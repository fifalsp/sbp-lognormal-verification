/-
Moments of the cycle counts `C_k` of the bipartite graph of the `±1` matrix
(proof of Theorem 2.5: `𝔼C_k = 0` and `𝔼C_k² ≤ 2k`), with
`C_k = (nm)^{-k/2} ∑_{i, j injective} ∏_ℓ G_{j_ℓ i_ℓ} G_{j_ℓ i_{ℓ+1}}`.
-/
import SBPParity.Defs

open Finset
open scoped BigOperators Classical

namespace SBPParity

/-- The entry `G_{j,i}` as a real number. -/
def ent {m n : ℕ} (G : Fin m → SignVec n) (j : Fin m) (i : Fin n) : ℝ := (((G j i : ℤˣ) : ℤ) : ℝ)

/-- The unnormalised `k`-cycle sum `∑_{i, j injective} ∏_ℓ G_{j_ℓ i_ℓ} G_{j_ℓ i_{ℓ+1}}`
(indices `ℓ` modulo `k`). -/
noncomputable def cycSum {m n : ℕ} (k : ℕ) (G : Fin m → SignVec n) : ℝ :=
  ∑ i : Fin k ↪ Fin n, ∑ j : Fin k ↪ Fin m,
    ∏ l : Fin k, ent G (j l) (i l) * ent G (j l) (i (finRotate k l))

/-! ### Orthogonality of products of entries -/

/-- `G_e` for a position `e = (j, i)`. -/
private def entP {m n : ℕ} (G : Fin m → SignVec n) (e : Fin m × Fin n) : ℝ := ent G e.1 e.2

private lemma entP_mul_self {m n : ℕ} (G : Fin m → SignVec n) (e : Fin m × Fin n) :
    entP G e * entP G e = 1 := by
  unfold entP ent
  rcases Int.units_eq_one_or (G e.1 e.2) with h | h <;> rw [h] <;> simp

/-- Flip the sign of `G` at the position `e₀`. -/
private def flipAt {m n : ℕ} (e₀ : Fin m × Fin n) (G : Fin m → SignVec n) : Fin m → SignVec n :=
  fun j i => if (j, i) = e₀ then -G j i else G j i

private lemma flipAt_involutive {m n : ℕ} (e₀ : Fin m × Fin n) :
    Function.Involutive (flipAt e₀) := by
  intro G
  funext j i
  by_cases h : (j, i) = e₀ <;> simp [flipAt, h]

private lemma entP_flipAt {m n : ℕ} (e₀ e : Fin m × Fin n) (G : Fin m → SignVec n) :
    entP (flipAt e₀ G) e = if e = e₀ then -entP G e else entP G e := by
  unfold entP ent flipAt
  simp only [Prod.mk.eta]
  split_ifs <;> simp

private lemma prod_flipAt {m n : ℕ} (e₀ : Fin m × Fin n) (S : Finset (Fin m × Fin n))
    (G : Fin m → SignVec n) :
    ∏ e ∈ S, entP (flipAt e₀ G) e =
      if e₀ ∈ S then -∏ e ∈ S, entP G e else ∏ e ∈ S, entP G e := by
  have hrest : ∀ e ∈ S.erase e₀, entP (flipAt e₀ G) e = entP G e := by
    intro e he
    rw [entP_flipAt, if_neg (Finset.ne_of_mem_erase he)]
  split_ifs with h
  · rw [← mul_prod_erase S (fun e => entP (flipAt e₀ G) e) h,
      ← mul_prod_erase S (fun e => entP G e) h, prod_congr rfl hrest, entP_flipAt,
      if_pos rfl, neg_mul]
  · refine prod_congr rfl fun e he => ?_
    rw [entP_flipAt, if_neg (fun h' : e = e₀ => h (h' ▸ he))]

private lemma sum_prod_prod_ne {m n : ℕ} {S T : Finset (Fin m × Fin n)} (hST : S ≠ T) :
    ∑ G : Fin m → SignVec n, (∏ e ∈ S, entP G e) * ∏ e ∈ T, entP G e = 0 := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀, ¬ (e₀ ∈ S ↔ e₀ ∈ T) := by
    by_contra h
    exact hST (Finset.ext fun e => not_not.mp fun h' => h ⟨e, h'⟩)
  have hneg : ∀ G : Fin m → SignVec n,
      (∏ e ∈ S, entP (flipAt e₀ G) e) * ∏ e ∈ T, entP (flipAt e₀ G) e =
        -((∏ e ∈ S, entP G e) * ∏ e ∈ T, entP G e) := by
    intro G
    rw [prod_flipAt, prod_flipAt]
    by_cases hS : e₀ ∈ S <;> by_cases hT : e₀ ∈ T <;> simp [hS, hT] at he₀ ⊢
  have h1 := Equiv.sum_comp (flipAt_involutive e₀).toPerm
    (fun G => (∏ e ∈ S, entP G e) * ∏ e ∈ T, entP G e)
  simp only [Function.Involutive.coe_toPerm, hneg, sum_neg_distrib] at h1
  linarith

private lemma sum_prod_prod_self {m n : ℕ} (S : Finset (Fin m × Fin n)) :
    ∑ G : Fin m → SignVec n, (∏ e ∈ S, entP G e) * ∏ e ∈ S, entP G e = 2 ^ (n * m) := by
  simp_rw [← prod_mul_distrib, entP_mul_self, prod_const_one]
  simp [Finset.card_univ, Fintype.card_units_int, ← pow_mul]

/-- Orthogonality: `𝔼[∏_{e ∈ S} G_e ∏_{e ∈ T} G_e] = [S = T]`. -/
private lemma sum_prod_prod {m n : ℕ} (S T : Finset (Fin m × Fin n)) :
    ∑ G : Fin m → SignVec n, (∏ e ∈ S, entP G e) * ∏ e ∈ T, entP G e =
      if S = T then 2 ^ (n * m) else 0 := by
  split_ifs with h
  · subst h
    exact sum_prod_prod_self S
  · exact sum_prod_prod_ne h

/-! ### The edge set of a cycle -/

/-- The edge set `{(j ℓ, i ℓ)} ∪ {(j ℓ, i (ℓ+1))}` of the cycle `(i, j)`. -/
private def cycE {m n k : ℕ} (i : Fin k ↪ Fin n) (j : Fin k ↪ Fin m) : Finset (Fin m × Fin n) :=
  univ.image (fun l => (j l, i l)) ∪ univ.image (fun l => (j l, i (finRotate k l)))

private lemma mem_cycE {m n k : ℕ} {i : Fin k ↪ Fin n} {j : Fin k ↪ Fin m}
    {e : Fin m × Fin n} :
    e ∈ cycE i j ↔ ∃ l, (j l, i l) = e ∨ (j l, i (finRotate k l)) = e := by
  simp only [cycE, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro (⟨l, hl⟩ | ⟨l, hl⟩)
    exacts [⟨l, Or.inl hl⟩, ⟨l, Or.inr hl⟩]
  · rintro ⟨l, hl | hl⟩
    exacts [Or.inl ⟨l, hl⟩, Or.inr ⟨l, hl⟩]

private lemma finRotate_ne_self {k : ℕ} (hk : 2 ≤ k) (l : Fin k) : finRotate k l ≠ l := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 2 := ⟨k - 2, by omega⟩
  rw [finRotate_succ_apply]
  intro h
  simp at h

private lemma cycE_inj1 {m n k : ℕ} (i : Fin k ↪ Fin n) (j : Fin k ↪ Fin m) :
    Function.Injective (fun l => (j l, i l)) :=
  fun _ _ h => j.injective (congrArg Prod.fst h)

private lemma cycE_inj2 {m n k : ℕ} (i : Fin k ↪ Fin n) (j : Fin k ↪ Fin m) :
    Function.Injective (fun l => (j l, i (finRotate k l))) :=
  fun _ _ h => j.injective (congrArg Prod.fst h)

private lemma cycE_disj {m n k : ℕ} (hk : 2 ≤ k) (i : Fin k ↪ Fin n) (j : Fin k ↪ Fin m) :
    Disjoint (univ.image (fun l => (j l, i l)))
      (univ.image (fun l => (j l, i (finRotate k l)))) := by
  rw [disjoint_left]
  intro e h1 h2
  simp only [mem_image, mem_univ, true_and] at h1 h2
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, hb⟩ := h2
  simp only [Prod.mk.injEq] at hb
  have hab : b = a := j.injective hb.1
  subst hab
  exact finRotate_ne_self hk b (i.injective hb.2)

private lemma prod_cyc_eq {m n k : ℕ} (hk : 2 ≤ k) (i : Fin k ↪ Fin n) (j : Fin k ↪ Fin m)
    (G : Fin m → SignVec n) :
    ∏ l : Fin k, ent G (j l) (i l) * ent G (j l) (i (finRotate k l)) =
      ∏ e ∈ cycE i j, entP G e := by
  rw [cycE, prod_union (cycE_disj hk i j), prod_image (by intro a _ b _ h; exact cycE_inj1 i j h),
    prod_image (by intro a _ b _ h; exact cycE_inj2 i j h), prod_mul_distrib]
  rfl

private lemma card_cycE {m n k : ℕ} (hk : 2 ≤ k) (i : Fin k ↪ Fin n) (j : Fin k ↪ Fin m) :
    #(cycE i j) = 2 * k := by
  rw [cycE, card_union_of_disjoint (cycE_disj hk i j), card_image_of_injective _ (cycE_inj1 i j),
    card_image_of_injective _ (cycE_inj2 i j), card_univ, Fintype.card_fin]
  ring

/-- Following the cycle one step: same edge set and agreement at `ℓ` give agreement
at `ℓ + 1`. -/
private lemma cyc_step {m n k : ℕ} (hk : 2 ≤ k) {i i' : Fin k ↪ Fin n} {j j' : Fin k ↪ Fin m}
    (hE : cycE i j = cycE i' j') {l : Fin k} (hi : i l = i' l) (hj : j l = j' l) :
    i (finRotate k l) = i' (finRotate k l) ∧ j (finRotate k l) = j' (finRotate k l) := by
  have hrot := finRotate_ne_self hk l
  have h1 : (j' l, i' (finRotate k l)) ∈ cycE i j := by
    rw [hE]
    exact mem_cycE.2 ⟨l, Or.inr rfl⟩
  have hi2 : i (finRotate k l) = i' (finRotate k l) := by
    obtain ⟨a, ha | ha⟩ := mem_cycE.1 h1
    · simp only [Prod.mk.injEq] at ha
      have hal : a = l := j.injective (ha.1.trans hj.symm)
      subst hal
      exact absurd (i'.injective (ha.2.symm.trans hi)) hrot
    · simp only [Prod.mk.injEq] at ha
      have hal : a = l := j.injective (ha.1.trans hj.symm)
      subst hal
      exact ha.2
  refine ⟨hi2, ?_⟩
  have h2 : (j' (finRotate k l), i' (finRotate k l)) ∈ cycE i j := by
    rw [hE]
    exact mem_cycE.2 ⟨_, Or.inl rfl⟩
  obtain ⟨a, ha | ha⟩ := mem_cycE.1 h2
  · simp only [Prod.mk.injEq] at ha
    have hal : a = finRotate k l := i.injective (ha.2.trans hi2.symm)
    subst hal
    exact ha.1
  · simp only [Prod.mk.injEq] at ha
    have hal : a = l := (finRotate k).injective (i.injective (ha.2.trans hi2.symm))
    subst hal
    exact absurd (j'.injective (ha.1.symm.trans hj)) hrot

/-- A cycle is determined by its edge set together with `i 0` and `j 0`. -/
private lemma cyc_unique {m n k : ℕ} (hk : 2 ≤ k) {i i' : Fin k ↪ Fin n}
    {j j' : Fin k ↪ Fin m} (hE : cycE i j = cycE i' j') (z : Fin k) (hz : z.val = 0)
    (hi : i z = i' z) (hj : j z = j' z) : i = i' ∧ j = j' := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hz0 : z = 0 := by
    ext
    simpa using hz
  subst hz0
  have key : ∀ l : Fin (K + 1), i l = i' l ∧ j l = j' l := by
    intro l
    induction l using Fin.induction with
    | zero => exact ⟨hi, hj⟩
    | succ l ih =>
      have h := cyc_step hk hE ih.1 ih.2
      rwa [finRotate_succ_apply, Fin.coeSucc_eq_succ] at h
  exact ⟨Function.Embedding.ext fun l => (key l).1, Function.Embedding.ext fun l => (key l).2⟩

/-- At most `2k` cycles share a given edge set. -/
private lemma card_same_cycE_le {m n k : ℕ} (hk : 2 ≤ k)
    (c : (Fin k ↪ Fin n) × (Fin k ↪ Fin m)) :
    #(univ.filter fun c' : (Fin k ↪ Fin n) × (Fin k ↪ Fin m) =>
      cycE c.1 c.2 = cycE c'.1 c'.2) ≤ 2 * k := by
  let z : Fin k := ⟨0, by omega⟩
  rw [← card_cycE hk c.1 c.2]
  apply card_le_card_of_injOn (fun c' => (c'.2 z, c'.1 z))
  · intro c' hc'
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hc'
    simp only [mem_coe]
    rw [hc']
    exact mem_cycE.2 ⟨z, Or.inl rfl⟩
  · intro c' hc' c'' hc'' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hc' hc''
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := cyc_unique hk (hc'.symm.trans hc'') z rfl h.2 h.1
    exact Prod.ext h1 h2

/-! ### Moments of the cycle sums -/

private lemma cycSum_eq {m n k : ℕ} (hk : 2 ≤ k) (G : Fin m → SignVec n) :
    cycSum k G = ∑ c : (Fin k ↪ Fin n) × (Fin k ↪ Fin m), ∏ e ∈ cycE c.1 c.2, entP G e := by
  rw [cycSum, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => prod_cyc_eq hk i j G

private lemma sum_cycSum_mul {m n k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ∑ G : Fin m → SignVec n, cycSum k G * cycSum l G =
      ∑ c : (Fin k ↪ Fin n) × (Fin k ↪ Fin m), ∑ c' : (Fin l ↪ Fin n) × (Fin l ↪ Fin m),
        if cycE c.1 c.2 = cycE c'.1 c'.2 then (2 : ℝ) ^ (n * m) else 0 := by
  simp_rw [cycSum_eq hk, cycSum_eq hl, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c' _ => sum_prod_prod _ _

/-- `𝔼 C_k = 0` for `k ≥ 2`. -/
theorem cyc_mean {m n k : ℕ} (hk : 2 ≤ k) :
    (∑ G : Fin m → SignVec n, cycSum k G) / 2 ^ (n * m) = 0 := by
  have h : ∑ G : Fin m → SignVec n, cycSum k G = 0 := by
    simp_rw [cycSum_eq hk]
    rw [sum_comm]
    refine sum_eq_zero fun c _ => ?_
    have hne : cycE c.1 c.2 ≠ ∅ := by
      intro h
      have := card_cycE hk c.1 c.2
      rw [h, card_empty] at this
      omega
    have := sum_prod_prod_ne (T := ∅) hne
    simpa only [prod_empty, mul_one] using this
  rw [h, zero_div]

/-- `𝔼 C_k C_l = 0` for `2 ≤ k < l`. -/
theorem cyc_orth {m n k l : ℕ} (hk : 2 ≤ k) (hkl : k < l) :
    (∑ G : Fin m → SignVec n, cycSum k G * cycSum l G) / 2 ^ (n * m) = 0 := by
  have hl : 2 ≤ l := by omega
  have h : ∑ G : Fin m → SignVec n, cycSum k G * cycSum l G = 0 := by
    rw [sum_cycSum_mul hk hl]
    refine sum_eq_zero fun c _ => sum_eq_zero fun c' _ => if_neg fun h => ?_
    have h1 := card_cycE hk c.1 c.2
    have h2 := card_cycE hl c'.1 c'.2
    rw [h] at h1
    omega
  rw [h, zero_div]

/-- `𝔼 C_k² ≤ 2k`, i.e. `𝔼 (cycSum k)² ≤ 2k (nm)^k`. -/
theorem cyc_sq_le {m n k : ℕ} (hk : 2 ≤ k) :
    (∑ G : Fin m → SignVec n, cycSum k G ^ 2) / 2 ^ (n * m) ≤ 2 * k * ((n : ℝ) * m) ^ k := by
  simp_rw [sq]
  rw [sum_cycSum_mul hk hk]
  have hpos : (0 : ℝ) < 2 ^ (n * m) := by positivity
  rw [div_le_iff₀ hpos]
  calc ∑ c : (Fin k ↪ Fin n) × (Fin k ↪ Fin m), ∑ c' : (Fin k ↪ Fin n) × (Fin k ↪ Fin m),
        (if cycE c.1 c.2 = cycE c'.1 c'.2 then (2 : ℝ) ^ (n * m) else 0)
      ≤ ∑ _c : (Fin k ↪ Fin n) × (Fin k ↪ Fin m), (2 * k : ℝ) * 2 ^ (n * m) := by
        refine sum_le_sum fun c _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_same_cycE_le hk c) hpos.le
    _ = (2 * k : ℝ) * ((n.descFactorial k : ℝ) * m.descFactorial k) * 2 ^ (n * m) := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_embedding_eq,
          Fintype.card_embedding_eq]
        simp only [Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        ring
    _ ≤ 2 * k * ((n : ℝ) * m) ^ k * 2 ^ (n * m) := by
        rw [mul_pow]
        gcongr <;> exact_mod_cast Nat.descFactorial_le_pow _ _

end SBPParity
