/-
Theorem 2.4, the two estimates of the revised proof:
* `freezing_gap`: for two vectors at Hamming distance `1 ≤ ℓ ≤ δ₂ n`,
  `ℙ(E₁) − ℙ(E₁ ∩ E₂) ≥ c √(ℓ/n)`, where `Eᵢ = {|⟨g, Xᵢ⟩| ≤ κ√n}` (the event used in the
  previous version of the paper was not contained in `E₁ ∩ E₂ᶜ`);
* `sum_choose_exp_tendsto`: `∑_{ℓ=1}^{δn} C(n,ℓ) e^{−c√(ℓn)} → 0` for small `δ`.

Proof of `freezing_gap`. Write `J = {i : xᵢ ≠ yᵢ}`, `ℓ = |J|`, `c = κ√n`, and split
`ε = g * x` into its coordinates in `J` and outside `J` (`split_sum`):
`⟨g,x⟩ = B₁ + B₂`, `⟨g,y⟩ = B₂ − B₁` with independent Rademacher sums `B₁` (length `ℓ`) and
`B₂` (length `n − ℓ`). Then `Pn − q2 = ℙ(|B₁+B₂| ≤ c < |B₂−B₁|)` (`gap_eq`), which is at least
`ℙ(−c ≤ B₁ < 0, c − |B₁| < B₂ ≤ c + |B₁|)`. The window `(c − j, c + j]` contains `j` points of
the support of `B₂`, each of probability `≥ e^{−16κ²}/(4√n)` (`local_lower`, `count_window`),
and `𝔼[|B₁|; −c ≤ B₁ < 0] ≥ √ℓ/18` for `ℓ ≤ κ² n/324` (`H_lower`, from the second and fourth
moments of `B₁`, `mom2`, `mom4`).

**Note on `sum_choose_exp_tendsto`.** As typed, the bound variable `δ` in `∃ δ > 0, …⌊δ * n⌋₊…`
is elaborated in `ℕ` (from `δ * n` with `n : ℕ`), which makes the statement false for small
`c₀` (`sum_choose_exp_tendsto_nat_false`). The intended statement, with `δ : ℝ`, is proved as
`sum_choose_exp_tendsto_real`.
-/
import SBPParity.PairDefs

open Finset Filter Topology
open scoped BigOperators Classical

namespace SBPParity

/-- Sum of a sign vector indexed by a finite type. -/
private noncomputable def sS {ι : Type*} [Fintype ι] (u : ι → ℤˣ) : ℝ :=
  ∑ i, (((u i : ℤˣ) : ℤ) : ℝ)

private lemma sum_units_int (g : ℤˣ → ℝ) : ∑ a : ℤˣ, g a = g 1 + g (-1) := by
  have : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [this, Finset.sum_pair (by decide)]

private lemma sS_cons {m : ℕ} (a : ℤˣ) (u : Fin m → ℤˣ) :
    sS (Fin.cons a u : Fin (m + 1) → ℤˣ) = ((a : ℤ) : ℝ) + sS u := by
  simp [sS, Fin.sum_univ_succ]

private lemma sum_fin_succ (m : ℕ) (f : ℝ → ℝ) :
    ∑ u : Fin (m + 1) → ℤˣ, f (sS u) = ∑ u : Fin m → ℤˣ, (f (sS u + 1) + f (sS u - 1)) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ => ℤˣ))
    (fun p => f (sS (Fin.cons p.1 p.2 : Fin (m + 1) → ℤˣ))) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, sum_units_int, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [sS_cons, sS_cons]
  simp only [Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg]
  ring_nf

private lemma sum_transport {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (h : Fintype.card ι = m)
    (f : ℝ → ℝ) : ∑ u : ι → ℤˣ, f (sS u) = ∑ u : Fin m → ℤˣ, f (sS u) := by
  let e : ι ≃ Fin m := Fintype.equivFinOfCardEq h
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl ℤˣ)) _ _ (fun u => ?_)
  congr 1
  simp only [sS, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_def]
  exact (Equiv.sum_comp e.symm (fun j => (((u j : ℤˣ) : ℤ) : ℝ))).symm

private lemma sum_binom (m : ℕ) : ∀ f : ℝ → ℝ,
    ∑ u : Fin m → ℤˣ, f (sS u) = ∑ k ∈ range (m + 1), (m.choose k : ℝ) * f (m - 2 * k) := by
  induction m with
  | zero => intro f; simp [sS]
  | succ m ih =>
    intro f
    rw [sum_fin_succ, ih (fun s => f (s + 1) + f (s - 1))]
    simp only [mul_add, Finset.sum_add_distrib]
    have hA : ∑ k ∈ range (m + 1), (m.choose k : ℝ) * f ((m : ℝ) - 2 * k + 1) =
        ∑ k ∈ range (m + 1), (m.choose (k + 1) : ℝ) *
          f (((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) + f ((m + 1 : ℕ) : ℝ) := by
      have h1 : ∑ k ∈ range (m + 2), (m.choose k : ℝ) * f ((m : ℝ) - 2 * k + 1) =
          ∑ k ∈ range (m + 1), (m.choose k : ℝ) * f ((m : ℝ) - 2 * k + 1) := by
        rw [Finset.sum_range_succ, Nat.choose_succ_self]; simp
      rw [← h1, Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        congr 2; push_cast; ring
      · simp
    have hB : ∑ k ∈ range (m + 1), (m.choose k : ℝ) * f ((m : ℝ) - 2 * k - 1) =
        ∑ k ∈ range (m + 1), (m.choose k : ℝ) *
          f (((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      congr 2; push_cast; ring
    rw [hA, hB, Finset.sum_range_succ' _ (m + 1)]
    have hC : ∀ k ∈ range (m + 1), ((m + 1).choose (k + 1) : ℝ) *
        f (((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) =
        (m.choose k : ℝ) * f (((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) +
        (m.choose (k + 1) : ℝ) * f (((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) := by
      intro k _; rw [Nat.choose_succ_succ', Nat.cast_add, add_mul]
    rw [Finset.sum_congr rfl hC, Finset.sum_add_distrib]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, CharP.cast_eq_zero, mul_zero,
      sub_zero]
    ring

private lemma card_signs (m : ℕ) : ∑ _u : Fin m → ℤˣ, (1 : ℝ) = 2 ^ m := by
  simp [Finset.card_univ, Fintype.card_units_int]

private lemma mom2 (m : ℕ) : ∑ u : Fin m → ℤˣ, (sS u) ^ 2 = m * 2 ^ m := by
  induction m with
  | zero => simp [sS]
  | succ m ih =>
    rw [sum_fin_succ (f := fun s => s ^ 2)]
    have : ∀ u : Fin m → ℤˣ, (sS u + 1) ^ 2 + (sS u - 1) ^ 2 = 2 * (sS u) ^ 2 + 2 * 1 :=
      fun u => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, ih, card_signs]
    push_cast; ring

private lemma mom4 (m : ℕ) : ∑ u : Fin m → ℤˣ, (sS u) ^ 4 = (3 * m ^ 2 - 2 * m) * 2 ^ m := by
  induction m with
  | zero => simp [sS]
  | succ m ih =>
    rw [sum_fin_succ (f := fun s => s ^ 4)]
    have : ∀ u : Fin m → ℤˣ, (sS u + 1) ^ 4 + (sS u - 1) ^ 4 =
        2 * (sS u) ^ 4 + 12 * (sS u) ^ 2 + 2 * 1 := fun u => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, ih, card_signs, mom2]
    push_cast; ring

private lemma sS_neg {ι : Type*} [Fintype ι] (u : ι → ℤˣ) : sS (-u) = - sS u := by
  simp [sS, Finset.sum_neg_distrib]

private lemma sum_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) :
    ∑ u : ι → ℤˣ, f (sS u) = ∑ u : ι → ℤˣ, f (- sS u) :=
  Fintype.sum_equiv (Equiv.neg _) _ _ (fun u => by simp [sS_neg])


/-! ### First and absolute moments of a Rademacher sum -/

private lemma sq_le_aux {A s : ℝ} (hA : 0 < A) : s ^ 2 ≤ A * |s| + s ^ 4 / A ^ 2 := by
  rcases le_or_gt |s| A with h | h
  · have h1 : s ^ 2 ≤ A * |s| := by
      rw [← sq_abs]; nlinarith [abs_nonneg s]
    have h2 : 0 ≤ s ^ 4 / A ^ 2 := by positivity
    linarith
  · have h1 : s ^ 2 ≤ s ^ 4 / A ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : A ^ 2 ≤ s ^ 2 := by
        have h3 := mul_pos (sub_pos.2 h) (by linarith : 0 < |s| + A)
        nlinarith [sq_abs s]
      nlinarith [sq_nonneg s]
    have h2 : 0 ≤ A * |s| := by positivity
    linarith

private lemma abs_mom (m : ℕ) (hm : 1 ≤ m) :
    (2 / 9) * Real.sqrt m * 2 ^ m ≤ ∑ u : Fin m → ℤˣ, |sS u| := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set r := Real.sqrt m with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = m := Real.sq_sqrt (by linarith)
  set A := 3 * r with hA_def
  have hA : 0 < A := by positivity
  have key : ∑ u : Fin m → ℤˣ, (sS u) ^ 2 ≤
      ∑ u : Fin m → ℤˣ, (A * |sS u| + (sS u) ^ 4 / A ^ 2) :=
    Finset.sum_le_sum (fun u _ => sq_le_aux hA)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, mom2, mom4] at key
  have hA2 : A ^ 2 = 9 * m := by rw [hA_def, mul_pow, hr2]; ring
  rw [hA2] at key
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have h4 : (3 * (m : ℝ) ^ 2 - 2 * m) * 2 ^ m / (9 * m) ≤ (m / 3) * 2 ^ m := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hS : (2 / 3) * (m : ℝ) * 2 ^ m ≤ 3 * r * ∑ u : Fin m → ℤˣ, |sS u| := by
    rw [hA_def] at key; linarith
  have : (2 / 9) * r * 2 ^ m * (3 * r) ≤ (∑ u : Fin m → ℤˣ, |sS u|) * (3 * r) := by
    have e : (2 / 9) * r * 2 ^ m * (3 * r) = (2 / 3) * (r ^ 2) * 2 ^ m := by ring
    rw [e, hr2]; linarith
  exact le_of_mul_le_mul_right this (by positivity)

private lemma H_lower (m : ℕ) (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    (hmc : 18 * (m : ℝ) ≤ c * Real.sqrt m) :
    Real.sqrt m * 2 ^ m / 18 ≤
      ∑ u : Fin m → ℤˣ, (if -c ≤ sS u ∧ sS u < 0 then - sS u else 0) := by
  set g : ℝ → ℝ := fun s => if s < 0 then -s else 0 with hg
  have habs : ∀ s : ℝ, |s| = g s + g (-s) := by
    intro s
    simp only [hg]
    by_cases h1 : s < 0
    · rw [if_pos h1, if_neg (by linarith), abs_of_neg h1]; ring
    · rw [if_neg h1, abs_of_nonneg (by linarith)]
      by_cases h2 : -s < 0
      · rw [if_pos h2]; ring
      · rw [if_neg h2]; linarith
  have hpt : ∀ s : ℝ, g s - s ^ 2 / c ≤ (if -c ≤ s ∧ s < 0 then -s else 0) := by
    intro s
    have hsq : 0 ≤ s ^ 2 / c := by positivity
    simp only [hg]
    by_cases h1 : s < 0
    · rw [if_pos h1]
      by_cases h2 : -c ≤ s
      · rw [if_pos ⟨h2, h1⟩]; linarith
      · rw [if_neg (fun h => h2 h.1)]
        have : -s ≤ s ^ 2 / c := by
          rw [le_div_iff₀ hc]; nlinarith
        linarith
    · rw [if_neg h1, if_neg (fun h => h1 h.2)]; linarith
  have hsum : ∑ u : Fin m → ℤˣ, (g (sS u) - (sS u) ^ 2 / c) ≤
      ∑ u : Fin m → ℤˣ, (if -c ≤ sS u ∧ sS u < 0 then - sS u else 0) :=
    Finset.sum_le_sum (fun u _ => hpt _)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, mom2] at hsum
  have h2g : ∑ u : Fin m → ℤˣ, |sS u| = 2 * ∑ u : Fin m → ℤˣ, g (sS u) := by
    simp only [habs]
    rw [Finset.sum_add_distrib, ← sum_symm (ι := Fin m) g]; ring
  have hab := abs_mom m hm
  have hmc' : (m : ℝ) * 2 ^ m / c ≤ Real.sqrt m * 2 ^ m / 18 := by
    rw [div_le_div_iff₀ hc (by norm_num)]
    have : (0 : ℝ) ≤ 2 ^ m := by positivity
    nlinarith
  linarith

/-! ### A local lower bound for binomial probabilities -/

private lemma cb_lower (K : ℕ) (hK : 1 ≤ K) :
    (16 : ℝ) ^ K ≤ 4 * K * (K.centralBinom : ℝ) ^ 2 := by
  induction K, hK using Nat.le_induction with
  | base => norm_num [Nat.centralBinom_eq_two_mul_choose]
  | succ K hK ih =>
    have hrec : ((K : ℝ) + 1) * ((K + 1).centralBinom : ℝ) =
        2 * (2 * K + 1) * (K.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ K
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    set a := (K.centralBinom : ℝ)
    set b := ((K + 1).centralBinom : ℝ)
    push_cast
    have h1 : (16 : ℝ) ^ (K + 1) * (K + 1) ≤ 4 * (((K : ℝ) + 1) * b) ^ 2 := by
      rw [hrec, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 16 * (K + 1)),
        sq_nonneg a]
    have hpos : (0 : ℝ) < K + 1 := by linarith
    have : (16 : ℝ) ^ (K + 1) * (K + 1) ≤ (4 * ((K : ℝ) + 1) * b ^ 2) * (K + 1) := by
      nlinarith [h1]
    exact le_of_mul_le_mul_right this hpos

private lemma cb_lower' (K : ℕ) (hK : 1 ≤ K) :
    (4 : ℝ) ^ K ≤ 2 * Real.sqrt K * (K.centralBinom : ℝ) := by
  have h := cb_lower K hK
  have hs : Real.sqrt K ^ 2 = K := Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 : 0 ≤ 2 * Real.sqrt K * (K.centralBinom : ℝ) := by positivity
  by_contra hcon
  push_neg at hcon
  have h1 : (2 * Real.sqrt K * (K.centralBinom : ℝ)) ^ 2 < ((4 : ℝ) ^ K) ^ 2 :=
    pow_lt_pow_left₀ hcon h0 (by norm_num)
  have e1 : ((4 : ℝ) ^ K) ^ 2 = 16 ^ K := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (2 * Real.sqrt K * (K.centralBinom : ℝ)) ^ 2 = 4 * K * (K.centralBinom : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, hs]; ring
  linarith

private lemma mid_lower (m : ℕ) (hm : 2 ≤ m) :
    (2 : ℝ) ^ m ≤ 4 * Real.sqrt ((m / 2 : ℕ) : ℝ) * (m.choose (m / 2) : ℝ) := by
  set K := m / 2 with hK_def
  have hK : 1 ≤ K := by omega
  have h1 : 2 * K ≤ m := by omega
  have h2 : m ≤ 2 * K + 1 := by omega
  have hc : (K.centralBinom : ℝ) ≤ m.choose K := by
    rw [Nat.centralBinom_eq_two_mul_choose]; exact_mod_cast Nat.choose_le_choose K h1
  have hp : (2 : ℝ) ^ m ≤ 2 * 4 ^ K := by
    calc (2 : ℝ) ^ m ≤ 2 ^ (2 * K + 1) := pow_le_pow_right₀ (by norm_num) h2
      _ = 2 * 4 ^ K := by rw [pow_succ, pow_mul]; norm_num; ring
  have := cb_lower' K hK
  have hsq : 0 ≤ Real.sqrt K := Real.sqrt_nonneg _
  calc (2 : ℝ) ^ m ≤ 2 * 4 ^ K := hp
    _ ≤ 2 * (2 * Real.sqrt K * K.centralBinom) := by linarith
    _ ≤ 4 * Real.sqrt K * m.choose K := by nlinarith

private lemma choose_step (m i : ℕ) (hi : i < m) {ρ : ℝ} (hρ : ρ * ((m : ℝ) - i) ≤ i + 1) :
    ρ * (m.choose (i + 1) : ℝ) ≤ m.choose i := by
  have h := Nat.choose_succ_right_eq m i
  have h' : (m.choose (i + 1) : ℝ) * ((i : ℝ) + 1) = (m.choose i : ℝ) * ((m : ℝ) - i) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) h
    simpa [Nat.cast_sub hi.le] using this
  have hci : (0 : ℝ) ≤ m.choose i := Nat.cast_nonneg _
  have : ρ * (m.choose (i + 1) : ℝ) * ((i : ℝ) + 1) ≤ (m.choose i : ℝ) * ((i : ℝ) + 1) := by
    calc ρ * (m.choose (i + 1) : ℝ) * ((i : ℝ) + 1)
        = (m.choose i : ℝ) * (ρ * ((m : ℝ) - i)) := by rw [mul_assoc, h']; ring
      _ ≤ (m.choose i : ℝ) * ((i : ℝ) + 1) := mul_le_mul_of_nonneg_left hρ hci
  exact le_of_mul_le_mul_right this (by positivity)

private lemma choose_iter (m k : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i, k ≤ i → i < m → ρ * ((m : ℝ) - i) ≤ i + 1) :
    ∀ p i, k ≤ i → i + p ≤ m → ρ ^ p * (m.choose (i + p) : ℝ) ≤ m.choose i := by
  intro p
  induction p with
  | zero => intro i _ _; simp
  | succ p ih =>
    intro i hki hip
    have h1 := ih (i + 1) (by omega) (by omega)
    have h2 := choose_step m i (by omega) (hρ i hki (by omega))
    rw [show i + (p + 1) = i + 1 + p by ring, pow_succ]
    calc ρ ^ p * ρ * (m.choose (i + 1 + p) : ℝ) = ρ * (ρ ^ p * m.choose (i + 1 + p)) := by ring
      _ ≤ ρ * m.choose (i + 1) := mul_le_mul_of_nonneg_left h1 hρ0
      _ ≤ m.choose i := h2

private lemma exp_neg_two_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have h2 : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [h2]
  have hpos : 0 < 1 + 2 * t := by linarith
  calc (Real.exp (2 * t))⁻¹ ≤ (1 + 2 * t)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 - t := by rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith

private lemma local_lower {κ : ℝ} (hκ : 0 < κ) {n m k : ℕ} (hn : 256 * κ ^ 2 + 4 ≤ (n : ℝ))
    (hm1 : (n : ℝ) ≤ 2 * m) (hm2 : m ≤ n) (hk : 2 * k ≤ m)
    (hd : (m : ℝ) - 2 * k ≤ 2 * κ * Real.sqrt n) :
    Real.exp (-16 * κ ^ 2) / 4 / Real.sqrt n * 2 ^ m ≤ (m.choose k : ℝ) := by
  have hn0 : (0 : ℝ) < n := by nlinarith [sq_nonneg κ]
  set sn := Real.sqrt n with hsn
  have hsn0 : 0 < sn := Real.sqrt_pos.2 hn0
  have hsn2 : sn ^ 2 = n := Real.sq_sqrt hn0.le
  have hsn16 : 16 * κ ≤ sn := by nlinarith
  have hm2' : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := by nlinarith [sq_nonneg κ]
    exact_mod_cast this
  have hmR : (0 : ℝ) < m := by positivity
  set K := m / 2 with hK
  have hkK : k ≤ K := by omega
  set p := K - k with hp
  have hKk : k + p = K := by omega
  have hk' : 2 * (k : ℝ) ≤ m := by exact_mod_cast hk
  set d : ℝ := (m : ℝ) - 2 * k with hd_def
  have hd0 : 0 ≤ d := by linarith
  have hmk : (0 : ℝ) < (m : ℝ) - k := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2'
    linarith
  set ρ : ℝ := (k : ℝ) / ((m : ℝ) - k) with hρ_def
  have hρ0 : 0 ≤ ρ := by positivity
  have hρstep : ∀ i, k ≤ i → i < m → ρ * ((m : ℝ) - i) ≤ i + 1 := by
    intro i hki him
    have hki' : (k : ℝ) ≤ i := by exact_mod_cast hki
    have him' : (i : ℝ) < m := by exact_mod_cast him
    rw [hρ_def, div_mul_eq_mul_div, div_le_iff₀ hmk]
    nlinarith
  have hiter := choose_iter m k hρ0 hρstep p k le_rfl (by omega)
  rw [hKk] at hiter
  set t : ℝ := 2 * d / m with ht_def
  have ht0 : 0 ≤ t := by positivity
  have hks : 16 * κ * sn ≤ sn * sn := mul_le_mul_of_nonneg_right hsn16 hsn0.le
  have ht_half : t ≤ 1 / 2 := by
    rw [ht_def, div_le_iff₀ hmR]
    have : sn * sn = n := by rw [← hsn2]; ring
    linarith
  have hρt : 1 - t ≤ ρ := by
    have h1 : d ≤ t * ((m : ℝ) - k) := by
      rw [ht_def, div_mul_eq_mul_div, le_div_iff₀ hmR]
      nlinarith [sq_nonneg d]
    rw [hρ_def, le_div_iff₀ hmk]
    linarith
  have hpow : Real.exp (-2 * t * p) ≤ ρ ^ p := by
    calc Real.exp (-2 * t * p) = (Real.exp (-2 * t)) ^ p := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 - t) ^ p := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_le ht0 ht_half) p
      _ ≤ ρ ^ p := pow_le_pow_left₀ (by linarith) hρt p
  have hp2 : 2 * (p : ℝ) ≤ d := by
    have h1 : 2 * p + 2 * k ≤ m := by omega
    have h2 : ((2 * p + 2 * k : ℕ) : ℝ) ≤ m := by exact_mod_cast h1
    push_cast at h2; linarith
  have htp : 2 * t * p ≤ 16 * κ ^ 2 := by
    have h1 : 2 * t * p ≤ t * d := by
      have := mul_le_mul_of_nonneg_left hp2 ht0; linarith
    have h2 : t * d ≤ 16 * κ ^ 2 := by
      rw [ht_def, div_mul_eq_mul_div, div_le_iff₀ hmR]
      have hd2 : d ^ 2 ≤ 4 * κ ^ 2 * n := by
        have h3 : d ^ 2 ≤ (2 * κ * sn) ^ 2 := pow_le_pow_left₀ hd0 hd 2
        have h4 : (2 * κ * sn) ^ 2 = 4 * κ ^ 2 * n := by rw [mul_pow, hsn2]; ring
        linarith
      have h5 := mul_le_mul_of_nonneg_left hm1 (sq_nonneg κ)
      have h6 : d * d = d ^ 2 := by ring
      linarith
    linarith
  have hmid := mid_lower m hm2'
  have hKn : Real.sqrt (K : ℝ) ≤ sn :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show K ≤ n by omega))
  have hmid' : (2 : ℝ) ^ m ≤ 4 * sn * m.choose K := by
    calc (2 : ℝ) ^ m ≤ 4 * Real.sqrt K * m.choose K := hmid
      _ ≤ 4 * sn * m.choose K := by gcongr
  have hE : Real.exp (-16 * κ ^ 2) ≤ ρ ^ p := le_trans (Real.exp_le_exp.2 (by linarith)) hpow
  calc Real.exp (-16 * κ ^ 2) / 4 / sn * 2 ^ m ≤ ρ ^ p / 4 / sn * (4 * sn * m.choose K) := by
        gcongr
    _ = ρ ^ p * m.choose K := by field_simp
    _ ≤ m.choose k := hiter


/-- At least `j` lattice points of the support of a Rademacher sum of length `m` fall in the
window `(c - j, c + j]`, each carrying probability `≳ 1/√n`. -/
private lemma count_window {κ : ℝ} (hκ : 0 < κ) {n m : ℕ} (hn : 256 * κ ^ 2 + 4 ≤ (n : ℝ))
    (hm1 : (n : ℝ) ≤ 2 * m) (hm2 : m ≤ n) (j : ℕ) (hj : (j : ℝ) ≤ κ * Real.sqrt n) :
    j * (Real.exp (-16 * κ ^ 2) / 4 / Real.sqrt n * 2 ^ m) ≤
      ∑ v : Fin m → ℤˣ, (if κ * Real.sqrt n - j < sS v ∧ sS v ≤ κ * Real.sqrt n + j
        then (1 : ℝ) else 0) := by
  have hb := sum_binom m (fun s => if κ * Real.sqrt n - j < s ∧ s ≤ κ * Real.sqrt n + j
    then (1 : ℝ) else 0)
  simp only at hb
  rw [hb]
  set c := κ * Real.sqrt n with hc
  set L := Real.exp (-16 * κ ^ 2) / 4 / Real.sqrt n * 2 ^ m with hL
  have hn0 : (0 : ℝ) < n := by nlinarith [sq_nonneg κ]
  have hsn0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hsn2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hsn16 : 16 * κ ≤ Real.sqrt n := by nlinarith
  have hks : 16 * κ * Real.sqrt n ≤ Real.sqrt n * Real.sqrt n :=
    mul_le_mul_of_nonneg_right hsn16 hsn0.le
  have hc16 : 16 * c ≤ n := by
    have : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    rw [hc]; linarith
  have hc0 : 0 ≤ c := by positivity
  set α : ℝ := ((m : ℝ) - c - j) / 2 with hα
  have hα0 : 0 ≤ α := by rw [hα]; linarith
  set S := Finset.Ico ⌈α⌉₊ ⌈α + j⌉₊ with hS
  have hcard : S.card = j := by
    rw [hS, Nat.card_Ico, Nat.ceil_add_natCast hα0]; omega
  have hsub : S ⊆ range (m + 1) := by
    intro k hk
    rw [hS, Finset.mem_Ico] at hk
    have h2 : (k : ℝ) < α + j := Nat.lt_ceil.1 hk.2
    rw [Finset.mem_range]
    have : (k : ℝ) < m + 1 := by rw [hα] at h2; linarith
    exact_mod_cast this
  have hterm : ∀ k ∈ S, L ≤ (m.choose k : ℝ) *
      (if c - j < (m : ℝ) - 2 * k ∧ (m : ℝ) - 2 * k ≤ c + j then 1 else 0) := by
    intro k hk
    rw [hS, Finset.mem_Ico] at hk
    have h1 : α ≤ k := Nat.ceil_le.1 hk.1
    have h2 : (k : ℝ) < α + j := Nat.lt_ceil.1 hk.2
    rw [hα] at h1 h2
    rw [if_pos ⟨by linarith, by linarith⟩, mul_one]
    apply local_lower hκ hn hm1 hm2
    · have : ((2 * k : ℕ) : ℝ) ≤ m := by push_cast; linarith
      exact_mod_cast this
    · linarith
  calc (j : ℝ) * L = ∑ k ∈ S, L := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ k ∈ S, (m.choose k : ℝ) *
        (if c - j < (m : ℝ) - 2 * k ∧ (m : ℝ) - 2 * k ≤ c + j then 1 else 0) :=
      Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ range (m + 1), (m.choose k : ℝ) *
        (if c - j < (m : ℝ) - 2 * k ∧ (m : ℝ) - 2 * k ≤ c + j then 1 else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro k _ _
      apply mul_nonneg (Nat.cast_nonneg _)
      split_ifs <;> norm_num

/-! ### Splitting `g` into the coordinates where `x` and `y` differ and the rest -/

private lemma units_ne_val {a b : ℤˣ} (h : a ≠ b) :
    (((b : ℤˣ) : ℤ) : ℝ) = -(((a : ℤˣ) : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> simp_all

private lemma split_sum {n : ℕ} (x y : SignVec n) (F : ℝ → ℝ → ℝ) :
    ∑ g : SignVec n, F (ip g x) (ip g y) =
      ∑ u : {i // x i ≠ y i} → ℤˣ, ∑ v : {i // ¬ x i ≠ y i} → ℤˣ,
        F (sS u + sS v) (sS v - sS u) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.mulRight x).trans
    (Equiv.piEquivPiSubtypeProd (fun i => x i ≠ y i) (fun _ => ℤˣ))) _ _ (fun g => ?_)
  simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.piEquivPiSubtypeProd_apply]
  have e1 : ∀ i, ((((g * x) i : ℤˣ) : ℤ) : ℝ) =
      (((g i : ℤˣ) : ℤ) : ℝ) * (((x i : ℤˣ) : ℤ) : ℝ) := by
    intro i; simp [Pi.mul_apply, Units.val_mul, Int.cast_mul]
  have hX : ip g x = sS (fun i : {i // x i ≠ y i} => (g * x) i) +
      sS (fun i : {i // ¬ x i ≠ y i} => (g * x) i) := by
    simp only [sS, e1, ip]
    exact (Fintype.sum_subtype_add_sum_subtype (fun i => x i ≠ y i)
      (fun i => (((g i : ℤˣ) : ℤ) : ℝ) * (((x i : ℤˣ) : ℤ) : ℝ))).symm
  have hY : ip g y = sS (fun i : {i // ¬ x i ≠ y i} => (g * x) i) -
      sS (fun i : {i // x i ≠ y i} => (g * x) i) := by
    simp only [sS, e1, ip]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => x i ≠ y i)]
    have h1 : ∑ i : {i // x i ≠ y i}, (((g i : ℤˣ) : ℤ) : ℝ) * (((y i : ℤˣ) : ℤ) : ℝ) =
        - ∑ i : {i // x i ≠ y i}, (((g i : ℤˣ) : ℤ) : ℝ) * (((x i : ℤˣ) : ℤ) : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [units_ne_val i.2]; ring
    have h2 : ∑ i : {i // ¬ x i ≠ y i}, (((g i : ℤˣ) : ℤ) : ℝ) * (((y i : ℤˣ) : ℤ) : ℝ) =
        ∑ i : {i // ¬ x i ≠ y i}, (((g i : ℤˣ) : ℤ) : ℝ) * (((x i : ℤˣ) : ℤ) : ℝ) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← not_not.1 i.2]
    rw [h1, h2]; ring
  rw [hX, hY]

private lemma gap_eq {n : ℕ} (x y : SignVec n) (c : ℝ) :
    Pn n c - q2 c x y =
      (∑ g : SignVec n, if |ip g x| ≤ c ∧ ¬ |ip g y| ≤ c then (1 : ℝ) else 0) / 2 ^ n := by
  have hP : ((window n c).card : ℝ) = ∑ g : SignVec n, if |ip g x| ≤ c then (1 : ℝ) else 0 := by
    rw [window, Finset.card_filter]; push_cast
    refine (Fintype.sum_equiv (Equiv.mulRight x) _ _ (fun g => ?_)).symm
    simp [ip, sumS]
  have hQ : ((univ.filter fun g : SignVec n => |ip g x| ≤ c ∧ |ip g y| ≤ c).card : ℝ) =
      ∑ g : SignVec n, if |ip g x| ≤ c ∧ |ip g y| ≤ c then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [Pn, q2, hP, hQ, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun g _ => ?_)
  by_cases h1 : |ip g x| ≤ c <;> by_cases h2 : |ip g y| ≤ c <;> simp [h1, h2]


theorem freezing_gap {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ₂ c₀ N₀ : ℝ, 0 < δ₂ ∧ 0 < c₀ ∧ ∀ n : ℕ, N₀ ≤ n → ∀ x y : SignVec n,
      1 ≤ hamming x y → (hamming x y : ℝ) ≤ δ₂ * n →
      c₀ * Real.sqrt ((hamming x y : ℝ) / n) ≤ Pn n (κ * Real.sqrt n) - q2 (κ * Real.sqrt n) x y := by
  refine ⟨min (1 / 2) (κ ^ 2 / 324), Real.exp (-16 * κ ^ 2) / 4 / 18, 256 * κ ^ 2 + 4,
    by positivity, by positivity, ?_⟩
  intro n hn x y hl1 hl2
  rw [gap_eq]
  set c := κ * Real.sqrt n with hc
  set ℓ := hamming x y with hℓ
  have hn0 : (0 : ℝ) < n := by nlinarith [sq_nonneg κ]
  have hsn0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hsn2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hc0 : 0 < c := by positivity
  -- cardinalities
  have hc1 : Fintype.card {i // x i ≠ y i} = ℓ := by
    rw [Fintype.card_subtype]; rfl
  have hc2 : Fintype.card {i // ¬ x i ≠ y i} = n - ℓ := by
    rw [Fintype.card_subtype_compl, hc1, Fintype.card_fin]
  have hℓn : ℓ ≤ n := by
    have := Finset.card_le_univ (univ.filter fun i => x i ≠ y i)
    rw [Fintype.card_fin] at this; exact this
  set m := n - ℓ with hm
  have hl0 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hl1
  have hδa : (ℓ : ℝ) ≤ n / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (1 / 2 : ℝ) (κ ^ 2 / 324)) hn0.le
    linarith
  have hδb : (ℓ : ℝ) ≤ κ ^ 2 / 324 * n := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (κ ^ 2 / 324)) hn0.le
    linarith
  have hmR : (m : ℝ) = n - ℓ := by rw [hm, Nat.cast_sub hℓn]
  have hm1 : (n : ℝ) ≤ 2 * m := by rw [hmR]; linarith
  have hm2 : m ≤ n := Nat.sub_le n ℓ
  have hmℓ : m + ℓ = n := by omega
  set L := Real.exp (-16 * κ ^ 2) / 4 / Real.sqrt n * 2 ^ m with hL
  have hL0 : 0 ≤ L := by positivity
  -- the pointwise bound for the inner sum over `v`
  have inner : ∀ u : {i // x i ≠ y i} → ℤˣ,
      L * (if -c ≤ sS u ∧ sS u < 0 then -sS u else 0) ≤
      ∑ v : {i // ¬ x i ≠ y i} → ℤˣ,
        (if |sS u + sS v| ≤ c ∧ ¬ |sS v - sS u| ≤ c then (1 : ℝ) else 0) := by
    intro u
    by_cases hu : -c ≤ sS u ∧ sS u < 0
    · rw [if_pos hu]
      obtain ⟨z, hz⟩ : ∃ z : ℤ, sS u = z := ⟨∑ i, ((u i : ℤˣ) : ℤ), by simp [sS]⟩
      have hz0 : z < 0 := by
        have := hu.2; rw [hz] at this; exact_mod_cast this
      set j : ℕ := (-z).toNat with hj_def
      have hjz : ((j : ℕ) : ℤ) = -z := Int.toNat_of_nonneg (by omega)
      have hj : (j : ℝ) = - sS u := by
        rw [hz]; exact_mod_cast hjz
      have hjc : (j : ℝ) ≤ c := by rw [hj]; linarith [hu.1]
      have hcount := count_window hκ hn hm1 hm2 j hjc
      calc L * (-sS u) = j * L := by rw [hj]; ring
        _ ≤ ∑ v : Fin m → ℤˣ, (if c - j < sS v ∧ sS v ≤ c + j then (1 : ℝ) else 0) := hcount
        _ = ∑ v : {i // ¬ x i ≠ y i} → ℤˣ,
              (if c - j < sS v ∧ sS v ≤ c + j then (1 : ℝ) else 0) :=
          (sum_transport hc2 (fun s => if c - j < s ∧ s ≤ c + j then (1 : ℝ) else 0)).symm
        _ ≤ ∑ v : {i // ¬ x i ≠ y i} → ℤˣ,
              (if |sS u + sS v| ≤ c ∧ ¬ |sS v - sS u| ≤ c then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro v _
          by_cases hv : c - j < sS v ∧ sS v ≤ c + j
          · rw [if_pos hv, if_pos]
            refine ⟨abs_le.2 ⟨by linarith [hv.1, hu.1], by linarith [hv.2]⟩, ?_⟩
            rw [abs_le]; push_neg; intro _; linarith [hv.1]
          · rw [if_neg hv]; split_ifs <;> norm_num
    · rw [if_neg hu, mul_zero]
      apply Finset.sum_nonneg; intro v _; split_ifs <;> norm_num
  -- the moment bound for the outer sum over `u`
  have hsl : Real.sqrt ℓ ≤ κ * Real.sqrt n / 18 := by
    have h1 : (ℓ : ℝ) ≤ (κ * Real.sqrt n / 18) ^ 2 := by
      have : (κ * Real.sqrt n / 18) ^ 2 = κ ^ 2 / 324 * n := by
        rw [div_pow, mul_pow, Real.sq_sqrt hn0.le]; ring
      rw [this]; exact hδb
    calc Real.sqrt ℓ ≤ Real.sqrt ((κ * Real.sqrt n / 18) ^ 2) := Real.sqrt_le_sqrt h1
      _ = κ * Real.sqrt n / 18 := Real.sqrt_sq (by positivity)
  have h18 : 18 * (ℓ : ℝ) ≤ c * Real.sqrt ℓ := by
    have hl2' : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt (by linarith)
    have := mul_le_mul_of_nonneg_right hsl (Real.sqrt_nonneg (ℓ : ℝ))
    rw [hc]; nlinarith
  have hH := H_lower ℓ hl1 hc0 h18
  rw [← sum_transport hc1 (fun s => if -c ≤ s ∧ s < 0 then -s else 0)] at hH
  have hsplit := split_sum x y (fun a b => if |a| ≤ c ∧ ¬ |b| ≤ c then (1 : ℝ) else 0)
  simp only at hsplit
  rw [hsplit]
  have hmain : L * (Real.sqrt ℓ * 2 ^ ℓ / 18) ≤
      ∑ u : {i // x i ≠ y i} → ℤˣ, ∑ v : {i // ¬ x i ≠ y i} → ℤˣ,
        (if |sS u + sS v| ≤ c ∧ ¬ |sS v - sS u| ≤ c then (1 : ℝ) else 0) := by
    calc L * (Real.sqrt ℓ * 2 ^ ℓ / 18)
        ≤ L * ∑ u : {i // x i ≠ y i} → ℤˣ, (if -c ≤ sS u ∧ sS u < 0 then -sS u else 0) :=
          mul_le_mul_of_nonneg_left hH hL0
      _ = ∑ u : {i // x i ≠ y i} → ℤˣ, L * (if -c ≤ sS u ∧ sS u < 0 then -sS u else 0) :=
          Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun u _ => inner u)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hmain
  rw [Real.sqrt_div' _ hn0.le, hL, ← hmℓ, pow_add]
  field_simp


/-! ### The entropy sum -/

private lemma log_le_aux {c₀ r : ℝ} (hc : 0 < c₀) (hr : 10 ^ 4 / c₀ ^ 4 ≤ r) :
    1 + Real.log r ≤ c₀ / 2 * Real.sqrt r := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  set s := Real.sqrt r with hs
  set t := Real.sqrt s with ht
  have hs0 : 0 < s := Real.sqrt_pos.2 hr0
  have ht0 : 0 < t := Real.sqrt_pos.2 hs0
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr0.le
  have ht2 : t ^ 2 = s := Real.sq_sqrt hs0.le
  have hr4 : r = t ^ 4 := by rw [← hs2, ← ht2]; ring
  have hlog : Real.log r = 4 * Real.log t := by rw [hr4, Real.log_pow]; norm_num
  have hlt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  have ht10 : 10 / c₀ ≤ t := by
    by_contra h
    push_neg at h
    have h1 : t ^ 4 < (10 / c₀) ^ 4 := pow_lt_pow_left₀ h ht0.le (by norm_num)
    rw [div_pow, ← hr4] at h1
    linarith
  have hct : 10 ≤ c₀ * t := by rw [div_le_iff₀ hc] at ht10; linarith
  rw [hlog, ← ht2]
  nlinarith [mul_le_mul_of_nonneg_right hct ht0.le]

private lemma term_le {c₀ : ℝ} (hc : 0 < c₀) {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hr1 : 10 ^ 4 / c₀ ^ 4 ≤ (n : ℝ) / ℓ) :
    (n.choose ℓ : ℝ) * Real.exp (-c₀ * Real.sqrt (ℓ * n)) ≤
      Real.exp (-(c₀ / 2) * Real.sqrt n) := by
  have hl0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hl1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  set r := (n : ℝ) / ℓ with hr
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
  have hnr : (n : ℝ) = r * ℓ := by rw [hr]; field_simp
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hC : (n.choose ℓ : ℝ) ≤ Real.exp (ℓ * (1 + Real.log r)) := by
    have h1 : (n.choose ℓ : ℝ) ≤ (n : ℝ) ^ ℓ / ℓ.factorial := Nat.choose_le_pow_div ℓ n
    have h2 : (ℓ : ℝ) ^ ℓ / ℓ.factorial ≤ Real.exp ℓ := Real.pow_div_factorial_le_exp (ℓ : ℝ) hl0.le ℓ
    have h3 : (n : ℝ) ^ ℓ / ℓ.factorial = r ^ ℓ * ((ℓ : ℝ) ^ ℓ / ℓ.factorial) := by
      rw [hnr, mul_pow]; ring
    have h4 : Real.exp (ℓ * Real.log r) = r ^ ℓ := by
      rw [Real.exp_nat_mul, Real.exp_log hr0]
    have h5 : Real.exp (ℓ * (1 + Real.log r)) = r ^ ℓ * Real.exp ℓ := by
      rw [← h4, ← Real.exp_add]; ring_nf
    rw [h5]
    calc (n.choose ℓ : ℝ) ≤ (n : ℝ) ^ ℓ / ℓ.factorial := h1
      _ = r ^ ℓ * ((ℓ : ℝ) ^ ℓ / ℓ.factorial) := h3
      _ ≤ r ^ ℓ * Real.exp ℓ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsq : Real.sqrt (ℓ * n) = ℓ * Real.sqrt r := by
    rw [hnr, show (ℓ : ℝ) * (r * ℓ) = (ℓ : ℝ) ^ 2 * r by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hl0.le]
  have hsqn : Real.sqrt n ≤ Real.sqrt (ℓ * n) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hlog := log_le_aux hc hr1
  have hexp : ℓ * (1 + Real.log r) - c₀ * Real.sqrt (ℓ * n) ≤ -(c₀ / 2) * Real.sqrt n := by
    have := mul_le_mul_of_nonneg_left hlog hl0.le
    rw [hsq] at hsqn ⊢
    nlinarith
  calc (n.choose ℓ : ℝ) * Real.exp (-c₀ * Real.sqrt (ℓ * n))
      ≤ Real.exp (ℓ * (1 + Real.log r)) * Real.exp (-c₀ * Real.sqrt (ℓ * n)) :=
        mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    _ = Real.exp (ℓ * (1 + Real.log r) - c₀ * Real.sqrt (ℓ * n)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(c₀ / 2) * Real.sqrt n) := Real.exp_le_exp.2 hexp

/-- `sum_choose_exp_tendsto` with `δ : ℝ` (the intended statement). -/
theorem sum_choose_exp_tendsto {c₀ : ℝ} (hc : 0 < c₀) :
    ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun n : ℕ => ∑ ℓ ∈ Finset.Icc 1 ⌊δ * n⌋₊,
      (n.choose ℓ : ℝ) * Real.exp (-c₀ * Real.sqrt (ℓ * n))) atTop (𝓝 0) := by
  refine ⟨min 1 (c₀ ^ 4 / 10 ^ 4), by positivity, ?_⟩
  set δ := min 1 (c₀ ^ 4 / 10 ^ 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ c₀ ^ 4 / 10 ^ 4 := min_le_right _ _
  have hbound : ∀ n : ℕ, ∑ ℓ ∈ Finset.Icc 1 ⌊δ * n⌋₊,
      (n.choose ℓ : ℝ) * Real.exp (-c₀ * Real.sqrt (ℓ * n)) ≤
        n * Real.exp (-(c₀ / 2) * Real.sqrt n) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc _ ≤ ∑ ℓ ∈ Finset.Icc 1 ⌊δ * n⌋₊, Real.exp (-(c₀ / 2) * Real.sqrt n) := by
          apply Finset.sum_le_sum
          intro ℓ hℓ
          rw [Finset.mem_Icc] at hℓ
          have hl0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.1
          have hle : (ℓ : ℝ) ≤ δ * n := (Nat.le_floor_iff (by positivity)).1 hℓ.2
          apply term_le hc hℓ.1
          rw [le_div_iff₀ hl0]
          have h1 : (ℓ : ℝ) ≤ c₀ ^ 4 / 10 ^ 4 * n :=
            le_trans hle (mul_le_mul_of_nonneg_right hδ2 hn0)
          calc 10 ^ 4 / c₀ ^ 4 * (ℓ : ℝ) ≤ 10 ^ 4 / c₀ ^ 4 * (c₀ ^ 4 / 10 ^ 4 * n) := by gcongr
            _ = (n : ℝ) := by field_simp
      _ = ⌊δ * n⌋₊ * Real.exp (-(c₀ / 2) * Real.sqrt n) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ n * Real.exp (-(c₀ / 2) * Real.sqrt n) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          calc (⌊δ * n⌋₊ : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
            _ ≤ 1 * n := mul_le_mul_of_nonneg_right hδ1 hn0
            _ = (n : ℝ) := one_mul _
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(c₀ / 2) * Real.sqrt n)) atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
      refine tendsto_atTop_atTop.2 (fun b => ⟨⌈b ^ 2⌉₊, fun n hn => ?_⟩)
      have : b ^ 2 ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
      calc b ≤ |b| := le_abs_self b
        _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt this
    have h1 : Tendsto (fun n : ℕ => c₀ / 2 * Real.sqrt n) atTop atTop :=
      hs.const_mul_atTop (by positivity)
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1).const_mul (4 / c₀ ^ 2)
    rw [mul_zero] at h2
    refine h2.congr (fun n => ?_)
    simp only [Function.comp]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), neg_mul]
    field_simp
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => ?_) hbound
  apply Finset.sum_nonneg
  intro ℓ _
  positivity

end SBPParity
