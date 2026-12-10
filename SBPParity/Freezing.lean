/-
Theorem 2.4 (freezing of typical solutions) of the revised paper.
* `Estar_nbrs_eq`: `𝔼*(#{X₂ ∈ S(G) : 1 ≤ d(X, X₂) ≤ D}) = ∑_{ℓ=1}^{D} C(n,ℓ) q(ℓ)^m / P^m`.
* `freezing_gap` (in `FreezingGap.lean`): `ℙ(E₁) − ℙ(E₁ ∩ E₂) ≥ c √(ℓ/n)`.
* `freezing_planted` and, using contiguity (Theorem 2.2) and Theorem 2.3, `freezing`.
-/
import SBPParity.PairExact
import SBPParity.Consequences
import SBPParity.FreezingGap

open Finset Filter Topology
open scoped BigOperators Classical

namespace SBPParity

/-- `q(ℓ) = ℙ(both windows)` for two vectors at Hamming distance `ℓ` (Walsh form, see `q2_walsh`). -/
noncomputable def qh (n : ℕ) (c : ℝ) (ℓ : ℕ) : ℝ := ∑ k ∈ range (n + 1), fk n c k ^ 2 * kraw n ℓ k

/-- The number of other solutions within Hamming distance `D` of `X`. -/
noncomputable def nbrs {m n : ℕ} (c : ℝ) (D : ℕ) (G : Fin m → SignVec n) (X : SignVec n) : ℕ :=
  (univ.filter fun Y : SignVec n => Y ≠ X ∧ hamming X Y ≤ D ∧ ∀ j, |ip (G j) Y| ≤ c).card

/-- `𝔼*[F(G, X)]`: `X` uniform on `{±1}ⁿ`, `G` conditioned on `X ∈ S(G)`. -/
noncomputable def EstarF {m n : ℕ} (c : ℝ) (F : (Fin m → SignVec n) → SignVec n → ℝ) : ℝ :=
  (∑ G : Fin m → SignVec n, ∑ X ∈ univ.filter (fun X : SignVec n => ∀ j, |ip (G j) X| ≤ c), F G X)
    / 2 ^ (n * m) / EZ n m c

/-! ### Helper lemmas -/

private lemma card_signVec (n : ℕ) : (Fintype.card (SignVec n) : ℝ) = 2 ^ n := by
  simp [Fintype.card_pi, Fintype.card_units_int]

private lemma card_univ_G' (m n : ℕ) :
    ((univ : Finset (Fin m → SignVec n)).card : ℝ) = 2 ^ (n * m) := by
  simp [Fintype.card_pi, Fintype.card_units_int, pow_mul]

private lemma Pn_nonneg' (n : ℕ) (c : ℝ) : 0 ≤ Pn n c := by
  unfold Pn; positivity

private lemma Pn_le_one' (n : ℕ) (c : ℝ) : Pn n c ≤ 1 := by
  unfold Pn
  rw [div_le_one (by positivity)]
  have : (window n c).card ≤ 2 ^ n := by
    calc (window n c).card ≤ (univ : Finset (SignVec n)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp [Fintype.card_pi, Fintype.card_units_int]
  exact_mod_cast this

private lemma q2_nonneg {n : ℕ} (c : ℝ) (x y : SignVec n) : 0 ≤ q2 c x y := by
  unfold q2; positivity

private lemma qh_eq {n : ℕ} (c : ℝ) (x y : SignVec n) : qh n c (hamming x y) = q2 c x y := by
  rw [q2_walsh]; rfl

private lemma hamming_eq_zero {n : ℕ} (x y : SignVec n) : hamming x y = 0 ↔ x = y := by
  unfold hamming
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [funext_iff]

private lemma card_Tk' {n k : ℕ} (hk : k ≤ n) :
    (univ.filter fun i : Fin n => i.val < k).card = k := by
  calc _ = ((univ.filter fun i : Fin n => i.val < k).map Fin.valEmbedding).card := (card_map _).symm
    _ = (range k).card := by
      congr 1; ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
    _ = k := card_range k

private lemma exists_hamming {n ℓ : ℕ} (hℓ : ℓ ≤ n) : ∃ x y : SignVec n, hamming x y = ℓ := by
  refine ⟨fun _ => 1, fun i => if i.val < ℓ then -1 else 1, ?_⟩
  have e : (univ.filter fun i : Fin n => (fun _ => (1 : ℤˣ)) i ≠
      (fun i : Fin n => if i.val < ℓ then -1 else 1) i) = univ.filter fun i : Fin n => i.val < ℓ := by
    ext i; by_cases h : i.val < ℓ <;> simp [h]
  unfold hamming; rw [e, card_Tk' hℓ]

private lemma qh_nonneg {n ℓ : ℕ} (c : ℝ) (hℓ : ℓ ≤ n) : 0 ≤ qh n c ℓ := by
  obtain ⟨x, y, hxy⟩ := exists_hamming (n := n) hℓ
  rw [← hxy, qh_eq]; exact q2_nonneg c x y

private lemma hrow {m n : ℕ} (c : ℝ) (x y : SignVec n) : ∑ G : Fin m → SignVec n,
    ∏ j, (if |ip (G j) x| ≤ c ∧ |ip (G j) y| ≤ c then (1:ℝ) else 0) = (2 ^ n * q2 c x y) ^ m := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (g : SignVec n) =>
    if |ip g x| ≤ c ∧ |ip g y| ≤ c then (1:ℝ) else 0)]
  rw [prod_const, card_univ, Fintype.card_fin]
  congr 1
  unfold q2; rw [natCast_card_filter]; field_simp

private lemma sum_hamming' {n : ℕ} (x : SignVec n) (Ψ : ℕ → ℝ) :
    ∑ y, Ψ (hamming x y) = ∑ h ∈ range (n + 1), (n.choose h : ℝ) * Ψ h := by
  have h1 : ∑ y, Ψ (hamming x y) = ∑ T : Finset (Fin n), Ψ T.card := by
    apply Finset.sum_nbij' (fun y => univ.filter fun i => x i ≠ y i)
      (fun T i => if i ∈ T then -x i else x i)
    · intros; simp
    · intros; simp
    · intro y _; funext i
      by_cases h : x i = y i
      · simp [h]
      · simp only [mem_filter, mem_univ, true_and]
        rcases Int.units_eq_one_or (x i) with h1 | h1 <;>
          rcases Int.units_eq_one_or (y i) with h2 | h2 <;> simp_all
    · intro T _; ext i
      by_cases hi : i ∈ T
      · simp only [mem_filter, mem_univ, true_and, hi, if_true, iff_true]
        rcases Int.units_eq_one_or (x i) with h1 | h1 <;> simp [h1]
      · simp [hi]
    · intro y _; rfl
  rw [h1]
  have := sum_powerset_apply_card Ψ (x := (univ : Finset (Fin n)))
  rw [powerset_univ] at this
  rw [this]; simp [nsmul_eq_mul]

theorem Estar_nbrs_eq {m n : ℕ} (c : ℝ) (D : ℕ) :
    EstarF (m := m) (n := n) c (fun G X => (nbrs c D G X : ℝ)) =
      ∑ ℓ ∈ Finset.Icc 1 D, (n.choose ℓ : ℝ) * qh n c ℓ ^ m / Pn n c ^ m := by
  set T : ℝ := ∑ h ∈ range (n + 1),
    (n.choose h : ℝ) * (if 1 ≤ h ∧ h ≤ D then qh n c h ^ m else 0) with hT
  have hnum : ∑ G : Fin m → SignVec n,
      ∑ X ∈ univ.filter (fun X : SignVec n => ∀ j, |ip (G j) X| ≤ c), (nbrs c D G X : ℝ) =
        2 ^ n * ((2 ^ n) ^ m * T) := by
    calc ∑ G : Fin m → SignVec n,
          ∑ X ∈ univ.filter (fun X : SignVec n => ∀ j, |ip (G j) X| ≤ c), (nbrs c D G X : ℝ)
        = ∑ G : Fin m → SignVec n, ∑ X : SignVec n, ∑ Y : SignVec n,
            (if Y ≠ X ∧ hamming X Y ≤ D then (1:ℝ) else 0) *
              ∏ j, (if |ip (G j) X| ≤ c ∧ |ip (G j) Y| ≤ c then (1:ℝ) else 0) := by
          refine sum_congr rfl fun G _ => ?_
          rw [sum_filter]
          refine sum_congr rfl fun X _ => ?_
          unfold nbrs
          rw [natCast_card_filter]
          by_cases hX : ∀ j, |ip (G j) X| ≤ c
          · rw [if_pos hX]
            refine sum_congr rfl fun Y _ => ?_
            rw [prod_boole]
            by_cases hY : ∀ j, |ip (G j) Y| ≤ c
            · have h3 : ∀ i ∈ (univ : Finset (Fin m)), |ip (G i) X| ≤ c ∧ |ip (G i) Y| ≤ c :=
                fun i _ => ⟨hX i, hY i⟩
              rw [if_pos h3, mul_one]
              by_cases h2 : Y ≠ X ∧ hamming X Y ≤ D
              · rw [if_pos h2, if_pos ⟨h2.1, h2.2, hY⟩]
              · rw [if_neg h2, if_neg (fun h => h2 ⟨h.1, h.2.1⟩)]
            · have h3 : ¬ ∀ i ∈ (univ : Finset (Fin m)), |ip (G i) X| ≤ c ∧ |ip (G i) Y| ≤ c :=
                fun h => hY fun i => (h i (mem_univ i)).2
              rw [if_neg h3, mul_zero, if_neg (fun h => hY h.2.2)]
          · rw [if_neg hX]
            symm; apply sum_eq_zero; intro Y _
            rw [prod_boole]
            have h3 : ¬ ∀ i ∈ (univ : Finset (Fin m)), |ip (G i) X| ≤ c ∧ |ip (G i) Y| ≤ c :=
              fun h => hX fun i => (h i (mem_univ i)).1
            rw [if_neg h3, mul_zero]
      _ = ∑ X : SignVec n, ∑ Y : SignVec n, ∑ G : Fin m → SignVec n,
            (if Y ≠ X ∧ hamming X Y ≤ D then (1:ℝ) else 0) *
              ∏ j, (if |ip (G j) X| ≤ c ∧ |ip (G j) Y| ≤ c then (1:ℝ) else 0) := by
          rw [sum_comm]; refine sum_congr rfl fun X _ => ?_; rw [sum_comm]
      _ = ∑ X : SignVec n, ∑ Y : SignVec n,
            (if Y ≠ X ∧ hamming X Y ≤ D then (1:ℝ) else 0) * (2 ^ n * q2 c X Y) ^ m := by
          refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
          rw [← mul_sum, hrow]
      _ = ∑ X : SignVec n, ∑ Y : SignVec n, (2 ^ n) ^ m *
            (if 1 ≤ hamming X Y ∧ hamming X Y ≤ D then qh n c (hamming X Y) ^ m else 0) := by
          refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
          have h1 : (Y ≠ X) ↔ 1 ≤ hamming X Y := by
            rw [Nat.one_le_iff_ne_zero, ne_eq, ne_eq, hamming_eq_zero, eq_comm]
          rw [qh_eq, mul_pow]
          by_cases h : 1 ≤ hamming X Y ∧ hamming X Y ≤ D
          · rw [if_pos h, if_pos ⟨h1.2 h.1, h.2⟩, one_mul]
          · rw [if_neg h, if_neg (fun h' => h ⟨h1.1 h'.1, h'.2⟩), zero_mul, mul_zero]
      _ = ∑ X : SignVec n, (2 ^ n) ^ m * T := by
          refine sum_congr rfl fun X _ => ?_
          rw [← mul_sum, sum_hamming' X (fun h => if 1 ≤ h ∧ h ≤ D then qh n c h ^ m else 0)]
      _ = 2 ^ n * ((2 ^ n) ^ m * T) := by
          rw [sum_const, card_univ, nsmul_eq_mul, card_signVec]
  have hrhs : ∑ ℓ ∈ Finset.Icc 1 D, (n.choose ℓ : ℝ) * qh n c ℓ ^ m = T := by
    rw [hT]
    have e1 : ∑ h ∈ range (n + 1),
        (n.choose h : ℝ) * (if 1 ≤ h ∧ h ≤ D then qh n c h ^ m else 0) =
        ∑ h ∈ (range (n + 1)).filter (fun h => 1 ≤ h ∧ h ≤ D), (n.choose h : ℝ) * qh n c h ^ m := by
      rw [sum_filter]; refine sum_congr rfl fun h _ => ?_; split_ifs <;> simp
    have e2 : ∑ ℓ ∈ Finset.Icc 1 D, (n.choose ℓ : ℝ) * qh n c ℓ ^ m =
        ∑ ℓ ∈ (Finset.Icc 1 D).filter (fun ℓ => ℓ ≤ n), (n.choose ℓ : ℝ) * qh n c ℓ ^ m := by
      rw [sum_filter_of_ne]
      intro ℓ _ hne
      by_contra hlt
      apply hne
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [e1, e2]
    apply sum_congr _ (fun _ _ => rfl)
    ext h; simp only [mem_filter, mem_Icc, mem_range]; omega
  unfold EstarF EZ
  rw [hnum, ← sum_div, hrhs, pow_mul]
  generalize Pn n c ^ m = A
  by_cases hA : A = 0
  · simp [hA]
  · field_simp

/-- `(q/P)^m ≤ e^{−m t}` when `t ≤ P − q`, `0 ≤ q`, `0 < P ≤ 1`. -/
private lemma ratio_pow_le {P q t : ℝ} {m : ℕ} (hP0 : 0 < P) (hP1 : P ≤ 1) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (hgap : t ≤ P - q) : q ^ m / P ^ m ≤ Real.exp (-(m * t)) := by
  rw [← div_pow]
  have h1 : q / P ≤ Real.exp (-t) := by
    rw [div_le_iff₀ hP0]
    have h2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    nlinarith [mul_nonneg ht (sub_nonneg.2 hP1), mul_le_mul_of_nonneg_left h2 hP0.le]
  calc (q / P) ^ m ≤ Real.exp (-t) ^ m := pow_le_pow_left₀ (div_nonneg hq hP0.le) h1 m
    _ = Real.exp (-(m * t)) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma term_nonneg {m n ℓ : ℕ} (c : ℝ) :
    0 ≤ (n.choose ℓ : ℝ) * qh n c ℓ ^ m / Pn n c ^ m := by
  by_cases hℓ : ℓ ≤ n
  · have := qh_nonneg c hℓ
    have := Pn_nonneg' n c
    positivity
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Theorem 2.4 in the planted model. -/
theorem freezing_planted {κ α Pκ : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hP : 0 < Pκ)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ)) :
    ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun n : ℕ => EstarF (m := ⌊α * n⌋₊) (n := n) (κ * Real.sqrt n)
      (fun G X => (nbrs (κ * Real.sqrt n) ⌊δ * n⌋₊ G X : ℝ))) atTop (𝓝 0) := by
  obtain ⟨δ₂, c₀, N₀, hδ₂, hc₀, hgap⟩ := freezing_gap hκ
  obtain ⟨δ', hδ', hsum⟩ := sum_choose_exp_tendsto (c₀ := α * c₀ / 2) (by positivity)
  refine ⟨min δ₂ δ', lt_min hδ₂ hδ', ?_⟩
  have hPpos : ∀ᶠ n : ℕ in atTop, 0 < Pn n (κ * Real.sqrt n) := hDML.eventually (lt_mem_nhds hP)
  have hN₀ : ∀ᶠ n : ℕ in atTop, N₀ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop N₀
  have hαn : ∀ᶠ n : ℕ in atTop, 1 ≤ α * (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hα).eventually_ge_atTop 1
  refine squeeze_zero' ?_ ?_ hsum
  · refine Eventually.of_forall fun n => ?_
    rw [Estar_nbrs_eq]
    exact sum_nonneg fun ℓ _ => term_nonneg _
  · filter_upwards [hPpos, hN₀, hαn] with n hPn hNn hαn'
    rw [Estar_nbrs_eq]
    have hn0 : (0 : ℝ) < n := pos_of_mul_pos_right (by linarith : (0 : ℝ) < α * n) hα.le
    have hm : α * n / 2 ≤ (⌊α * n⌋₊ : ℝ) := by
      have h1 := Nat.lt_floor_add_one (α * n)
      have h2 : (1 : ℝ) ≤ ⌊α * n⌋₊ := by
        have : 1 ≤ ⌊α * n⌋₊ := Nat.le_floor (by exact_mod_cast hαn')
        exact_mod_cast this
      linarith
    have hterm : ∀ ℓ ∈ Icc 1 ⌊min δ₂ δ' * n⌋₊,
        (n.choose ℓ : ℝ) * qh n (κ * Real.sqrt n) ℓ ^ ⌊α * n⌋₊ /
            Pn n (κ * Real.sqrt n) ^ ⌊α * n⌋₊ ≤
          (n.choose ℓ : ℝ) * Real.exp (-(α * c₀ / 2) * Real.sqrt (ℓ * n)) := by
      intro ℓ hℓ
      rw [mem_Icc] at hℓ
      by_cases hln : ℓ ≤ n
      swap
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      obtain ⟨x, y, hxy⟩ := exists_hamming hln
      have hℓδ : (ℓ : ℝ) ≤ δ₂ * n := by
        have h1 : (ℓ : ℝ) ≤ min δ₂ δ' * n :=
          (Nat.le_floor_iff (by positivity)).1 hℓ.2
        have h2 : min δ₂ δ' * n ≤ δ₂ * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le
        linarith
      have hg := hgap n hNn x y (by omega) (by rw [hxy]; exact hℓδ)
      rw [← qh_eq, hxy] at hg
      have hq := qh_nonneg (κ * Real.sqrt n) hln
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine le_trans (ratio_pow_le hPn (Pn_le_one' _ _) hq (by positivity) hg) ?_
      apply Real.exp_le_exp.2
      have hsq : Real.sqrt (ℓ * n) = n * Real.sqrt (ℓ / n) := by
        have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
        have hnn := Real.mul_self_sqrt hn0.le
        field_simp
        linear_combination (Real.sqrt ℓ) * hnn
      rw [hsq]
      have hs0 : 0 ≤ c₀ * Real.sqrt (ℓ / n) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hm hs0]
    calc ∑ ℓ ∈ Icc 1 ⌊min δ₂ δ' * n⌋₊, (n.choose ℓ : ℝ) * qh n (κ * Real.sqrt n) ℓ ^ ⌊α * n⌋₊ /
            Pn n (κ * Real.sqrt n) ^ ⌊α * n⌋₊
        ≤ ∑ ℓ ∈ Icc 1 ⌊min δ₂ δ' * n⌋₊,
            (n.choose ℓ : ℝ) * Real.exp (-(α * c₀ / 2) * Real.sqrt (ℓ * n)) := sum_le_sum hterm
      _ ≤ ∑ ℓ ∈ Icc 1 ⌊δ' * n⌋₊,
            (n.choose ℓ : ℝ) * Real.exp (-(α * c₀ / 2) * Real.sqrt (ℓ * n)) := by
          apply sum_le_sum_of_subset_of_nonneg
          · exact Icc_subset_Icc le_rfl
              (Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)))
          · intro _ _ _; positivity

/-! ### Helpers for `freezing` -/

private lemma card_split {n : ℕ} (p : SignVec n → Prop) [DecidablePred p] (k : SignVec n → ℕ) :
    ((univ.filter fun X => p X ∧ k X = 0).card : ℝ) +
      ((univ.filter fun X => p X ∧ 1 ≤ k X).card : ℝ) = (univ.filter p).card := by
  rw [← Nat.cast_add]; congr 1
  have h1 : (univ.filter fun X => p X ∧ k X = 0) = (univ.filter p).filter (fun X => k X = 0) := by
    ext X; simp
  have h2 : (univ.filter fun X => p X ∧ 1 ≤ k X) =
      (univ.filter p).filter (fun X => ¬ k X = 0) := by
    ext X; simp [Nat.one_le_iff_ne_zero]
  rw [h1, h2]
  exact Finset.filter_card_add_filter_neg_card_eq_card _

private lemma Pstar_nonneg' {m n : ℕ} (c : ℝ) (A : Finset (Fin m → SignVec n)) :
    0 ≤ Pstar c A := by
  unfold Pstar; positivity

private lemma freezing_upper {m n : ℕ} (c : ℝ) (D : ℕ) :
    (∑ G : Fin m → SignVec n,
        if 1 ≤ Z c G then
          ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ c) ∧
              nbrs c D G X = 0).card : ℝ) / Z c G
        else 0) / 2 ^ (n * m) ≤ 1 := by
  rw [div_le_one (by positivity)]
  calc _ ≤ ∑ _G : Fin m → SignVec n, (1 : ℝ) := by
        apply sum_le_sum; intro G _
        split_ifs with hZ
        · have hZpos : (0 : ℝ) < Z c G := Nat.cast_pos.mpr (by omega)
          rw [div_le_one hZpos]
          have : (univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ c) ∧
              nbrs c D G X = 0).card ≤ Z c G := by
            unfold Z
            exact card_le_card fun X hX => by
              simp only [mem_filter, mem_univ, true_and] at hX ⊢; exact hX.1
          exact_mod_cast this
        · norm_num
    _ = 2 ^ (n * m) := by
        rw [sum_const, nsmul_eq_mul, mul_one, card_univ_G']

private lemma freezing_lower {m n : ℕ} (c : ℝ) (D : ℕ) {η : ℝ} (hη1 : η < 1) :
    (1 - η) * (probG (univ.filter fun G : Fin m → SignVec n => 1 ≤ Z c G) -
      probG (univ.filter fun G : Fin m → SignVec n => η * (Z c G : ℝ) ≤
        ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ c) ∧
          1 ≤ nbrs c D G X).card : ℝ)))
    ≤ (∑ G : Fin m → SignVec n,
        if 1 ≤ Z c G then
          ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ c) ∧
              nbrs c D G X = 0).card : ℝ) / Z c G
        else 0) / 2 ^ (n * m) := by
  set B := univ.filter fun G : Fin m → SignVec n => 1 ≤ Z c G with hB
  set A := univ.filter fun G : Fin m → SignVec n => η * (Z c G : ℝ) ≤
    ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ c) ∧
      1 ≤ nbrs c D G X).card : ℝ) with hA
  set s : (Fin m → SignVec n) → ℝ := fun G => if 1 ≤ Z c G then
    ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ c) ∧
      nbrs c D G X = 0).card : ℝ) / Z c G else 0 with hs
  have hs0 : ∀ G, 0 ≤ s G := fun G => by
    simp only [hs]; split_ifs <;> positivity
  have hsB : ∀ G ∈ B \ A, 1 - η ≤ s G := by
    intro G hG
    simp only [hB, hA, mem_sdiff, mem_filter, mem_univ, true_and, not_le] at hG
    obtain ⟨hZ, hlt⟩ := hG
    have hsplit : ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ c) ∧
          nbrs c D G X = 0).card : ℝ) +
        ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ c) ∧
          1 ≤ nbrs c D G X).card : ℝ) = (Z c G : ℝ) :=
      card_split (fun X => ∀ j, |ip (G j) X| ≤ c) (fun X => nbrs c D G X)
    have hZpos : (0 : ℝ) < Z c G := Nat.cast_pos.mpr (by omega)
    simp only [hs, if_pos hZ]
    rw [le_div_iff₀ hZpos]
    linarith
  have hcard : (B.card : ℝ) ≤ (B \ A).card + A.card := by
    exact_mod_cast card_le_card_sdiff_add_card
  have hsum : (1 - η) * ((B \ A).card : ℝ) ≤ ∑ G, s G := by
    calc (1 - η) * ((B \ A).card : ℝ) = ∑ _G ∈ B \ A, (1 - η) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ G ∈ B \ A, s G := sum_le_sum hsB
      _ ≤ ∑ G, s G := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun G _ _ => hs0 G)
  unfold probG
  rw [← sub_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (1 - η) * ((B.card : ℝ) - A.card) ≤ (1 - η) * ((B \ A).card : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

private lemma Pstar_le {m n : ℕ} (c : ℝ) (D : ℕ) {η : ℝ} (hη : 0 < η) (hn : 0 < n)
    (hP : Pn n c ≠ 0) :
    Pstar c (univ.filter fun G : Fin m → SignVec n => η * (Z c G : ℝ) ≤
        ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ c) ∧
          1 ≤ nbrs c D G X).card : ℝ))
      ≤ η⁻¹ * EstarF (m := m) (n := n) c (fun G X => (nbrs c D G X : ℝ)) := by
  rw [Pstar_eq c hn hP]
  unfold EstarF
  have hE : 0 ≤ EZ n m c := by unfold EZ; have := Pn_nonneg' n c; positivity
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hE
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum]
  have hpt : ∀ G : Fin m → SignVec n, ((univ.filter fun X : SignVec n =>
      (∀ j, |ip (G j) X| ≤ c) ∧ 1 ≤ nbrs c D G X).card : ℝ) ≤
      ∑ X ∈ univ.filter (fun X : SignVec n => ∀ j, |ip (G j) X| ≤ c), (nbrs c D G X : ℝ) := by
    intro G
    rw [card_eq_sum_ones, Nat.cast_sum]
    calc ∑ X ∈ univ.filter (fun X : SignVec n => (∀ j, |ip (G j) X| ≤ c) ∧ 1 ≤ nbrs c D G X),
          ((1 : ℕ) : ℝ)
        ≤ ∑ X ∈ univ.filter (fun X : SignVec n => (∀ j, |ip (G j) X| ≤ c) ∧ 1 ≤ nbrs c D G X),
            (nbrs c D G X : ℝ) := by
          apply sum_le_sum; intro X hX
          simp only [mem_filter, mem_univ, true_and] at hX
          exact_mod_cast hX.2
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro X hX
            simp only [mem_filter, mem_univ, true_and] at hX ⊢; exact hX.1
          · intro _ _ _; positivity
  calc ∑ G ∈ univ.filter (fun G : Fin m → SignVec n => η * (Z c G : ℝ) ≤
        ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ c) ∧
          1 ≤ nbrs c D G X).card : ℝ)), (Z c G : ℝ)
      ≤ ∑ G ∈ univ.filter (fun G : Fin m → SignVec n => η * (Z c G : ℝ) ≤
        ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ c) ∧
          1 ≤ nbrs c D G X).card : ℝ)),
          η⁻¹ * ∑ X ∈ univ.filter (fun X : SignVec n => ∀ j, |ip (G j) X| ≤ c),
            (nbrs c D G X : ℝ) := by
        apply sum_le_sum; intro G hG
        simp only [mem_filter, mem_univ, true_and] at hG
        calc (Z c G : ℝ) = η⁻¹ * (η * Z c G) := by field_simp
          _ ≤ η⁻¹ * ∑ X ∈ univ.filter (fun X : SignVec n => ∀ j, |ip (G j) X| ≤ c),
              (nbrs c D G X : ℝ) :=
            mul_le_mul_of_nonneg_left (hG.trans (hpt G)) (inv_nonneg.2 hη.le)
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro _ _ _; positivity

/-- Theorem 2.4: with `X` uniform on `S(G)`, `ℙ(no other solution within distance δn) → 1`.
The hypotheses `hUI` and `hLow` are those of `contiguity` (consequences of Theorem 2.1). -/
theorem freezing {κ α Pκ : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hP : 0 < Pκ)
    (hαc : α * (-Real.log Pκ) < Real.log 2)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ))
    (hUI : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      (∑ G ∈ univ.filter (fun G : Fin ⌊α * n⌋₊ → SignVec n =>
          M * EZ n ⌊α * n⌋₊ (κ * Real.sqrt n) ≤ Z (κ * Real.sqrt n) G),
        (Z (κ * Real.sqrt n) G : ℝ) / EZ n ⌊α * n⌋₊ (κ * Real.sqrt n)) / 2 ^ (n * ⌊α * n⌋₊) ≤ ε)
    (hLow : ∀ ε > 0, ∃ η > 0, ∀ᶠ n : ℕ in atTop,
      probG (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n =>
        (Z (κ * Real.sqrt n) G : ℝ) < η * EZ n ⌊α * n⌋₊ (κ * Real.sqrt n)) ≤ ε) :
    ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun n : ℕ =>
      (∑ G : Fin ⌊α * n⌋₊ → SignVec n,
        if 1 ≤ Z (κ * Real.sqrt n) G then
          ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ κ * Real.sqrt n) ∧
              nbrs (κ * Real.sqrt n) ⌊δ * n⌋₊ G X = 0).card : ℝ) / Z (κ * Real.sqrt n) G
        else 0) / 2 ^ (n * ⌊α * n⌋₊)) atTop (𝓝 1) := by
  obtain ⟨δ, hδ, hEst⟩ := freezing_planted hκ hα hP hDML
  refine ⟨δ, hδ, ?_⟩
  have hthr := threshold_lower hα.le hP hαc hDML hLow
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := min (ε / 4) (1 / 2) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hηε : η ≤ ε / 4 := min_le_left _ _
  let A : ∀ n : ℕ, Finset (Fin ⌊α * n⌋₊ → SignVec n) := fun n =>
    univ.filter fun G => η * (Z (κ * Real.sqrt n) G : ℝ) ≤
      ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ κ * Real.sqrt n) ∧
        1 ≤ nbrs (κ * Real.sqrt n) ⌊δ * n⌋₊ G X).card : ℝ)
  have hPstar : Tendsto (fun n : ℕ => Pstar (κ * Real.sqrt n) (A n)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => η⁻¹ * EstarF (m := ⌊α * n⌋₊) (n := n) (κ * Real.sqrt n)
        (fun G X => (nbrs (κ * Real.sqrt n) ⌊δ * n⌋₊ G X : ℝ))) atTop (𝓝 0) := by
      simpa using hEst.const_mul η⁻¹
    refine squeeze_zero' (Eventually.of_forall fun n => Pstar_nonneg' _ _) ?_ hlim
    have hPpos : ∀ᶠ n : ℕ in atTop, 0 < Pn n (κ * Real.sqrt n) :=
      hDML.eventually (lt_mem_nhds hP)
    filter_upwards [hPpos, eventually_gt_atTop 0] with n hPn hn
    exact Pstar_le _ _ hη0 hn hPn.ne'
  have hprob := (contiguity hP hDML hUI hLow A).mpr hPstar
  have e1 := (tendsto_order.1 hprob).2 (ε / 4) (by linarith)
  have e2 := (tendsto_order.1 hthr).1 (1 - ε / 4) (by linarith)
  filter_upwards [e1, e2] with n h1 h2
  have hlow := freezing_lower (m := ⌊α * n⌋₊) (n := n) (κ * Real.sqrt n) ⌊δ * n⌋₊ (η := η)
    (by linarith)
  have hup := freezing_upper (m := ⌊α * n⌋₊) (n := n) (κ * Real.sqrt n) ⌊δ * n⌋₊
  have h1' : probG (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n =>
      η * (Z (κ * Real.sqrt n) G : ℝ) ≤
        ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ κ * Real.sqrt n) ∧
          1 ≤ nbrs (κ * Real.sqrt n) ⌊δ * n⌋₊ G X).card : ℝ)) < ε / 4 := h1
  have hmul := mul_lt_mul_of_pos_left (show 1 - ε / 2 < probG (univ.filter
      fun G : Fin ⌊α * n⌋₊ → SignVec n => 1 ≤ Z (κ * Real.sqrt n) G) -
      probG (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n =>
      η * (Z (κ * Real.sqrt n) G : ℝ) ≤
        ((univ.filter fun X : SignVec n => (∀ j, |ip (G j) X| ≤ κ * Real.sqrt n) ∧
          1 ≤ nbrs (κ * Real.sqrt n) ⌊δ * n⌋₊ G X).card : ℝ)) by linarith)
    (show (0 : ℝ) < 1 - η by linarith)
  rw [Real.dist_eq, abs_lt]
  constructor
  · nlinarith [mul_nonneg hη0.le hε.le]
  · linarith

end SBPParity
