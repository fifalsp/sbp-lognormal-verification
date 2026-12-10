/-
Section 2.2 of the revised paper: Remark 2.1 (residues modulo 4), the first-moment half of
the sharp threshold (Theorem 2.3), the second half from the lower tail of `Z/𝔼Z`, the
planted model `ℙ*` with `dℙ*/dℙ = Z/𝔼Z`, and contiguity (Theorem 2.2).

The two analytic inputs of Theorem 2.2 are taken as hypotheses: uniform integrability of
`Z/𝔼Z` (which follows from Theorem 2.1, since the limit has mean one) and the lower tail of
`Z/𝔼Z` (which follows from Theorem 2.1, since the limit is almost surely positive).
-/
import SBPParity.RowParity

open Finset Filter Topology
open scoped BigOperators Classical

namespace SBPParity

/-- `𝔼Z = 2ⁿ P_{κ,n}^m`. -/
noncomputable def EZ (n m : ℕ) (c : ℝ) : ℝ := 2 ^ n * Pn n c ^ m

/-- The probability of a set of matrices under the uniform law. -/
noncomputable def probG {m n : ℕ} (A : Finset (Fin m → SignVec n)) : ℝ :=
  (A.card : ℝ) / 2 ^ (n * m)

/-- The planted law: plant a uniform `X`, then condition `G` on `X ∈ S(G)`. -/
noncomputable def Pstar {m n : ℕ} (c : ℝ) (A : Finset (Fin m → SignVec n)) : ℝ :=
  (∑ X : SignVec n,
      ((A.filter fun G => ∀ j, |ip (G j) X| ≤ c).card : ℝ) /
        ((univ.filter fun G : Fin m → SignVec n => ∀ j, |ip (G j) X| ≤ c).card : ℝ)) / 2 ^ n

/-- Remark 2.1: `⟨g, x⟩ = n − 2k` with `π(g)σ(x) = (−1)^k`, so the residue of `⟨g, x⟩`
modulo `4` is determined by `n` and `π(g)σ(x)`. -/
theorem ip_eq_parity {n : ℕ} (g x : SignVec n) :
    ∃ k : ℕ, k ≤ n ∧ ip g x = (n : ℝ) - 2 * k ∧ sgn g * sgn x = (-1 : ℝ) ^ k := by
  refine ⟨(univ.filter fun i => g i * x i = -1).card, ?_, ?_, ?_⟩
  · calc _ ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  · have h : ∀ i, (((g i : ℤˣ) : ℤ) : ℝ) * (((x i : ℤˣ) : ℤ) : ℝ) =
        1 - 2 * (if g i * x i = -1 then (1 : ℝ) else 0) := by
      intro i
      rcases Int.units_eq_one_or (g i) with h1 | h1 <;>
        rcases Int.units_eq_one_or (x i) with h2 | h2 <;> simp [h1, h2] <;> norm_num
    unfold ip
    simp_rw [h]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  · have h : ∀ i, (((g i * x i : ℤˣ) : ℤ) : ℝ) = (-1 : ℝ) ^ (if g i * x i = -1 then 1 else 0) := by
      intro i
      rcases Int.units_eq_one_or (g i) with h1 | h1 <;>
        rcases Int.units_eq_one_or (x i) with h2 | h2 <;> simp [h1, h2]
    have h2 : sgn g * sgn x = ∏ i, (((g i * x i : ℤˣ) : ℤ) : ℝ) := by
      simp [sgn, Units.coe_prod, Finset.prod_mul_distrib]
    rw [h2]
    simp_rw [h]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_boole]
    simp

/-- Markov's inequality: `ℙ(Z ≥ 1) ≤ 𝔼Z`. -/
theorem probG_Z_pos_le {m n : ℕ} (c : ℝ) :
    probG (univ.filter fun G : Fin m → SignVec n => 1 ≤ Z c G) ≤ EZ n m c := by
  unfold probG EZ
  rw [← expect_Z n m c]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.card_eq_sum_ones]
  push_cast
  calc ∑ _G ∈ univ.filter (fun G : Fin m → SignVec n => 1 ≤ Z c G), (1 : ℝ)
      ≤ ∑ G ∈ univ.filter (fun G : Fin m → SignVec n => 1 ≤ Z c G), (Z c G : ℝ) := by
        apply Finset.sum_le_sum
        intro G hG
        exact_mod_cast (Finset.mem_filter.mp hG).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)


private lemma Pn_nonneg (n : ℕ) (c : ℝ) : 0 ≤ Pn n c := by
  unfold Pn; positivity

private lemma Pn_le_one (n : ℕ) (c : ℝ) : Pn n c ≤ 1 := by
  unfold Pn
  rw [div_le_one (by positivity)]
  have : (window n c).card ≤ 2 ^ n := by
    calc (window n c).card ≤ (univ : Finset (SignVec n)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp [Fintype.card_pi, Fintype.card_units_int]
  exact_mod_cast this

private lemma EZ_nonneg (n m : ℕ) (c : ℝ) : 0 ≤ EZ n m c := by
  unfold EZ; have := Pn_nonneg n c; positivity

private lemma probG_nonneg {m n : ℕ} (A : Finset (Fin m → SignVec n)) : 0 ≤ probG A := by
  unfold probG; positivity

private lemma card_univ_G (m n : ℕ) :
    ((univ : Finset (Fin m → SignVec n)).card : ℝ) = 2 ^ (n * m) := by
  simp [Fintype.card_pi, Fintype.card_units_int, pow_mul]

private lemma probG_add_not {m n : ℕ} (p : (Fin m → SignVec n) → Prop) :
    probG (univ.filter p) + probG (univ.filter fun G => ¬ p G) = 1 := by
  unfold probG
  rw [← add_div]
  have h := Finset.filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin m → SignVec n))) p
  have h' : ((univ.filter p).card : ℝ) + (univ.filter fun G => ¬ p G).card = 2 ^ (n * m) := by
    rw [← card_univ_G]; exact_mod_cast h
  rw [h']; field_simp

private lemma probG_le_one {m n : ℕ} (A : Finset (Fin m → SignVec n)) : probG A ≤ 1 := by
  unfold probG
  rw [div_le_one (by positivity), ← card_univ_G]
  exact_mod_cast Finset.card_le_univ _

private lemma EZ_upper {κ α Pκ : ℝ} (hP0 : 0 < Pκ) (hP1 : Pκ < 1)
    (hα : Real.log 2 < α * (-Real.log Pκ))
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ)) :
    ∃ C d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      EZ n ⌊α * n⌋₊ (κ * Real.sqrt n) ≤ C * Real.exp (-d * n) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a, a = -Real.log Pκ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; have := Real.log_neg hP0 hP1; linarith
  rw [← ha] at hα
  have hα0 : 0 < α := by
    by_contra h; push_neg at h; nlinarith
  obtain ⟨η, hη⟩ : ∃ η, η = min (a / 2) ((α * a - Real.log 2) / (2 * α)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; apply lt_min (by linarith); apply div_pos (by linarith) (by linarith)
  have hη1 : η ≤ a / 2 := by rw [hη]; exact min_le_left _ _
  have hη2 : α * η ≤ (α * a - Real.log 2) / 2 := by
    calc α * η ≤ α * ((α * a - Real.log 2) / (2 * α)) :=
          mul_le_mul_of_nonneg_left (by rw [hη]; exact min_le_right _ _) hα0.le
      _ = (α * a - Real.log 2) / 2 := by field_simp
  set q := Pκ * Real.exp η with hq
  have hqpos : 0 < q := by positivity
  have hlq : Real.log q = -a + η := by
    rw [hq, Real.log_mul hP0.ne' (Real.exp_pos _).ne', Real.log_exp, ha]; ring
  have hlq0 : Real.log q < 0 := by rw [hlq]; linarith
  have hlt : Pκ < q := by
    rw [hq]; have := Real.one_lt_exp_iff.mpr hη0; nlinarith
  have hev : ∀ᶠ n : ℕ in atTop, Pn n (κ * Real.sqrt n) < q :=
    hDML.eventually (gt_mem_nhds hlt)
  refine ⟨Real.exp (-Real.log q), (α * a - Real.log 2) / 2, by nlinarith, ?_⟩
  filter_upwards [hev] with n hn
  set m := ⌊α * n⌋₊ with hm
  have hm1 : α * n - 1 ≤ m := by
    have := Nat.lt_floor_add_one (α * n); rw [← hm] at this; linarith
  have h1 : Pn n (κ * Real.sqrt n) ^ m ≤ q ^ m :=
    pow_le_pow_left₀ (Pn_nonneg _ _) hn.le m
  have h2 : q ^ m = Real.exp (m * Real.log q) := by
    conv_lhs => rw [← Real.exp_log hqpos]
    rw [← Real.exp_nat_mul]
  have h3 : (m : ℝ) * Real.log q ≤ (α * n - 1) * Real.log q :=
    mul_le_mul_of_nonpos_right hm1 hlq0.le
  have h4 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    conv_lhs => rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
    rw [← Real.exp_nat_mul]
  calc EZ n m (κ * Real.sqrt n) = 2 ^ n * Pn n (κ * Real.sqrt n) ^ m := rfl
    _ ≤ 2 ^ n * q ^ m := by gcongr
    _ = Real.exp (n * Real.log 2 + m * Real.log q) := by
        rw [h2, h4, Real.exp_add]
    _ ≤ Real.exp (n * Real.log 2 + (α * n - 1) * Real.log q) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ Real.exp (-Real.log q) * Real.exp (-((α * a - Real.log 2) / 2) * n) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [hlq]
        have : (n : ℝ) * (α * η) ≤ n * ((α * a - Real.log 2) / 2) :=
          mul_le_mul_of_nonneg_left hη2 (by positivity)
        nlinarith

private lemma EZ_lower {κ α Pκ : ℝ} (hα0 : 0 ≤ α) (hP0 : 0 < Pκ)
    (hα : α * (-Real.log Pκ) < Real.log 2)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ)) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, Real.exp (δ * n) ≤ EZ n ⌊α * n⌋₊ (κ * Real.sqrt n) := by
  have hP1 : Pκ ≤ 1 := le_of_tendsto' hDML (fun n => Pn_le_one _ _)
  obtain ⟨g, hg⟩ : ∃ g, g = Real.log 2 + α * Real.log Pκ := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; linarith
  obtain ⟨η, hη⟩ : ∃ η, η = g / (2 * (α + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη2 : α * η ≤ g / 2 := by
    have : η * (α + 1) = g / 2 := by rw [hη]; field_simp
    nlinarith
  set q := Pκ * Real.exp (-η) with hq
  have hqpos : 0 < q := by positivity
  have hlq : Real.log q = Real.log Pκ - η := by
    rw [hq, Real.log_mul hP0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hlq0 : Real.log q ≤ 0 := by
    rw [hlq]; have := Real.log_nonpos hP0.le hP1; linarith
  have hlt : q < Pκ := by
    rw [hq]; have := Real.exp_lt_one_iff.mpr (by linarith : -η < 0); nlinarith
  have hev : ∀ᶠ n : ℕ in atTop, q < Pn n (κ * Real.sqrt n) :=
    hDML.eventually (lt_mem_nhds hlt)
  refine ⟨g / 2, by linarith, ?_⟩
  filter_upwards [hev] with n hn
  set m := ⌊α * n⌋₊ with hm
  have hm1 : (m : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  have h1 : q ^ m ≤ Pn n (κ * Real.sqrt n) ^ m := pow_le_pow_left₀ hqpos.le hn.le m
  have h2 : q ^ m = Real.exp (m * Real.log q) := by
    conv_lhs => rw [← Real.exp_log hqpos]
    rw [← Real.exp_nat_mul]
  have h3 : α * n * Real.log q ≤ (m : ℝ) * Real.log q :=
    mul_le_mul_of_nonpos_right hm1 hlq0
  have h4 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    conv_lhs => rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
    rw [← Real.exp_nat_mul]
  calc Real.exp (g / 2 * n) ≤ Real.exp (n * Real.log 2 + α * n * Real.log q) := by
        apply Real.exp_le_exp.mpr
        rw [hlq]
        have : (n : ℝ) * (α * η) ≤ n * (g / 2) :=
          mul_le_mul_of_nonneg_left hη2 (by positivity)
        nlinarith
    _ ≤ Real.exp (n * Real.log 2 + m * Real.log q) := Real.exp_le_exp.mpr (by linarith)
    _ = 2 ^ n * q ^ m := by rw [h2, h4, Real.exp_add]
    _ ≤ 2 ^ n * Pn n (κ * Real.sqrt n) ^ m := by gcongr
    _ = EZ n m (κ * Real.sqrt n) := rfl

/-- Theorem 2.3, first part: for `α > α_c`, `ℙ(Z ≥ 1) → 0`. -/
theorem threshold_upper {κ α Pκ : ℝ} (hP0 : 0 < Pκ) (hP1 : Pκ < 1)
    (hα : Real.log 2 < α * (-Real.log Pκ))
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ)) :
    Tendsto (fun n : ℕ =>
      probG (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n => 1 ≤ Z (κ * Real.sqrt n) G))
      atTop (𝓝 0) := by
  obtain ⟨C, d, hd, hev⟩ := EZ_upper hP0 hP1 hα hDML
  have hlim : Tendsto (fun n : ℕ => C * Real.exp (-d * n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -d * (n : ℝ)) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => probG_nonneg _) ?_ hlim
  filter_upwards [hev] with n hn
  exact (probG_Z_pos_le _).trans hn

/-- For `α < α_c`, `𝔼Z ≥ e^{δn}` eventually. -/
theorem EZ_growth {κ α Pκ : ℝ} (hα0 : 0 ≤ α) (hP0 : 0 < Pκ)
    (hα : α * (-Real.log Pκ) < Real.log 2)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ)) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, Real.exp (δ * n) ≤ EZ n ⌊α * n⌋₊ (κ * Real.sqrt n) :=
  EZ_lower hα0 hP0 hα hDML

/-- Theorem 2.3, second part: for `α < α_c`, `ℙ(Z ≥ 1) → 1`, given the lower tail of `Z/𝔼Z`
(a consequence of Theorem 2.1). -/
theorem threshold_lower {κ α Pκ : ℝ} (hα0 : 0 ≤ α) (hP0 : 0 < Pκ)
    (hα : α * (-Real.log Pκ) < Real.log 2)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ))
    (hLow : ∀ ε > 0, ∃ η > 0, ∀ᶠ n : ℕ in atTop,
      probG (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n =>
        (Z (κ * Real.sqrt n) G : ℝ) < η * EZ n ⌊α * n⌋₊ (κ * Real.sqrt n)) ≤ ε) :
    Tendsto (fun n : ℕ =>
      probG (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n => 1 ≤ Z (κ * Real.sqrt n) G))
      atTop (𝓝 1) := by
  obtain ⟨δ, hδ, hgrow⟩ := EZ_lower hα0 hP0 hα hDML
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hη'⟩ := hLow (ε / 2) (by linarith)
  filter_upwards [hη', hgrow] with n h1 h2
  have hE : 0 < EZ n ⌊α * n⌋₊ (κ * Real.sqrt n) := lt_of_lt_of_le (Real.exp_pos _) h2
  have hsub : (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n => ¬ (1 ≤ Z (κ * Real.sqrt n) G)) ⊆
      (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n =>
        (Z (κ * Real.sqrt n) G : ℝ) < η * EZ n ⌊α * n⌋₊ (κ * Real.sqrt n)) := by
    intro G hG
    simp only [mem_filter, mem_univ, true_and, not_le] at hG ⊢
    have : Z (κ * Real.sqrt n) G = 0 := by omega
    rw [this]; push_cast; positivity
  have h3 : probG (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n =>
      ¬ (1 ≤ Z (κ * Real.sqrt n) G)) ≤ ε / 2 := by
    refine le_trans ?_ h1
    unfold probG
    gcongr
  have h4 : probG (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n =>
      1 ≤ Z (κ * Real.sqrt n) G) + probG (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n =>
      ¬ (1 ≤ Z (κ * Real.sqrt n) G)) = 1 := by
    convert probG_add_not (m := ⌊α * n⌋₊) (n := n) (fun G => 1 ≤ Z (κ * Real.sqrt n) G)
  have h5 := probG_le_one (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n =>
      1 ≤ Z (κ * Real.sqrt n) G)
  have h6 := probG_nonneg (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n =>
      ¬ (1 ≤ Z (κ * Real.sqrt n) G))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma card_filter_mul' {n : ℕ} (x : SignVec n) (q : SignVec n → Prop)
    [DecidablePred q] :
    (univ.filter fun g : SignVec n => q (g * x)).card = (univ.filter q).card := by
  apply Finset.card_bij (fun g _ => g * x)
  · intro g hg; simpa using hg
  · intro a _ b _ h; exact mul_right_cancel h
  · intro ε hε; exact ⟨ε * x⁻¹, by simpa using hε, by simp⟩

private lemma card_window_row' {n : ℕ} (x : SignVec n) (c : ℝ) :
    (univ.filter fun g : SignVec n => |ip g x| ≤ c).card = (window n c).card := by
  have : ∀ g : SignVec n, ip g x = sumS (g * x) := fun g => by simp [ip, sumS]
  simp only [this]
  exact card_filter_mul' x (fun ε => |sumS ε| ≤ c)

private lemma card_sol_set {m n : ℕ} (c : ℝ) (X : SignVec n) :
    (univ.filter fun G : Fin m → SignVec n => ∀ j, |ip (G j) X| ≤ c).card =
      (window n c).card ^ m := by
  have : (univ.filter fun G : Fin m → SignVec n => ∀ j, |ip (G j) X| ≤ c) =
      Fintype.piFinset (fun _ : Fin m => univ.filter fun g : SignVec n => |ip g X| ≤ c) := by
    ext G; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  simp [card_window_row']

/-- `dℙ*/dℙ = Z/𝔼Z`. -/
theorem Pstar_eq {m n : ℕ} (c : ℝ) (hn : 0 < n) (hP : Pn n c ≠ 0)
    (A : Finset (Fin m → SignVec n)) :
    Pstar c A = (∑ G ∈ A, (Z c G : ℝ)) / 2 ^ (n * m) / EZ n m c := by
  have hden : ∀ X : SignVec n,
      ((univ.filter fun G : Fin m → SignVec n => ∀ j, |ip (G j) X| ≤ c).card : ℝ) =
        2 ^ (n * m) * Pn n c ^ m := by
    intro X
    rw [card_sol_set]
    have : ((window n c).card : ℝ) = 2 ^ n * Pn n c := by
      unfold Pn; field_simp
    push_cast
    rw [this, mul_pow, pow_mul]
  have hnum : ∑ X : SignVec n,
      ((A.filter fun G => ∀ j, |ip (G j) X| ≤ c).card : ℝ) = ∑ G ∈ A, (Z c G : ℝ) := by
    have h1 : ∀ X : SignVec n, ((A.filter fun G => ∀ j, |ip (G j) X| ≤ c).card : ℝ) =
        ∑ G ∈ A, (if ∀ j, |ip (G j) X| ≤ c then (1 : ℝ) else 0) := by
      intro X; rw [Finset.card_filter]; push_cast; rfl
    have h2 : ∀ G : Fin m → SignVec n, (Z c G : ℝ) =
        ∑ X : SignVec n, (if ∀ j, |ip (G j) X| ≤ c then (1 : ℝ) else 0) := by
      intro G; unfold Z; rw [Finset.card_filter]; push_cast; rfl
    simp_rw [h1, h2]
    exact Finset.sum_comm
  unfold Pstar EZ
  simp_rw [hden]
  rw [← Finset.sum_div, hnum]
  have : (2 : ℝ) ^ (n * m) * Pn n c ^ m ≠ 0 := by positivity
  field_simp

private lemma tendsto_zero_of_le {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ ε) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)]
  linarith

private lemma le_of_tendsto_zero {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ ε := fun ε hε =>
  ((tendsto_order.1 h).2 ε hε).mono fun _ h => h.le

private lemma contig_aux {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (p W : ∀ n, ι n → ℝ) (hp : ∀ n i, 0 ≤ p n i) (hW : ∀ n i, 0 ≤ W n i)
    (hUI : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      ∑ i ∈ univ.filter (fun i => M ≤ W n i), p n i * W n i ≤ ε)
    (hLow : ∀ ε > 0, ∃ η > 0, ∀ᶠ n in atTop,
      ∑ i ∈ univ.filter (fun i => W n i < η), p n i ≤ ε)
    (A : ∀ n, Finset (ι n)) :
    Tendsto (fun n : ℕ => ∑ i ∈ A n, p n i) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => ∑ i ∈ A n, p n i * W n i) atTop (𝓝 0) := by
  have hpW : ∀ n i, 0 ≤ p n i * W n i := fun n i => mul_nonneg (hp n i) (hW n i)
  constructor
  · intro h
    apply tendsto_zero_of_le (fun n => Finset.sum_nonneg fun i _ => hpW n i)
    intro ε hε
    obtain ⟨M, hM⟩ := hUI (ε / 2) (by linarith)
    set M' := max M 0 with hM'
    have hM'0 : 0 ≤ M' := le_max_right _ _
    have h2 := le_of_tendsto_zero h (ε / (2 * (M' + 1))) (by positivity)
    filter_upwards [hM, h2] with n h1 h2
    rw [← Finset.sum_filter_add_sum_filter_not (A n) (fun i => M' ≤ W n i)]
    have e1 : ∑ i ∈ (A n).filter (fun i => M' ≤ W n i), p n i * W n i ≤ ε / 2 := by
      refine le_trans ?_ h1
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact le_trans (le_max_left _ _) hi.2
      · intro i _ _; exact hpW n i
    have e2 : ∑ i ∈ (A n).filter (fun i => ¬ M' ≤ W n i), p n i * W n i ≤ ε / 2 := by
      calc ∑ i ∈ (A n).filter (fun i => ¬ M' ≤ W n i), p n i * W n i
          ≤ ∑ i ∈ (A n).filter (fun i => ¬ M' ≤ W n i), p n i * M' := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [mem_filter, not_le] at hi
            exact mul_le_mul_of_nonneg_left hi.2.le (hp n i)
        _ ≤ ∑ i ∈ A n, p n i * M' :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ => mul_nonneg (hp n i) hM'0)
        _ = (∑ i ∈ A n, p n i) * M' := by rw [Finset.sum_mul]
        _ ≤ ε / (2 * (M' + 1)) * (M' + 1) := by
            calc (∑ i ∈ A n, p n i) * M' ≤ (∑ i ∈ A n, p n i) * (M' + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith)
                    (Finset.sum_nonneg fun i _ => hp n i)
              _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = ε / 2 := by field_simp
    linarith
  · intro h
    apply tendsto_zero_of_le (fun n => Finset.sum_nonneg fun i _ => hp n i)
    intro ε hε
    obtain ⟨η, hη, hη'⟩ := hLow (ε / 2) (by linarith)
    have h2 := le_of_tendsto_zero h (η * (ε / 2)) (by positivity)
    filter_upwards [hη', h2] with n h1 h2
    rw [← Finset.sum_filter_add_sum_filter_not (A n) (fun i => W n i < η)]
    have e1 : ∑ i ∈ (A n).filter (fun i => W n i < η), p n i ≤ ε / 2 := by
      refine le_trans ?_ h1
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact hi.2
      · intro i _ _; exact hp n i
    have e2 : ∑ i ∈ (A n).filter (fun i => ¬ W n i < η), p n i ≤ ε / 2 := by
      calc ∑ i ∈ (A n).filter (fun i => ¬ W n i < η), p n i
          ≤ ∑ i ∈ (A n).filter (fun i => ¬ W n i < η), η⁻¹ * (p n i * W n i) := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [mem_filter, not_lt] at hi
            have := hi.2
            have h1 : 1 ≤ η⁻¹ * W n i := by
              rw [← div_eq_inv_mul, le_div_iff₀ hη]; linarith
            calc p n i = p n i * 1 := by ring
              _ ≤ p n i * (η⁻¹ * W n i) := mul_le_mul_of_nonneg_left h1 (hp n i)
              _ = _ := by ring
        _ ≤ ∑ i ∈ A n, η⁻¹ * (p n i * W n i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ => mul_nonneg (inv_nonneg.2 hη.le) (hpW n i))
        _ = η⁻¹ * ∑ i ∈ A n, p n i * W n i := by rw [Finset.mul_sum]
        _ ≤ η⁻¹ * (η * (ε / 2)) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hη.le)
        _ = ε / 2 := by field_simp
    linarith

/-- Abstract contiguity: if `W ≥ 0` has mean one under `p`, is uniformly integrable, and has a
uniformly small lower tail, then `p(Aₙ) → 0` iff `𝔼[W; Aₙ] → 0`. -/
theorem contiguity_of_UI {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (p W : ∀ n, ι n → ℝ) (hp : ∀ n i, 0 ≤ p n i) (hW : ∀ n i, 0 ≤ W n i)
    (hW1 : ∀ n, ∑ i, p n i * W n i = 1)
    (hUI : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      ∑ i ∈ univ.filter (fun i => M ≤ W n i), p n i * W n i ≤ ε)
    (hLow : ∀ ε > 0, ∃ η > 0, ∀ᶠ n in atTop,
      ∑ i ∈ univ.filter (fun i => W n i < η), p n i ≤ ε)
    (A : ∀ n, Finset (ι n)) :
    Tendsto (fun n : ℕ => ∑ i ∈ A n, p n i) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => ∑ i ∈ A n, p n i * W n i) atTop (𝓝 0) := by
  exact contig_aux p W hp hW hUI hLow A

/-- Theorem 2.2 (contiguity of `ℙ` and `ℙ*`), given uniform integrability and the lower tail
of `Z/𝔼Z` (both consequences of Theorem 2.1). -/
theorem contiguity {κ α Pκ : ℝ} (hP0 : 0 < Pκ)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ))
    (hUI : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      (∑ G ∈ univ.filter (fun G : Fin ⌊α * n⌋₊ → SignVec n =>
          M * EZ n ⌊α * n⌋₊ (κ * Real.sqrt n) ≤ Z (κ * Real.sqrt n) G),
        (Z (κ * Real.sqrt n) G : ℝ) / EZ n ⌊α * n⌋₊ (κ * Real.sqrt n)) / 2 ^ (n * ⌊α * n⌋₊) ≤ ε)
    (hLow : ∀ ε > 0, ∃ η > 0, ∀ᶠ n : ℕ in atTop,
      probG (univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n =>
        (Z (κ * Real.sqrt n) G : ℝ) < η * EZ n ⌊α * n⌋₊ (κ * Real.sqrt n)) ≤ ε)
    (A : ∀ n : ℕ, Finset (Fin ⌊α * n⌋₊ → SignVec n)) :
    Tendsto (fun n : ℕ => probG (A n)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => Pstar (κ * Real.sqrt n) (A n)) atTop (𝓝 0) := by
  have hPpos : ∀ᶠ n : ℕ in atTop, 0 < Pn n (κ * Real.sqrt n) := hDML.eventually (lt_mem_nhds hP0)
  have hEpos : ∀ᶠ n : ℕ in atTop, 0 < EZ n ⌊α * n⌋₊ (κ * Real.sqrt n) := by
    filter_upwards [hPpos] with n hn
    unfold EZ; positivity
  have hnpos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  let p : ∀ n : ℕ, (Fin ⌊α * n⌋₊ → SignVec n) → ℝ := fun n _ => 1 / 2 ^ (n * ⌊α * n⌋₊)
  let W : ∀ n : ℕ, (Fin ⌊α * n⌋₊ → SignVec n) → ℝ :=
    fun n G => (Z (κ * Real.sqrt n) G : ℝ) / EZ n ⌊α * n⌋₊ (κ * Real.sqrt n)
  have hp : ∀ n i, 0 ≤ p n i := fun n i => by positivity
  have hW : ∀ n i, 0 ≤ W n i := fun n i => by
    have := EZ_nonneg n ⌊α * n⌋₊ (κ * Real.sqrt n)
    show 0 ≤ (Z (κ * Real.sqrt n) i : ℝ) / _
    positivity
  have hUI' : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      ∑ i ∈ univ.filter (fun i => M ≤ W n i), p n i * W n i ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hUI ε hε
    refine ⟨M, ?_⟩
    filter_upwards [hM, hEpos] with n h1 h2
    refine le_trans (le_of_eq ?_) h1
    rw [Finset.sum_div]
    apply Finset.sum_congr
    · ext G
      simp only [mem_filter, mem_univ, true_and, W]
      rw [le_div_iff₀ h2]
    · intro G _; simp only [p, W]; ring
  have hLow' : ∀ ε > 0, ∃ η > 0, ∀ᶠ n in atTop,
      ∑ i ∈ univ.filter (fun i => W n i < η), p n i ≤ ε := by
    intro ε hε
    obtain ⟨η, hη, hη'⟩ := hLow ε hε
    refine ⟨η, hη, ?_⟩
    filter_upwards [hη', hEpos] with n h1 h2
    refine le_trans (le_of_eq ?_) h1
    unfold probG
    have : (univ.filter fun i : Fin ⌊α * n⌋₊ → SignVec n => W n i < η) =
        univ.filter fun G : Fin ⌊α * n⌋₊ → SignVec n =>
          (Z (κ * Real.sqrt n) G : ℝ) < η * EZ n ⌊α * n⌋₊ (κ * Real.sqrt n) := by
      apply Finset.filter_congr
      intro G _
      simp only [W]
      rw [div_lt_iff₀ h2]
    rw [this]
    simp [p, Finset.sum_const, div_eq_mul_inv, mul_comm]
  have key := contig_aux p W hp hW hUI' hLow' A
  have e1 : ∀ n, probG (A n) = ∑ i ∈ A n, p n i := by
    intro n; simp [probG, p, Finset.sum_const, div_eq_mul_inv, mul_comm]
  have e2 : ∀ᶠ n : ℕ in atTop, Pstar (κ * Real.sqrt n) (A n) = ∑ i ∈ A n, p n i * W n i := by
    filter_upwards [hPpos, hnpos, hEpos] with n h1 h2 h3
    rw [Pstar_eq _ h2 h1.ne', Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro G _
    simp only [p, W]; ring
  simp_rw [e1]
  rw [key]
  exact tendsto_congr' (e2.mono fun n h => h.symm)

end SBPParity
