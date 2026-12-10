/-
Theorem 2.5 from Lemma 3.1, in abstract form on finite probability spaces.
`T3_bound` is the algebra turning Lemma 3.1 into `𝔼(Z/(W 𝔼Z) − 1)² ≤ 3ε`;
`convInP_of_secondMoment` is the deduction of `Ẑ/e^Y → 1` in probability from that bound,
`𝔼Y² ≤ B` and `𝔼(Y − Y_{M₁})² ≤ B r^{M₁}` (these follow from `𝔼C_k = 0`, `𝔼C_k² ≤ 2k`).
-/
import Mathlib

open Finset Filter Topology
open scoped BigOperators

namespace SBPParity

theorem T3_bound {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp1 : ∑ i, p i = 1)
    (Zv W : ι → ℝ) (EZ ε : ℝ) (hEZ : 0 < EZ)
    (h1 : (1 - ε) * EZ ≤ ∑ i, p i * (Zv i / W i))
    (h2 : ∑ i, p i * (Zv i / W i) ^ 2 ≤ (1 + ε) * EZ ^ 2) :
    ∑ i, p i * (Zv i / (W i * EZ) - 1) ^ 2 ≤ 3 * ε := by
  have hEZ' : EZ ≠ 0 := hEZ.ne'
  have key : ∀ i, p i * (Zv i / (W i * EZ) - 1) ^ 2
      = p i * (Zv i / W i) ^ 2 / EZ ^ 2 - 2 * (p i * (Zv i / W i)) / EZ + p i := by
    intro i
    have : Zv i / (W i * EZ) = (Zv i / W i) / EZ := by rw [div_div]
    rw [this]; generalize Zv i / W i = a; field_simp; ring
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    ← Finset.mul_sum, hp1]
  have e1 : (∑ i, p i * (Zv i / W i) ^ 2) / EZ ^ 2 ≤ 1 + ε := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have e2 : 1 - ε ≤ (∑ i, p i * (Zv i / W i)) / EZ := by
    rw [le_div_iff₀ hEZ]; linarith
  have : 2 * (∑ i, p i * (Zv i / W i)) / EZ = 2 * ((∑ i, p i * (Zv i / W i)) / EZ) := by ring
  linarith

private lemma markov_aux {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (X : ι → ℝ)
    {a : ℝ} (ha : 0 < a) :
    ∑ i ∈ univ.filter (fun i => a ≤ |X i|), p i ≤ (∑ i, p i * X i ^ 2) / a ^ 2 := by
  rw [Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_le_sum; intro i _
  split_ifs with h
  · have : a ^ 2 ≤ X i ^ 2 := by
      rw [← sq_abs (X i)]; exact pow_le_pow_left₀ ha.le h 2
    rw [le_div_iff₀ (by positivity)]; nlinarith [hp i]
  · exact div_nonneg (mul_nonneg (hp i) (sq_nonneg _)) (sq_nonneg _)

private lemma union_aux {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (S P Q : ι → Prop) [DecidablePred S] [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, S i → P i ∨ Q i) :
    ∑ i ∈ univ.filter S, p i ≤ ∑ i ∈ univ.filter P, p i + ∑ i ∈ univ.filter Q, p i := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  have := hp i
  have h' := h i
  split_ifs <;> first | linarith | (exfalso; tauto)

private lemma mono_aux {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (S P : ι → Prop) [DecidablePred S] [DecidablePred P]
    (h : ∀ i, S i → P i) :
    ∑ i ∈ univ.filter S, p i ≤ ∑ i ∈ univ.filter P, p i := by
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_le_sum; intro i _
  have := hp i
  have h' := h i
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem convInP_of_secondMoment {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (Zh Y : ∀ n, Ω n → ℝ) (YM : ℕ → ∀ n, Ω n → ℝ) (B r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hL31 : ∀ ε > 0, ∃ M1₀ : ℕ, ∃ M2₀ : ℝ, ∀ M₁ ≥ M1₀, ∀ M₂ ≥ M2₀, ∀ᶠ n in atTop,
      ∑ ω, p n ω * (Zh n ω / Real.exp (if |YM M₁ n ω| ≤ M₂ then YM M₁ n ω else 0) - 1) ^ 2 ≤ ε)
    (hY2 : ∀ᶠ n in atTop, ∑ ω, p n ω * Y n ω ^ 2 ≤ B)
    (hYM : ∀ M₁ : ℕ, ∀ᶠ n in atTop, ∑ ω, p n ω * (Y n ω - YM M₁ n ω) ^ 2 ≤ B * r ^ M₁) :
    ∀ ε > 0, Tendsto (fun n : ℕ =>
      ∑ ω ∈ univ.filter (fun ω => ε ≤ |Zh n ω / Real.exp (Y n ω) - 1|), p n ω) atTop (𝓝 0) := by
  intro ε hε
  have hB : 0 ≤ B := by
    obtain ⟨n, hn⟩ := hY2.exists
    exact le_trans (Finset.sum_nonneg fun ω _ => mul_nonneg (hp n ω) (sq_nonneg _)) hn
  obtain ⟨δ, hδ, hexp⟩ :=
    Metric.continuousAt_iff.1 Real.continuous_exp.continuousAt (ε / 2) (by linarith)
  have hηpos : 0 < δ / 2 := by positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = δ / 2 := ⟨_, rfl⟩
  rw [← hη] at hηpos
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ε / (2 + ε) := ⟨_, rfl⟩
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hθε : θ * (1 + ε / 2) = ε / 2 := by rw [hθ]; field_simp
  have pw : ∀ (z y a : ℝ), |z / Real.exp a - 1| < θ → |a - y| ≤ η →
      |z / Real.exp y - 1| < ε := by
    intro z y a h1 h2
    have hd : |Real.exp (a - y) - 1| < ε / 2 := by
      have := @hexp (a - y) (by rw [Real.dist_eq, sub_zero]; linarith)
      simpa [Real.dist_eq] using this
    have e : z / Real.exp y = (z / Real.exp a) * Real.exp (a - y) := by
      rw [Real.exp_sub]; field_simp
    generalize z / Real.exp a = u at *
    generalize hdd : Real.exp (a - y) = d at *
    have hdpos : 0 < d := by rw [← hdd]; exact Real.exp_pos _
    have hd' := abs_lt.1 hd
    have : u * d - 1 = (u - 1) * d + (d - 1) := by ring
    rw [e, this]
    have a1 : |u - 1| * d < θ * d := mul_lt_mul_of_pos_right h1 hdpos
    have a2 : θ * d ≤ θ * (1 + ε / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hd'.2]) hθpos.le
    have a3 : |(u - 1) * d + (d - 1)| ≤ |u - 1| * d + |d - 1| := by
      calc |(u - 1) * d + (d - 1)| ≤ |(u - 1) * d| + |d - 1| := abs_add_le _ _
        _ = |u - 1| * d + |d - 1| := by rw [abs_mul, abs_of_pos hdpos]
    linarith
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · exact Eventually.of_forall fun n =>
      lt_of_lt_of_le ha (Finset.sum_nonneg fun ω _ => hp n ω)
  · obtain ⟨M1₀, M2₀, hM⟩ := hL31 (a * θ ^ 2 / 3) (by positivity)
    have hr : Tendsto (fun M : ℕ => B * r ^ M / η ^ 2) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      simpa using (this.const_mul B).div_const (η ^ 2)
    obtain ⟨M₁, hM₁, hM₁'⟩ := ((hr.eventually (gt_mem_nhds
      (show (0 : ℝ) < a / 3 by positivity))).and (eventually_ge_atTop M1₀)).exists
    obtain ⟨M₂, hM₂⟩ : ∃ M₂ : ℝ, M₂ = max (max M2₀ 1) (24 * B / a) := ⟨_, rfl⟩
    have hM2a : M2₀ ≤ M₂ := by rw [hM₂]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hM2b : 1 ≤ M₂ := by rw [hM₂]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have hM2c : 24 * B / a ≤ M₂ := by rw [hM₂]; exact le_max_right _ _
    have hM2pos : 0 < M₂ := by linarith
    have hbound : 8 * B / M₂ ^ 2 ≤ a / 3 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ ha] at hM2c
      have h3 : M₂ ≤ M₂ ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 ha.le]
    have hrM : B * r ^ M₁ ≤ B := mul_le_of_le_one_right hB (pow_le_one₀ hr0 hr1.le)
    have hhalf : 0 < M₂ / 2 := by positivity
    have hq : B / (M₂ / 2) ^ 2 = 4 * B / M₂ ^ 2 := by field_simp; ring
    filter_upwards [hM M₁ hM₁' M₂ hM2a, hY2, hYM M₁] with n h1 h2 h3
    obtain ⟨A, hA⟩ : ∃ A : Ω n → ℝ,
        A = fun ω => if |YM M₁ n ω| ≤ M₂ then YM M₁ n ω else 0 := ⟨_, rfl⟩
    have h1' : ∑ ω, p n ω * (Zh n ω / Real.exp (A ω) - 1) ^ 2 ≤ a * θ ^ 2 / 3 := by
      subst hA; exact h1
    have hA' : ∀ ω, |YM M₁ n ω| ≤ M₂ → A ω = YM M₁ n ω := by
      intro ω h; subst hA; simp [h]
    have T1 := markov_aux (p n) (hp n) (fun ω => Zh n ω / Real.exp (A ω) - 1) hθpos
    have T1' : ∑ ω ∈ univ.filter (fun ω => θ ≤ |Zh n ω / Real.exp (A ω) - 1|), p n ω
        ≤ a / 3 := by
      refine T1.trans ?_
      calc _ ≤ (a * θ ^ 2 / 3) / θ ^ 2 := div_le_div_of_nonneg_right h1' (sq_nonneg θ)
        _ = a / 3 := by field_simp
    have step1 := union_aux (p n) (hp n)
      (fun ω => ε ≤ |Zh n ω / Real.exp (Y n ω) - 1|)
      (fun ω => θ ≤ |Zh n ω / Real.exp (A ω) - 1|) (fun ω => η ≤ |A ω - Y n ω|)
      (by
        intro ω hω
        by_contra hc
        push_neg at hc
        exact absurd (pw _ _ _ hc.1 hc.2.le) (not_lt.2 hω))
    have step2 := mono_aux (p n) (hp n)
      (fun ω => η ≤ |A ω - Y n ω|)
      (fun ω => M₂ / 2 ≤ |Y n ω| ∨ (M₂ / 2 ≤ |Y n ω - YM M₁ n ω| ∨ η ≤ |Y n ω - YM M₁ n ω|))
      (by
        intro ω hω
        by_cases hc : |YM M₁ n ω| ≤ M₂
        · right; right
          rw [hA' ω hc] at hω
          rwa [abs_sub_comm] at hω
        · push_neg at hc
          by_cases hY : M₂ / 2 ≤ |Y n ω|
          · left; exact hY
          · right; left
            push_neg at hY
            have : |YM M₁ n ω| ≤ |Y n ω| + |Y n ω - YM M₁ n ω| := by
              calc |YM M₁ n ω| = |Y n ω - (Y n ω - YM M₁ n ω)| := by ring_nf
                _ ≤ |Y n ω| + |Y n ω - YM M₁ n ω| := abs_sub _ _
            linarith)
    have step3 := union_aux (p n) (hp n)
      (fun ω => M₂ / 2 ≤ |Y n ω| ∨ (M₂ / 2 ≤ |Y n ω - YM M₁ n ω| ∨ η ≤ |Y n ω - YM M₁ n ω|))
      (fun ω => M₂ / 2 ≤ |Y n ω|)
      (fun ω => M₂ / 2 ≤ |Y n ω - YM M₁ n ω| ∨ η ≤ |Y n ω - YM M₁ n ω|)
      (fun ω h => h)
    have step4 := union_aux (p n) (hp n)
      (fun ω => M₂ / 2 ≤ |Y n ω - YM M₁ n ω| ∨ η ≤ |Y n ω - YM M₁ n ω|)
      (fun ω => M₂ / 2 ≤ |Y n ω - YM M₁ n ω|) (fun ω => η ≤ |Y n ω - YM M₁ n ω|)
      (fun ω h => h)
    have mY := markov_aux (p n) (hp n) (Y n) hhalf
    have mD1 := markov_aux (p n) (hp n) (fun ω => Y n ω - YM M₁ n ω) hhalf
    have mD2 := markov_aux (p n) (hp n) (fun ω => Y n ω - YM M₁ n ω) hηpos
    have c1 : (∑ ω, p n ω * Y n ω ^ 2) / (M₂ / 2) ^ 2 ≤ 4 * B / M₂ ^ 2 := by
      rw [← hq]; exact div_le_div_of_nonneg_right h2 (sq_nonneg _)
    have c2 : (∑ ω, p n ω * (Y n ω - YM M₁ n ω) ^ 2) / (M₂ / 2) ^ 2 ≤ 4 * B / M₂ ^ 2 := by
      rw [← hq]
      exact div_le_div_of_nonneg_right (h3.trans hrM) (sq_nonneg _)
    have c3 : (∑ ω, p n ω * (Y n ω - YM M₁ n ω) ^ 2) / η ^ 2 < a / 3 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right h3 (sq_nonneg _)) hM₁
    have e8 : 8 * B / M₂ ^ 2 = 4 * B / M₂ ^ 2 + 4 * B / M₂ ^ 2 := by ring
    simp only at step1 step2 step3 step4 mY mD1 mD2
    linarith

end SBPParity
