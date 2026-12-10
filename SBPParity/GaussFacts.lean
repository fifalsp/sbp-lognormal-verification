/-
Gaussian facts used in the revised paper:
* Lemma 4.9: `𝔼 f(ξ₁) = 1` and `𝔼 f(ξ₂)² ≤ e^{−L/2} + ℙ(|ξ₂| > M₂)`, uniformly in `L`;
* Theorem 2.1: the lognormal limit and `e^ξ 𝓜_w(N′)` have mean one; `L(M₁)` converges;
  `w = α (2φ(κ)/P_κ)² = 4β²/κ²`; the even-`n` limit is not lognormal (given Cramér's
  decomposition theorem as a hypothesis);
* the Gaussian constant `𝔼 exp(2β²(N² − 1)) = e^{−2β²}/√(1 − 4β²)` in the second moment.
-/
import SBPParity.Defs
import SBPParity.GaussId

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace SBPParity

/-- The truncation `f(y) = exp(−y 𝟙[|y| ≤ M])` of Lemma 4.9. -/
noncomputable def truncExp (M y : ℝ) : ℝ := if |y| ≤ M then Real.exp (-y) else 1

private lemma gauss_integral_exp_mul' (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(gaussianReal μ v) = Real.exp (μ * t + v * t ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := μ) (v := v)) t
  simpa [mgf] using this

private lemma measurable_truncExp (M : ℝ) : Measurable (truncExp M) := by
  unfold truncExp
  exact Measurable.ite (measurableSet_le measurable_abs measurable_const) (by fun_prop)
    measurable_const

/-- Lemma 4.9: `𝔼 f(ξ₁) = 1` for `ξ₁ ∼ 𝒩(L/4, L/2)`. -/
theorem integral_truncExp {L M : ℝ} (hL : 0 ≤ L) :
    ∫ y, truncExp M y ∂(gaussianReal (L / 4) (L / 2).toNNReal) = 1 := by
  rcases hL.eq_or_lt with rfl | hL'
  · simp [truncExp]
  · have hv : (L / 2).toNNReal ≠ 0 := by
      simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; linarith
    set φ := gaussianPDFReal (L / 4) (L / 2).toNNReal with hφdef
    have key : ∀ y, φ y * Real.exp (-y) = φ (-y) := by
      intro y
      simp only [φ, gaussianPDFReal, Real.coe_toNNReal _ (by linarith : 0 ≤ L / 2)]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      field_simp
      ring
    set g := fun y => φ y * truncExp M y with hgdef
    have hφ : Integrable φ := integrable_gaussianPDFReal _ _
    have hφn : Integrable (fun y => φ (-y)) := hφ.comp_neg
    have hgm : Measurable g := (measurable_gaussianPDFReal _ _).mul (measurable_truncExp M)
    have hg : Integrable g := by
      refine (hφ.add hφn).mono' hgm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      have h1 := gaussianPDFReal_nonneg (L / 4) (L / 2).toNNReal y
      have h2 := gaussianPDFReal_nonneg (L / 4) (L / 2).toNNReal (-y)
      simp only [g, truncExp, Pi.add_apply]
      split_ifs
      · rw [key, Real.norm_eq_abs, abs_of_nonneg h2]; linarith
      · rw [mul_one, Real.norm_eq_abs, abs_of_nonneg h1]; linarith
    have hsum : ∀ y, g y + g (-y) = φ y + φ (-y) := by
      intro y
      simp only [g, truncExp, abs_neg, neg_neg]
      split_ifs
      · have k2 := key (-y)
        simp only [neg_neg] at k2
        rw [key y, k2]; ring
      · ring
    rw [integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul]
    have h1 : ∫ y, g (-y) = ∫ y, g y := integral_neg_eq_self g volume
    have h2 : ∫ y, (g y + g (-y)) = 2 := by
      simp_rw [hsum]
      rw [integral_add hφ hφn, integral_neg_eq_self φ, hφdef,
        integral_gaussianPDFReal_eq_one _ hv]
      norm_num
    rw [integral_add hg hg.comp_neg, h1] at h2
    change ∫ y, g y = 1
    linarith

/-- Lemma 4.9: `𝔼 f(ξ₂)² ≤ e^{−L/2} + ℙ(|ξ₂| > M)` for `ξ₂ ∼ 𝒩(3L/4, L/2)`. -/
theorem integral_truncExp_sq_le {L M : ℝ} (hL : 0 ≤ L) :
    ∫ y, truncExp M y ^ 2 ∂(gaussianReal (3 * L / 4) (L / 2).toNNReal)
      ≤ Real.exp (-L / 2) + ((gaussianReal (3 * L / 4) (L / 2).toNNReal) {y | M < |y|}).toReal := by
  set γ := gaussianReal (3 * L / 4) (L / 2).toNNReal with hγ
  set S := {y : ℝ | M < |y|} with hSdef
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_abs
  have hE : Integrable (fun y => Real.exp (-2 * y)) γ := integrable_exp_mul_gaussianReal (-2)
  have hI : Integrable (S.indicator (1 : ℝ → ℝ)) γ := (integrable_const (1 : ℝ)).indicator hS
  have hb : ∀ y, truncExp M y ^ 2 ≤ Real.exp (-2 * y) + S.indicator 1 y := by
    intro y
    simp only [truncExp]
    by_cases h : |y| ≤ M
    · have hn : y ∉ S := by simp only [S, Set.mem_setOf_eq, not_lt]; exact h
      rw [if_pos h, Set.indicator_of_notMem hn, ← Real.exp_nat_mul]
      norm_num
    · have hm : y ∈ S := by simp only [S, Set.mem_setOf_eq]; exact lt_of_not_ge h
      rw [if_neg h, Set.indicator_of_mem hm]
      simp only [one_pow, Pi.one_apply]
      linarith [Real.exp_pos (-2 * y)]
  have hmeas : Measurable (fun y => truncExp M y ^ 2) := (measurable_truncExp M).pow_const 2
  have hf : Integrable (fun y => truncExp M y ^ 2) γ :=
    (hE.add hI).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb y)
  calc ∫ y, truncExp M y ^ 2 ∂γ ≤ ∫ y, (Real.exp (-2 * y) + S.indicator 1 y) ∂γ :=
        integral_mono hf (hE.add hI) hb
    _ = Real.exp (-L / 2) + (γ S).toReal := by
      rw [integral_add hE hI, integral_indicator_one hS, Measure.real_def, hγ,
        gauss_integral_exp_mul', Real.coe_toNNReal _ (by linarith)]
      congr 2
      ring

/-- Lemma 4.9: `sup_{L ≤ L∞} ℙ(|ξ₂| > M) → 0` as `M → ∞`. -/
theorem tail_uniform {Linf : ℝ} (hL : 0 ≤ Linf) :
    ∀ ε > 0, ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ L ∈ Set.Icc 0 Linf,
      ((gaussianReal (3 * L / 4) (L / 2).toNNReal) {y | M < |y|}).toReal ≤ ε := by
  intro ε hε
  refine ⟨3 * Linf / 4 + Linf / (2 * ε) + 1, fun M hM L hLI => ?_⟩
  obtain ⟨hL0, hL1⟩ := hLI
  set c := M - 3 * Linf / 4 with hcdef
  have hq : 0 ≤ Linf / (2 * ε) := by positivity
  have hc1 : Linf / (2 * ε) + 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hsub : {y : ℝ | M < |y|} ⊆
      {y | c ≤ |id y - ∫ x, id x ∂(gaussianReal (3 * L / 4) (L / 2).toNNReal)|} := by
    intro y hy
    simp only [Set.mem_setOf_eq, id] at hy ⊢
    rw [integral_id_gaussianReal]
    have := abs_sub_abs_le_abs_sub y (3 * L / 4)
    rw [abs_of_nonneg (by linarith : 0 ≤ 3 * L / 4)] at this
    linarith
  have hcheb := meas_ge_le_variance_div_sq (μ := gaussianReal (3 * L / 4) (L / 2).toNNReal)
    (X := id) (memLp_id_gaussianReal 2) hc0
  rw [variance_id_gaussianReal, Real.coe_toNNReal _ (by linarith)] at hcheb
  have h1 := (measure_mono hsub).trans hcheb
  have h2 : (L / 2) / c ^ 2 ≤ ε := by
    have h3 : Linf / 2 = ε * (Linf / (2 * ε)) := by field_simp
    have h4 : c ≤ c ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hε.le, mul_le_mul_of_nonneg_left hc1 hε.le]
  calc ((gaussianReal (3 * L / 4) (L / 2).toNNReal) {y | M < |y|}).toReal
      ≤ (ENNReal.ofReal ((L / 2) / c ^ 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = (L / 2) / c ^ 2 := ENNReal.toReal_ofReal (by positivity)
    _ ≤ ε := h2

/-- The lognormal limit has mean one: `𝔼 e^ξ = 1` for `ξ ∼ 𝒩(−s/2, s)`. -/
theorem integral_exp_lognormal {s : ℝ} (hs : 0 ≤ s) :
    ∫ y, Real.exp y ∂(gaussianReal (-s / 2) s.toNNReal) = 1 := by
  have := gauss_integral_exp_mul' (-s / 2) s.toNNReal 1
  simp only [one_mul, Real.coe_toNNReal _ hs, one_pow, mul_one] at this
  rw [this, show -s / 2 + s / 2 = 0 by ring, Real.exp_zero]

/-- The even-`n` limit has mean one: `𝔼[e^ξ 𝓜_w(N′)] = 1` for independent `ξ, N′`. -/
theorem integral_even_limit {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) :
    ∫ p : ℝ × ℝ, Real.exp p.1 * calM w p.2
      ∂((gaussianReal (-s / 2) s.toNNReal).prod (gaussianReal 0 1)) = 1 := by
  rw [integral_prod_mul (fun x => Real.exp x) (fun z => calM w z), integral_exp_lognormal hs,
    calM_mean hw, one_mul]

/-- `L(M₁) = ∑_{k=2}^{M₁} x^k/k → −log(1 − x) − x` (with `x = 4β²`). -/
theorem tendsto_L {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 2 M, x ^ k / k) atTop (𝓝 (-Real.log (1 - x) - x)) := by
  have h := ((Real.hasSum_pow_div_log_of_abs_lt_one hx).tendsto_sum_nat).sub_const x
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ← ih]
    push_cast
    ring

/-- The standard Gaussian density. -/
noncomputable def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x
/-- `P_κ = ℙ(|N| ≤ κ)`. -/
noncomputable def Pkap (κ : ℝ) : ℝ := ∫ x in (-κ)..κ, phi x
/-- `μ_{2,κ} = 𝔼[N² ∣ |N| ≤ κ]`. -/
noncomputable def mu2kap (κ : ℝ) : ℝ := (∫ x in (-κ)..κ, x ^ 2 * phi x) / Pkap κ
/-- `β = −(√α/2)(1 − μ_{2,κ})`. -/
noncomputable def betaK (κ α : ℝ) : ℝ := -(Real.sqrt α / 2) * (1 - mu2kap κ)
/-- `w = α (2φ(κ)/P_κ)²`. -/
noncomputable def wK (κ α : ℝ) : ℝ := α * (2 * phi κ / Pkap κ) ^ 2

private lemma phi_eq : phi = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  funext x
  simp [phi, gaussianPDFReal]

private lemma phi_pos (x : ℝ) : 0 < phi x := gaussianPDFReal_pos 0 1 x one_ne_zero

private lemma continuous_phi : Continuous phi := by
  rw [phi_eq]; fun_prop

private lemma Pkap_pos {κ : ℝ} (hκ : 0 < κ) : 0 < Pkap κ :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_phi.intervalIntegrable _ _)
    (fun x _ => phi_pos x) (by linarith)

private lemma hasDerivAt_mul_phi (x : ℝ) :
    HasDerivAt (fun x => x * phi x) (phi x - x ^ 2 * phi x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert this using 1; push_cast; ring
  have h2 : HasDerivAt phi ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * (-x))) x := by
    rw [phi_eq]
    exact (h1.exp).const_mul _
  convert (hasDerivAt_id x).mul h2 using 1
  rw [phi_eq]; simp only [id]; ring

/-- Integration by parts: `1 − μ_{2,κ} = 2κφ(κ)/P_κ`. -/
theorem one_sub_mu2kap {κ : ℝ} (hκ : 0 < κ) : 1 - mu2kap κ = 2 * κ * phi κ / Pkap κ := by
  have hP := Pkap_pos hκ
  have hc2 : Continuous (fun x : ℝ => x ^ 2 * phi x) := (continuous_pow 2).mul continuous_phi
  have hFTC : ∫ x in (-κ)..κ, (phi x - x ^ 2 * phi x) = κ * phi κ - (-κ) * phi (-κ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_mul_phi x)
      ((continuous_phi.sub hc2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (continuous_phi.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _)] at hFTC
  have heven : phi (-κ) = phi κ := by rw [phi_eq]; simp
  rw [heven] at hFTC
  unfold mu2kap
  rw [eq_div_iff hP.ne', sub_mul, div_mul_cancel₀ _ hP.ne']
  unfold Pkap
  linarith

/-- Section 2.1: `w = 4β²/κ²`. -/
theorem wK_eq {κ α : ℝ} (hκ : 0 < κ) (hα : 0 ≤ α) : wK κ α = 4 * betaK κ α ^ 2 / κ ^ 2 := by
  unfold wK betaK
  rw [one_sub_mu2kap hκ]
  have hs := Real.sq_sqrt hα
  have hP := (Pkap_pos hκ).ne'
  field_simp
  rw [hs]
  ring

/-- The Gaussian constant in the second moment: `𝔼 exp(2β²(N² − 1)) = e^{−2β²}/√(1 − 4β²)`. -/
theorem integral_exp_sq_gauss {β : ℝ} (hβ : 4 * β ^ 2 < 1) :
    ∫ t, Real.exp (2 * β ^ 2 * (t ^ 2 - 1)) ∂(gaussianReal 0 1)
      = Real.exp (-2 * β ^ 2) / Real.sqrt (1 - 4 * β ^ 2) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : ∀ t, gaussianPDFReal 0 1 t • Real.exp (2 * β ^ 2 * (t ^ 2 - 1)) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2 * β ^ 2)) *
        Real.exp (-((1 - 4 * β ^ 2) / 2) * t ^ 2) := by
    intro t
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, sub_zero, mul_one]
    simp only [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian]
  have hpos : 0 < 1 - 4 * β ^ 2 := by linarith
  rw [show Real.pi / ((1 - 4 * β ^ 2) / 2) = (2 * Real.pi) / (1 - 4 * β ^ 2) by field_simp,
    Real.sqrt_div' _ hpos.le]
  have h1 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt (1 - 4 * β ^ 2) := Real.sqrt_pos.mpr hpos
  field_simp

/-- `log 𝓜_w(N′)` is not Gaussian for `w > 0` (it is bounded below and not constant). -/
theorem log_calM_not_gaussian {w : ℝ} (hw : 0 < w) (a : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun z => Real.log (calM w z)) ≠ gaussianReal a v := by
  intro h
  have hmeas : Measurable (fun z => Real.log (calM w z)) := by unfold calM; fun_prop
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var] at h
    have hnull : (gaussianReal 0 1) ((fun z => Real.log (calM w z)) ⁻¹' {a}) = 0 := by
      haveI := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
      rcases Set.eq_empty_or_nonempty ((fun z => Real.log (calM w z)) ⁻¹' {a}) with he | ⟨z₁, hz₁⟩
      · rw [he, measure_empty]
      · refine Set.Finite.measure_zero (Set.Finite.subset (Set.toFinite {z₁, -z₁}) ?_) _
        intro z hz
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz hz₁
        have hcal : ∀ y, 0 < calM w y := fun y => by unfold calM; positivity
        have hM : calM w z = calM w z₁ := by
          rw [← Real.exp_log (hcal z), ← Real.exp_log (hcal z₁), hz, hz₁]
        have hc : Real.cosh (Real.sqrt w * z) = Real.cosh (Real.sqrt w * z₁) := by
          unfold calM at hM
          exact mul_left_cancel₀ (Real.exp_pos _).ne' hM
        have habs : |Real.sqrt w * z| = |Real.sqrt w * z₁| :=
          le_antisymm (Real.cosh_le_cosh.mp hc.le) (Real.cosh_le_cosh.mp hc.ge)
        have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
        rw [abs_mul, abs_mul, abs_of_pos hsw] at habs
        have := abs_eq_abs.mp (mul_left_cancel₀ hsw.ne' habs)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact this
    have h1 : ((gaussianReal 0 1).map (fun z => Real.log (calM w z))) {a} =
        (Measure.dirac a) {a} := by rw [h]
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton a), Measure.map_apply hmeas (measurableSet_singleton a),
      hnull] at h1
    exact zero_ne_one h1
  · have h1 : ((gaussianReal 0 1).map (fun z => Real.log (calM w z))) (Set.Iio (-w / 2)) =
        (gaussianReal a v) (Set.Iio (-w / 2)) := by rw [h]
    rw [Measure.map_apply hmeas measurableSet_Iio] at h1
    have hempty : (fun z => Real.log (calM w z)) ⁻¹' Set.Iio (-w / 2) = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      unfold calM
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]
      have := Real.log_nonneg (Real.one_le_cosh (Real.sqrt w * z))
      linarith
    rw [hempty, measure_empty] at h1
    have h2 := gaussianReal_absolutelyContinuous' a hv h1.symm
    rw [Real.volume_Iio] at h2
    exact ENNReal.top_ne_zero h2

/-- Cramér's decomposition theorem (Lukacs, *Characteristic functions*, Thm 8.2.1), taken as
a hypothesis: if the convolution of two probability measures is Gaussian, so is each factor. -/
def CramerDecomposition : Prop :=
  ∀ (μ ν : Measure ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    ∀ (a : ℝ) (v : ℝ≥0), μ ∗ ν = gaussianReal a v → ∃ (a' : ℝ) (v' : ℝ≥0), ν = gaussianReal a' v'

/-- Theorem 2.1: for `w > 0`, `log(e^ξ 𝓜_w(N′)) = ξ + log 𝓜_w(N′)` is not Gaussian,
so `e^ξ 𝓜_w(N′)` is not lognormal. -/
theorem even_limit_not_lognormal (hC : CramerDecomposition) {s w : ℝ} (hw : 0 < w)
    (a : ℝ) (v : ℝ≥0) :
    (gaussianReal (-s / 2) s.toNNReal) ∗ ((gaussianReal 0 1).map (fun z => Real.log (calM w z)))
      ≠ gaussianReal a v := by
  intro h
  have hmeas : Measurable (fun z => Real.log (calM w z)) := by unfold calM; fun_prop
  haveI : IsProbabilityMeasure ((gaussianReal 0 1).map (fun z => Real.log (calM w z))) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  obtain ⟨a', v', h'⟩ := hC _ _ inferInstance inferInstance a v h
  exact log_calM_not_gaussian hw a' v' h'

end SBPParity
