/-
Lemma `l:gaussid`, and the first two moments of `𝓜_w(N')`.
-/
import SBPParity.Defs

open MeasureTheory ProbabilityTheory

namespace SBPParity

/-! ### Gaussian helper lemmas -/

/-- Cameron–Martin shift: `∫ f(z + a) dγ = ∫ f(z) e^{az - a²/2} dγ`
(no integrability hypothesis needed). -/
lemma integral_gaussian_shift (f : ℝ → ℝ) (a : ℝ) :
    ∫ z, f (z + a) ∂(gaussianReal 0 1) =
      ∫ z, f z * Real.exp (a * z - a ^ 2 / 2) ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_sub_right_eq_self (fun z => gaussianPDFReal 0 1 z • f (z + a)) a]
  congr 1
  ext z
  simp only [smul_eq_mul, sub_add_cancel, gaussianPDFReal, NNReal.coe_one]
  have : Real.exp (-(z - a - 0) ^ 2 / (2 * 1)) =
      Real.exp (-(z - 0) ^ 2 / (2 * 1)) * Real.exp (a * z - a ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

/-- An odd function has zero standard-Gaussian integral. -/
lemma integral_gaussian_odd (h : ℝ → ℝ) (hodd : ∀ z, h (-z) = -h z) :
    ∫ z, h z ∂(gaussianReal 0 1) = 0 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 := integral_neg_eq_self (fun z => gaussianPDFReal 0 1 z • h z) volume
  have h2 : (fun z => gaussianPDFReal 0 1 (-z) • h (-z)) =
      fun z => -(gaussianPDFReal 0 1 z • h z) := by
    ext z; simp [gaussianPDFReal, hodd]
  rw [h2, integral_neg] at h1
  linarith

/-- `∫ e^{tz} dγ = e^{t²/2}`. -/
lemma integral_exp_mul_gaussian (t : ℝ) :
    ∫ z, Real.exp (t * z) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [mgf] using this

/-- `tanh(c z) = sinh(c z)/cosh(c z)` is integrable (it is bounded by `1`). -/
lemma integrable_tanh (c : ℝ) :
    Integrable (fun z => Real.sinh (c * z) / Real.cosh (c * z)) (gaussianReal 0 1) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.cosh_pos _), div_le_one (Real.cosh_pos _),
    abs_le]
  constructor
  · have := Real.sinh_lt_cosh (-(c * z))
    rw [Real.sinh_neg, Real.cosh_neg] at this
    linarith
  · exact (Real.sinh_lt_cosh _).le

/-- `∫ (1 + tanh(c z)) dγ = 1`, since `tanh` is odd. -/
lemma integral_one_add_tanh (c : ℝ) :
    ∫ z, (1 + Real.sinh (c * z) / Real.cosh (c * z)) ∂(gaussianReal 0 1) = 1 := by
  rw [integral_add (integrable_const _) (integrable_tanh c),
    integral_gaussian_odd (fun z => Real.sinh (c * z) / Real.cosh (c * z))
      fun z => by simp [Real.sinh_neg, Real.cosh_neg, neg_div]]
  simp

/-! ### The identities -/

/-- Lemma `l:gaussid`, first identity: `𝔼[𝓜_w(N' + √w)⁻¹] = 1`. -/
theorem gaussid_one {w : ℝ} (hw : 0 ≤ w) :
    ∫ z, (calM w (z + Real.sqrt w))⁻¹ ∂(gaussianReal 0 1) = 1 := by
  rw [integral_gaussian_shift (fun z => (calM w z)⁻¹) (Real.sqrt w),
    ← integral_one_add_tanh (Real.sqrt w)]
  congr 1; ext z
  have hc := Real.cosh_pos (Real.sqrt w * z)
  have he := Real.exp_pos (w / 2)
  rw [calM, Real.sq_sqrt hw, show -w / 2 = -(w / 2) by ring, Real.exp_neg, Real.exp_sub,
    ← Real.cosh_add_sinh (Real.sqrt w * z)]
  field_simp

/-- Lemma `l:gaussid`, second identity:
`½(e^w 𝔼[𝓜_w(N' + 2√w)⁻²] + e^{−w} 𝔼[𝓜_w(N')⁻²]) = 1`. -/
theorem gaussid_two {w : ℝ} (hw : 0 ≤ w) :
    (Real.exp w * ∫ z, ((calM w (z + 2 * Real.sqrt w))⁻¹) ^ 2 ∂(gaussianReal 0 1) +
        Real.exp (-w) * ∫ z, ((calM w z)⁻¹) ^ 2 ∂(gaussianReal 0 1)) / 2 = 1 := by
  have hs : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw
  rw [integral_gaussian_shift (fun z => ((calM w z)⁻¹) ^ 2) (2 * Real.sqrt w),
    ← integral_const_mul, ← integral_const_mul]
  -- pointwise: `g₁ + g₂ = 2 (1 + tanh(√w z))`
  have hpt : ∀ z, Real.exp w * (((calM w z)⁻¹) ^ 2 *
        Real.exp (2 * Real.sqrt w * z - (2 * Real.sqrt w) ^ 2 / 2)) +
      Real.exp (-w) * ((calM w z)⁻¹) ^ 2 =
      2 * (1 + Real.sinh (Real.sqrt w * z) / Real.cosh (Real.sqrt w * z)) := by
    intro z
    have e1 : Real.exp (2 * Real.sqrt w * z - (2 * Real.sqrt w) ^ 2 / 2) =
        Real.exp (Real.sqrt w * z) ^ 2 / Real.exp (w / 2) ^ 4 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast
      rw [mul_pow, hs]; ring
    have e2 : Real.exp w = Real.exp (w / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : Real.exp (-w) = (Real.exp (w / 2) ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    have e4 : Real.exp (-w / 2) = (Real.exp (w / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hc := Real.cosh_pos (Real.sqrt w * z)
    have he := Real.exp_pos (w / 2)
    rw [calM, e1, e2, e3, e4, ← Real.cosh_add_sinh (Real.sqrt w * z)]
    field_simp
    linear_combination -(Real.cosh_sq (Real.sqrt w * z))
  -- both integrands are nonnegative and their sum is bounded, so both are integrable
  have hint : Integrable (fun z => 2 * (1 + Real.sinh (Real.sqrt w * z) /
      Real.cosh (Real.sqrt w * z))) (gaussianReal 0 1) :=
    ((integrable_const 1).add (integrable_tanh _)).const_mul 2
  have h1 : Integrable (fun z => Real.exp w * (((calM w z)⁻¹) ^ 2 *
      Real.exp (2 * Real.sqrt w * z - (2 * Real.sqrt w) ^ 2 / 2))) (gaussianReal 0 1) := by
    refine hint.mono' (Measurable.aestronglyMeasurable (by unfold calM; fun_prop))
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← hpt z]
    have : 0 ≤ Real.exp (-w) * ((calM w z)⁻¹) ^ 2 := by positivity
    linarith
  have h2 : Integrable (fun z => Real.exp (-w) * ((calM w z)⁻¹) ^ 2) (gaussianReal 0 1) := by
    refine hint.mono' (Measurable.aestronglyMeasurable (by unfold calM; fun_prop))
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← hpt z]
    have : 0 ≤ Real.exp w * (((calM w z)⁻¹) ^ 2 *
        Real.exp (2 * Real.sqrt w * z - (2 * Real.sqrt w) ^ 2 / 2)) := by positivity
    linarith
  rw [← integral_add h1 h2, ← integral_div, ← integral_one_add_tanh (Real.sqrt w)]
  congr 1; ext z
  rw [hpt z]; ring

/-- `𝔼[𝓜_w(N')] = 1`. -/
theorem calM_mean {w : ℝ} (hw : 0 ≤ w) : ∫ z, calM w z ∂(gaussianReal 0 1) = 1 := by
  have h : ∀ z, calM w z = Real.exp (-w / 2) *
      ((Real.exp (Real.sqrt w * z) + Real.exp (-Real.sqrt w * z)) / 2) := by
    intro z; simp [calM, Real.cosh_eq, neg_mul]
  simp_rw [h]
  rw [integral_const_mul, integral_div,
    integral_add (integrable_exp_mul_gaussianReal _) (integrable_exp_mul_gaussianReal _),
    integral_exp_mul_gaussian, integral_exp_mul_gaussian, neg_sq, Real.sq_sqrt hw, ← two_mul,
    mul_div_cancel_left₀ _ two_ne_zero, ← Real.exp_add, show -w / 2 + w / 2 = 0 by ring,
    Real.exp_zero]

/-- `𝔼[𝓜_w(N')²] = cosh w`. -/
theorem calM_sq_mean {w : ℝ} (hw : 0 ≤ w) :
    ∫ z, calM w z ^ 2 ∂(gaussianReal 0 1) = Real.cosh w := by
  have hs : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw
  -- `𝓜_w(z)² = e^{-w} (e^{2√w z} + e^{-2√w z} + 2) / 4`
  have h : ∀ z, calM w z ^ 2 = Real.exp (-w) / 4 * Real.exp (2 * Real.sqrt w * z) +
      Real.exp (-w) / 4 * Real.exp (-(2 * Real.sqrt w) * z) + Real.exp (-w) / 2 := by
    intro z
    have e1 : Real.exp (2 * Real.sqrt w * z) = Real.exp (Real.sqrt w * z) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (-(2 * Real.sqrt w) * z) = (Real.exp (Real.sqrt w * z) ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    have e3 : Real.exp (-w / 2) ^ 2 = Real.exp (-w) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [calM, mul_pow, e3, Real.cosh_eq, Real.exp_neg (Real.sqrt w * z), e1, e2]
    field_simp
    ring
  have hA : Integrable (fun z => Real.exp (-w) / 4 * Real.exp (2 * Real.sqrt w * z))
      (gaussianReal 0 1) := (integrable_exp_mul_gaussianReal _).const_mul _
  have hB : Integrable (fun z => Real.exp (-w) / 4 * Real.exp (-(2 * Real.sqrt w) * z))
      (gaussianReal 0 1) := (integrable_exp_mul_gaussianReal _).const_mul _
  have hAB : Integrable (fun z => Real.exp (-w) / 4 * Real.exp (2 * Real.sqrt w * z) +
      Real.exp (-w) / 4 * Real.exp (-(2 * Real.sqrt w) * z)) (gaussianReal 0 1) := hA.add hB
  simp_rw [h]
  rw [integral_add hAB (integrable_const _), integral_add hA hB, integral_const_mul,
    integral_const_mul, integral_exp_mul_gaussian, integral_exp_mul_gaussian, neg_sq, mul_pow, hs,
    integral_const, measureReal_univ_eq_one, one_smul, Real.cosh_eq,
    show (2 : ℝ) ^ 2 * w / 2 = w + w by ring, Real.exp_add, Real.exp_neg]
  field_simp
  ring

end SBPParity
