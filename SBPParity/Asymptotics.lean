/-
Lemma `l:parity` (ii), limits: along even `n = 2k` with `c = κ√n`,
`√n |d_n| → 2φ(κ)`, and, assuming the de Moivre–Laplace limit `P_{κ,n} → P_κ`
(a classical result not available in Mathlib v4.24), `m ρ_n² → α (2φ(κ)/P_κ)² = w`.
-/
import SBPParity.ParityBias
import SBPParity.BinomLocal

open Filter Topology

namespace SBPParity

/-- `2φ(κ) = 2 e^{−κ²/2}/√(2π)`. -/
noncomputable def twoPhi (κ : ℝ) : ℝ := 2 * (Real.exp (-κ ^ 2 / 2) / Real.sqrt (2 * Real.pi))

/-- For `k ≥ 1`, `|d_{2k}|` (window `c = κ√(2k)`) is given by the binomial expression of
`binom_local_limit`. -/
lemma abs_dn_even_eq {κ : ℝ} (hκ : 0 < κ) {k : ℕ} (hk : 1 ≤ k) :
    |dn (2 * k) (κ * Real.sqrt (2 * k))| =
      2 * ((2 * k - 1).choose (k + ⌊κ * Real.sqrt (2 * k) / 2⌋₊) : ℝ) / 2 ^ (2 * k) := by
  set c : ℝ := κ * Real.sqrt (2 * k) with hc
  set j : ℕ := ⌊c / 2⌋₊ with hj
  have hc0 : 0 ≤ c / 2 := by positivity
  have hK₁ : ((2 * j : ℕ) : ℝ) ≤ c := by
    have := Nat.floor_le hc0
    push_cast; linarith
  have hK₂ : c < ((2 * j : ℕ) : ℝ) + 2 := by
    have := Nat.lt_floor_add_one (c / 2)
    push_cast; linarith
  have hb : (2 * k + 2 * j) / 2 = k + j := by omega
  have hn : Even (2 * k) := even_two_mul k
  have hK : Even (2 * j) := even_two_mul j
  have h := dn_even hn (by omega) hK hK₁ hK₂
  rw [hb] at h
  rw [h, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  simp [abs_of_nonneg]

/-- Lemma `l:parity` (ii): along even `n`, `√n |d_n| → 2φ(κ)`. -/
theorem sqrt_mul_abs_dn_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun k : ℕ => Real.sqrt (2 * k) * |dn (2 * k) (κ * Real.sqrt (2 * k))|) atTop
      (𝓝 (twoPhi κ)) := by
  refine (binom_local_limit hκ).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [abs_dn_even_eq hκ hk]

/-- Lemma `l:parity` (ii): along even `n`, if `m/n → α` and `P_{κ,n} → P_κ > 0`
(de Moivre–Laplace, taken as a hypothesis), then `m ρ_n² → α (2φ(κ)/P_κ)² = w`. -/
theorem m_mul_rhon_sq_tendsto {κ α Pκ : ℝ} (hκ : 0 < κ) (hP : 0 < Pκ) {m : ℕ → ℕ}
    (hm : Tendsto (fun k : ℕ => (m k : ℝ) / (2 * k)) atTop (𝓝 α))
    (hDML : Tendsto (fun k : ℕ => Pn (2 * k) (κ * Real.sqrt (2 * k))) atTop (𝓝 Pκ)) :
    Tendsto (fun k : ℕ => (m k : ℝ) * rhon (2 * k) (κ * Real.sqrt (2 * k)) ^ 2) atTop
      (𝓝 (α * (twoPhi κ / Pκ) ^ 2)) := by
  have hd := (sqrt_mul_abs_dn_tendsto hκ).pow 2
  have hlim := (hm.mul (hd.div (hDML.pow 2) (by positivity)))
  refine hlim.congr' ?_ |>.trans (le_of_eq ?_)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < 2 * k := by positivity
    have hs : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt hk'.le
    simp only [Pi.div_apply, rhon, div_pow, mul_pow, sq_abs]
    rw [hs]
    field_simp
  · congr 1; rw [div_pow]

/-- For `0 ≤ x < 1`: `x(2+x)/(2(1+x)) ≤ artanh x ≤ x(2−x)/(2(1−x))`. -/
lemma artanh_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x * (2 + x) / (2 * (1 + x)) ≤ artanh x ∧ artanh x ≤ x * (2 - x) / (2 * (1 - x)) := by
  have hp : 0 < 1 + x := by linarith
  have hm : 0 < 1 - x := by linarith
  have hsplit : artanh x = (Real.log (1 + x) - Real.log (1 - x)) / 2 := by
    unfold artanh; rw [Real.log_div hp.ne' hm.ne']; ring
  have l1 : Real.log (1 + x) ≤ x := by have := Real.log_le_sub_one_of_pos hp; linarith
  have l2 : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos hp
  have l3 : Real.log (1 - x) ≤ -x := by have := Real.log_le_sub_one_of_pos hm; linarith
  have l4 : 1 - (1 - x)⁻¹ ≤ Real.log (1 - x) := Real.one_sub_inv_le_log_of_pos hm
  have e2 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  have e4 : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
  rw [e2] at l2; rw [e4] at l4
  constructor
  · rw [hsplit]
    have : x * (2 + x) / (2 * (1 + x)) = (x / (1 + x) + x) / 2 := by field_simp; ring
    rw [this]; linarith
  · rw [hsplit]
    have : x * (2 - x) / (2 * (1 - x)) = (x + x / (1 - x)) / 2 := by field_simp; ring
    rw [this]; linarith

/-- Lemma `l:parity` (iii): if `m ρ² → w` and `ρ → 0`, then `a_n = √m · artanh|ρ| → √w`. -/
theorem tendsto_an {ρ : ℕ → ℝ} {m : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun k => (m k : ℝ) * ρ k ^ 2) atTop (𝓝 w))
    (h0 : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun k => Real.sqrt (m k) * artanh |ρ k|) atTop (𝓝 (Real.sqrt w)) := by
  set x : ℕ → ℝ := fun k => |ρ k| with hxdef
  have hx : Tendsto x atTop (𝓝 0) := by simpa using h0.abs
  have hs : Tendsto (fun k => Real.sqrt (m k) * x k) atTop (𝓝 (Real.sqrt w)) := by
    have := (Real.continuous_sqrt.tendsto w).comp h
    refine this.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp, hxdef]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs]
  have hlo : Tendsto (fun k => Real.sqrt (m k) * x k * ((2 + x k) / (2 * (1 + x k)))) atTop
      (𝓝 (Real.sqrt w * ((2 + 0) / (2 * (1 + 0))))) :=
    hs.mul ((tendsto_const_nhds.add hx).div (tendsto_const_nhds.mul (tendsto_const_nhds.add hx))
      (by norm_num))
  have hhi : Tendsto (fun k => Real.sqrt (m k) * x k * ((2 - x k) / (2 * (1 - x k)))) atTop
      (𝓝 (Real.sqrt w * ((2 - 0) / (2 * (1 - 0))))) :=
    hs.mul ((tendsto_const_nhds.sub hx).div (tendsto_const_nhds.mul (tendsto_const_nhds.sub hx))
      (by norm_num))
  norm_num at hlo hhi
  have hev : ∀ᶠ k in atTop, x k < 1 := hx.eventually (gt_mem_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with k hk
    have hb := (artanh_bounds (abs_nonneg (ρ k)) hk).1
    have hsq := Real.sqrt_nonneg (m k : ℝ)
    calc Real.sqrt (m k) * x k * ((2 + x k) / (2 * (1 + x k)))
        = Real.sqrt (m k) * (x k * (2 + x k) / (2 * (1 + x k))) := by ring
      _ ≤ Real.sqrt (m k) * artanh |ρ k| := mul_le_mul_of_nonneg_left hb hsq
  · filter_upwards [hev] with k hk
    have hb := (artanh_bounds (abs_nonneg (ρ k)) hk).2
    have hsq := Real.sqrt_nonneg (m k : ℝ)
    calc Real.sqrt (m k) * artanh |ρ k|
        ≤ Real.sqrt (m k) * (x k * (2 - x k) / (2 * (1 - x k))) :=
          mul_le_mul_of_nonneg_left hb hsq
      _ = Real.sqrt (m k) * x k * ((2 - x k) / (2 * (1 - x k))) := by ring


