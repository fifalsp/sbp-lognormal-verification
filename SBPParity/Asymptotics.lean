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
