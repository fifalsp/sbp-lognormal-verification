/-
Lemma `l:parity` (iii): `M_n = c_n cosh(a_n Π)`, `M_n ≥ c_n`, and the first two moments of
`M_n` when the parities are i.i.d. uniform signs; limits of `c_n` and of `𝔼[M_n²]`.
In the paper `a_n Π = √m artanh|ρ_n| · (∑ⱼ πⱼ)/√m = artanh|ρ_n| ∑ⱼ πⱼ`; since `cosh` is even
and `artanh` is odd, we may use `artanh ρ` instead of `artanh |ρ|`.
-/
import SBPParity.Defs

open Finset Filter Topology
open scoped BigOperators Classical

namespace SBPParity

/-- Sum over the two units of `ℤ`. -/
lemma sum_units (g : ℤˣ → ℝ) : ∑ s : ℤˣ, g s = g 1 + g (-1) := by
  have : (univ : Finset ℤˣ) = {1, -1} := by
    ext u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [this, Finset.sum_pair (by decide)]

/-- `∑_π ∏_j g(π_j) = (g(1) + g(-1))^m`. -/
lemma sum_prod_units (m : ℕ) (g : ℤˣ → ℝ) :
    ∑ π : Fin m → ℤˣ, ∏ j, g (π j) = (g 1 + g (-1)) ^ m := by
  have := Finset.sum_prod_piFinset (univ : Finset ℤˣ) (fun _ : Fin m => g)
  rw [Fintype.piFinset_univ] at this
  rw [this]; simp

/-- `1 + ρ s = √(1-ρ²) exp(artanh ρ · s)` for `s = ±1`. -/
lemma key {ρ s : ℝ} (hρ : |ρ| < 1) (hs : s = 1 ∨ s = -1) :
    1 + ρ * s = Real.sqrt (1 - ρ ^ 2) * Real.exp (artanh ρ * s) := by
  have h1 : 0 < 1 + ρ := by linarith [(abs_lt.mp hρ).1]
  have h2 : 0 < 1 - ρ := by linarith [(abs_lt.mp hρ).2]
  have hc2 : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hcpos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hE : Real.exp (artanh ρ) ^ 2 = (1 + ρ) / (1 - ρ) := by
    rw [← Real.exp_nat_mul, artanh]
    have : ((2 : ℕ) : ℝ) * (1 / 2 * Real.log ((1 + ρ) / (1 - ρ))) = Real.log ((1 + ρ) / (1 - ρ)) := by
      push_cast; ring
    rw [this, Real.exp_log (by positivity)]
  have hEpos := Real.exp_pos (artanh ρ)
  have hcE : Real.sqrt (1 - ρ ^ 2) * Real.exp (artanh ρ) = 1 + ρ := by
    have hsq : (Real.sqrt (1 - ρ ^ 2) * Real.exp (artanh ρ)) ^ 2 = (1 + ρ) ^ 2 := by
      rw [mul_pow, hc2, hE]; field_simp; ring
    exact (sq_eq_sq₀ (mul_pos hcpos hEpos).le h1.le).mp hsq
  rcases hs with rfl | rfl
  · simpa using hcE.symm
  · rw [mul_neg_one, mul_neg_one, Real.exp_neg]
    have : Real.sqrt (1 - ρ ^ 2) * (Real.exp (artanh ρ))⁻¹ = 1 - ρ := by
      field_simp
      nlinarith [hcE, hc2]
    rw [this]; ring

lemma prod_plus {m : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (π : Fin m → ℤˣ) :
    ∏ j, (1 + ρ * (((π j : ℤˣ) : ℤ) : ℝ)) =
      Real.sqrt (1 - ρ ^ 2) ^ m * Real.exp (artanh ρ * ∑ j, (((π j : ℤˣ) : ℤ) : ℝ)) := by
  have : ∀ j, 1 + ρ * (((π j : ℤˣ) : ℤ) : ℝ) =
      Real.sqrt (1 - ρ ^ 2) * Real.exp (artanh ρ * (((π j : ℤˣ) : ℤ) : ℝ)) := fun j =>
    key hρ (by rcases Int.units_eq_one_or (π j) with h | h <;> simp [h])
  rw [Finset.prod_congr rfl fun j _ => this j, Finset.prod_mul_distrib, Finset.prod_const,
    ← Real.exp_sum, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]

lemma prod_minus {m : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (π : Fin m → ℤˣ) :
    ∏ j, (1 - ρ * (((π j : ℤˣ) : ℤ) : ℝ)) =
      Real.sqrt (1 - ρ ^ 2) ^ m * Real.exp (-(artanh ρ * ∑ j, (((π j : ℤˣ) : ℤ) : ℝ))) := by
  have : ∀ j, 1 - ρ * (((π j : ℤˣ) : ℤ) : ℝ) =
      Real.sqrt (1 - ρ ^ 2) * Real.exp (artanh ρ * (-(((π j : ℤˣ) : ℤ) : ℝ))) := fun j => by
    rw [sub_eq_add_neg, ← mul_neg]
    exact key hρ (by rcases Int.units_eq_one_or (π j) with h | h <;> simp [h])
  rw [Finset.prod_congr rfl fun j _ => this j, Finset.prod_mul_distrib, Finset.prod_const,
    ← Real.exp_sum, Finset.card_univ, Fintype.card_fin]
  congr 2
  rw [← Finset.mul_sum, Finset.sum_neg_distrib, mul_neg]

/-- Lemma `l:parity` (iii): `M_n = (1 − ρ²)^{m/2} cosh(artanh(ρ) ∑ⱼ πⱼ)`. -/
theorem Mn_eq_cosh {m : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (π : Fin m → ℤˣ) :
    Mn ρ π = Real.sqrt (1 - ρ ^ 2) ^ m * Real.cosh (artanh ρ * ∑ j, (((π j : ℤˣ) : ℤ) : ℝ)) := by
  rw [Mn, prod_plus hρ, prod_minus hρ, Real.cosh_eq]; ring

/-- Lemma `l:parity` (iii): `M_n ≥ c_n = (1 − ρ²)^{m/2}`. -/
theorem Mn_ge {m : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (π : Fin m → ℤˣ) :
    Real.sqrt (1 - ρ ^ 2) ^ m ≤ Mn ρ π := by
  rw [Mn_eq_cosh hρ]
  have := Real.one_le_cosh (artanh ρ * ∑ j, (((π j : ℤˣ) : ℤ) : ℝ))
  have h0 : 0 ≤ Real.sqrt (1 - ρ ^ 2) ^ m := pow_nonneg (Real.sqrt_nonneg _) _
  nlinarith

/-- `𝔼[M_n] = 1` when `π₁,…,π_m` are i.i.d. uniform signs. -/
theorem Mn_mean (m : ℕ) (ρ : ℝ) : (∑ π : Fin m → ℤˣ, Mn ρ π) / 2 ^ m = 1 := by
  have h1 := sum_prod_units m (fun s => 1 + ρ * (((s : ℤˣ) : ℤ) : ℝ))
  have h2 := sum_prod_units m (fun s => 1 - ρ * (((s : ℤˣ) : ℤ) : ℝ))
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at h1 h2
  simp only [Mn, ← Finset.sum_div, Finset.sum_add_distrib, h1, h2]
  have : (1 + ρ * 1 + (1 + ρ * -1)) = (2 : ℝ) := by ring
  have h' : (1 - ρ * 1 + (1 - ρ * -1)) = (2 : ℝ) := by ring
  rw [this, h']
  field_simp; ring

/-- `𝔼[M_n²] = ½((1 + ρ²)^m + (1 − ρ²)^m)` when `π₁,…,π_m` are i.i.d. uniform signs. -/
theorem Mn_sq_mean (m : ℕ) (ρ : ℝ) :
    (∑ π : Fin m → ℤˣ, Mn ρ π ^ 2) / 2 ^ m = ((1 + ρ ^ 2) ^ m + (1 - ρ ^ 2) ^ m) / 2 := by
  have e : ∀ π : Fin m → ℤˣ, Mn ρ π ^ 2 =
      (∏ j, (1 + ρ * (((π j : ℤˣ) : ℤ) : ℝ)) ^ 2 + ∏ j, (1 - ρ * (((π j : ℤˣ) : ℤ) : ℝ)) ^ 2
        + 2 * ∏ j, ((1 + ρ * (((π j : ℤˣ) : ℤ) : ℝ)) * (1 - ρ * (((π j : ℤˣ) : ℤ) : ℝ)))) / 4 := by
    intro π
    simp only [Mn, Finset.prod_pow, Finset.prod_mul_distrib]; ring
  have h1 := sum_prod_units m (fun s => (1 + ρ * (((s : ℤˣ) : ℤ) : ℝ)) ^ 2)
  have h2 := sum_prod_units m (fun s => (1 - ρ * (((s : ℤˣ) : ℤ) : ℝ)) ^ 2)
  have h3 := sum_prod_units m
    (fun s => (1 + ρ * (((s : ℤˣ) : ℤ) : ℝ)) * (1 - ρ * (((s : ℤˣ) : ℤ) : ℝ)))
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at h1 h2 h3
  simp only [e, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3]
  have a1 : ((1 + ρ * 1) ^ 2 + (1 + ρ * -1) ^ 2) = 2 * (1 + ρ ^ 2) := by ring
  have a2 : ((1 - ρ * 1) ^ 2 + (1 - ρ * -1) ^ 2) = 2 * (1 + ρ ^ 2) := by ring
  have a3 : ((1 + ρ * 1) * (1 - ρ * 1) + (1 + ρ * -1) * (1 - ρ * -1)) = 2 * (1 - ρ ^ 2) := by
    ring
  rw [a1, a2, a3, mul_pow, mul_pow]
  have : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp
  ring

/-- `m y → w`, `y → 0` ⟹ `(1 + y)^m → e^w`, and similarly `(1 - y)^m → e^{-w}`. -/
lemma tendsto_pow_one_add {y : ℕ → ℝ} {m : ℕ → ℕ} {w : ℝ} (sgn : ℝ) (hs : sgn = 1 ∨ sgn = -1)
    (h : Tendsto (fun k => (m k : ℝ) * y k) atTop (𝓝 w))
    (h0 : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun k => (1 + sgn * y k) ^ m k) atTop (𝓝 (Real.exp (sgn * w))) := by
  have hev : ∀ᶠ k in atTop, |y k| < 1 / 2 := by
    have := (h0.abs).eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1 / 2))
    simpa using this
  -- log(1 + s y) ≤ s y and ≥ s y/(1 + s y)
  have key2 : Tendsto (fun k => (m k : ℝ) * Real.log (1 + sgn * y k)) atTop (𝓝 (sgn * w)) := by
    have hlim : Tendsto (fun k => (m k : ℝ) * (sgn * y k) / (1 + sgn * y k)) atTop
        (𝓝 (sgn * w)) := by
      have h1 : Tendsto (fun k => (m k : ℝ) * y k * (sgn / (1 + sgn * y k))) atTop
          (𝓝 (w * (sgn / (1 + sgn * 0)))) := by
        refine h.mul (Tendsto.div tendsto_const_nhds (tendsto_const_nhds.add
          (tendsto_const_nhds.mul h0)) (by rcases hs with rfl | rfl <;> norm_num))
      have : w * (sgn / (1 + sgn * 0)) = sgn * w := by simp; ring
      rw [this] at h1
      refine h1.congr (fun k => ?_)
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim
      (h := fun k => (m k : ℝ) * (sgn * y k)) ?_ ?_ ?_
    · -- upper bound: m log ≤ m s y
      have : Tendsto (fun k => (m k : ℝ) * (sgn * y k)) atTop (𝓝 (sgn * w)) := by
        have := h.const_mul sgn
        refine this.congr (fun k => by ring)
      exact this
    · filter_upwards [hev] with k hk
      have hpos : 0 < 1 + sgn * y k := by
        rcases hs with rfl | rfl <;> [skip; skip] <;> (have := abs_lt.mp hk; nlinarith [this.1, this.2])
      have := Real.one_sub_inv_le_log_of_pos hpos
      have e : 1 - (1 + sgn * y k)⁻¹ = sgn * y k / (1 + sgn * y k) := by field_simp; ring
      rw [e] at this
      calc (m k : ℝ) * (sgn * y k) / (1 + sgn * y k) = (m k : ℝ) * (sgn * y k / (1 + sgn * y k)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    · filter_upwards [hev] with k hk
      have hpos : 0 < 1 + sgn * y k := by
        rcases hs with rfl | rfl <;> (have := abs_lt.mp hk; nlinarith [this.1, this.2])
      have := Real.log_le_sub_one_of_pos hpos
      have : Real.log (1 + sgn * y k) ≤ sgn * y k := by linarith
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  have := (Real.continuous_exp.tendsto _).comp key2
  refine this.congr' ?_
  filter_upwards [hev] with k hk
  have hpos : 0 < 1 + sgn * y k := by
    rcases hs with rfl | rfl <;> (have := abs_lt.mp hk; nlinarith [this.1, this.2])
  simp only [Function.comp]
  rw [← Real.exp_log hpos, ← Real.exp_nat_mul, Real.exp_log hpos]

/-- If `m ρ² → w` and `ρ → 0`, then `c_n = (1 − ρ²)^{m/2} → e^{−w/2}`. -/
theorem tendsto_cn {ρ : ℕ → ℝ} {m : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun k => (m k : ℝ) * ρ k ^ 2) atTop (𝓝 w))
    (h0 : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun k => Real.sqrt (1 - ρ k ^ 2) ^ m k) atTop (𝓝 (Real.exp (-w / 2))) := by
  have h0' : Tendsto (fun k => ρ k ^ 2) atTop (𝓝 0) := by simpa using h0.pow 2
  have T := tendsto_pow_one_add (-1) (Or.inr rfl) h h0'
  have S := (Real.continuous_sqrt.tendsto _).comp T
  have : Real.sqrt (Real.exp (-1 * w)) = Real.exp (-w / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    congr 1; ring
  rw [this] at S
  refine S.congr' ?_
  filter_upwards [h0'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with k hk
  have hx : 0 ≤ 1 - ρ k ^ 2 := by linarith
  simp only [Function.comp, neg_mul, one_mul, ← sub_eq_add_neg]
  have e : (1 - ρ k ^ 2) ^ m k = (Real.sqrt (1 - ρ k ^ 2) ^ m k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]
  rw [e]
  exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)

/-- If `m ρ² → w` and `ρ → 0`, then `𝔼[M_n²] → cosh w` (the factor `cosh(w)` in the
second moment of `Z`). -/
theorem tendsto_Mn_sq_mean {ρ : ℕ → ℝ} {m : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun k => (m k : ℝ) * ρ k ^ 2) atTop (𝓝 w))
    (h0 : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun k => ((1 + ρ k ^ 2) ^ m k + (1 - ρ k ^ 2) ^ m k) / 2) atTop
      (𝓝 (Real.cosh w)) := by
  have h0' : Tendsto (fun k => ρ k ^ 2) atTop (𝓝 0) := by simpa using h0.pow 2
  have T1 := tendsto_pow_one_add 1 (Or.inl rfl) h h0'
  have T2 := tendsto_pow_one_add (-1) (Or.inr rfl) h h0'
  have := (T1.add T2).div_const 2
  rw [Real.cosh_eq]
  simp only [one_mul, neg_one_mul, one_mul] at this ⊢
  convert this using 2

end SBPParity
