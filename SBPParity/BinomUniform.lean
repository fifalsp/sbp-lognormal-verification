/-
Binomial estimates for the second moment: the uniform local de Moivre–Laplace theorem for
`|t| ≤ log n` (from Stirling's formula) and the Chernoff bound `C(n,h)/2ⁿ ≤ e^{−(n−2h)²/(2n)}`.
-/
import SBPParity.GaussFacts

open Finset Filter Topology
open scoped BigOperators

namespace SBPParity

private lemma phi_eq' (x : ℝ) :
    phi x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [phi, ProbabilityTheory.gaussianPDFReal]

/-- Entropy expansion: with `a = n(1-x)/2`, `b = n(1+x)/2`,
`|n log n - a log a - b log b - n log 2 + n x²/2| ≤ 4 n x⁴` for `|x| ≤ 1/2`. -/
private lemma ent_bound {n x : ℝ} (hn : 0 < n) (hx : |x| ≤ 1 / 2) :
    |n * Real.log n - (n * (1 - x) / 2) * Real.log (n * (1 - x) / 2)
      - (n * (1 + x) / 2) * Real.log (n * (1 + x) / 2) - n * Real.log 2 + n * x ^ 2 / 2|
      ≤ 4 * n * x ^ 4 := by
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx
  have hx1 : |x| < 1 := by linarith
  have hb : |x| ^ (3 + 1) / (1 - |x|) ≤ 2 * x ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    have e : |x| ^ (3 + 1) = x ^ 4 := by
      rw [show (3 + 1 : ℕ) = 4 by norm_num, pow_abs, abs_of_nonneg (by positivity)]
    rw [e]
    have : 0 ≤ x ^ 4 := by positivity
    have : 0 ≤ |x| := abs_nonneg x
    nlinarith
  have h1 := (Real.abs_log_sub_add_sum_range_le hx1 3).trans hb
  have h2 := (Real.abs_log_sub_add_sum_range_le (x := -x) (by rwa [abs_neg]) 3)
  rw [abs_neg] at h2
  have h2 := h2.trans hb
  have e1 : (∑ i ∈ Finset.range 3, x ^ (i + 1) / ((i : ℝ) + 1)) = x + x ^ 2 / 2 + x ^ 3 / 3 := by
    simp [Finset.sum_range_succ]; ring
  have e2 : (∑ i ∈ Finset.range 3, (-x) ^ (i + 1) / ((i : ℝ) + 1))
      = -x + x ^ 2 / 2 - x ^ 3 / 3 := by
    simp [Finset.sum_range_succ]; ring
  rw [e1] at h1
  rw [e2, sub_neg_eq_add] at h2
  set E1 := x + x ^ 2 / 2 + x ^ 3 / 3 + Real.log (1 - x) with hE1
  set E2 := -x + x ^ 2 / 2 - x ^ 3 / 3 + Real.log (1 + x) with hE2
  have hl1 : Real.log (n * (1 - x) / 2) = Real.log n + Real.log (1 - x) - Real.log 2 := by
    rw [Real.log_div (mul_pos hn (by linarith)).ne' (by norm_num),
      Real.log_mul hn.ne' (by linarith)]
  have hl2 : Real.log (n * (1 + x) / 2) = Real.log n + Real.log (1 + x) - Real.log 2 := by
    rw [Real.log_div (mul_pos hn (by linarith)).ne' (by norm_num),
      Real.log_mul hn.ne' (by linarith)]
  have key : n * Real.log n - (n * (1 - x) / 2) * Real.log (n * (1 - x) / 2)
      - (n * (1 + x) / 2) * Real.log (n * (1 + x) / 2) - n * Real.log 2 + n * x ^ 2 / 2
      = -(n / 2) * ((1 - x) * E1 + (1 + x) * E2 + 2 * x ^ 4 / 3) := by
    rw [hl1, hl2, hE1, hE2]; ring
  rw [key, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < n / 2)]
  have hin : |(1 - x) * E1 + (1 + x) * E2 + 2 * x ^ 4 / 3| ≤ 8 * x ^ 4 := by
    have hx4 : 0 ≤ x ^ 4 := by positivity
    calc |(1 - x) * E1 + (1 + x) * E2 + 2 * x ^ 4 / 3|
        ≤ |(1 - x) * E1| + |(1 + x) * E2| + |2 * x ^ 4 / 3| := abs_add_three _ _ _
      _ = (1 - x) * |E1| + (1 + x) * |E2| + 2 * x ^ 4 / 3 := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - x),
            abs_of_pos (by linarith : 0 < 1 + x), abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * x ^ 4 / 3)]
      _ ≤ (3 / 2) * (2 * x ^ 4) + (3 / 2) * (2 * x ^ 4) + 2 * x ^ 4 / 3 := by
          gcongr
          · linarith
          · linarith
      _ ≤ 8 * x ^ 4 := by linarith
  calc n / 2 * |(1 - x) * E1 + (1 + x) * E2 + 2 * x ^ 4 / 3| ≤ n / 2 * (8 * x ^ 4) := by
        gcongr
    _ = 4 * n * x ^ 4 := by ring

private lemma fact_eq (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℝ) = Stirling.stirlingSeq m *
      (Real.sqrt 2 * Real.sqrt m * ((m : ℝ) ^ m / Real.exp 1 ^ m)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < Real.sqrt (2 * m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
  unfold Stirling.stirlingSeq
  rw [← Real.sqrt_mul (by norm_num), ← div_pow, div_mul_cancel₀ _ hpos.ne']

private lemma exp_nat_mul_log (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (m * Real.log x) = x ^ m := by
  rw [← Real.log_pow, Real.exp_log (pow_pos hx m)]

private lemma stirling_pos {m : ℕ} (hm : 1 ≤ m) : 0 < Stirling.stirlingSeq m :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq (by omega))

/-- Exact Stirling form of the normalized binomial ratio. -/
private lemma main_identity (n h k : ℕ) (hnk : n = h + k) (hh : 1 ≤ h) (hk : 1 ≤ k) :
    Real.sqrt n / 2 * ((n.choose h : ℝ) / 2 ^ n) / phi (((n : ℝ) - 2 * h) / Real.sqrt n)
      = (Real.sqrt Real.pi * Stirling.stirlingSeq n /
          (Stirling.stirlingSeq h * Stirling.stirlingSeq k))
        * (Real.sqrt n * Real.sqrt n / (2 * Real.sqrt h * Real.sqrt k))
        * Real.exp ((n : ℝ) * Real.log n - h * Real.log h - k * Real.log k - n * Real.log 2
            + ((n : ℝ) - 2 * h) ^ 2 / (2 * n)) := by
  have hn1 : 1 ≤ n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hH : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hK : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hchoose : (n.choose h : ℝ) * h.factorial * k.factorial = n.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show h ≤ n by omega)
    rw [show n - h = k by omega] at this
    exact_mod_cast this
  have hc : (n.choose h : ℝ) = n.factorial / (h.factorial * k.factorial) := by
    rw [eq_div_iff (by positivity), ← mul_assoc, hchoose]
  have hphi : phi (((n : ℝ) - 2 * h) / Real.sqrt n)
      = (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ *
          (Real.exp (((n : ℝ) - 2 * h) ^ 2 / (2 * n)))⁻¹ := by
    rw [phi_eq', Real.sqrt_mul (by norm_num), ← Real.exp_neg]
    congr 2
    rw [div_pow, Real.sq_sqrt hN.le]
    field_simp
  have he : Real.exp 1 ^ n = Real.exp 1 ^ h * Real.exp 1 ^ k := by rw [hnk, pow_add]
  have hsn := stirling_pos hn1
  have hsh := stirling_pos hh
  have hsk := stirling_pos hk
  rw [hc, fact_eq n hn1, fact_eq h hh, fact_eq k hk, hphi, he]
  simp only [Real.exp_add, Real.exp_sub]
  rw [exp_nat_mul_log n hN, exp_nat_mul_log h hH, exp_nat_mul_log k hK,
    exp_nat_mul_log n two_pos]
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hp : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsN : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hN
  have hsH : (0 : ℝ) < Real.sqrt h := Real.sqrt_pos.mpr hH
  have hsK : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hK
  field_simp

/-- The Stirling factor `√π s(n)/(s(h) s(k))` is close to `1`. -/
private lemma stir_factor {p u v w η : ℝ} (hp : 1 ≤ p) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hu : p ≤ u) (hu' : u ≤ p + η) (hv : p ≤ v) (hv' : v ≤ p + η)
    (hw : p ≤ w) (hw' : w ≤ p + η) : |p * u / (v * w) - 1| ≤ 2 * η := by
  have hp0 : 0 < p := by linarith
  have hvw : p * p ≤ v * w := mul_le_mul hv hw hp0.le (by linarith)
  have hvw' : v * w ≤ (p + η) * (p + η) := mul_le_mul hv' hw' (by linarith) (by linarith)
  have hvw0 : 0 < v * w := by nlinarith
  have hup : p * u / (v * w) ≤ 1 + η := by
    rw [div_le_iff₀ hvw0]
    have h1 : p * u ≤ p * (p + η) := mul_le_mul_of_nonneg_left hu' hp0.le
    have h2 : p * η ≤ p * p * η := by
      have h := mul_nonneg (mul_nonneg hη hp0.le) (sub_nonneg.mpr hp)
      nlinarith [h]
    have h3 : (1 + η) * (p * p) ≤ (1 + η) * (v * w) := mul_le_mul_of_nonneg_left hvw (by linarith)
    nlinarith
  have hlo : 1 - 2 * η ≤ p * u / (v * w) := by
    rw [le_div_iff₀ hvw0]
    have h1 : (1 - 2 * η) * (v * w) ≤ (1 - 2 * η) * ((p + η) * (p + η)) :=
      mul_le_mul_of_nonneg_left hvw' (by linarith)
    have h2 : p * p ≤ p * u := mul_le_mul_of_nonneg_left hu hp0.le
    have h3 : 0 ≤ η * p * (p - 1) := by
      have : 0 ≤ p - 1 := by linarith
      positivity
    have h4 : 0 ≤ η * η * (p - 1) := by
      have : 0 ≤ p - 1 := by linarith
      positivity
    have h5 : 0 ≤ η ^ 3 := by positivity
    have h6 : 0 ≤ η * η := by positivity
    nlinarith
  rw [abs_le]; constructor <;> linarith

/-- The prefactor `N/q` with `q² = N² − s²` is close to `1`. -/
private lemma B_bound {N q s : ℝ} (hN : 0 < N) (hq : 0 < q) (hq2 : q ^ 2 = N ^ 2 - s ^ 2)
    (hs : 2 * s ^ 2 ≤ N ^ 2) : |N / q - 1| ≤ 2 * (s ^ 2 / N ^ 2) := by
  have hqN : q ≤ N := by nlinarith [sq_nonneg s]
  have h1 : 1 ≤ N / q := by rw [le_div_iff₀ hq]; linarith
  set c := s ^ 2 / N ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hN2 : 0 < N ^ 2 := by positivity
  have hs2 : s ^ 2 = c * N ^ 2 := by rw [hc]; field_simp
  have hc1 : 2 * c ≤ 1 := by
    have : 2 * (c * N ^ 2) ≤ 1 * N ^ 2 := by rw [← hs2]; linarith
    nlinarith
  have hqlow : N * (1 - c) ≤ q := by
    have hqq : q ^ 2 ≤ N * q := by nlinarith
    have : N * (N * (1 - c)) ≤ N * q := by
      have : N * (N * (1 - c)) = q ^ 2 := by rw [hq2, hs2]; ring
      linarith
    exact le_of_mul_le_mul_left this hN
  have h2 : N / q ≤ 1 + 2 * c := by
    rw [div_le_iff₀ hq]
    have h3 : (1 + 2 * c) * (N * (1 - c)) ≤ (1 + 2 * c) * q :=
      mul_le_mul_of_nonneg_left hqlow (by linarith)
    have h4 : 0 ≤ N * (c * (1 - 2 * c)) := by
      have : 0 ≤ 1 - 2 * c := by linarith
      positivity
    nlinarith
  rw [abs_le]; constructor <;> linarith

/-- Product of three factors close to `1`. -/
private lemma combine3 {A B C δ : ℝ} (hδ : δ ≤ 1) (hA : |A - 1| ≤ δ) (hB : |B - 1| ≤ δ)
    (hC : |C - 1| ≤ δ) : |A * B * C - 1| ≤ 7 * δ := by
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hA
  have hB2 : |B| ≤ 2 := by
    calc |B| = |(B - 1) + 1| := by ring_nf
      _ ≤ |B - 1| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ 2 := by rw [abs_one]; linarith
  have hC2 : |C| ≤ 2 := by
    calc |C| = |(C - 1) + 1| := by ring_nf
      _ ≤ |C - 1| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ 2 := by rw [abs_one]; linarith
  have e : A * B * C - 1 = (A - 1) * (B * C) + (B - 1) * C + (C - 1) := by ring
  rw [e]
  calc _ ≤ |(A - 1) * (B * C)| + |(B - 1) * C| + |C - 1| := abs_add_three _ _ _
    _ = |A - 1| * (|B| * |C|) + |B - 1| * |C| + |C - 1| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ δ * (2 * 2) + δ * 2 + δ := by gcongr
    _ = 7 * δ := by ring

private lemma tendsto_log_pow_div (j : ℕ) :
    Tendsto (fun n : ℕ => Real.log n ^ j / n) atTop (𝓝 0) := by
  have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  refine this.congr' (Eventually.of_forall fun n => ?_)
  simp

/-- The prefactor `n/(2√h√k)` is within `δ` of `1`. -/
private lemma pre_bound {n h k : ℕ} {δ : ℝ} (hk : n = h + k) (hh : 1 ≤ h) (hk1 : 1 ≤ k)
    (hδ1 : δ ≤ 1) (hsn2 : ((n : ℝ) - 2 * h) ^ 2 ≤ δ / 4 * (n : ℝ) ^ 2) :
    |Real.sqrt n * Real.sqrt n / (2 * Real.sqrt h * Real.sqrt k) - 1| ≤ δ := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkR : (k : ℝ) = n - h := by
    have : (n : ℝ) = h + k := by exact_mod_cast hk
    linarith
  have hsh : (0 : ℝ) < Real.sqrt h := Real.sqrt_pos.mpr hhpos
  have hsk : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hkpos
  have hq2 : (2 * Real.sqrt h * Real.sqrt k) ^ 2 = (n : ℝ) ^ 2 - ((n : ℝ) - 2 * h) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hhpos.le, Real.sq_sqrt hkpos.le, hkR]
    ring
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hs22 : 2 * ((n : ℝ) - 2 * h) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hB0 := B_bound hN (by positivity) hq2 hs22
  rw [Real.mul_self_sqrt hN.le]
  refine hB0.trans ?_
  have : ((n : ℝ) - 2 * h) ^ 2 / (n : ℝ) ^ 2 ≤ δ / 4 := by rw [div_le_iff₀ hn2]; exact hsn2
  have hδ0 : 0 ≤ δ / 4 := le_trans (by positivity) this
  linarith

/-- The exponential factor is within `δ` of `1`. -/
private lemma exp_bound {n h k : ℕ} {δ : ℝ} (hk : n = h + k) (hn : 1 ≤ n) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hsabs : |(n : ℝ) - 2 * h| ≤ n / 2)
    (hs2 : ((n : ℝ) - 2 * h) ^ 2 ≤ n * Real.log n ^ 2)
    (hL4 : Real.log n ^ 4 ≤ δ / 16 * n) :
    |Real.exp ((n : ℝ) * Real.log n - h * Real.log h - k * Real.log k - n * Real.log 2
      + ((n : ℝ) - 2 * h) ^ 2 / (2 * n)) - 1| ≤ δ := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (k : ℝ) = n - h := by
    have : (n : ℝ) = h + k := by exact_mod_cast hk
    linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (n : ℝ) - 2 * h := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log n := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = s / n := ⟨_, rfl⟩
  rw [← hsdef] at hsabs hs2 ⊢
  rw [← hL] at hs2 hL4
  have hxabs : |x| ≤ 1 / 2 := by
    rw [hx, abs_div, abs_of_pos hN, div_le_iff₀ hN]; linarith
  have hent := ent_bound hN hxabs
  have e1 : (n : ℝ) * (1 - x) / 2 = h := by rw [hx, hsdef]; field_simp; ring
  have e2 : (n : ℝ) * (1 + x) / 2 = k := by rw [hx, hsdef, hkR]; field_simp; ring
  have e3 : (n : ℝ) * x ^ 2 / 2 = s ^ 2 / (2 * n) := by rw [hx]; field_simp
  rw [e1, e2, e3] at hent
  have hx2 : x ^ 2 ≤ L ^ 2 / n := by
    rw [hx, div_pow, div_le_div_iff₀ (by positivity) hN]
    nlinarith
  have hx4 : 4 * n * x ^ 4 ≤ δ / 4 := by
    have h1 : x ^ 4 ≤ (L ^ 2 / n) ^ 2 := by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ ≤ (L ^ 2 / n) ^ 2 := pow_le_pow_left₀ (sq_nonneg x) hx2 2
    have h2' : 4 * n * (L ^ 2 / n) ^ 2 = 4 * (L ^ 4 / n) := by field_simp
    have h3 : L ^ 4 / n ≤ δ / 16 := by rw [div_le_iff₀ hN]; linarith
    have h0 : (0 : ℝ) ≤ 4 * n := by positivity
    have h5 := mul_le_mul_of_nonneg_left h1 h0
    rw [h2'] at h5
    linarith
  have hEb := hent.trans hx4
  have hE1 : δ / 4 ≤ 1 := by linarith
  have := Real.abs_exp_sub_one_le (hEb.trans hE1)
  linarith

/-- Uniform local de Moivre–Laplace theorem for `|t| ≤ log n`, `t = (n − 2h)/√n`. -/
theorem binom_local_uniform : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h ≤ n →
    |(n : ℝ) - 2 * h| ≤ Real.sqrt n * Real.log n →
    |Real.sqrt n / 2 * ((n.choose h : ℝ) / 2 ^ n) / phi (((n : ℝ) - 2 * h) / Real.sqrt n) - 1| ≤ ε := by
  intro ε hε
  set δ : ℝ := min (ε / 7) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : 7 * δ ≤ ε := by have := min_le_left (ε / 7) 1; linarith
  clear_value δ
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m ≥ M, Stirling.stirlingSeq m < Real.sqrt Real.pi + δ / 2 :=
    eventually_atTop.mp (Stirling.tendsto_stirlingSeq_sqrt_pi.eventually
      (gt_mem_nhds (by linarith)))
  filter_upwards [(tendsto_log_pow_div 2).eventually
      (gt_mem_nhds (show (0 : ℝ) < δ / 4 by positivity)),
    (tendsto_log_pow_div 4).eventually (gt_mem_nhds (show (0 : ℝ) < δ / 16 by positivity)),
    eventually_ge_atTop (4 * M + 4)] with n h2 h4 hnM
  intro h hh hs
  obtain ⟨k, hk⟩ : ∃ k, n = h + k := ⟨n - h, by omega⟩
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hNM : (4 * M + 4 : ℝ) ≤ n := by exact_mod_cast hnM
  have hkR : (k : ℝ) = n - h := by
    have : (n : ℝ) = h + k := by exact_mod_cast hk
    linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hs2 : ((n : ℝ) - 2 * h) ^ 2 ≤ n * Real.log n ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt hN.le] at this
  have hL2 : Real.log n ^ 2 ≤ δ / 4 * n := by
    have := (div_lt_iff₀ hN).mp h2
    linarith
  have hL4 : Real.log n ^ 4 ≤ δ / 16 * n := by
    have := (div_lt_iff₀ hN).mp h4
    linarith
  have hsn2 : ((n : ℝ) - 2 * h) ^ 2 ≤ δ / 4 * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hL2 hN.le
    nlinarith
  have hsn : ((n : ℝ) - 2 * h) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by nlinarith
  have hsabs : |(n : ℝ) - 2 * h| ≤ n / 2 := by
    have := sq_le_sq.mp hsn
    rwa [abs_of_pos (by positivity : (0 : ℝ) < n / 2)] at this
  obtain ⟨hsl, hsu⟩ := abs_le.mp hsabs
  have hhR : (M : ℝ) + 1 ≤ h := by linarith
  have hkR' : (M : ℝ) + 1 ≤ k := by linarith
  have hhM : M + 1 ≤ h := by exact_mod_cast hhR
  have hkM : M + 1 ≤ k := by exact_mod_cast hkR'
  have hB := pre_bound hk (by omega) (by omega) hδ1 hsn2
  have hC := exp_bound hk (by omega) hδ0 hδ1 hsabs hs2 hL4
  -- the Stirling factor
  have hp1 : 1 ≤ Real.sqrt Real.pi := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hA : |Real.sqrt Real.pi * Stirling.stirlingSeq n /
      (Stirling.stirlingSeq h * Stirling.stirlingSeq k) - 1| ≤ δ := by
    have := stir_factor (η := δ / 2) hp1 (by positivity) (by linarith)
      (Stirling.sqrt_pi_le_stirlingSeq (by omega)) (hM n (by omega)).le
      (Stirling.sqrt_pi_le_stirlingSeq (by omega)) (hM h (by omega)).le
      (Stirling.sqrt_pi_le_stirlingSeq (by omega)) (hM k (by omega)).le
    rw [mul_div_assoc] at this ⊢
    linarith
  rw [main_identity n h k hk (by omega) (by omega)]
  exact (combine3 hδ1 hA hB hC).trans hδε

/-- Chernoff: `C(n,h)/2ⁿ ≤ exp(−(n − 2h)²/(2n))`. -/
theorem binom_chernoff (n h : ℕ) (hn : 0 < n) :
    (n.choose h : ℝ) / 2 ^ n ≤ Real.exp (-((n : ℝ) - 2 * h) ^ 2 / (2 * n)) := by
  rcases le_or_gt h n with hh | hh
  swap
  · rw [Nat.choose_eq_zero_of_lt hh]; simp only [Nat.cast_zero, zero_div]; positivity
  set l : ℝ := ((n : ℝ) - 2 * h) / n with hl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : (n.choose h : ℝ) * (Real.exp (-l) ^ h * Real.exp l ^ (n - h))
      ≤ (Real.exp (-l) + Real.exp l) ^ n := by
    rw [add_pow]
    have := Finset.single_le_sum (s := Finset.range (n + 1))
      (f := fun m => Real.exp (-l) ^ m * Real.exp l ^ (n - m) * (n.choose m : ℝ))
      (fun m _ => by positivity) (Finset.mem_range.mpr (by omega : h < n + 1))
    calc (n.choose h : ℝ) * (Real.exp (-l) ^ h * Real.exp l ^ (n - h))
        = Real.exp (-l) ^ h * Real.exp l ^ (n - h) * (n.choose h : ℝ) := by ring
      _ ≤ _ := this
  have hcosh : Real.exp (-l) + Real.exp l = 2 * Real.cosh l := by rw [Real.cosh_eq]; ring
  have hpow : (Real.exp (-l) + Real.exp l) ^ n ≤ 2 ^ n * Real.exp (n * (l ^ 2 / 2)) := by
    rw [hcosh, mul_pow, Real.exp_nat_mul]
    gcongr
    exact Real.cosh_le_exp_half_sq l
  have hexp : Real.exp (-l) ^ h * Real.exp l ^ (n - h) = Real.exp (l * ((n : ℝ) - 2 * h)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hh]; ring_nf
  rw [hexp] at hterm
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2]
  have hfin : Real.exp (-((n : ℝ) - 2 * h) ^ 2 / (2 * n)) * Real.exp (l * ((n : ℝ) - 2 * h))
      = Real.exp (n * (l ^ 2 / 2)) := by
    rw [← Real.exp_add, hl]; congr 1; field_simp; ring
  have hpos : 0 < Real.exp (l * ((n : ℝ) - 2 * h)) := Real.exp_pos _
  have := hterm.trans hpow
  rw [← hfin] at this
  nlinarith [this]

end SBPParity
