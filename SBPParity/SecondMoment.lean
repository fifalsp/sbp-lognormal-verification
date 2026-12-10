/-
The corrected second moment (end of the proof of Lemma 3.1 in the revised paper):
`𝔼Z²/(𝔼Z)² → e^{−2β²} cosh(w)/√(1 − 4β²)`, with `w = lim m ρ_n²` (`w = 0` along odd `n`).

Inputs taken as hypotheses:
* de Moivre–Laplace: `P_{κ,n} → P_κ > 0`, and `β_n² = m(1 − μ_{2,κ,n})²/(4n) → β²` with `4β² < 1`
  (in the paper `−1/2 < β < 0` follows from Lemma 4.1 = `h:1`);
* `m ρ_n² → w` (proved in `m_mul_rhon_sq_tendsto` along even `n`; `ρ_n = 0` for odd `n`);
* the large-deviation bound for `|t| ≥ δ√n`, which the paper derives from Lemma `h:1`
  (the special-function inequality verified by interval arithmetic) and the bivariate CLT.

Proof: by `secondMoment_eq` the ratio is `∑_{h ≤ n} C(n,h)/2ⁿ · (q_h/P²)^m`. The range
`|n − 2h| > δn` is killed by the large-deviation hypothesis, the range
`√n log n < |n − 2h| ≤ δn` by the Chernoff bound and `pair_upper_wide`, and in the central range
`|n − 2h| ≤ √n log n` the local limit theorem (`binom_local_uniform`) and `pair_expansion` turn
the sum into `e^{w_n} S₀ + e^{−w_n} S₁` up to a factor `1 + O(ε)`, where `S_e` are the parity
Riemann sums of `parity_riemann`.
-/
import SBPParity.Pair
import SBPParity.GaussFacts
import SBPParity.BinomUniform
import SBPParity.LatticeSum

open Finset Filter Topology
open scoped BigOperators Classical

namespace SBPParity

/-- `q(h)`: probability that one row accepts two vectors at Hamming distance `h`. -/
noncomputable def qpair (n : ℕ) (c : ℝ) (h : ℕ) : ℝ := ∑ k ∈ range (n + 1), fk n c k ^ 2 * kraw n h k

/-! ### The bridge `qpair ↔ q2` -/

private lemma card_lt_filter {n k : ℕ} (hk : k ≤ n) :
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

private lemma exists_hamming {n h : ℕ} (hh : h ≤ n) : ∃ x y : SignVec n, hamming x y = h := by
  refine ⟨fun _ => 1, fun i => if i.val < h then -1 else 1, ?_⟩
  unfold hamming
  convert card_lt_filter hh using 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hi
  · simp only [hi, iff_true]; decide
  · simp [hi]

private lemma qpair_eq_q2 {n h : ℕ} (c : ℝ) {x y : SignVec n} (hxy : hamming x y = h) :
    qpair n c h = q2 c x y := by
  rw [q2_walsh, hxy]; rfl

private lemma qpair_nonneg {n h : ℕ} (c : ℝ) (hh : h ≤ n) : 0 ≤ qpair n c h := by
  obtain ⟨x, y, hxy⟩ := exists_hamming hh
  rw [qpair_eq_q2 c hxy]; unfold q2; positivity

private lemma qpair_expansion {κ : ℝ}
    (hPE : ∃ C N₀ : ℝ, ∀ n : ℕ, N₀ ≤ n → ∀ x y : SignVec n,
      |((n : ℝ) - 2 * hamming x y) / Real.sqrt n| ≤ Real.log n →
      |q2 (κ * Real.sqrt n) x y - Pn n (κ * Real.sqrt n) ^ 2 *
          (1 + ((((n : ℝ) - 2 * hamming x y) / Real.sqrt n) ^ 2 - 1) *
                (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (2 * n)
             + (-1 : ℝ) ^ hamming x y * rhon n (κ * Real.sqrt n) ^ 2)|
        ≤ C * Pn n (κ * Real.sqrt n) ^ 2 * Real.log n ^ 4 / (n * Real.sqrt n)) :
    ∃ C N₀ : ℝ, ∀ n : ℕ, N₀ ≤ n → ∀ h : ℕ, h ≤ n →
      |((n : ℝ) - 2 * h) / Real.sqrt n| ≤ Real.log n →
      |qpair n (κ * Real.sqrt n) h - Pn n (κ * Real.sqrt n) ^ 2 *
          (1 + ((((n : ℝ) - 2 * h) / Real.sqrt n) ^ 2 - 1) *
                (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (2 * n)
             + (-1 : ℝ) ^ h * rhon n (κ * Real.sqrt n) ^ 2)|
        ≤ C * Pn n (κ * Real.sqrt n) ^ 2 * Real.log n ^ 4 / (n * Real.sqrt n) := by
  obtain ⟨C, N₀, hC⟩ := hPE
  refine ⟨C, N₀, fun n hn h hh ht => ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_hamming hh
  have := hC n hn x y (by rw [hxy]; exact ht)
  rw [hxy] at this
  rwa [qpair_eq_q2 _ hxy]

private lemma qpair_upper_wide {κ : ℝ}
    (hPW : ∀ ε > 0, ∃ δ > 0, ∃ C N₀ : ℝ, ∀ n : ℕ, N₀ ≤ n → ∀ x y : SignVec n,
      |(n : ℝ) - 2 * hamming x y| ≤ δ * n →
      q2 (κ * Real.sqrt n) x y ≤ Pn n (κ * Real.sqrt n) ^ 2 *
        (1 + (1 - mu2 n (κ * Real.sqrt n)) ^ 2 * ((n : ℝ) - 2 * hamming x y) ^ 2 / (2 * (n : ℝ) ^ 2)
           + ε * ((n : ℝ) - 2 * hamming x y) ^ 2 / (n : ℝ) ^ 2 + C / n)) :
    ∀ ε > 0, ∃ δ > 0, ∃ C N₀ : ℝ, ∀ n : ℕ, N₀ ≤ n → ∀ h : ℕ, h ≤ n →
      |(n : ℝ) - 2 * h| ≤ δ * n →
      qpair n (κ * Real.sqrt n) h ≤ Pn n (κ * Real.sqrt n) ^ 2 *
        (1 + (1 - mu2 n (κ * Real.sqrt n)) ^ 2 * ((n : ℝ) - 2 * h) ^ 2 / (2 * (n : ℝ) ^ 2)
           + ε * ((n : ℝ) - 2 * h) ^ 2 / (n : ℝ) ^ 2 + C / n) := by
  intro ε hε
  obtain ⟨δ, hδ, C, N₀, hC⟩ := hPW ε hε
  refine ⟨δ, hδ, C, N₀, fun n hn h hh hu => ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_hamming hh
  have := hC n hn x y (by rw [hxy]; exact hu)
  rw [hxy] at this
  rwa [qpair_eq_q2 _ hxy]

/-! ### The ratio as a sum over Hamming distances -/

private lemma ratio_eq (n m : ℕ) (c : ℝ) (hP : Pn n c ≠ 0) :
    (∑ G : Fin m → SignVec n, (Z c G : ℝ) ^ 2) / 2 ^ (n * m) / (2 ^ n * Pn n c ^ m) ^ 2 =
      ∑ h ∈ range (n + 1), (n.choose h : ℝ) / 2 ^ n * (qpair n c h / Pn n c ^ 2) ^ m := by
  rw [secondMoment_eq, mul_sum, sum_div]
  refine sum_congr rfl fun h _ => ?_
  unfold qpair
  rw [div_pow]
  field_simp
  ring

/-- The summand `C(n,h)/2ⁿ · (q_h/P²)^m`. -/
private noncomputable def aT (κ α : ℝ) (n h : ℕ) : ℝ :=
  (n.choose h : ℝ) / 2 ^ n * (qpair n (κ * Real.sqrt n) h / Pn n (κ * Real.sqrt n) ^ 2) ^ ⌊α * n⌋₊

/-- The Riemann-sum summand of `parity_riemann`. -/
private noncomputable def gT (b : ℝ) (n h : ℕ) : ℝ :=
  2 / Real.sqrt n * phi (((n : ℝ) - 2 * h) / Real.sqrt n) *
    Real.exp (2 * b ^ 2 * ((((n : ℝ) - 2 * h) / Real.sqrt n) ^ 2 - 1))

/-- `β_n² = m(1 − μ₂)²/(4n)`. -/
private noncomputable def bsqF (κ α : ℝ) (n : ℕ) : ℝ :=
  (⌊α * n⌋₊ : ℝ) * (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (4 * n)

/-- `w_n = m ρ_n²`. -/
private noncomputable def wF (κ α : ℝ) (n : ℕ) : ℝ :=
  (⌊α * n⌋₊ : ℝ) * rhon n (κ * Real.sqrt n) ^ 2

private lemma phi_pos' (x : ℝ) : 0 < phi x :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero

private lemma aT_nonneg (κ α : ℝ) {n h : ℕ} (hh : h ≤ n) : 0 ≤ aT κ α n h := by
  unfold aT
  have := qpair_nonneg (κ * Real.sqrt n) hh
  positivity

/-! ### Elementary limits -/

private lemma tendsto_log_pow_div' (j : ℕ) :
    Tendsto (fun n : ℕ => Real.log n ^ j / n) atTop (𝓝 0) := by
  have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  refine this.congr' (Eventually.of_forall fun n => ?_)
  simp

private lemma tendsto_ell :
    Tendsto (fun n : ℕ => Real.log n ^ 4 / Real.sqrt n) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_log_pow_div' 8)
  rw [Real.sqrt_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp]
  rw [Real.sqrt_div (by positivity) _,
    show Real.log n ^ 8 = (Real.log n ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]

private lemma tendsto_far {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.exp (-c * n)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin).const_mul (1 / c)
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have := h1.add h2
  simp only [mul_zero, add_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp, pow_one, neg_mul]
  field_simp

private lemma tendsto_mid {γ : ℝ} (hγ : 0 < γ) (K : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.exp (K - 2 * γ * Real.log n ^ 2)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ => 2 * Real.exp K * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (2 * Real.exp K)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hup
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (1 / γ), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL : 1 ≤ γ * Real.log n := by rw [div_le_iff₀ hγ] at hn; linarith
  have hL0 : 0 ≤ Real.log n := Real.log_nonneg hn1'
  have h1 : 2 * Real.log n ≤ 2 * γ * Real.log n ^ 2 := by nlinarith
  have h2 : Real.exp (K - 2 * γ * Real.log n ^ 2) ≤ Real.exp K / (n : ℝ) ^ 2 := by
    have e : (n : ℝ) ^ 2 = Real.exp (2 * Real.log n) := by
      rw [show 2 * Real.log n = Real.log n + Real.log n by ring, Real.exp_add,
        Real.exp_log hn0]; ring
    rw [e, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith)
  calc ((n : ℝ) + 1) * Real.exp (K - 2 * γ * Real.log n ^ 2)
      ≤ ((n : ℝ) + 1) * (Real.exp K / (n : ℝ) ^ 2) := by gcongr
    _ ≤ (2 * n) * (Real.exp K / (n : ℝ) ^ 2) := by gcongr; linarith
    _ = 2 * Real.exp K * (n : ℝ)⁻¹ := by field_simp

/-! ### Smallness of the error terms in the central range -/

private lemma small_point {D M ρ ℓ K₁ K₂ K α s ε : ℝ}
    (hD : D / M ≤ K₁ * ℓ) (hD2 : D ^ 2 / M ≤ K₂ * ℓ) (hρ : ρ ≤ K * ℓ) (hMρ : M * ρ ≤ α * K * ℓ)
    (hρ0 : 0 ≤ ρ) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ s) (hs1 : s ≤ 1)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hs2 : (K₁ + K) * s ≤ 1 / 2) (hs3 : (4 * K₂ + 4 * α * K ^ 2 + α * K) * s ≤ ε) :
    D / M + ρ ≤ 1 / 2 ∧ 4 * D ^ 2 / M + 4 * M * ρ ^ 2 + M * ρ ≤ ε := by
  constructor
  · calc D / M + ρ ≤ K₁ * ℓ + K * ℓ := add_le_add hD hρ
      _ = (K₁ + K) * ℓ := by ring
      _ ≤ (K₁ + K) * s := by gcongr
      _ ≤ 1 / 2 := hs2
  · have h1 : M * ρ ^ 2 ≤ (α * K * ℓ) * (K * ℓ) := by
      have : M * ρ ^ 2 = (M * ρ) * ρ := by ring
      rw [this]; exact mul_le_mul hMρ hρ hρ0 (by positivity)
    have h2 : ℓ * ℓ ≤ ℓ := by nlinarith
    have h3 : (α * K * ℓ) * (K * ℓ) ≤ α * K ^ 2 * ℓ := by
      have : (α * K * ℓ) * (K * ℓ) = (α * K ^ 2) * (ℓ * ℓ) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    calc 4 * D ^ 2 / M + 4 * M * ρ ^ 2 + M * ρ
        = 4 * (D ^ 2 / M) + 4 * (M * ρ ^ 2) + M * ρ := by ring
      _ ≤ 4 * (K₂ * ℓ) + 4 * (α * K ^ 2 * ℓ) + α * K * ℓ := by
          have := h1.trans h3
          linarith
      _ = (4 * K₂ + 4 * α * K ^ 2 + α * K) * ℓ := by ring
      _ ≤ (4 * K₂ + 4 * α * K ^ 2 + α * K) * s := by gcongr
      _ ≤ ε := hs3

private lemma bounds_point {A B K α n sn Λ M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hα : 0 < α) (hΛ : 1 ≤ Λ) (hsn : 1 ≤ sn) (hsn2 : sn ^ 2 = n) (hM1 : α * n / 2 ≤ M)
    (hM2 : M ≤ α * n) :
    (A * (Λ ^ 2 + 1) + B) / M ≤ (2 * (2 * A + B) / α) * (Λ ^ 4 / sn) ∧
    (A * (Λ ^ 2 + 1) + B) ^ 2 / M ≤ (2 * (2 * A + B) ^ 2 / α) * (Λ ^ 4 / sn) ∧
    K * Λ ^ 4 / (n * sn) ≤ K * (Λ ^ 4 / sn) ∧
    M * (K * Λ ^ 4 / (n * sn)) ≤ α * K * (Λ ^ 4 / sn) := by
  have hsn0 : 0 < sn := by linarith
  have hn1 : 1 ≤ n := by nlinarith
  have hn0 : 0 < n := by linarith
  have hsnn : sn ≤ n := by nlinarith
  have hΛ2 : 1 ≤ Λ ^ 2 := by nlinarith
  have hΛ24 : Λ ^ 2 ≤ Λ ^ 4 := by nlinarith
  have hαn : 0 < α * n / 2 := by positivity
  set D := A * (Λ ^ 2 + 1) + B with hDdef
  have hD0 : 0 ≤ D := by positivity
  have hDle : D ≤ (2 * A + B) * Λ ^ 2 := by
    rw [hDdef]; nlinarith
  have hD2le : D ^ 2 ≤ (2 * A + B) ^ 2 * Λ ^ 4 := by
    have := pow_le_pow_left₀ hD0 hDle 2
    calc D ^ 2 ≤ ((2 * A + B) * Λ ^ 2) ^ 2 := this
      _ = (2 * A + B) ^ 2 * Λ ^ 4 := by ring
  have hK0 : 0 ≤ 2 * A + B := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc D / M ≤ D / (α * n / 2) := div_le_div_of_nonneg_left hD0 hαn hM1
      _ = (2 / α) * (D / n) := by field_simp
      _ ≤ (2 / α) * ((2 * A + B) * Λ ^ 2 / n) := by gcongr
      _ ≤ (2 / α) * ((2 * A + B) * Λ ^ 4 / sn) := by gcongr
      _ = (2 * (2 * A + B) / α) * (Λ ^ 4 / sn) := by ring
  · have hD20 : 0 ≤ D ^ 2 := sq_nonneg D
    calc D ^ 2 / M ≤ D ^ 2 / (α * n / 2) := div_le_div_of_nonneg_left hD20 hαn hM1
      _ = (2 / α) * (D ^ 2 / n) := by field_simp
      _ ≤ (2 / α) * ((2 * A + B) ^ 2 * Λ ^ 4 / n) := by gcongr
      _ ≤ (2 / α) * ((2 * A + B) ^ 2 * Λ ^ 4 / sn) := by gcongr
      _ = (2 * (2 * A + B) ^ 2 / α) * (Λ ^ 4 / sn) := by ring
  · have h1 : sn ≤ n * sn := by nlinarith
    calc K * Λ ^ 4 / (n * sn) ≤ K * Λ ^ 4 / sn :=
          div_le_div_of_nonneg_left (by positivity) hsn0 h1
      _ = K * (Λ ^ 4 / sn) := by ring
  · have hρ0 : 0 ≤ K * Λ ^ 4 / (n * sn) := by positivity
    calc M * (K * Λ ^ 4 / (n * sn)) ≤ (α * n) * (K * Λ ^ 4 / (n * sn)) :=
          mul_le_mul_of_nonneg_right hM2 hρ0
      _ = α * K * (Λ ^ 4 / sn) := by field_simp

private lemma log_ge_one' {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private lemma small_ev {A B K α ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hα : 0 < α)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < ⌊α * n⌋₊ ∧
      (A * (Real.log n ^ 2 + 1) + B) / ⌊α * n⌋₊ + K * Real.log n ^ 4 / (n * Real.sqrt n) ≤ 1 / 2 ∧
      4 * (A * (Real.log n ^ 2 + 1) + B) ^ 2 / ⌊α * n⌋₊
        + 4 * ⌊α * n⌋₊ * (K * Real.log n ^ 4 / (n * Real.sqrt n)) ^ 2
        + ⌊α * n⌋₊ * (K * Real.log n ^ 4 / (n * Real.sqrt n)) ≤ ε := by
  set K₁ := 2 * (2 * A + B) / α with hK₁
  set K₂ := 2 * (2 * A + B) ^ 2 / α with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  set s := min 1 (min (1 / (2 * (K₁ + K + 1))) (ε / (4 * K₂ + 4 * α * K ^ 2 + α * K + 1)))
    with hsdef
  have hpos1 : 0 < 2 * (K₁ + K + 1) := by positivity
  have hpos2 : 0 < 4 * K₂ + 4 * α * K ^ 2 + α * K + 1 := by positivity
  have hs0 : 0 < s := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsa : s ≤ 1 / (2 * (K₁ + K + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hsb : s ≤ ε / (4 * K₂ + 4 * α * K ^ 2 + α * K + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hs2 : (K₁ + K) * s ≤ 1 / 2 := by
    rw [le_div_iff₀ hpos1] at hsa
    nlinarith
  have hs3 : (4 * K₂ + 4 * α * K ^ 2 + α * K) * s ≤ ε := by
    rw [le_div_iff₀ hpos2] at hsb
    nlinarith
  clear_value s
  filter_upwards [tendsto_ell.eventually (gt_mem_nhds hs0),
    eventually_ge_atTop (max 3 ⌈2 / α⌉₊)] with n hℓ hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hnα : 2 / α ≤ (n : ℝ) := Nat.ceil_le.mp (le_trans (le_max_right _ _) hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hαn : 2 ≤ α * n := by rw [div_le_iff₀ hα] at hnα; linarith
  have hΛ := log_ge_one' hn3
  have hsn1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
  have hsn2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hM2 : (⌊α * n⌋₊ : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  have hM3 : α * n < (⌊α * n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM1 : α * n / 2 ≤ (⌊α * n⌋₊ : ℝ) := by linarith
  have hMpos : 0 < ⌊α * n⌋₊ := by
    have : (0 : ℝ) < ⌊α * n⌋₊ := by linarith
    exact_mod_cast this
  obtain ⟨b1, b2, b3, b4⟩ := bounds_point hA hB hK hα hΛ hsn1 hsn2 hM1 hM2
  have hρ0 : 0 ≤ K * Real.log n ^ 4 / (n * Real.sqrt n) := by positivity
  have hℓ0 : 0 ≤ Real.log n ^ 4 / Real.sqrt n := by positivity
  obtain ⟨c1, c2⟩ := small_point b1 b2 b3 b4 hρ0 hℓ0 hℓ.le hs1 hK₁0 hK₂0 hK hα.le hs2 hs3
  exact ⟨hMpos, c1, c2⟩

/-! ### The central range: pointwise estimates -/

private lemma log_one_add_sub {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx' := abs_le.mp hx
  have h1 : 0 < 1 + x := by linarith
  have hu : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos h1]
  have hl : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos h1
  have e : 1 - (1 + x)⁻¹ = x - x ^ 2 / (1 + x) := by field_simp; ring
  have h2 : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ h1]; nlinarith [sq_nonneg x]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]

private lemma pow_close {Q E D ρ η : ℝ} {M : ℕ} (hM : 0 < M) (hE : |E| ≤ D)
    (hr : |Q - 1 - E / M| ≤ ρ) (h1 : D / M + ρ ≤ 1 / 2)
    (h2 : 4 * D ^ 2 / M + 4 * M * ρ ^ 2 + M * ρ ≤ η) (hη : η ≤ 1) :
    |Q ^ M - Real.exp E| ≤ 2 * η * Real.exp E := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg _) hr
  have hEM : |E / M| ≤ D / M := by
    rw [abs_div, abs_of_pos hM']; exact div_le_div_of_nonneg_right hE hM'.le
  set x := Q - 1 with hx
  have hxb : |x| ≤ D / M + ρ := by
    calc |x| = |E / M + (Q - 1 - E / M)| := by rw [hx]; ring_nf
      _ ≤ |E / M| + |Q - 1 - E / M| := abs_add_le _ _
      _ ≤ _ := add_le_add hEM hr
  have hx2 : |x| ≤ 1 / 2 := hxb.trans h1
  have hQ : Q = 1 + x := by rw [hx]; ring
  have hQpos : 0 < Q := by rw [hQ]; linarith [neg_abs_le x]
  have hsq : x ^ 2 ≤ (D / M + ρ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxb 2
  have hamgm : 2 * D * ρ ≤ D ^ 2 / M + M * ρ ^ 2 := by
    have e : D ^ 2 / M + M * ρ ^ 2 - 2 * D * ρ = (D - M * ρ) ^ 2 / M := by
      field_simp; ring
    have : 0 ≤ (D - M * ρ) ^ 2 / M := by positivity
    linarith
  have hb1 : M * (D / M + ρ) ^ 2 ≤ 2 * (D ^ 2 / M) + 2 * (M * ρ ^ 2) := by
    have e : (M : ℝ) * (D / M + ρ) ^ 2 = D ^ 2 / M + 2 * D * ρ + M * ρ ^ 2 := by
      field_simp; ring
    rw [e]; linarith
  have hd : |M * Real.log Q - E| ≤ η := by
    have e1 : M * Real.log Q - E = M * (Real.log (1 + x) - x) + M * (Q - 1 - E / M) := by
      rw [← hQ]; field_simp; ring
    rw [e1]
    have hl := log_one_add_sub hx2
    calc |(M : ℝ) * (Real.log (1 + x) - x) + M * (Q - 1 - E / M)|
        ≤ |(M : ℝ) * (Real.log (1 + x) - x)| + |(M : ℝ) * (Q - 1 - E / M)| := abs_add_le _ _
      _ = M * |Real.log (1 + x) - x| + M * |Q - 1 - E / M| := by
          rw [abs_mul, abs_mul, abs_of_pos hM']
      _ ≤ M * (2 * x ^ 2) + M * ρ := by gcongr
      _ ≤ M * (2 * (D / M + ρ) ^ 2) + M * ρ := by gcongr
      _ = 2 * (M * (D / M + ρ) ^ 2) + M * ρ := by ring
      _ ≤ 2 * (2 * (D ^ 2 / M) + 2 * (M * ρ ^ 2)) + M * ρ := by gcongr
      _ = 4 * D ^ 2 / M + 4 * M * ρ ^ 2 + M * ρ := by ring
      _ ≤ η := h2
  have hpow : Q ^ M = Real.exp E * Real.exp (M * Real.log Q - E) := by
    rw [← Real.exp_add, add_sub_cancel, Real.exp_nat_mul, Real.exp_log hQpos]
  rw [hpow, show Real.exp E * Real.exp (M * Real.log Q - E) - Real.exp E
      = Real.exp E * (Real.exp (M * Real.log Q - E) - 1) by ring, abs_mul,
    abs_of_pos (Real.exp_pos E)]
  have := Real.abs_exp_sub_one_le (hd.trans hη)
  calc Real.exp E * |Real.exp (M * Real.log Q - E) - 1|
      ≤ Real.exp E * (2 * |M * Real.log Q - E|) := by gcongr
    _ ≤ Real.exp E * (2 * η) := by gcongr
    _ = 2 * η * Real.exp E := by ring

private lemma comb_close {B G X Y ε : ℝ} (hG : 0 < G) (hY : 0 < Y) (hε1 : ε ≤ 1)
    (hB : |B / G - 1| ≤ ε) (hX : |X - Y| ≤ 2 * ε * Y) :
    |B * X - G * Y| ≤ 5 * ε * (G * Y) := by
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) hB
  set θ₁ := B / G - 1 with hθ₁
  set θ₂ := (X - Y) / Y with hθ₂
  have hB' : B = G * (1 + θ₁) := by rw [hθ₁]; field_simp; ring
  have hX' : X = Y * (1 + θ₂) := by rw [hθ₂]; field_simp; ring
  have h2 : |θ₂| ≤ 2 * ε := by
    rw [hθ₂, abs_div, abs_of_pos hY, div_le_iff₀ hY]; exact hX
  have e : B * X - G * Y = G * Y * (θ₁ + θ₂ + θ₁ * θ₂) := by rw [hB', hX']; ring
  rw [e, abs_mul, abs_of_pos (mul_pos hG hY)]
  have h3 : |θ₁ + θ₂ + θ₁ * θ₂| ≤ 5 * ε := by
    calc |θ₁ + θ₂ + θ₁ * θ₂| ≤ |θ₁| + |θ₂| + |θ₁| * |θ₂| := by
          rw [← abs_mul]; exact abs_add_three _ _ _
      _ ≤ ε + 2 * ε + ε * (2 * ε) := by gcongr
      _ ≤ 5 * ε := by nlinarith
  calc G * Y * |θ₁ + θ₂ + θ₁ * θ₂| ≤ G * Y * (5 * ε) := by gcongr
    _ = 5 * ε * (G * Y) := by ring

private lemma E_bound {bsq t Λ s wk β w : ℝ} (hb0 : 0 ≤ bsq) (hb : bsq ≤ β ^ 2 + 1)
    (ht : |t| ≤ Λ) (hs : |s| = 1) (hw0 : 0 ≤ wk) (hw : wk ≤ w + 1) :
    |2 * bsq * (t ^ 2 - 1) + s * wk| ≤ 2 * (β ^ 2 + 1) * (Λ ^ 2 + 1) + (|w| + 1) := by
  have ht2 : t ^ 2 ≤ Λ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have h1 : |t ^ 2 - 1| ≤ Λ ^ 2 + 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  calc |2 * bsq * (t ^ 2 - 1) + s * wk| ≤ |2 * bsq * (t ^ 2 - 1)| + |s * wk| := abs_add_le _ _
    _ = 2 * bsq * |t ^ 2 - 1| + wk := by
        rw [abs_mul, abs_mul, abs_mul, hs, abs_of_nonneg hw0, abs_of_nonneg hb0]; norm_num
    _ ≤ 2 * (β ^ 2 + 1) * (Λ ^ 2 + 1) + (|w| + 1) := by
        have : 2 * bsq * |t ^ 2 - 1| ≤ 2 * (β ^ 2 + 1) * (Λ ^ 2 + 1) := by
          have := mul_le_mul hb h1 (abs_nonneg _) (by positivity)
          linarith
        linarith [le_abs_self w]

private lemma central_point {M : ℕ} {n t Λ sn B φ q P μ ρ bsq wk C ε s Dc : ℝ}
    (hn : 0 < n) (hsn : 0 < sn) (hφ : 0 < φ) (hP : 0 < P) (hM : 0 < M)
    (hB : |sn / 2 * B / φ - 1| ≤ ε)
    (hq : |q - P ^ 2 * (1 + (t ^ 2 - 1) * (1 - μ) ^ 2 / (2 * n) + s * ρ ^ 2)|
        ≤ C * P ^ 2 * Λ ^ 4 / (n * sn))
    (hbsq : bsq = M * (1 - μ) ^ 2 / (4 * n)) (hwk : wk = M * ρ ^ 2)
    (hE : |2 * bsq * (t ^ 2 - 1) + s * wk| ≤ Dc)
    (h1 : Dc / M + |C| * Λ ^ 4 / (n * sn) ≤ 1 / 2)
    (h2 : 4 * Dc ^ 2 / M + 4 * M * (|C| * Λ ^ 4 / (n * sn)) ^ 2 + M * (|C| * Λ ^ 4 / (n * sn))
      ≤ ε)
    (hε1 : ε ≤ 1) :
    |B * (q / P ^ 2) ^ M - Real.exp (s * wk) * (2 / sn * φ * Real.exp (2 * bsq * (t ^ 2 - 1)))|
      ≤ 5 * ε * (Real.exp (s * wk) * (2 / sn * φ * Real.exp (2 * bsq * (t ^ 2 - 1)))) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set E := 2 * bsq * (t ^ 2 - 1) + s * wk with hEdef
  have hr : |q / P ^ 2 - 1 - E / M| ≤ |C| * Λ ^ 4 / (n * sn) := by
    have e : q / P ^ 2 - 1 - E / M =
        (q - P ^ 2 * (1 + (t ^ 2 - 1) * (1 - μ) ^ 2 / (2 * n) + s * ρ ^ 2)) / P ^ 2 := by
      rw [hEdef, hbsq, hwk]; field_simp; ring
    have hP2 : 0 < P ^ 2 := by positivity
    rw [e, abs_div, abs_of_pos hP2, div_le_iff₀ hP2]
    calc _ ≤ C * P ^ 2 * Λ ^ 4 / (n * sn) := hq
      _ ≤ |C| * P ^ 2 * Λ ^ 4 / (n * sn) := by gcongr; exact le_abs_self C
      _ = _ := by ring
  have hpow := pow_close hM hE hr h1 h2 hε1
  have hG : 0 < 2 / sn * φ := by positivity
  have hB' : |B / (2 / sn * φ) - 1| ≤ ε := by
    have : B / (2 / sn * φ) = sn / 2 * B / φ := by field_simp
    rw [this]; exact hB
  have hc := comb_close hG (Real.exp_pos E) hε1 hB' hpow
  have eE : 2 / sn * φ * Real.exp E =
      Real.exp (s * wk) * (2 / sn * φ * Real.exp (2 * bsq * (t ^ 2 - 1))) := by
    rw [hEdef, Real.exp_add]; ring
  rw [eE] at hc
  exact hc

/-! ### The central range: eventual estimate -/

private lemma central_ev {κ α Pκ β w : ℝ} (hα : 0 < α) (hP : 0 < Pκ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ))
    (hbeta : Tendsto (fun k => bsqF κ α (N k)) atTop (𝓝 (β ^ 2)))
    (hw : Tendsto (fun k => wF κ α (N k)) atTop (𝓝 w))
    (hQE : ∃ C N₀ : ℝ, ∀ n : ℕ, N₀ ≤ n → ∀ h : ℕ, h ≤ n →
      |((n : ℝ) - 2 * h) / Real.sqrt n| ≤ Real.log n →
      |qpair n (κ * Real.sqrt n) h - Pn n (κ * Real.sqrt n) ^ 2 *
          (1 + ((((n : ℝ) - 2 * h) / Real.sqrt n) ^ 2 - 1) *
                (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (2 * n)
             + (-1 : ℝ) ^ h * rhon n (κ * Real.sqrt n) ^ 2)|
        ≤ C * Pn n (κ * Real.sqrt n) ^ 2 * Real.log n ^ 4 / (n * Real.sqrt n)) :
    ∀ ε > 0, ε ≤ 1 → ∀ᶠ k in atTop, ∀ h ∈ (range (N k + 1)).filter
      (fun h : ℕ => |(N k : ℝ) - 2 * h| ≤ Real.sqrt (N k) * Real.log (N k)),
      |aT κ α (N k) h - Real.exp ((-1) ^ h * wF κ α (N k)) *
          gT (Real.sqrt (bsqF κ α (N k))) (N k) h|
        ≤ 5 * ε * (Real.exp ((-1) ^ h * wF κ α (N k)) *
          gT (Real.sqrt (bsqF κ α (N k))) (N k) h) := by
  intro ε hε hε1
  obtain ⟨C, N₀, hC⟩ := hQE
  have hPev : ∀ᶠ k in atTop, Pκ / 2 < Pn (N k) (κ * Real.sqrt (N k)) :=
    (hDML.comp hN).eventually (lt_mem_nhds (half_lt_self hP))
  have hbev : ∀ᶠ k in atTop, bsqF κ α (N k) < β ^ 2 + 1 :=
    hbeta.eventually (gt_mem_nhds (lt_add_one _))
  have hwev : ∀ᶠ k in atTop, wF κ α (N k) < w + 1 :=
    hw.eventually (gt_mem_nhds (lt_add_one _))
  have hbin := hN.eventually (binom_local_uniform ε hε)
  have hsm := hN.eventually (small_ev (A := 2 * (β ^ 2 + 1)) (B := |w| + 1) (K := |C|)
    (by positivity) (by positivity) (abs_nonneg C) hα hε)
  have hNbig := hN.eventually (eventually_ge_atTop (max ⌈N₀⌉₊ 1))
  filter_upwards [hPev, hbev, hwev, hbin, hsm, hNbig] with k hPk hbk hwk hbink hsmk hNk
  intro h hh
  rw [mem_filter, mem_range] at hh
  obtain ⟨hhn, hu⟩ := hh
  have hhn' : h ≤ N k := by omega
  obtain ⟨hMpos, hs1, hs2⟩ := hsmk
  have hN0 : N₀ ≤ (N k : ℝ) := Nat.ceil_le.mp (le_trans (le_max_left _ _) hNk)
  have hn0 : (0 : ℝ) < N k := by exact_mod_cast (show 0 < N k by omega)
  have hsn : 0 < Real.sqrt (N k) := Real.sqrt_pos.mpr hn0
  have ht : |((N k : ℝ) - 2 * h) / Real.sqrt (N k)| ≤ Real.log (N k) := by
    rw [abs_div, abs_of_pos hsn, div_le_iff₀ hsn]; linarith
  have hb0 : 0 ≤ bsqF κ α (N k) := by unfold bsqF; positivity
  have hw0 : 0 ≤ wF κ α (N k) := by unfold wF; positivity
  have hEb := E_bound (s := (-1 : ℝ) ^ h) (wk := wF κ α (N k)) hb0 hbk.le ht
    (by simp) hw0 hwk.le
  have hPpos : 0 < Pn (N k) (κ * Real.sqrt (N k)) := by linarith
  unfold aT gT
  rw [Real.sq_sqrt hb0]
  exact central_point hn0 hsn (phi_pos' _) hPpos hMpos (hbink h hhn' hu)
    (hC (N k) hN0 h hhn' ht) rfl rfl hEb hs1 hs2 hε1

/-! ### The middle range -/

private lemma mid_point {B Q u n μ' ε' C α bsq γ Λ : ℝ} {M : ℕ} (hn : 0 < n)
    (hB : B ≤ Real.exp (-u ^ 2 / (2 * n))) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ 1 + μ' * u ^ 2 / (2 * n ^ 2) + ε' * u ^ 2 / n ^ 2 + C / n)
    (hm : (M : ℝ) ≤ α * n) (hbsq : bsq = M * μ' / (4 * n))
    (hcoef : -1 / 2 + 2 * bsq + ε' * α ≤ -2 * γ) (hγ : 0 ≤ γ) (hε' : 0 ≤ ε')
    (hu : n * Λ ^ 2 ≤ u ^ 2) : B * Q ^ M ≤ Real.exp (|C| * α - 2 * γ * Λ ^ 2) := by
  set y := μ' * u ^ 2 / (2 * n ^ 2) + ε' * u ^ 2 / n ^ 2 + C / n with hy
  have hQy : Q ≤ Real.exp y := by
    have := Real.add_one_le_exp y
    linarith
  have hpow : Q ^ M ≤ Real.exp (M * y) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hQ0 hQy M
  have hprod : B * Q ^ M ≤ Real.exp (-u ^ 2 / (2 * n) + M * y) := by
    rw [Real.exp_add]
    exact mul_le_mul hB hpow (by positivity) (Real.exp_pos _).le
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  have hMn : (M : ℝ) / n ≤ α := by rw [div_le_iff₀ hn]; linarith
  have hMn0 : 0 ≤ (M : ℝ) / n := by positivity
  have hτ : Λ ^ 2 ≤ u ^ 2 / n := by rw [le_div_iff₀ hn]; linarith
  have hτ0 : 0 ≤ u ^ 2 / n := by positivity
  have e : -u ^ 2 / (2 * n) + M * y = (-1 / 2 + 2 * bsq) * (u ^ 2 / n)
      + ε' * (M / n) * (u ^ 2 / n) + C * (M / n) := by
    rw [hy, hbsq]; field_simp; ring
  rw [e]
  have h1 : ε' * (M / n) * (u ^ 2 / n) ≤ ε' * α * (u ^ 2 / n) := by gcongr
  have h2 : C * (M / n) ≤ |C| * α := by
    calc C * (M / n) ≤ |C| * (M / n) := by gcongr; exact le_abs_self C
      _ ≤ |C| * α := by gcongr
  have h3 : (-1 / 2 + 2 * bsq + ε' * α) * (u ^ 2 / n) ≤ (-2 * γ) * (u ^ 2 / n) :=
    mul_le_mul_of_nonneg_right hcoef hτ0
  have h4 : (-2 * γ) * (u ^ 2 / n) ≤ (-2 * γ) * Λ ^ 2 := by nlinarith
  nlinarith

private lemma mid_ev {κ α Pκ β : ℝ} (hα : 0 < α) (hβ : 4 * β ^ 2 < 1) (hP : 0 < Pκ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ))
    (hbeta : Tendsto (fun k => bsqF κ α (N k)) atTop (𝓝 (β ^ 2)))
    (hQW : ∀ ε > 0, ∃ δ > 0, ∃ C N₀ : ℝ, ∀ n : ℕ, N₀ ≤ n → ∀ h : ℕ, h ≤ n →
      |(n : ℝ) - 2 * h| ≤ δ * n →
      qpair n (κ * Real.sqrt n) h ≤ Pn n (κ * Real.sqrt n) ^ 2 *
        (1 + (1 - mu2 n (κ * Real.sqrt n)) ^ 2 * ((n : ℝ) - 2 * h) ^ 2 / (2 * (n : ℝ) ^ 2)
           + ε * ((n : ℝ) - 2 * h) ^ 2 / (n : ℝ) ^ 2 + C / n)) :
    ∃ δ > 0, ∃ K γ : ℝ, 0 < γ ∧ ∀ᶠ k in atTop, ∀ h ∈ ((range (N k + 1)).filter
        (fun h : ℕ => ¬ |(N k : ℝ) - 2 * h| ≤ Real.sqrt (N k) * Real.log (N k))).filter
        (fun h : ℕ => |(N k : ℝ) - 2 * h| ≤ δ * N k),
      aT κ α (N k) h ≤ Real.exp (K - 2 * γ * Real.log (N k) ^ 2) := by
  set γ : ℝ := (1 / 2 - 2 * β ^ 2) / 4 with hγdef
  have hγ : 0 < γ := by rw [hγdef]; linarith
  obtain ⟨δ, hδ, C, N₀, hC⟩ := hQW (γ / α) (div_pos hγ hα)
  refine ⟨δ, hδ, |C| * α, γ, hγ, ?_⟩
  have hPev : ∀ᶠ k in atTop, Pκ / 2 < Pn (N k) (κ * Real.sqrt (N k)) :=
    (hDML.comp hN).eventually (lt_mem_nhds (half_lt_self hP))
  have hbev : ∀ᶠ k in atTop, bsqF κ α (N k) < β ^ 2 + γ / 2 :=
    hbeta.eventually (gt_mem_nhds (by linarith))
  have hNbig := hN.eventually (eventually_ge_atTop (max ⌈N₀⌉₊ 1))
  filter_upwards [hPev, hbev, hNbig] with k hPk hbk hNk
  intro h hh
  simp only [mem_filter, mem_range] at hh
  obtain ⟨⟨hhn, hnc⟩, hδh⟩ := hh
  have hhn' : h ≤ N k := by omega
  have hN0 : N₀ ≤ (N k : ℝ) := Nat.ceil_le.mp (le_trans (le_max_left _ _) hNk)
  have hn1 : 1 ≤ N k := le_trans (le_max_right _ _) hNk
  have hn0 : (0 : ℝ) < N k := by exact_mod_cast (show 0 < N k by omega)
  have hPpos : 0 < Pn (N k) (κ * Real.sqrt (N k)) := by linarith
  have hP2 : 0 < Pn (N k) (κ * Real.sqrt (N k)) ^ 2 := by positivity
  have hΛ0 : 0 ≤ Real.log (N k) := Real.log_nonneg (by exact_mod_cast hn1)
  have hu : (N k : ℝ) * Real.log (N k) ^ 2 ≤ ((N k : ℝ) - 2 * h) ^ 2 := by
    have hlt : Real.sqrt (N k) * Real.log (N k) < |(N k : ℝ) - 2 * h| := lt_of_not_ge hnc
    have h0 : 0 ≤ Real.sqrt (N k) * Real.log (N k) := by positivity
    have := pow_le_pow_left₀ h0 hlt.le 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hn0.le] at this
    exact this
  have hQ := hC (N k) hN0 h hhn' hδh
  have hQ' : qpair (N k) (κ * Real.sqrt (N k)) h / Pn (N k) (κ * Real.sqrt (N k)) ^ 2 ≤
      1 + (1 - mu2 (N k) (κ * Real.sqrt (N k))) ^ 2 * ((N k : ℝ) - 2 * h) ^ 2
        / (2 * (N k : ℝ) ^ 2) + γ / α * ((N k : ℝ) - 2 * h) ^ 2 / (N k : ℝ) ^ 2 + C / N k := by
    rw [div_le_iff₀ hP2]; linarith
  have hcoef : -1 / 2 + 2 * bsqF κ α (N k) + γ / α * α ≤ -2 * γ := by
    rw [div_mul_cancel₀ _ hα.ne']
    have : -1 / 2 + 2 * β ^ 2 = -4 * γ := by rw [hγdef]; ring
    linarith
  unfold aT
  exact mid_point hn0 (binom_chernoff (N k) h (by omega))
    (div_nonneg (qpair_nonneg _ hhn') hP2.le) hQ' (Nat.floor_le (by positivity)) rfl hcoef
    hγ.le (div_pos hγ hα).le hu

/-! ### Assembly -/

private lemma tendsto_of_rel {x T : ℕ → ℝ} {L : ℝ} (hT : Tendsto T atTop (𝓝 L))
    (h : ∀ ε > 0, ε ≤ 1 → ∀ᶠ k in atTop, |x k - T k| ≤ 5 * ε * T k) :
    Tendsto x atTop (𝓝 L) := by
  have hd : Tendsto (fun k => x k - T k) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set ε₁ := min 1 (ε / (10 * (|L| + 1))) with hε₁def
    have hL1 : 0 < |L| + 1 := by positivity
    have hε₁ : 0 < ε₁ := lt_min one_pos (by positivity)
    filter_upwards [h ε₁ hε₁ (min_le_left _ _),
      hT.eventually (gt_mem_nhds (show L < |L| + 1 by linarith [le_abs_self L]))] with k hk hTk
    rw [Real.dist_eq, sub_zero]
    calc |x k - T k| ≤ 5 * ε₁ * T k := hk
      _ ≤ 5 * ε₁ * (|L| + 1) := by gcongr
      _ ≤ 5 * (ε / (10 * (|L| + 1))) * (|L| + 1) := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp; ring
      _ < ε := by linarith
  have := hd.add hT
  simp only [sub_add_cancel, zero_add] at this
  exact this

private lemma sum_rel {s : Finset ℕ} {a g : ℕ → ℝ} {c ε : ℝ}
    (h : ∀ i ∈ s, |a i - c * g i| ≤ ε * (c * g i)) :
    |∑ i ∈ s, a i - c * ∑ i ∈ s, g i| ≤ ε * (c * ∑ i ∈ s, g i) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

private lemma sum_cen_split (n : ℕ) (f : ℕ → ℝ) :
    ∑ h ∈ (range (n + 1)).filter (fun h : ℕ => |(n : ℝ) - 2 * h| ≤ Real.sqrt n * Real.log n), f h =
      ∑ h ∈ (range (n + 1)).filter
          (fun h : ℕ => h % 2 = 0 % 2 ∧ |(n : ℝ) - 2 * h| ≤ Real.sqrt n * Real.log n), f h +
      ∑ h ∈ (range (n + 1)).filter
          (fun h : ℕ => h % 2 = 1 % 2 ∧ |(n : ℝ) - 2 * h| ≤ Real.sqrt n * Real.log n), f h := by
  rw [← sum_filter_add_sum_filter_not _ (fun h : ℕ => h % 2 = 0)]
  congr 1
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext h; simp only [mem_filter, mem_range, Nat.zero_mod]; tauto
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext h
    have e : (¬ h % 2 = 0) ↔ h % 2 = 1 % 2 := by omega
    simp only [mem_filter, mem_range]
    rw [e]; tauto

/-- One parity class of the Riemann sum of `parity_riemann`, with `b_k = √(β_n²)`. -/
private noncomputable def Spar (κ α : ℝ) (N : ℕ → ℕ) (e k : ℕ) : ℝ :=
  ∑ h ∈ (range (N k + 1)).filter
      (fun h : ℕ => h % 2 = e % 2 ∧ |(N k : ℝ) - 2 * h| ≤ Real.sqrt (N k) * Real.log (N k)),
    gT (Real.sqrt (bsqF κ α (N k))) (N k) h

private lemma two_rel {A0 A1 X0 X1 ε : ℝ} (h0 : |A0 - X0| ≤ ε * X0) (h1 : |A1 - X1| ≤ ε * X1) :
    |A0 + A1 - (X0 + X1)| ≤ ε * (X0 + X1) := by
  calc |A0 + A1 - (X0 + X1)| = |(A0 - X0) + (A1 - X1)| := by ring_nf
    _ ≤ |A0 - X0| + |A1 - X1| := abs_add_le _ _
    _ ≤ ε * X0 + ε * X1 := add_le_add h0 h1
    _ = ε * (X0 + X1) := by ring

private lemma central_tendsto {κ α Pκ β w : ℝ} (hα : 0 < α) (hP : 0 < Pκ)
    (hβ : 4 * β ^ 2 < 1) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ))
    (hbeta : Tendsto (fun k => bsqF κ α (N k)) atTop (𝓝 (β ^ 2)))
    (hw : Tendsto (fun k => wF κ α (N k)) atTop (𝓝 w))
    (hQE : ∃ C N₀ : ℝ, ∀ n : ℕ, N₀ ≤ n → ∀ h : ℕ, h ≤ n →
      |((n : ℝ) - 2 * h) / Real.sqrt n| ≤ Real.log n →
      |qpair n (κ * Real.sqrt n) h - Pn n (κ * Real.sqrt n) ^ 2 *
          (1 + ((((n : ℝ) - 2 * h) / Real.sqrt n) ^ 2 - 1) *
                (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (2 * n)
             + (-1 : ℝ) ^ h * rhon n (κ * Real.sqrt n) ^ 2)|
        ≤ C * Pn n (κ * Real.sqrt n) ^ 2 * Real.log n ^ 4 / (n * Real.sqrt n)) :
    Tendsto (fun k => ∑ h ∈ (range (N k + 1)).filter
      (fun h : ℕ => |(N k : ℝ) - 2 * h| ≤ Real.sqrt (N k) * Real.log (N k)), aT κ α (N k) h) atTop
      (𝓝 (Real.exp (-2 * β ^ 2) * Real.cosh w / Real.sqrt (1 - 4 * β ^ 2))) := by
  have hb : Tendsto (fun k => Real.sqrt (bsqF κ α (N k))) atTop (𝓝 |β|) := by
    have := (Real.continuous_sqrt.tendsto (β ^ 2)).comp hbeta
    rwa [Real.sqrt_sq_eq_abs] at this
  have hβ' : 4 * |β| ^ 2 < 1 := by rwa [sq_abs]
  have hS : ∀ e, Tendsto (Spar κ α N e) atTop
      (𝓝 (Real.exp (-2 * β ^ 2) / (2 * Real.sqrt (1 - 4 * β ^ 2)))) := by
    intro e
    have := parity_riemann hβ' N hN (fun k => Real.sqrt (bsqF κ α (N k))) hb e
    rw [sq_abs] at this
    exact this
  have hT : Tendsto (fun k => Real.exp (wF κ α (N k)) * Spar κ α N 0 k
        + Real.exp (-wF κ α (N k)) * Spar κ α N 1 k) atTop
      (𝓝 (Real.exp (-2 * β ^ 2) * Real.cosh w / Real.sqrt (1 - 4 * β ^ 2))) := by
    have h1 := ((Real.continuous_exp.tendsto w).comp hw).mul (hS 0)
    have h2 := ((Real.continuous_exp.tendsto (-w)).comp hw.neg).mul (hS 1)
    have := h1.add h2
    convert this using 2
    rw [Real.cosh_eq]; ring
  refine tendsto_of_rel hT ?_
  intro ε hε hε1
  filter_upwards [central_ev hα hP N hN hDML hbeta hw hQE ε hε hε1] with k hk
  rw [sum_cen_split]
  have h0 : ∀ h ∈ (range (N k + 1)).filter
      (fun h : ℕ => h % 2 = 0 % 2 ∧ |(N k : ℝ) - 2 * h| ≤ Real.sqrt (N k) * Real.log (N k)),
      |aT κ α (N k) h - Real.exp (wF κ α (N k)) * gT (Real.sqrt (bsqF κ α (N k))) (N k) h|
        ≤ 5 * ε * (Real.exp (wF κ α (N k)) * gT (Real.sqrt (bsqF κ α (N k))) (N k) h) := by
    intro h hh
    have hh' := hh
    simp only [mem_filter, mem_range] at hh'
    have hpar : (-1 : ℝ) ^ h = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
    have := hk h (by simp only [mem_filter, mem_range]; exact ⟨hh'.1, hh'.2.2⟩)
    rw [hpar, one_mul] at this
    exact this
  have h1 : ∀ h ∈ (range (N k + 1)).filter
      (fun h : ℕ => h % 2 = 1 % 2 ∧ |(N k : ℝ) - 2 * h| ≤ Real.sqrt (N k) * Real.log (N k)),
      |aT κ α (N k) h - Real.exp (-wF κ α (N k)) * gT (Real.sqrt (bsqF κ α (N k))) (N k) h|
        ≤ 5 * ε * (Real.exp (-wF κ α (N k)) * gT (Real.sqrt (bsqF κ α (N k))) (N k) h) := by
    intro h hh
    have hh' := hh
    simp only [mem_filter, mem_range] at hh'
    have hpar : (-1 : ℝ) ^ h = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    have := hk h (by simp only [mem_filter, mem_range]; exact ⟨hh'.1, hh'.2.2⟩)
    rw [hpar, neg_one_mul] at this
    exact this
  exact two_rel (sum_rel h0) (sum_rel h1)

private lemma sum_le_card_mul {s : Finset ℕ} {f : ℕ → ℝ} {c : ℝ} (n : ℕ)
    (hs : s ⊆ range (n + 1)) (hc : 0 ≤ c) (hf : ∀ h ∈ s, f h ≤ c) :
    ∑ h ∈ s, f h ≤ ((n : ℝ) + 1) * c := by
  calc ∑ h ∈ s, f h ≤ ∑ _h ∈ s, c := sum_le_sum hf
    _ = s.card * c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((range (n + 1)).card : ℝ) * c := by
        gcongr
    _ = ((n : ℝ) + 1) * c := by rw [card_range]; push_cast; ring

theorem second_moment_limit {κ α Pκ β w : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hP : 0 < Pκ)
    (hβ : 4 * β ^ 2 < 1) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ))
    (hbeta : Tendsto (fun k => (⌊α * N k⌋₊ : ℝ) * (1 - mu2 (N k) (κ * Real.sqrt (N k))) ^ 2
      / (4 * N k)) atTop (𝓝 (β ^ 2)))
    (hw : Tendsto (fun k => (⌊α * N k⌋₊ : ℝ) * rhon (N k) (κ * Real.sqrt (N k)) ^ 2) atTop (𝓝 w))
    (hLD : ∀ δ > 0, ∃ ε₃ > 0, ∀ᶠ k in atTop, ∀ h : ℕ, h ≤ N k →
      δ * N k ≤ |(N k : ℝ) - 2 * h| →
      ((N k).choose h : ℝ) / 2 ^ N k *
        (qpair (N k) (κ * Real.sqrt (N k)) h / Pn (N k) (κ * Real.sqrt (N k)) ^ 2) ^ ⌊α * N k⌋₊
        ≤ Real.exp (-ε₃ * N k)) :
    Tendsto (fun k =>
      (∑ G : Fin ⌊α * N k⌋₊ → SignVec (N k), (Z (κ * Real.sqrt (N k)) G : ℝ) ^ 2)
        / 2 ^ (N k * ⌊α * N k⌋₊)
        / (2 ^ N k * Pn (N k) (κ * Real.sqrt (N k)) ^ ⌊α * N k⌋₊) ^ 2) atTop
      (𝓝 (Real.exp (-2 * β ^ 2) * Real.cosh w / Real.sqrt (1 - 4 * β ^ 2))) := by
  have hQE := qpair_expansion (pair_expansion hκ hP hDML)
  have hQW := qpair_upper_wide (pair_upper_wide hκ hP hDML)
  obtain ⟨δ, hδ, K, γ, hγ, hmid⟩ := mid_ev hα hβ hP N hN hDML hbeta hQW
  obtain ⟨ε₃, hε₃, hfar⟩ := hLD δ hδ
  have hcen := central_tendsto hα hP hβ N hN hDML hbeta hw hQE
  have hmidT : Tendsto (fun k => ∑ h ∈ ((range (N k + 1)).filter
      (fun h : ℕ => ¬ |(N k : ℝ) - 2 * h| ≤ Real.sqrt (N k) * Real.log (N k))).filter
      (fun h : ℕ => |(N k : ℝ) - 2 * h| ≤ δ * N k), aT κ α (N k) h) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k => sum_nonneg fun h hh => ?_) ?_
      ((tendsto_mid hγ K).comp hN)
    · simp only [mem_filter, mem_range] at hh
      exact aT_nonneg κ α (by omega)
    · filter_upwards [hmid] with k hk
      exact sum_le_card_mul (N k) (fun h hh => by
        simp only [mem_filter] at hh; exact hh.1.1) (by positivity) hk
  have hfarT : Tendsto (fun k => ∑ h ∈ ((range (N k + 1)).filter
      (fun h : ℕ => ¬ |(N k : ℝ) - 2 * h| ≤ Real.sqrt (N k) * Real.log (N k))).filter
      (fun h : ℕ => ¬ |(N k : ℝ) - 2 * h| ≤ δ * N k), aT κ α (N k) h) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k => sum_nonneg fun h hh => ?_) ?_
      ((tendsto_far hε₃).comp hN)
    · simp only [mem_filter, mem_range] at hh
      exact aT_nonneg κ α (by omega)
    · filter_upwards [hfar] with k hk
      refine sum_le_card_mul (N k) (fun h hh => by
        simp only [mem_filter] at hh; exact hh.1.1) (by positivity) ?_
      intro h hh
      simp only [mem_filter, mem_range] at hh
      exact hk h (by omega) (le_of_lt (lt_of_not_ge hh.2))
  have hsum := (hcen.add hmidT).add hfarT
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  have hPev : ∀ᶠ k in atTop, Pκ / 2 < Pn (N k) (κ * Real.sqrt (N k)) :=
    (hDML.comp hN).eventually (lt_mem_nhds (half_lt_self hP))
  filter_upwards [hPev] with k hPk
  have hPne : Pn (N k) (κ * Real.sqrt (N k)) ≠ 0 := by linarith
  rw [ratio_eq _ _ _ hPne]
  change _ = ∑ h ∈ range (N k + 1), aT κ α (N k) h
  rw [← sum_filter_add_sum_filter_not (range (N k + 1))
    (fun h : ℕ => |(N k : ℝ) - 2 * h| ≤ Real.sqrt (N k) * Real.log (N k)),
    ← sum_filter_add_sum_filter_not ((range (N k + 1)).filter
      (fun h : ℕ => ¬ |(N k : ℝ) - 2 * h| ≤ Real.sqrt (N k) * Real.log (N k)))
      (fun h : ℕ => |(N k : ℝ) - 2 * h| ≤ δ * N k)]
  ring

end SBPParity
