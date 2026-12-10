import Mathlib

/-!
# A binomial local limit theorem

For `κ > 0` and `n = 2k`, with `b_k = k + ⌊κ√(2k)/2⌋₊`, we prove
`√n · 2 C(n-1, b_k) / 2^n → 2 φ(κ)`, `φ(κ) = e^{-κ²/2}/√(2π)`
(the limit in Lemma `l:parity` (ii)).

Proof: `C(2k-1, k+j) = C(2k-1, k) ∏_{i<j} (k-(i+1))/(k+(i+1))`, `2 C(2k-1,k) = C(2k,k)`,
`√k C(2k,k)/4^k → 1/√π` (from Mathlib's Stirling formula), and the log of the product is
`-j(j+1)/k + O(j³/k²) → -κ²/2`.
-/

open Filter Topology Real

namespace SBPParity

lemma centralBinom_stirling (n : ℕ) (hn : n ≠ 0) :
    Real.sqrt n * (n.centralBinom : ℝ) / 4 ^ n
      = Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2 := by
  have hfac : ((2 * n).factorial : ℝ) = n.centralBinom * n.factorial * n.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h2 : 2 * n - n = n := by omega
    rw [h2] at this
    exact_mod_cast this.symm
  unfold Stirling.stirlingSeq
  rw [hfac]
  have hn' : (0:ℝ) < n := by positivity
  have hs : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = 2 * Real.sqrt n := by
    push_cast
    rw [show (2:ℝ) * (2 * n) = 2^2 * n by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hs]
  have hp : (((2 * n : ℕ) : ℝ) / exp 1) ^ (2 * n) = 4 ^ n * (((n : ℝ) / exp 1) ^ n * ((n:ℝ) / exp 1) ^ n) := by
    push_cast
    rw [show (2:ℝ) * n / exp 1 = 2 * (n / exp 1) by ring, mul_pow, two_mul, pow_add, pow_add]
    rw [show (2:ℝ) ^ n * 2 ^ n = 4 ^ n by rw [← mul_pow]; norm_num]
  have he : 0 < ((n:ℝ) / exp 1) ^ n := by positivity
  rw [hp]
  generalize ((n:ℝ) / exp 1) ^ n = X at he ⊢
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hsq : Real.sqrt (n:ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have hsp : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn'
  have hf : (0:ℝ) < n.factorial := by positivity
  field_simp
  rw [hsq]
  ring


/-- Central binomial asymptotics from Stirling: `√n · C(2n,n) / 4^n → 1/√π`. -/
lemma tendsto_centralBinom :
    Tendsto (fun n : ℕ => Real.sqrt n * (n.centralBinom : ℝ) / 4 ^ n) atTop
      (𝓝 (1 / Real.sqrt π)) := by
  have h2 : Tendsto (fun n : ℕ => Stirling.stirlingSeq (2 * n)) atTop (𝓝 (√π)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_id.const_mul_atTop' two_pos)
  have h := h2.div (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2)
    (by have := Real.sqrt_pos.mpr Real.pi_pos; positivity)
  have hlim : √π / √π ^ 2 = 1 / √π := by
    have := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (centralBinom_stirling n hn).symm

/-- Ratio of binomial coefficients: for `j ≤ k`,
`C(2k-1, k+j) = C(2k-1, k) ∏_{i<j} (k-(i+1))/(k+(i+1))`. -/
lemma choose_ratio (k : ℕ) : ∀ j : ℕ, j ≤ k →
    ((2 * k - 1).choose (k + j) : ℝ)
      = ((2 * k - 1).choose k : ℝ) *
          ∏ i ∈ Finset.range j, (((k:ℝ) - (i + 1)) / ((k:ℝ) + (i + 1)))
  | 0, _ => by simp
  | j + 1, hj => by
    rw [Finset.prod_range_succ, ← mul_assoc, ← choose_ratio k j (by omega)]
    have h := Nat.choose_succ_right_eq (2 * k - 1) (k + j)
    have h2 : 2 * k - 1 - (k + j) = k - (j + 1) := by omega
    rw [h2] at h
    have h3 : ((2 * k - 1).choose (k + j + 1) : ℝ) * (((k + j : ℕ) : ℝ) + 1)
        = ((2 * k - 1).choose (k + j) : ℝ) * ((k - (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_sub hj] at h3
    push_cast at h3
    rw [show k + (j + 1) = k + j + 1 by ring]
    have hpos : (0:ℝ) < k + (j + 1) := by positivity
    field_simp
    linarith [h3]

/-- `2 · C(2k-1, k) = C(2k, k)` for `k ≥ 1`. -/
lemma choose_odd_half (k : ℕ) (hk : 1 ≤ k) : 2 * ((2 * k - 1).choose k) = k.centralBinom := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ' (2 * m + 1) m, Nat.choose_symm_half]
  ring

/-- `|log(1-x) - log(1+x) + 2x| ≤ 4x²` for `0 ≤ x ≤ 1/2`. -/
lemma log_ratio_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) :
    |Real.log (1 - x) - Real.log (1 + x) + 2 * x| ≤ 4 * x ^ 2 := by
  have hax : |x| = x := abs_of_nonneg hx0
  have h1 := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [hax]; linarith) 1
  have h2 := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg, hax]; linarith) 1
  simp only [Finset.sum_range_one, abs_neg, hax, sub_neg_eq_add] at h1 h2
  norm_num at h1 h2
  have h3 : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  calc |Real.log (1 - x) - Real.log (1 + x) + 2 * x|
      = |(x + Real.log (1 - x)) - (-x + Real.log (1 + x))| := by ring_nf
    _ ≤ |x + Real.log (1 - x)| + |-x + Real.log (1 + x)| := abs_sub _ _
    _ ≤ 4 * x ^ 2 := by linarith

/-- `1/√k → 0`. -/
lemma tendsto_one_div_sqrt : Tendsto (fun k : ℕ => 1 / Real.sqrt k) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards with k
  simp only [Function.comp_apply]
  rw [one_div, one_div, Real.sqrt_inv]

/-- The offset `j_k = ⌊κ√(2k)/2⌋₊`, so that `b_k = k + j_k`. -/
noncomputable def jSeq (κ : ℝ) (k : ℕ) : ℕ := ⌊κ * Real.sqrt (2 * k) / 2⌋₊

lemma jSeq_le {κ : ℝ} (hκ : 0 ≤ κ) (k : ℕ) : (jSeq κ k : ℝ) ≤ κ * Real.sqrt (2 * k) / 2 :=
  Nat.floor_le (by positivity)

lemma jSeq_gt (κ : ℝ) (k : ℕ) : κ * Real.sqrt (2 * k) / 2 - 1 < (jSeq κ k : ℝ) := by
  have := Nat.lt_floor_add_one (κ * Real.sqrt (2 * k) / 2)
  unfold jSeq; linarith

lemma tendsto_jSeq_div_sqrt {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun k : ℕ => (jSeq κ k : ℝ) / Real.sqrt k) atTop (𝓝 (κ * Real.sqrt 2 / 2)) := by
  have hlow : Tendsto (fun k : ℕ => κ * Real.sqrt 2 / 2 - 1 / Real.sqrt k) atTop
      (𝓝 (κ * Real.sqrt 2 / 2)) := by
    simpa using (tendsto_const_nhds (x := κ * Real.sqrt 2 / 2)).sub tendsto_one_div_sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hs : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk)
    have h2 : Real.sqrt (2 * (k:ℝ)) = Real.sqrt 2 * Real.sqrt k := Real.sqrt_mul (by norm_num) _
    have := jSeq_gt κ k
    rw [h2] at this
    rw [le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']
    linarith
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hs : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk)
    have h2 : Real.sqrt (2 * (k:ℝ)) = Real.sqrt 2 * Real.sqrt k := Real.sqrt_mul (by norm_num) _
    have := jSeq_le hκ.le k
    rw [h2] at this
    rw [div_le_iff₀ hs]
    linarith

lemma tendsto_jSeq_sq {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun k : ℕ => (jSeq κ k : ℝ) ^ 2 / k) atTop (𝓝 (κ ^ 2 / 2)) := by
  have h := (tendsto_jSeq_div_sqrt hκ).pow 2
  have hv : (κ * Real.sqrt 2 / 2) ^ 2 = κ ^ 2 / 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards with k
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]

lemma tendsto_jSeq_div {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun k : ℕ => (jSeq κ k : ℝ) / k) atTop (𝓝 0) := by
  have h := (tendsto_jSeq_div_sqrt hκ).mul tendsto_one_div_sqrt
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards with k
  rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt (Nat.cast_nonneg _)]

lemma sum_two_mul (k j : ℕ) :
    ∑ i ∈ Finset.range j, (2 * ((i:ℝ) + 1) / k) = (j:ℝ) * (j + 1) / k := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Quantitative log-sum estimate. -/
lemma S_bound (k j : ℕ) (hk : 0 < k) (hj : 2 * j ≤ k) :
    |∑ i ∈ Finset.range j, Real.log (((k:ℝ) - (i + 1)) / ((k:ℝ) + (i + 1)))
        + (j:ℝ) * (j + 1) / k| ≤ 4 * (j:ℝ) ^ 3 / (k:ℝ) ^ 2 := by
  rw [← sum_two_mul k j, ← Finset.sum_add_distrib]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  calc _ ≤ ∑ i ∈ Finset.range j,
        |Real.log (((k:ℝ) - (i + 1)) / ((k:ℝ) + (i + 1))) + 2 * ((i:ℝ) + 1) / k| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range j, 4 * ((j:ℝ) / k) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i + 1 ≤ j := Finset.mem_range.mp hi
        set x : ℝ := ((i:ℝ) + 1) / k with hx
        have hx0 : 0 ≤ x := by positivity
        have hxj : x ≤ (j:ℝ) / k := by
          apply div_le_div_of_nonneg_right _ hk'.le; exact_mod_cast hi'
        have hjk : (j:ℝ) / k ≤ 1/2 := by
          rw [div_le_iff₀ hk']
          have : (2 * j : ℝ) ≤ k := by exact_mod_cast hj
          linarith
        have hx1 : x ≤ 1/2 := le_trans hxj hjk
        have heq : ((k:ℝ) - (i + 1)) / ((k:ℝ) + (i + 1)) = (1 - x) / (1 + x) := by
          rw [hx]; field_simp
        have h2 : 2 * ((i:ℝ) + 1) / k = 2 * x := by rw [hx]; ring
        rw [heq, h2, Real.log_div (by linarith) (by linarith)]
        calc _ ≤ 4 * x ^ 2 := log_ratio_bound hx0 hx1
          _ ≤ 4 * ((j:ℝ) / k) ^ 2 := by gcongr
    _ = 4 * (j:ℝ) ^ 3 / (k:ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- `S_k = ∑_{i<j_k} log((k-(i+1))/(k+(i+1)))`, the log of the binomial ratio. -/
noncomputable def SSeq (κ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (jSeq κ k), Real.log (((k:ℝ) - (i + 1)) / ((k:ℝ) + (i + 1)))

lemma eventually_jSeq_le {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ 2 * jSeq κ k ≤ k := by
  have h := (tendsto_jSeq_div hκ).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [h, eventually_gt_atTop 0] with k hk hk0
  refine ⟨hk0, ?_⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  rw [div_lt_iff₀ hk'] at hk
  have : (2 * jSeq κ k : ℝ) ≤ k := by linarith
  exact_mod_cast this

lemma tendsto_SSeq {κ : ℝ} (hκ : 0 < κ) : Tendsto (SSeq κ) atTop (𝓝 (-(κ ^ 2 / 2))) := by
  have hT : Tendsto (fun k : ℕ => (jSeq κ k : ℝ) * (jSeq κ k + 1) / k) atTop
      (𝓝 (κ ^ 2 / 2)) := by
    have := (tendsto_jSeq_sq hκ).add (tendsto_jSeq_div hκ)
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards with k
    ring
  have hE : Tendsto (fun k : ℕ => 4 * (jSeq κ k : ℝ) ^ 3 / (k:ℝ) ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_jSeq_sq hκ).mul (tendsto_jSeq_div hκ)).const_mul 4
    rw [mul_zero, mul_zero] at this
    refine this.congr' ?_
    filter_upwards with k
    ring
  have hD : Tendsto (fun k : ℕ => SSeq κ k + (jSeq κ k : ℝ) * (jSeq κ k + 1) / k) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hE
    filter_upwards [eventually_jSeq_le hκ] with k hk
    rw [Real.norm_eq_abs]
    exact S_bound k (jSeq κ k) hk.1 hk.2
  have := hD.sub hT
  rw [zero_sub] at this
  refine this.congr' ?_
  filter_upwards with k
  ring

/-- For `κ > 0` and even `n = 2k`, with `K_k = 2⌊κ√(2k)/2⌋` (largest even integer `≤ κ√n`)
and `b_k = (n + K_k)/2 = k + ⌊κ√(2k)/2⌋`, we have `√n · 2 C(n-1, b_k)/2^n → 2 φ(κ)`
where `φ(κ) = e^{-κ²/2}/√(2π)`. -/
theorem binom_local_limit {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun k : ℕ => Real.sqrt (2 * k) * (2 * ((2 * k - 1).choose (k + ⌊κ * Real.sqrt (2 * k) / 2⌋₊) : ℝ) / 2 ^ (2 * k)))
      atTop (𝓝 (2 * (Real.exp (-κ ^ 2 / 2) / Real.sqrt (2 * Real.pi)))) := by
  have hlim : Tendsto (fun k : ℕ => Real.sqrt 2 * (Real.sqrt k * (k.centralBinom : ℝ) / 4 ^ k)
      * Real.exp (SSeq κ k)) atTop
      (𝓝 (Real.sqrt 2 * (1 / Real.sqrt π) * Real.exp (-(κ ^ 2 / 2)))) :=
    (tendsto_centralBinom.const_mul _).mul ((Real.continuous_exp.tendsto _).comp (tendsto_SSeq hκ))
  have hval : Real.sqrt 2 * (1 / Real.sqrt π) * Real.exp (-(κ ^ 2 / 2))
      = 2 * (Real.exp (-κ ^ 2 / 2) / Real.sqrt (2 * Real.pi)) := by
    rw [Real.sqrt_mul (by norm_num), neg_div]
    have hp : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    have hs : 0 < Real.sqrt 2 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [eventually_jSeq_le hκ] with k hk
  obtain ⟨hk0, hjk⟩ := hk
  change Real.sqrt 2 * (Real.sqrt k * (k.centralBinom : ℝ) / 4 ^ k) * Real.exp (SSeq κ k)
    = Real.sqrt (2 * k) * (2 * ((2 * k - 1).choose (k + jSeq κ k) : ℝ) / 2 ^ (2 * k))
  rw [choose_ratio k (jSeq κ k) (by omega)]
  have hcb : (k.centralBinom : ℝ) = 2 * ((2 * k - 1).choose k : ℝ) := by
    exact_mod_cast (choose_odd_half k hk0).symm
  rw [hcb]
  have hexp : Real.exp (SSeq κ k)
      = ∏ i ∈ Finset.range (jSeq κ k), (((k:ℝ) - (i + 1)) / ((k:ℝ) + (i + 1))) := by
    unfold SSeq
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl (fun i hi => Real.exp_log ?_)
    have hi' := Finset.mem_range.mp hi
    have : ((i:ℝ) + 1) < k := by exact_mod_cast (show i + 1 < k by omega)
    have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    apply div_pos <;> linarith
  rw [hexp, Real.sqrt_mul (by norm_num), pow_mul]
  norm_num
  ring

end SBPParity
