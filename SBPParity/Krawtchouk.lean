/-
Krawtchouk polynomials: symmetry, three-term recurrence, orthogonality, and the decay
bound `|Kₖ(h)|/C(n,k) ≤ C (1+|t|)³ / n^{3/2}` for `3 ≤ k ≤ n−3` and `|t| ≤ log n`,
where `t = (n − 2h)/√n`.
-/
import SBPParity.PairDefs

open Finset Filter
open scoped BigOperators Classical
open Polynomial

namespace SBPParity

private lemma natDegree_lin_le (a b : ℝ) : (C a + C b * X).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans ?_
  simp only [natDegree_C, zero_le, max_le_iff, true_and]
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

private lemma reflect_lin_pow (a b : ℝ) (m : ℕ) :
    reflect m ((C a + C b * X) ^ m) = (C b + C a * X) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hd1 : ((C a + C b * X) ^ m).natDegree ≤ m := by
      refine (natDegree_pow_le).trans ?_
      calc m * (C a + C b * X).natDegree ≤ m * 1 := Nat.mul_le_mul_left _ (natDegree_lin_le a b)
        _ = m := mul_one m
    rw [pow_succ, reflect_mul _ _ hd1 (natDegree_lin_le a b), ih, pow_succ]
    congr 1
    rw [reflect_add, reflect_C, ← pow_one X, reflect_C_mul_X_pow]
    simp [revAt_le]
    ring

private lemma coeff_one_sub_X_pow (h j : ℕ) :
    ((1 - X : ℝ[X]) ^ h).coeff j = (-1) ^ j * (h.choose j : ℝ) := by
  have e : (1 - X : ℝ[X]) ^ h =
      ∑ m ∈ range (h + 1), C ((-1) ^ m * (h.choose m : ℝ)) * X ^ m := by
    rw [sub_eq_neg_add, add_pow]
    refine sum_congr rfl fun m _ => ?_
    have : (-X : ℝ[X]) ^ m = C ((-1) ^ m) * X ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow]; simp
    rw [this, one_pow, mul_one, map_mul, ← C_eq_natCast]
    ring
  rw [e, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with hj
  · rfl
  · rw [mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

private lemma kraw_eq_coeff (n h k : ℕ) :
    kraw n h k = ((1 - X : ℝ[X]) ^ h * (1 + X) ^ (n - h)).coeff k := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, kraw]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_one_sub_X_pow, coeff_one_add_X_pow]

private lemma natDegree_lin_pow_le (a b : ℝ) (m : ℕ) : ((C a + C b * X) ^ m).natDegree ≤ m := by
  refine (natDegree_pow_le).trans ?_
  calc m * (C a + C b * X).natDegree ≤ m * 1 := Nat.mul_le_mul_left _ (natDegree_lin_le a b)
    _ = m := mul_one m

theorem kraw_symm {n h k : ℕ} (hh : h ≤ n) (hk : k ≤ n) :
    kraw n h (n - k) = (-1 : ℝ) ^ h * kraw n h k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hh
  have e1 : (1 - X : ℝ[X]) = C 1 + C (-1) * X := by simp; ring
  have e2 : (1 + X : ℝ[X]) = C 1 + C 1 * X := by simp
  have hR : reflect (h + m) ((1 - X : ℝ[X]) ^ h * (1 + X) ^ m) =
      C ((-1) ^ h) * ((1 - X : ℝ[X]) ^ h * (1 + X) ^ m) := by
    rw [e1, e2, reflect_mul _ _ (natDegree_lin_pow_le _ _ _) (natDegree_lin_pow_le _ _ _),
      reflect_lin_pow, reflect_lin_pow]
    have : (C (-1) + C 1 * X : ℝ[X]) = C (-1) * (C 1 + C (-1) * X) := by
      simp; ring
    rw [this, mul_pow, ← map_pow]
    ring
  rw [kraw_eq_coeff, kraw_eq_coeff, Nat.add_sub_cancel_left, ← revAt_le hk, ← coeff_reflect, hR,
    coeff_C_mul]


private lemma deriv_ident (h m : ℕ) :
    (1 - X ^ 2) * derivative ((1 - X : ℝ[X]) ^ h * (1 + X) ^ m) =
      (C ((m : ℝ) - h) - C ((h : ℝ) + m) * X) * ((1 - X : ℝ[X]) ^ h * (1 + X) ^ m) := by
  have d1 : (1 - X) * derivative ((1 - X : ℝ[X]) ^ h) = -(h : ℝ[X]) * (1 - X) ^ h := by
    rcases h with _ | h
    · simp
    · rw [derivative_pow, pow_succ]; simp; ring
  have d2 : (1 + X) * derivative ((1 + X : ℝ[X]) ^ m) = (m : ℝ[X]) * (1 + X) ^ m := by
    rcases m with _ | m
    · simp
    · rw [derivative_pow, pow_succ]; simp; ring
  calc (1 - X ^ 2) * derivative ((1 - X : ℝ[X]) ^ h * (1 + X) ^ m)
      = (1 + X) * ((1 - X) * derivative ((1 - X : ℝ[X]) ^ h)) * (1 + X) ^ m +
          (1 - X) * (1 - X) ^ h * ((1 + X) * derivative ((1 + X : ℝ[X]) ^ m)) := by
        rw [derivative_mul]; ring
    _ = _ := by
        rw [d1, d2]; simp only [map_sub, map_add, map_natCast]; ring

theorem kraw_rec {n h k : ℕ} (hh : h ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    ((k : ℝ) + 1) * kraw n h (k + 1) =
      ((n : ℝ) - 2 * h) * kraw n h k - ((n : ℝ) - k + 1) * kraw n h (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have H := congrArg (fun p => p.coeff (j + 1)) (deriv_ident h m)
  simp only [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', coeff_derivative, coeff_C_mul,
    mul_assoc, coeff_X_mul] at H
  simp only [kraw_eq_coeff, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  rcases j with _ | i
  · simp at H ⊢
    linarith
  · simp only [show 2 ≤ i + 1 + 1 from by omega, if_true, show i + 1 + 1 - 2 = i from by omega] at H
    push_cast at H ⊢
    linarith


private lemma coeff_one_add_CX_pow (w : ℝ) (n k : ℕ) (hk : k ≤ n) :
    ((1 + C w * X : ℝ[X]) ^ n).coeff k = (n.choose k : ℝ) * w ^ k := by
  have e : (1 + C w * X : ℝ[X]) ^ n =
      ∑ m ∈ range (n + 1), C (w ^ m * (n.choose m : ℝ)) * X ^ m := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_pow, ← map_pow, map_mul, ← C_eq_natCast]
    ring
  rw [e, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq, if_pos (mem_range.2 (by omega))]
  ring

private lemma gen_ident (n : ℕ) (w : ℝ) :
    ∑ h ∈ range (n + 1), C ((n.choose h : ℝ) * ((1 - w) ^ h * (1 + w) ^ (n - h))) *
        ((1 - X : ℝ[X]) ^ h * (1 + X) ^ (n - h)) = C (2 ^ n) * (1 + C w * X) ^ n := by
  have e : (C 2 * (1 + C w * X) : ℝ[X]) = C (1 - w) * (1 - X) + C (1 + w) * (1 + X) := by
    simp only [map_sub, map_add, map_one, map_ofNat]; ring
  rw [map_pow, ← mul_pow, e, add_pow]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_pow, mul_pow, map_mul, map_mul, map_pow, map_pow, ← C_eq_natCast]
  ring

theorem kraw_orth {n k : ℕ} (hk : k ≤ n) :
    ∑ h ∈ range (n + 1), (n.choose h : ℝ) * kraw n h k ^ 2 = 2 ^ n * (n.choose k : ℝ) := by
  set Q : ℝ[X] := ∑ h ∈ range (n + 1), C ((n.choose h : ℝ) * kraw n h k) *
    ((1 - X : ℝ[X]) ^ h * (1 + X) ^ (n - h)) with hQ
  have hQe : Q = C (2 ^ n * (n.choose k : ℝ)) * X ^ k := by
    apply Polynomial.funext
    intro w
    have H := congrArg (fun p => p.coeff k) (gen_ident n w)
    simp only [finset_sum_coeff, coeff_C_mul, coeff_one_add_CX_pow w n k hk] at H
    simp only [hQ, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_one,
      eval_X]
    simp only [← kraw_eq_coeff] at H
    rw [mul_assoc, ← H]
    refine sum_congr rfl fun h _ => ?_
    ring
  have := congrArg (fun p => p.coeff k) hQe
  simp only [hQ, finset_sum_coeff, coeff_C_mul, coeff_X_pow_self, mul_one,
    ← kraw_eq_coeff] at this
  rw [← this]
  refine sum_congr rfl fun h _ => ?_
  ring


/-! ### Decay bound

Strategy: with `u = n − 2h` and `β = 384 (1+|t|)³/(n√n)`, the bound `|Kₖ(h)| ≤ β C(n,k)` is
proved for `k ≤ n/2` by
* Region A (`8(k−1) ≤ n`): induction via the three-term recurrence, starting from the explicit
  `K₃, K₄`, using `|u| ≤ n/8`;
* Region B (`8(k−1) > n`): one term of the orthogonality relation gives
  `C(n,h) Kₖ² ≤ 2ⁿ C(n,k)`, and `C(n,h) C(n,k) ≥ 2ⁿ n³` for `n` large;
and for `k > n/2` by the symmetry `K_{n−k} = ±Kₖ`. -/

private lemma kraw_zero (n h : ℕ) : kraw n h 0 = 1 := by simp [kraw]

private lemma kraw_one {n h : ℕ} (hh : h ≤ n) : kraw n h 1 = (n : ℝ) - 2 * h := by
  simp [kraw, sum_range_succ, Nat.cast_sub hh]; ring

private lemma kraw_two {n h : ℕ} (hh : h ≤ n) (hn : 1 < n) :
    kraw n h 2 = (((n : ℝ) - 2 * h) ^ 2 - n) / 2 := by
  have := kraw_rec hh le_rfl hn
  rw [kraw_one hh, show 1 - 1 = 0 from rfl, kraw_zero] at this
  norm_num at this
  linear_combination this / 2

private lemma kraw_three {n h : ℕ} (hh : h ≤ n) (hn : 2 < n) :
    kraw n h 3 = ((n : ℝ) - 2 * h) * (((n : ℝ) - 2 * h) ^ 2 - 3 * n + 2) / 6 := by
  have := kraw_rec hh (by norm_num : 1 ≤ 2) hn
  rw [kraw_two hh (by omega), show 2 - 1 = 1 from rfl, kraw_one hh] at this
  norm_num at this
  linear_combination this / 3

private lemma kraw_four {n h : ℕ} (hh : h ≤ n) (hn : 3 < n) :
    kraw n h 4 = (((n : ℝ) - 2 * h) ^ 4 - 6 * n * ((n : ℝ) - 2 * h) ^ 2 +
      8 * ((n : ℝ) - 2 * h) ^ 2 + 3 * (n : ℝ) ^ 2 - 6 * n) / 24 := by
  have := kraw_rec hh (by norm_num : 1 ≤ 3) hn
  rw [kraw_three hh (by omega), show 3 - 1 = 2 from rfl, kraw_two hh (by omega)] at this
  norm_num at this
  linear_combination this / 4

private lemma base3 (n u : ℝ) (hn : 1 ≤ n) :
    |u * (u ^ 2 - 3 * n + 2) / 6| ≤ (1 + |u / Real.sqrt n|) ^ 3 * (n * Real.sqrt n) := by
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
  set s := Real.sqrt n
  set T := |u / s| with hT
  have hT0 : 0 ≤ T := abs_nonneg _
  have hu : |u| = T * s := by rw [hT, abs_div, abs_of_pos hs0, div_mul_cancel₀ _ hs0.ne']
  have hu2 : u ^ 2 = T ^ 2 * n := by rw [← sq_abs, hu, mul_pow, hss]
  have h1 : |u ^ 2 - 3 * n + 2| ≤ u ^ 2 + 3 * n := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg u]
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), hu]
  have hns : 0 ≤ n * s := by positivity
  calc T * s * |u ^ 2 - 3 * n + 2| / 6 ≤ T * s * (u ^ 2 + 3 * n) / 6 := by
        gcongr
    _ = (T ^ 3 + 3 * T) * (n * s) / 6 := by rw [hu2]; ring
    _ ≤ (1 + T) ^ 3 * (n * s) := by
        have : T ^ 3 + 3 * T ≤ 6 * (1 + T) ^ 3 := by nlinarith [sq_nonneg T]
        nlinarith

private lemma base4 (n u : ℝ) (hn : 1 ≤ n) :
    |(u ^ 4 - 6 * n * u ^ 2 + 8 * u ^ 2 + 3 * n ^ 2 - 6 * n) / 24| ≤
      (1 + |u / Real.sqrt n|) ^ 4 * n ^ 2 := by
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
  set s := Real.sqrt n
  set T := |u / s| with hT
  have hT0 : 0 ≤ T := abs_nonneg _
  have hu : |u| = T * s := by rw [hT, abs_div, abs_of_pos hs0, div_mul_cancel₀ _ hs0.ne']
  have hu2 : u ^ 2 = T ^ 2 * n := by rw [← sq_abs, hu, mul_pow, hss]
  have hu4 : u ^ 4 = T ^ 4 * n ^ 2 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]; ring
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have h1 : |u ^ 4 - 6 * n * u ^ 2 + 8 * u ^ 2 + 3 * n ^ 2 - 6 * n| ≤
      T ^ 4 * n ^ 2 + 6 * T ^ 2 * n ^ 2 + 8 * T ^ 2 * n + 3 * n ^ 2 + 6 * n := by
    rw [hu4, hu2, abs_le]
    have : 0 ≤ T ^ 2 * n := by positivity
    have : 0 ≤ T ^ 4 * n ^ 2 := by positivity
    constructor <;> nlinarith
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hT2 : 0 ≤ T ^ 2 := by positivity
  have h2 : T ^ 4 * n ^ 2 + 6 * T ^ 2 * n ^ 2 + 8 * T ^ 2 * n + 3 * n ^ 2 + 6 * n ≤
      (T ^ 4 + 14 * T ^ 2 + 9) * n ^ 2 := by nlinarith
  have h3 : T ^ 4 + 14 * T ^ 2 + 9 ≤ 24 * (1 + T) ^ 4 := by nlinarith [sq_nonneg T, pow_nonneg hT0 3]
  have : 0 ≤ n ^ 2 := by positivity
  nlinarith

private lemma choose_lb (n : ℕ) :
    ∀ k, 2 * k ≤ n → (n : ℝ) ^ k ≤ 2 ^ k * k.factorial * n.choose k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := choose_lb n k (by omega)
    have e : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * (n - k) := by
      have := Nat.choose_succ_right_eq n k
      rw [← Nat.cast_sub (by omega : k ≤ n)]; exact_mod_cast this
    have h2 : (n : ℝ) ≤ 2 * (n - k) := by
      have : (2 * k : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * k ≤ n)
      linarith
    rw [pow_succ, Nat.factorial_succ]; push_cast
    calc (n : ℝ) ^ k * n ≤ (2 ^ k * k.factorial * n.choose k) * (2 * (n - k)) :=
          mul_le_mul ih h2 (by positivity) (by positivity)
      _ = 2 ^ k * 2 * ((k + 1) * k.factorial) * n.choose (k + 1) := by
          linear_combination (-(2 : ℝ) ^ k * 2 * k.factorial) * e

private lemma choose3_lb {n : ℕ} (hn : 6 ≤ n) : (n : ℝ) ^ 3 ≤ 48 * n.choose 3 := by
  have := choose_lb n 3 (by omega)
  norm_num [Nat.factorial] at this; linarith

private lemma choose4_lb {n : ℕ} (hn : 8 ≤ n) : (n : ℝ) ^ 4 ≤ 384 * n.choose 4 := by
  have := choose_lb n 4 (by omega)
  norm_num [Nat.factorial] at this; linarith


private lemma stepA {n h k : ℕ} (hh : h ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) (β : ℝ) (hβ : 0 ≤ β)
    (hu : |(n : ℝ) - 2 * h| + k ≤ n - k)
    (hk : |kraw n h k| ≤ β * n.choose k) (hk' : |kraw n h (k - 1)| ≤ β * n.choose (k - 1)) :
    |kraw n h (k + 1)| ≤ β * n.choose (k + 1) := by
  have hrec := kraw_rec hh hk1 hkn
  have e1 : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * (n - k) := by
    have := Nat.choose_succ_right_eq n k
    rw [← Nat.cast_sub hkn.le]; exact_mod_cast this
  have e2 : (n.choose k : ℝ) * k = n.choose (k - 1) * (n - k + 1) := by
    have := Nat.choose_succ_right_eq n (k - 1)
    rw [Nat.sub_add_cancel hk1] at this
    have hc : ((n - (k - 1) : ℕ) : ℝ) = n - k + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hk1]; push_cast; ring
    rw [← hc]; exact_mod_cast this
  have hpos : (0 : ℝ) < k + 1 := by positivity
  have hnk : (0 : ℝ) ≤ n - k + 1 := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
    linarith
  have key : ((k : ℝ) + 1) * |kraw n h (k + 1)| ≤ ((k : ℝ) + 1) * (β * n.choose (k + 1)) := by
    calc ((k : ℝ) + 1) * |kraw n h (k + 1)| = |((k : ℝ) + 1) * kraw n h (k + 1)| := by
          rw [abs_mul, abs_of_pos hpos]
      _ = |((n : ℝ) - 2 * h) * kraw n h k - ((n : ℝ) - k + 1) * kraw n h (k - 1)| := by rw [hrec]
      _ ≤ |(n : ℝ) - 2 * h| * |kraw n h k| + ((n : ℝ) - k + 1) * |kraw n h (k - 1)| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hnk]
      _ ≤ |(n : ℝ) - 2 * h| * (β * n.choose k) + ((n : ℝ) - k + 1) * (β * n.choose (k - 1)) := by
          gcongr
      _ = β * n.choose k * (|(n : ℝ) - 2 * h| + k) := by
          linear_combination (-β) * e2
      _ ≤ β * n.choose k * (n - k) := by
          gcongr
      _ = ((k : ℝ) + 1) * (β * n.choose (k + 1)) := by
          linear_combination (-β) * e1
  exact le_of_mul_le_mul_left key hpos

private lemma regionA {n h : ℕ} (hh : h ≤ n) (β : ℝ) (hβ : 0 ≤ β)
    (hu : 8 * |(n : ℝ) - 2 * h| ≤ n)
    (h3 : |kraw n h 3| ≤ β * n.choose 3) (h4 : |kraw n h 4| ≤ β * n.choose 4) :
    ∀ m, 8 * (m + 3) ≤ n →
      |kraw n h (m + 3)| ≤ β * n.choose (m + 3) ∧ |kraw n h (m + 4)| ≤ β * n.choose (m + 4)
  | 0, _ => ⟨h3, h4⟩
  | m + 1, hm => by
    obtain ⟨ih1, ih2⟩ := regionA hh β hβ hu h3 h4 m (by omega)
    refine ⟨ih2, ?_⟩
    have hm' : (8 * (m + 4) : ℝ) ≤ n := by exact_mod_cast (by omega : 8 * (m + 4) ≤ n)
    have := stepA hh (k := m + 4) (by omega) (by omega) β hβ (by push_cast; linarith) ih2
      (by simpa using ih1)
    simpa [show m + 4 + 1 = m + 1 + 4 by ring] using this

private lemma log_facts {x : ℝ} (hx : 2 ^ 20 ≤ x) :
    Real.sqrt x * Real.log x ≤ x / 8 ∧ 1 + Real.log x ≤ Real.sqrt x := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  set q := Real.sqrt (Real.sqrt x) with hq
  have hsx : Real.sqrt x = q ^ 2 := by rw [hq, Real.sq_sqrt hs0]
  have hq32 : 32 ≤ q := by
    rw [hq, Real.le_sqrt (by norm_num) hs0, Real.le_sqrt (by norm_num) hx0]
    norm_num; linarith
  have hlog : Real.log x = 4 * Real.log q := by
    rw [hq, Real.log_sqrt hs0, Real.log_sqrt hx0]; ring
  have hlq : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hL : Real.log x ≤ Real.sqrt x / 8 := by
    rw [hlog, hsx]; nlinarith
  have hsxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  constructor
  · calc Real.sqrt x * Real.log x ≤ Real.sqrt x * (Real.sqrt x / 8) := by gcongr
      _ = x / 8 := by rw [← mul_div_assoc, hsxx]
  · have : 8 ≤ Real.sqrt x := by rw [hsx]; nlinarith
    linarith

private lemma asymp_pow : ∃ K₀ : ℕ, ∀ k ≥ K₀, 12288 * k ^ 5 * 3 ^ k ≤ 4 ^ k := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 5 (r := 3 / 4)
    (by rw [abs_of_pos] <;> norm_num)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1
    (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 12288 by norm_num)))
  refine ⟨K₀, fun k hk => ?_⟩
  have h1 := hK₀ k hk
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have e : ((3 : ℝ) / 4) ^ k * 4 ^ k = 3 ^ k := by rw [← mul_pow]; norm_num
  have : (12288 * k ^ 5 * 3 ^ k : ℝ) ≤ 4 ^ k := by
    have h2 : (k : ℝ) ^ 5 * (3 / 4) ^ k * 4 ^ k ≤ 1 / 12288 * 4 ^ k :=
      mul_le_mul_of_nonneg_right h1.le h4.le
    rw [mul_assoc, e] at h2
    linarith
  exact_mod_cast this


private lemma two_pow_le_mid (n : ℕ) : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
  rw [← Nat.sum_range_choose]
  calc ∑ m ∈ range (n + 1), n.choose m ≤ ∑ _m ∈ range (n + 1), n.choose (n / 2) :=
        sum_le_sum fun m _ => Nat.choose_le_middle m n
    _ = (n + 1) * n.choose (n / 2) := by simp

private lemma choose_descent (n : ℕ) :
    ∀ d m, m + d = n / 2 → 7 * n ≤ 16 * m → 7 ^ d * n.choose (n / 2) ≤ 9 ^ d * n.choose m
  | 0, m, hd, _ => by simp at hd; subst hd; simp
  | d + 1, m, hd, hm => by
    have ih := choose_descent n d (m + 1) (by omega) (by omega)
    have e := Nat.choose_succ_right_eq n m
    have h7 : 7 * n.choose (m + 1) ≤ 9 * n.choose m := by
      have hle : 7 * (n - m) ≤ 9 * (m + 1) := by omega
      have : 7 * n.choose (m + 1) * (m + 1) ≤ 9 * n.choose m * (m + 1) := by
        calc 7 * n.choose (m + 1) * (m + 1) = 7 * (n.choose m * (n - m)) := by
              rw [mul_assoc, e]
          _ = n.choose m * (7 * (n - m)) := by ring
          _ ≤ n.choose m * (9 * (m + 1)) := Nat.mul_le_mul_left _ hle
          _ = 9 * n.choose m * (m + 1) := by ring
      exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos m)
    calc 7 ^ (d + 1) * n.choose (n / 2) = 7 * (7 ^ d * n.choose (n / 2)) := by ring
      _ ≤ 7 * (9 ^ d * n.choose (m + 1)) := Nat.mul_le_mul_left _ ih
      _ = 9 ^ d * (7 * n.choose (m + 1)) := by ring
      _ ≤ 9 ^ d * (9 * n.choose m) := Nat.mul_le_mul_left _ h7
      _ = 9 ^ (d + 1) * n.choose m := by ring

private lemma regionB_nat {n h k : ℕ} (hh : h ≤ n) (h7 : 7 * n ≤ 16 * h) (h9 : 16 * h ≤ 9 * n)
    (hk1 : n < 8 * k) (hk2 : 2 * k ≤ n) (hK : 12288 * k ^ 5 * 3 ^ k ≤ 4 ^ k) :
    2 ^ n * n ^ 3 ≤ n.choose h * n.choose k := by
  obtain ⟨h', hh'1, hh'2, hh'3⟩ :
      ∃ h', n.choose h = n.choose h' ∧ 7 * n ≤ 16 * h' ∧ h' ≤ n / 2 := by
    by_cases hc : h ≤ n / 2
    · exact ⟨h, rfl, h7, hc⟩
    · exact ⟨n - h, (Nat.choose_symm hh).symm, by omega, by omega⟩
  set s := n / 2 - h' with hs
  have f1 := two_pow_le_mid n
  have f2 := choose_descent n s h' (by omega) hh'2
  have f3 : 4 ^ k ≤ (2 * k + 1) * n.choose k :=
    (Nat.four_pow_le_two_mul_add_one_mul_central_binom k).trans
      (Nat.mul_le_mul_left _ (Nat.choose_le_choose k hk2))
  have f4 : 9 ^ s ≤ 3 ^ k := by
    calc 9 ^ s = 3 ^ (2 * s) := by rw [pow_mul]; norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have f5 : (n + 1) * (2 * k + 1) * n ^ 3 * 3 ^ k ≤ 4 ^ k := by
    have a1 : n + 1 ≤ 8 * k := by omega
    have a2 : 2 * k + 1 ≤ 3 * k := by omega
    have a3 : n ^ 3 ≤ (8 * k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc (n + 1) * (2 * k + 1) * n ^ 3 * 3 ^ k ≤ (8 * k) * (3 * k) * (8 * k) ^ 3 * 3 ^ k := by
          gcongr
      _ = 12288 * k ^ 5 * 3 ^ k := by ring
      _ ≤ 4 ^ k := hK
  have hA : n.choose (n / 2) ≤ 3 ^ k * n.choose h := by
    calc n.choose (n / 2) ≤ 7 ^ s * n.choose (n / 2) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 9 ^ s * n.choose h' := f2
      _ ≤ 3 ^ k * n.choose h := by rw [hh'1]; exact Nat.mul_le_mul_right _ f4
  have key : 2 ^ n * n ^ 3 * 4 ^ k ≤ n.choose h * n.choose k * 4 ^ k := by
    calc 2 ^ n * n ^ 3 * 4 ^ k
        ≤ ((n + 1) * n.choose (n / 2)) * n ^ 3 * ((2 * k + 1) * n.choose k) := by gcongr
      _ ≤ ((n + 1) * (3 ^ k * n.choose h)) * n ^ 3 * ((2 * k + 1) * n.choose k) := by gcongr
      _ = ((n + 1) * (2 * k + 1) * n ^ 3 * 3 ^ k) * (n.choose h * n.choose k) := by ring
      _ ≤ 4 ^ k * (n.choose h * n.choose k) := by gcongr
      _ = n.choose h * n.choose k * 4 ^ k := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

private lemma regionB_real {n h k : ℕ} (hh : h ≤ n) (hk : k ≤ n) (hn : 1 ≤ n)
    (hnat : 2 ^ n * n ^ 3 ≤ n.choose h * n.choose k) :
    |kraw n h k| ≤ (n.choose k : ℝ) / (n * Real.sqrt n) := by
  have horth := kraw_orth (n := n) hk
  have hsingle : (n.choose h : ℝ) * kraw n h k ^ 2 ≤ 2 ^ n * n.choose k := by
    rw [← horth]
    exact single_le_sum (f := fun h => (n.choose h : ℝ) * kraw n h k ^ 2)
      (fun i _ => by positivity) (mem_range.2 (by omega))
  have hnatR : (2 : ℝ) ^ n * n ^ 3 ≤ n.choose h * n.choose k := by exact_mod_cast hnat
  have hch : (0 : ℝ) < n.choose h := by exact_mod_cast Nat.choose_pos hh
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have h1 : (n : ℝ) ^ 3 * kraw n h k ^ 2 ≤ (n.choose k : ℝ) ^ 2 := by
    have : (n.choose h : ℝ) * ((n : ℝ) ^ 3 * kraw n h k ^ 2) ≤
        (n.choose h : ℝ) * (n.choose k : ℝ) ^ 2 := by
      calc (n.choose h : ℝ) * ((n : ℝ) ^ 3 * kraw n h k ^ 2)
          = (n : ℝ) ^ 3 * ((n.choose h : ℝ) * kraw n h k ^ 2) := by ring
        _ ≤ (n : ℝ) ^ 3 * (2 ^ n * n.choose k) := by gcongr
        _ = (2 ^ n * n ^ 3) * n.choose k := by ring
        _ ≤ (n.choose h * n.choose k) * n.choose k := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hch
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [div_pow, mul_pow, hsq, le_div_iff₀ (by positivity)]
  have : kraw n h k ^ 2 * ((n : ℝ) ^ 2 * n) = (n : ℝ) ^ 3 * kraw n h k ^ 2 := by ring
  linarith

theorem kraw_decay : ∃ C N₀ : ℝ, 0 < C ∧ ∀ n h k : ℕ, N₀ ≤ n → h ≤ n → 3 ≤ k → k + 3 ≤ n →
    |(n : ℝ) - 2 * h| ≤ Real.sqrt n * Real.log n →
    |kraw n h k| ≤
      C * (1 + |((n : ℝ) - 2 * h) / Real.sqrt n|) ^ 3 / (n * Real.sqrt n) * (n.choose k : ℝ) := by
  obtain ⟨K₀, hK₀⟩ := asymp_pow
  refine ⟨384, ((2 ^ 20 + 8 * K₀ : ℕ) : ℝ), by norm_num, ?_⟩
  intro n h k hN hh hk3 hkn hu
  have hNn : 2 ^ 20 + 8 * K₀ ≤ n := by exact_mod_cast hN
  have hnR : (2 : ℝ) ^ 20 ≤ n := by exact_mod_cast (by omega : 2 ^ 20 ≤ n)
  obtain ⟨hlog1, hlog2⟩ := log_facts hnR
  set u : ℝ := (n : ℝ) - 2 * h with hu_def
  set a : ℝ := 1 + |u / Real.sqrt n| with ha_def
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hnR
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hu8 : 8 * |u| ≤ n := by linarith
  have ha1 : 1 ≤ a := by rw [ha_def]; linarith [abs_nonneg (u / Real.sqrt n)]
  have has : a ≤ Real.sqrt n := by
    have : |u / Real.sqrt n| ≤ Real.log n := by
      rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]; linarith
    linarith
  set β : ℝ := 384 * a ^ 3 / (n * Real.sqrt n) with hβ_def
  have hns : 0 < (n : ℝ) * Real.sqrt n := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hb3 : |kraw n h 3| ≤ β * n.choose 3 := by
    rw [kraw_three hh (by omega)]
    have hb := base3 (n : ℝ) u (by linarith)
    have hc := choose3_lb (n := n) (by omega)
    refine hb.trans ?_
    rw [hβ_def, div_mul_eq_mul_div, le_div_iff₀ hns]
    have e : (n : ℝ) * Real.sqrt n * (n * Real.sqrt n) = n ^ 3 := by
      rw [show (n : ℝ) * Real.sqrt n * (n * Real.sqrt n) = n * n * (Real.sqrt n * Real.sqrt n)
        by ring, hss]; ring
    rw [mul_assoc, e]
    have ha3 : 0 ≤ a ^ 3 := by positivity
    have hc0 : (0 : ℝ) ≤ n.choose 3 := by positivity
    nlinarith
  have hb4 : |kraw n h 4| ≤ β * n.choose 4 := by
    rw [kraw_four hh (by omega)]
    have hb := base4 (n : ℝ) u (by linarith)
    have hc := choose4_lb (n := n) (by omega)
    refine hb.trans ?_
    rw [hβ_def, div_mul_eq_mul_div, le_div_iff₀ hns]
    have ha3 : 0 ≤ a ^ 3 := by positivity
    have hn3 : (0 : ℝ) ≤ n ^ 3 := by positivity
    calc a ^ 4 * n ^ 2 * (n * Real.sqrt n) = a ^ 3 * (n ^ 3 * (a * Real.sqrt n)) := by ring
      _ ≤ a ^ 3 * (n ^ 3 * (Real.sqrt n * Real.sqrt n)) := by gcongr
      _ = a ^ 3 * n ^ 4 := by rw [hss]; ring
      _ ≤ a ^ 3 * (384 * n.choose 4) := by gcongr
      _ = 384 * a ^ 3 * n.choose 4 := by ring
  have hu8' : 8 * |(n : ℝ) - 2 * h| ≤ n := hu8
  have claim : ∀ k, 3 ≤ k → 2 * k ≤ n → |kraw n h k| ≤ β * n.choose k := by
    intro k hk3 hk2
    by_cases hA : 8 * (k - 1) ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rcases m with _ | m
      · exact (regionA hh β hβ0 hu8' hb3 hb4 0 (by omega)).1
      · have := (regionA hh β hβ0 hu8' hb3 hb4 m (by omega)).2
        simpa [show m + 1 + 3 = m + 4 by ring] using this
    · have hk8 : n < 8 * k := by omega
      have hKk : K₀ ≤ k := by omega
      have h7R : (7 : ℝ) * n ≤ 16 * h := by
        linarith [neg_abs_le u, le_abs_self u]
      have h9R : (16 : ℝ) * h ≤ 9 * n := by
        linarith [neg_abs_le u, le_abs_self u]
      have h7 : 7 * n ≤ 16 * h := by exact_mod_cast h7R
      have h9 : 16 * h ≤ 9 * n := by exact_mod_cast h9R
      have hB := regionB_real hh (by omega) (by omega)
        (regionB_nat hh h7 h9 hk8 hk2 (hK₀ k hKk))
      refine hB.trans ?_
      rw [hβ_def, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hns]
      have : 1 ≤ 384 * a ^ 3 := by nlinarith [one_le_pow₀ ha1 (n := 3)]
      have hc0 : (0 : ℝ) ≤ n.choose k := by positivity
      nlinarith
  by_cases hk2 : 2 * k ≤ n
  · exact claim k hk3 hk2
  · have hk' := claim (n - k) (by omega) (by omega)
    have hsym := kraw_symm (n := n) (h := h) (k := k) hh (by omega)
    have e1 : |kraw n h (n - k)| = |kraw n h k| := by
      rw [hsym, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [Nat.choose_symm (by omega : k ≤ n), e1] at hk'
    exact hk'

end SBPParity
