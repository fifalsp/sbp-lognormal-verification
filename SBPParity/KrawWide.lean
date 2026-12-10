/-
Krawtchouk decay in the wide range `|n − 2h| ≤ δn`, used for the bound on `q_n(t)` for
`log n ≤ |t| ≤ δ√n` in the proof of Lemma 3.1 (the "Moreover" part of Lemma 4.7).
-/
import SBPParity.Krawtchouk

open Finset Filter
open scoped BigOperators Classical

namespace SBPParity

/-! ### Strategy

With `u = n − 2h`, `|u| ≤ δn`, `δ = min(ε/8, 1/16)` and `β = ε u²/n² + 384/n`, the bound
`|Kₖ(h)| ≤ β C(n,k)` is proved for `k ≤ n/2` by
* Region A (`|u| + 2k ≤ n`): induction via the three-term recurrence, starting from the
  explicit `K₃, K₄`;
* Region B (`|u| + 2k > n`): one term of the orthogonality relation gives
  `C(n,h) Kₖ² ≤ 2ⁿ C(n,k)`, and `C(n,h) C(n,k) ≥ 2ⁿ n²` for `n` large, since both `h` and `k`
  are within `n/32` of `n/2`;
and for `k > n/2` by the symmetry `K_{n−k} = ±Kₖ`.

The helper lemmas below are copies (renamed with suffix `_w`) of private lemmas of
`SBPParity.Krawtchouk`, or variants of them. -/

private lemma kraw_zero_w (n h : ℕ) : kraw n h 0 = 1 := by simp [kraw]

private lemma kraw_one_w {n h : ℕ} (hh : h ≤ n) : kraw n h 1 = (n : ℝ) - 2 * h := by
  simp [kraw, sum_range_succ, Nat.cast_sub hh]; ring

private lemma kraw_two_w {n h : ℕ} (hh : h ≤ n) (hn : 1 < n) :
    kraw n h 2 = (((n : ℝ) - 2 * h) ^ 2 - n) / 2 := by
  have := kraw_rec hh le_rfl hn
  rw [kraw_one_w hh, show 1 - 1 = 0 from rfl, kraw_zero_w] at this
  norm_num at this
  linear_combination this / 2

private lemma kraw_three_w {n h : ℕ} (hh : h ≤ n) (hn : 2 < n) :
    kraw n h 3 = ((n : ℝ) - 2 * h) * (((n : ℝ) - 2 * h) ^ 2 - 3 * n + 2) / 6 := by
  have := kraw_rec hh (by norm_num : 1 ≤ 2) hn
  rw [kraw_two_w hh (by omega), show 2 - 1 = 1 from rfl, kraw_one_w hh] at this
  norm_num at this
  linear_combination this / 3

private lemma kraw_four_w {n h : ℕ} (hh : h ≤ n) (hn : 3 < n) :
    kraw n h 4 = (((n : ℝ) - 2 * h) ^ 4 - 6 * n * ((n : ℝ) - 2 * h) ^ 2 +
      8 * ((n : ℝ) - 2 * h) ^ 2 + 3 * (n : ℝ) ^ 2 - 6 * n) / 24 := by
  have := kraw_rec hh (by norm_num : 1 ≤ 3) hn
  rw [kraw_three_w hh (by omega), show 3 - 1 = 2 from rfl, kraw_two_w hh (by omega)] at this
  norm_num at this
  linear_combination this / 4

private lemma choose_lb_w (n : ℕ) :
    ∀ k, 2 * k ≤ n → (n : ℝ) ^ k ≤ 2 ^ k * k.factorial * n.choose k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := choose_lb_w n k (by omega)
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

private lemma choose3_lb_w {n : ℕ} (hn : 6 ≤ n) : (n : ℝ) ^ 3 ≤ 48 * n.choose 3 := by
  have := choose_lb_w n 3 (by omega)
  norm_num [Nat.factorial] at this; linarith

private lemma choose4_lb_w {n : ℕ} (hn : 8 ≤ n) : (n : ℝ) ^ 4 ≤ 384 * n.choose 4 := by
  have := choose_lb_w n 4 (by omega)
  norm_num [Nat.factorial] at this; linarith

/-- Base case `k = 3`. -/
private lemma base3_w {n : ℕ} (hn : 6 ≤ n) (u ε δ C : ℝ) (hε : 0 < ε) (hδε : δ ≤ ε / 8)
    (hδ : δ ≤ 1 / 16) (hC : 2 ≤ C) (hu : |u| ≤ δ * n) :
    |u * (u ^ 2 - 3 * n + 2) / 6| ≤ (ε * u ^ 2 / (n : ℝ) ^ 2 + C / n) * n.choose 3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hc := choose3_lb_w hn
  set a := |u| with ha
  have ha0 : 0 ≤ a := abs_nonneg u
  have hu2 : u ^ 2 = a ^ 2 := (sq_abs u).symm
  have h1 : |u ^ 2 - 3 * n + 2| ≤ a ^ 2 + 3 * n := by
    rw [← hu2, abs_le]; constructor <;> nlinarith [sq_nonneg u]
  have hL : |u * (u ^ 2 - 3 * n + 2) / 6| ≤ a ^ 3 / 6 + a * n / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have : a * |u ^ 2 - 3 * n + 2| ≤ a * (a ^ 2 + 3 * n) := mul_le_mul_of_nonneg_left h1 ha0
    linarith
  have hβn : (ε * u ^ 2 / (n : ℝ) ^ 2 + C / n) * (n : ℝ) ^ 3 = ε * a ^ 2 * n + C * n ^ 2 := by
    rw [hu2]; field_simp
  have h3 : a ^ 3 ≤ ε / 8 * n * a ^ 2 :=
    calc a ^ 3 = a * a ^ 2 := by ring
      _ ≤ (δ * n) * a ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg a)
      _ ≤ (ε / 8 * n) * a ^ 2 := by gcongr
      _ = ε / 8 * n * a ^ 2 := by ring
  have h4 : a * n ≤ (n : ℝ) ^ 2 / 16 :=
    calc a * n ≤ (δ * n) * n := mul_le_mul_of_nonneg_right hu hn0.le
      _ ≤ (1 / 16 * n) * n := by gcongr
      _ = (n : ℝ) ^ 2 / 16 := by ring
  have hβ0 : 0 ≤ ε * u ^ 2 / (n : ℝ) ^ 2 + C / n :=
    add_nonneg (by positivity) (div_nonneg (by linarith) hn0.le)
  have hmain : a ^ 3 / 6 + a * n / 2 ≤ (ε * u ^ 2 / (n : ℝ) ^ 2 + C / n) * ((n : ℝ) ^ 3 / 48) := by
    have e : (ε * u ^ 2 / (n : ℝ) ^ 2 + C / n) * ((n : ℝ) ^ 3 / 48) =
        (ε * a ^ 2 * n + C * n ^ 2) / 48 := by rw [← hβn]; ring
    rw [e]
    have : 2 * (n : ℝ) ^ 2 ≤ C * n ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    nlinarith
  calc |u * (u ^ 2 - 3 * n + 2) / 6| ≤ a ^ 3 / 6 + a * n / 2 := hL
    _ ≤ (ε * u ^ 2 / (n : ℝ) ^ 2 + C / n) * ((n : ℝ) ^ 3 / 48) := hmain
    _ ≤ (ε * u ^ 2 / (n : ℝ) ^ 2 + C / n) * n.choose 3 :=
        mul_le_mul_of_nonneg_left (by linarith) hβ0

/-- The numerical inequality behind the base case `k = 4` (with `a = |u|`). -/
private lemma base4_num (a n ε δ : ℝ) (ha0 : 0 ≤ a) (hn1 : 1 ≤ n) (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε / 8) (hδ : δ ≤ 1 / 16) (hu : a ≤ δ * n) :
    |a ^ 4 - 6 * n * a ^ 2 + 8 * a ^ 2 + 3 * n ^ 2 - 6 * n| ≤
      ε / 128 * n ^ 2 * a ^ 2 + 24 * n ^ 3 := by
  have hn0 : 0 ≤ n := by linarith
  have hε0 : 0 ≤ ε := by linarith
  have hn2 : 0 ≤ n ^ 2 := sq_nonneg n
  have hA2 : 0 ≤ a ^ 2 := sq_nonneg a
  have hA4 : 0 ≤ a ^ 4 := by positivity
  have hnA : 0 ≤ n * a ^ 2 := mul_nonneg hn0 hA2
  have hεnA : 0 ≤ ε * n ^ 2 * a ^ 2 := by positivity
  have ha2 : a ^ 2 ≤ δ ^ 2 * n ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ ha0 hu 2
  have hδ2 : δ ^ 2 ≤ ε / 128 := by
    have := mul_le_mul hδε hδ hδ0 (by linarith)
    rw [sq]; linarith
  have hδ2' : δ ^ 2 ≤ 1 / 256 := by
    have := mul_le_mul hδ hδ hδ0 (by norm_num)
    rw [sq]; linarith
  have ha2' : a ^ 2 ≤ n ^ 2 / 256 := by
    have := mul_le_mul_of_nonneg_right hδ2' hn2
    linarith
  have h4 : a ^ 4 ≤ ε / 128 * n ^ 2 * a ^ 2 :=
    calc a ^ 4 = a ^ 2 * a ^ 2 := by ring
      _ ≤ (δ ^ 2 * n ^ 2) * a ^ 2 := mul_le_mul_of_nonneg_right ha2 hA2
      _ ≤ (ε / 128 * n ^ 2) * a ^ 2 := by gcongr
      _ = ε / 128 * n ^ 2 * a ^ 2 := by ring
  have hn3 : n ^ 2 ≤ n ^ 3 := by
    have := mul_le_mul_of_nonneg_left hn1 hn2
    have e : n ^ 2 * n = n ^ 3 := by ring
    linarith
  have hn13 : n ≤ n ^ 2 := by
    have := mul_le_mul_of_nonneg_left hn1 hn0
    have e : n * n = n ^ 2 := by ring
    linarith
  have e1 : n * a ^ 2 ≤ n * (n ^ 2 / 256) := mul_le_mul_of_nonneg_left ha2' hn0
  have e2 : n * (n ^ 2 / 256) = n ^ 3 / 256 := by ring
  rw [abs_le]; constructor <;> linarith

/-- Base case `k = 4`. -/
private lemma base4_w {n : ℕ} (hn : 8 ≤ n) (u ε δ C : ℝ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε / 8) (hδ : δ ≤ 1 / 16) (hC : 384 ≤ C) (hu : |u| ≤ δ * n) :
    |(u ^ 4 - 6 * n * u ^ 2 + 8 * u ^ 2 + 3 * (n : ℝ) ^ 2 - 6 * n) / 24| ≤
      (ε * u ^ 2 / (n : ℝ) ^ 2 + C / n) * n.choose 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hc := choose4_lb_w hn
  have hnum := base4_num |u| n ε δ (abs_nonneg u) hn1 hδ0 hδε hδ hu
  have hu2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have hu4 : u ^ 4 = |u| ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]; ring
  rw [hu4, hu2]
  set a := |u| with ha
  clear_value a
  have hβn : (ε * a ^ 2 / (n : ℝ) ^ 2 + C / n) * (n : ℝ) ^ 4 =
      ε * a ^ 2 * n ^ 2 + C * n ^ 3 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_mul_eq_mul_div,
      div_eq_iff (by positivity)]
    ring
  have hβ0 : 0 ≤ ε * a ^ 2 / (n : ℝ) ^ 2 + C / n :=
    add_nonneg (by positivity) (div_nonneg (by linarith) hn0.le)
  have hL : |(a ^ 4 - 6 * n * a ^ 2 + 8 * a ^ 2 + 3 * (n : ℝ) ^ 2 - 6 * n) / 24| ≤
      (ε / 128 * (n : ℝ) ^ 2 * a ^ 2 + 24 * (n : ℝ) ^ 3) / 24 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    exact div_le_div_of_nonneg_right hnum (by norm_num)
  have hmain : (ε / 128 * (n : ℝ) ^ 2 * a ^ 2 + 24 * (n : ℝ) ^ 3) / 24 ≤
      (ε * a ^ 2 / (n : ℝ) ^ 2 + C / n) * ((n : ℝ) ^ 4 / 384) := by
    have e : (ε * a ^ 2 / (n : ℝ) ^ 2 + C / n) * ((n : ℝ) ^ 4 / 384) =
        (ε * a ^ 2 * n ^ 2 + C * n ^ 3) / 384 := by rw [← hβn]; ring
    rw [e]
    have : 384 * (n : ℝ) ^ 3 ≤ C * n ^ 3 := mul_le_mul_of_nonneg_right hC (by positivity)
    have : 0 ≤ ε * a ^ 2 * (n : ℝ) ^ 2 := by positivity
    linarith
  calc _ ≤ _ := hL
    _ ≤ (ε * a ^ 2 / (n : ℝ) ^ 2 + C / n) * ((n : ℝ) ^ 4 / 384) := hmain
    _ ≤ (ε * a ^ 2 / (n : ℝ) ^ 2 + C / n) * n.choose 4 :=
        mul_le_mul_of_nonneg_left (by linarith) hβ0

private lemma stepA_w {n h k : ℕ} (hh : h ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) (β : ℝ) (hβ : 0 ≤ β)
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

/-- Region A: induction from `(K₃, K₄)` as long as `|u| + 2k ≤ n`. -/
private lemma regionA_w {n h : ℕ} (hh : h ≤ n) (β : ℝ) (hβ : 0 ≤ β)
    (h3 : |kraw n h 3| ≤ β * n.choose 3) (h4 : |kraw n h 4| ≤ β * n.choose 4) :
    ∀ m : ℕ, |(n : ℝ) - 2 * h| + 2 * ((m : ℝ) + 3) ≤ n →
      |kraw n h (m + 3)| ≤ β * n.choose (m + 3) ∧ |kraw n h (m + 4)| ≤ β * n.choose (m + 4)
  | 0, _ => ⟨h3, h4⟩
  | m + 1, hm => by
    have hm' : |(n : ℝ) - 2 * h| + 2 * ((m : ℝ) + 4) ≤ n := by push_cast at hm; linarith
    obtain ⟨ih1, ih2⟩ := regionA_w hh β hβ h3 h4 m (by linarith)
    refine ⟨ih2, ?_⟩
    have hmn : 2 * (m + 4) ≤ n := by
      have : ((2 * (m + 4) : ℕ) : ℝ) ≤ n := by
        push_cast; linarith [abs_nonneg ((n : ℝ) - 2 * h)]
      exact_mod_cast this
    have := stepA_w hh (k := m + 4) (by omega) (by omega) β hβ (by push_cast; linarith) ih2
      (by simpa using ih1)
    simpa [show m + 4 + 1 = m + 1 + 4 by ring] using this

private lemma two_pow_le_mid_w (n : ℕ) : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
  rw [← Nat.sum_range_choose]
  calc ∑ m ∈ range (n + 1), n.choose m ≤ ∑ _m ∈ range (n + 1), n.choose (n / 2) :=
        sum_le_sum fun m _ => Nat.choose_le_middle m n
    _ = (n + 1) * n.choose (n / 2) := by simp

private lemma choose_descent_w (n : ℕ) :
    ∀ d m, m + d = n / 2 → 7 * n ≤ 16 * m → 7 ^ d * n.choose (n / 2) ≤ 9 ^ d * n.choose m
  | 0, m, hd, _ => by simp at hd; subst hd; simp
  | d + 1, m, hd, hm => by
    have ih := choose_descent_w n d (m + 1) (by omega) (by omega)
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

/-- `(n+1)² n² 9ˢ ≤ 2ⁿ` for `16 s ≤ n` and `n` large. -/
private lemma asymp_w : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 16 * s ≤ n →
    (n + 1) ^ 2 * n ^ 2 * 9 ^ s ≤ 2 ^ n := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := 1 / 2)
    (by rw [abs_of_pos] <;> norm_num)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 81 by norm_num)))
  have hM' : ∀ m ≥ M, 81 * m ^ 4 ≤ 2 ^ m := by
    intro m hm
    have h1 := hM m hm
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    have e : ((1 : ℝ) / 2) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
    have : (81 * m ^ 4 : ℝ) ≤ 2 ^ m := by
      have h3 : (m : ℝ) ^ 4 * (1 / 2) ^ m * 2 ^ m ≤ 1 / 81 * 2 ^ m :=
        mul_le_mul_of_nonneg_right h1.le h2.le
      rw [mul_assoc, e] at h3
      linarith
    exact_mod_cast this
  refine ⟨2 * M + 2, fun n s hn hs => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 * s := ⟨n - 4 * s, by omega⟩
  have hm : M ≤ m := by omega
  have hnm1 : m + 4 * s + 1 ≤ 3 * m := by omega
  have hnm2 : m + 4 * s ≤ 3 * m := by omega
  calc (m + 4 * s + 1) ^ 2 * (m + 4 * s) ^ 2 * 9 ^ s ≤ (3 * m) ^ 2 * (3 * m) ^ 2 * 16 ^ s := by
        gcongr; omega
    _ = 81 * m ^ 4 * 2 ^ (4 * s) := by rw [pow_mul]; ring
    _ ≤ 2 ^ m * 2 ^ (4 * s) := by gcongr; exact hM' m hm
    _ = 2 ^ (m + 4 * s) := by rw [pow_add]

/-- Region B, combinatorial part: `C(n,h) C(n,k) ≥ 2ⁿ n²` when `h, k` are near `n/2`. -/
private lemma regionB_nat_w {n h k : ℕ} (hh : h ≤ n) (h15 : 15 * n ≤ 32 * h)
    (h17 : 32 * h ≤ 17 * n) (hk1 : 15 * n < 32 * k) (hk2 : 2 * k ≤ n)
    (hK : ∀ s, 16 * s ≤ n → (n + 1) ^ 2 * n ^ 2 * 9 ^ s ≤ 2 ^ n) :
    2 ^ n * n ^ 2 ≤ n.choose h * n.choose k := by
  obtain ⟨h', hh'1, hh'2, hh'3⟩ :
      ∃ h', n.choose h = n.choose h' ∧ 15 * n ≤ 32 * h' ∧ h' ≤ n / 2 := by
    by_cases hc : h ≤ n / 2
    · exact ⟨h, rfl, h15, hc⟩
    · exact ⟨n - h, (Nat.choose_symm hh).symm, by omega, by omega⟩
  have f1 := two_pow_le_mid_w n
  have f2 := choose_descent_w n (n / 2 - h') h' (by omega) (by omega)
  have f3 := choose_descent_w n (n / 2 - k) k (by omega) (by omega)
  have hA : n.choose (n / 2) ≤ 9 ^ (n / 2 - h') * n.choose h := by
    calc n.choose (n / 2) ≤ 7 ^ (n / 2 - h') * n.choose (n / 2) :=
          Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 9 ^ (n / 2 - h') * n.choose h' := f2
      _ = 9 ^ (n / 2 - h') * n.choose h := by rw [hh'1]
  have hB : n.choose (n / 2) ≤ 9 ^ (n / 2 - k) * n.choose k :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans f3
  have hK' := hK (n / 2 - h' + (n / 2 - k)) (by omega)
  have key : 2 ^ n * n ^ 2 * 2 ^ n ≤ n.choose h * n.choose k * 2 ^ n := by
    calc 2 ^ n * n ^ 2 * 2 ^ n
        ≤ ((n + 1) * n.choose (n / 2)) * n ^ 2 * ((n + 1) * n.choose (n / 2)) := by gcongr
      _ ≤ ((n + 1) * (9 ^ (n / 2 - h') * n.choose h)) * n ^ 2 *
            ((n + 1) * (9 ^ (n / 2 - k) * n.choose k)) := by gcongr
      _ = ((n + 1) ^ 2 * n ^ 2 * 9 ^ (n / 2 - h' + (n / 2 - k))) *
            (n.choose h * n.choose k) := by rw [pow_add]; ring
      _ ≤ 2 ^ n * (n.choose h * n.choose k) := by gcongr
      _ = n.choose h * n.choose k * 2 ^ n := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- Region B, analytic part: orthogonality turns the combinatorial bound into `|Kₖ| ≤ C(n,k)/n`. -/
private lemma regionB_real_w {n h k : ℕ} (hh : h ≤ n) (hk : k ≤ n) (hn : 1 ≤ n)
    (hnat : 2 ^ n * n ^ 2 ≤ n.choose h * n.choose k) :
    |kraw n h k| ≤ (n.choose k : ℝ) / n := by
  have horth := kraw_orth (n := n) hk
  have hsingle : (n.choose h : ℝ) * kraw n h k ^ 2 ≤ 2 ^ n * n.choose k := by
    rw [← horth]
    exact single_le_sum (f := fun h => (n.choose h : ℝ) * kraw n h k ^ 2)
      (fun i _ => by positivity) (mem_range.2 (by omega))
  have hnatR : (2 : ℝ) ^ n * n ^ 2 ≤ n.choose h * n.choose k := by exact_mod_cast hnat
  have hch : (0 : ℝ) < n.choose h := by exact_mod_cast Nat.choose_pos hh
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ 2 * kraw n h k ^ 2 ≤ (n.choose k : ℝ) ^ 2 := by
    have : (n.choose h : ℝ) * ((n : ℝ) ^ 2 * kraw n h k ^ 2) ≤
        (n.choose h : ℝ) * (n.choose k : ℝ) ^ 2 := by
      calc (n.choose h : ℝ) * ((n : ℝ) ^ 2 * kraw n h k ^ 2)
          = (n : ℝ) ^ 2 * ((n.choose h : ℝ) * kraw n h k ^ 2) := by ring
        _ ≤ (n : ℝ) ^ 2 * (2 ^ n * n.choose k) := by gcongr
        _ = (2 ^ n * n ^ 2) * n.choose k := by ring
        _ ≤ (n.choose h * n.choose k) * n.choose k := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hch
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith

theorem kraw_decay_wide : ∀ ε > 0, ∃ δ > 0, ∃ C N₀ : ℝ, ∀ n h k : ℕ, N₀ ≤ n → h ≤ n → 3 ≤ k →
    k + 3 ≤ n → |(n : ℝ) - 2 * h| ≤ δ * n →
    |kraw n h k| ≤ (ε * ((n : ℝ) - 2 * h) ^ 2 / (n : ℝ) ^ 2 + C / n) * (n.choose k : ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := asymp_w
  refine ⟨min (ε / 8) (1 / 16), by positivity, 384, ((N + 8 : ℕ) : ℝ), ?_⟩
  intro n h k hN0 hh hk3 hkn hu
  have hn8 : N + 8 ≤ n := by exact_mod_cast hN0
  have hδ1 : min (ε / 8) (1 / 16) ≤ ε / 8 := min_le_left _ _
  have hδ2 : min (ε / 8) (1 / 16) ≤ 1 / 16 := min_le_right _ _
  have hδ0 : 0 ≤ min (ε / 8) (1 / 16) := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb3 : |kraw n h 3| ≤
      (ε * ((n : ℝ) - 2 * h) ^ 2 / (n : ℝ) ^ 2 + 384 / n) * n.choose 3 := by
    rw [kraw_three_w hh (by omega)]
    exact base3_w (by omega) _ ε _ 384 hε hδ1 hδ2 (by norm_num) hu
  have hb4 : |kraw n h 4| ≤
      (ε * ((n : ℝ) - 2 * h) ^ 2 / (n : ℝ) ^ 2 + 384 / n) * n.choose 4 := by
    rw [kraw_four_w hh (by omega)]
    exact base4_w (by omega) _ ε _ 384 hε hδ0 hδ1 hδ2 le_rfl hu
  set u : ℝ := (n : ℝ) - 2 * h with hu_def
  set β : ℝ := ε * u ^ 2 / (n : ℝ) ^ 2 + 384 / n with hβ_def
  have hβ0 : 0 ≤ β := by positivity
  have hu16 : 16 * |u| ≤ n := by
    have : min (ε / 8) (1 / 16) * (n : ℝ) ≤ 1 / 16 * n := mul_le_mul_of_nonneg_right hδ2 hn0.le
    linarith
  have claim : ∀ k, 3 ≤ k → 2 * k ≤ n → |kraw n h k| ≤ β * n.choose k := by
    intro k hk3 hk2
    by_cases hA : |u| + 2 * (k : ℝ) ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      exact (regionA_w hh β hβ0 hb3 hb4 m (by push_cast at hA; linarith)).1
    · push_neg at hA
      have h15R : (15 : ℝ) * n ≤ 32 * h := by linarith [le_abs_self u, neg_abs_le u]
      have h17R : (32 : ℝ) * h ≤ 17 * n := by linarith [le_abs_self u, neg_abs_le u]
      have hk1R : (15 : ℝ) * n < 32 * k := by linarith
      have h15 : 15 * n ≤ 32 * h := by exact_mod_cast h15R
      have h17 : 32 * h ≤ 17 * n := by exact_mod_cast h17R
      have hk1 : 15 * n < 32 * k := by exact_mod_cast hk1R
      have hB := regionB_real_w hh (by omega) (by omega)
        (regionB_nat_w hh h15 h17 hk1 hk2 (fun s hs => hN n s (by omega) hs))
      refine hB.trans ?_
      have h1n : 1 / (n : ℝ) ≤ β := by
        have : 0 ≤ ε * u ^ 2 / (n : ℝ) ^ 2 := by positivity
        have : 1 / (n : ℝ) ≤ 384 / n := by gcongr; norm_num
        linarith
      have hc0 : (0 : ℝ) ≤ n.choose k := by positivity
      calc (n.choose k : ℝ) / n = 1 / (n : ℝ) * n.choose k := by ring
        _ ≤ β * n.choose k := by gcongr
  by_cases hk2 : 2 * k ≤ n
  · exact claim k hk3 hk2
  · have hk' := claim (n - k) (by omega) (by omega)
    have hsym := kraw_symm (n := n) (h := h) (k := k) hh (by omega)
    have e1 : |kraw n h (n - k)| = |kraw n h k| := by
      rw [hsym, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [Nat.choose_symm (by omega : k ≤ n), e1] at hk'
    exact hk'

end SBPParity
