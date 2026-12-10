/-
Lemma 4.7 (`l:pair`) of the revised paper. Here `h` is the Hamming distance of `X₁, X₂`
and `t = (n − 2h)/√n`, so that `⟨X₁, X₂⟩ = t√n`. The only classical input is the
de Moivre–Laplace limit `P_{κ,n} → P_κ > 0`, used to keep `P_{κ,n}` away from `0`.
-/
import SBPParity.PairExact
import SBPParity.Krawtchouk
import SBPParity.AltSum
import SBPParity.KrawWide

open Finset Filter Topology
open scoped BigOperators Classical

namespace SBPParity

/-! ### Elementary facts -/

private lemma hamming_le {n : ℕ} (x y : SignVec n) : hamming x y ≤ n := by
  unfold hamming
  calc _ ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

private lemma Pn_nonneg' (n : ℕ) (c : ℝ) : 0 ≤ Pn n c := by
  unfold Pn; positivity

private lemma Pn_le_one' (n : ℕ) (c : ℝ) : Pn n c ≤ 1 := by
  unfold Pn
  rw [div_le_one (by positivity)]
  have : (window n c).card ≤ 2 ^ n := by
    calc (window n c).card ≤ (univ : Finset (SignVec n)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp [Fintype.card_pi, Fintype.card_units_int]
  exact_mod_cast this

private lemma mu2_nonneg (n : ℕ) (c : ℝ) : 0 ≤ mu2 n c := by
  unfold mu2
  apply div_nonneg
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · positivity

private lemma mu2_le (κ : ℝ) (n : ℕ) : mu2 n (κ * Real.sqrt n) ≤ κ ^ 2 := by
  unfold mu2
  set W := window n (κ * Real.sqrt n) with hW
  by_cases hd : (n : ℝ) * (W.card : ℝ) = 0
  · rw [hd, div_zero]; positivity
  have hpos : 0 < (n : ℝ) * (W.card : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hd)
  rw [div_le_iff₀ hpos]
  have hb : ∀ ε ∈ W, sumS ε ^ 2 ≤ κ ^ 2 * n := by
    intro ε hε
    rw [hW, window, mem_filter] at hε
    have h1 : |sumS ε| ^ 2 ≤ (κ * Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hε.2 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1
    exact h1
  calc ∑ ε ∈ W, sumS ε ^ 2 ≤ ∑ ε ∈ W, κ ^ 2 * n := sum_le_sum hb
    _ = κ ^ 2 * ((n : ℝ) * (W.card : ℝ)) := by rw [sum_const, nsmul_eq_mul]; ring

private lemma one_sub_mu2_sq_le (κ : ℝ) (n : ℕ) :
    (1 - mu2 n (κ * Real.sqrt n)) ^ 2 ≤ (1 + κ ^ 2) ^ 2 := by
  have h0 := mu2_nonneg n (κ * Real.sqrt n)
  have h1 := mu2_le κ n
  apply sq_le_sq' <;> nlinarith [sq_nonneg κ]

private lemma log_ge_one {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private lemma log_pow_four_le {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 4 ≤ 4096 * Real.sqrt x := by
  have h1 := Real.log_le_rpow_div (by linarith : (0:ℝ) ≤ x) (by norm_num : (0:ℝ) < 1 / 8)
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h4 : (x ^ (1 / 8 : ℝ)) ^ 4 = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  calc Real.log x ^ 4 ≤ (x ^ (1 / 8 : ℝ) / (1 / 8)) ^ 4 := pow_le_pow_left₀ h0 h1 4
    _ = 4096 * (x ^ (1 / 8 : ℝ)) ^ 4 := by ring
    _ = 4096 * Real.sqrt x := by rw [h4]

/-- Split the sum over levels `0..n` into the special levels and the middle range. -/
private lemma sum_split (g : ℕ → ℝ) {n : ℕ} (hn : 6 ≤ n) :
    ∑ k ∈ range (n + 1), g k = g 0 + g 1 + g 2 + ∑ k ∈ Ico 3 (n - 2), g k
      + g (n - 2) + g (n - 1) + g n := by
  rw [range_eq_Ico, ← sum_Ico_consecutive g (show 0 ≤ n - 2 by omega) (show n - 2 ≤ n + 1 by omega),
    ← sum_Ico_consecutive g (show 0 ≤ 3 by omega) (show 3 ≤ n - 2 by omega)]
  have e1 : ∑ k ∈ Ico 0 3, g k = g 0 + g 1 + g 2 := by
    rw [← range_eq_Ico]; simp [sum_range_succ]
  have e2 : ∑ k ∈ Ico (n - 2) (n + 1), g k = g (n - 2) + g (n - 1) + g n := by
    rw [sum_Ico_eq_sum_range, show n + 1 - (n - 2) = 3 by omega]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rw [show n - 2 + 0 = n - 2 by omega, show n - 2 + 1 = n - 1 by omega,
      show n - 2 + 2 = n by omega]
  rw [e1, e2]; ring


/-! ### The Walsh expansions, split into special levels and the middle range -/

private lemma kraw_n {n h : ℕ} (hh : h ≤ n) : kraw n h n = (-1 : ℝ) ^ h := by
  have := kraw_symm hh (Nat.zero_le n)
  rwa [Nat.sub_zero, kraw_zero, mul_one] at this

private lemma q2_split {n : ℕ} (c : ℝ) (x y : SignVec n) (hn : 6 ≤ n) :
    q2 c x y = Pn n c ^ 2 + fk n c 2 ^ 2 * kraw n (hamming x y) 2
      + ∑ k ∈ Ico 3 (n - 2), fk n c k ^ 2 * kraw n (hamming x y) k
      + (-1 : ℝ) ^ hamming x y * (fk n c (n - 2) ^ 2 * kraw n (hamming x y) 2)
      + (-1 : ℝ) ^ hamming x y * (fk n c (n - 1) ^ 2 * kraw n (hamming x y) 1)
      + (-1 : ℝ) ^ hamming x y * dn n c ^ 2 := by
  have hh := hamming_le x y
  rw [q2_walsh, sum_split _ hn, fk_zero, fk_self, fk_odd c odd_one (by omega), kraw_zero,
    kraw_n hh, kraw_symm hh (show 2 ≤ n by omega), kraw_symm hh (show 1 ≤ n by omega)]
  ring

private lemma q2par_split {n : ℕ} (c : ℝ) (x y : SignVec n) (hn : 6 ≤ n) :
    q2par c x y = (1 + (-1 : ℝ) ^ hamming x y) * (Pn n c * dn n c)
      + (1 + (-1 : ℝ) ^ hamming x y) * (fk n c (n - 2) * fk n c 2 * kraw n (hamming x y) 2)
      + ∑ k ∈ Ico 3 (n - 2), fk n c (n - k) * fk n c k * kraw n (hamming x y) k := by
  have hh := hamming_le x y
  rw [q2par_walsh, sum_split _ hn, Nat.sub_zero, Nat.sub_self, show n - (n - 2) = 2 by omega,
    show n - (n - 1) = 1 by omega, fk_zero, fk_self, fk_odd c odd_one (by omega), kraw_zero,
    kraw_n hh, kraw_symm hh (show 2 ≤ n by omega), kraw_symm hh (show 1 ≤ n by omega)]
  ring

/-- The middle range of the Walsh expansion of `q2`. -/
private lemma mid_sq_bound {n h : ℕ} (c B : ℝ) (hB : 0 ≤ B)
    (hK : ∀ k, 3 ≤ k → k + 3 ≤ n → |kraw n h k| ≤ B * (n.choose k : ℝ)) :
    |∑ k ∈ Ico 3 (n - 2), fk n c k ^ 2 * kraw n h k| ≤ B * Pn n c := by
  calc |∑ k ∈ Ico 3 (n - 2), fk n c k ^ 2 * kraw n h k|
      ≤ ∑ k ∈ Ico 3 (n - 2), |fk n c k ^ 2 * kraw n h k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Ico 3 (n - 2), B * ((n.choose k : ℝ) * fk n c k ^ 2) := by
        apply sum_le_sum; intro k hk; rw [mem_Ico] at hk
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have := hK k hk.1 (by omega)
        calc fk n c k ^ 2 * |kraw n h k| ≤ fk n c k ^ 2 * (B * (n.choose k : ℝ)) :=
              mul_le_mul_of_nonneg_left this (sq_nonneg _)
          _ = B * ((n.choose k : ℝ) * fk n c k ^ 2) := by ring
    _ = B * ∑ k ∈ Ico 3 (n - 2), (n.choose k : ℝ) * fk n c k ^ 2 := by rw [mul_sum]
    _ ≤ B * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * fk n c k ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
        · intro k _ _; positivity
    _ = B * Pn n c := by rw [sum_choose_fk_sq]

private lemma sum_choose_fk_sq_reflect (n : ℕ) (c : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * fk n c (n - k) ^ 2 = Pn n c := by
  have e : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * fk n c (n - k) ^ 2
      = ∑ k ∈ range (n + 1), (n.choose (n - k) : ℝ) * fk n c (n - k) ^ 2 := by
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.choose_symm (by simp only [mem_range] at hk; omega)]
  have := sum_range_reflect (fun j => (n.choose j : ℝ) * fk n c j ^ 2) (n + 1)
  simp only [Nat.add_sub_cancel] at this
  rw [e, this, sum_choose_fk_sq]

/-- The middle range of the Walsh expansion of `q2par`. -/
private lemma mid_par_bound {n h : ℕ} (c B : ℝ) (hB : 0 ≤ B)
    (hK : ∀ k, 3 ≤ k → k + 3 ≤ n → |kraw n h k| ≤ B * (n.choose k : ℝ)) :
    |∑ k ∈ Ico 3 (n - 2), fk n c (n - k) * fk n c k * kraw n h k| ≤ B * Pn n c := by
  have hsub : Ico 3 (n - 2) ⊆ range (n + 1) := by
    intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
  have hA : ∑ k ∈ Ico 3 (n - 2), (n.choose k : ℝ) * fk n c (n - k) ^ 2 ≤ Pn n c := by
    rw [← sum_choose_fk_sq_reflect n c]
    exact sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
  have hB' : ∑ k ∈ Ico 3 (n - 2), (n.choose k : ℝ) * fk n c k ^ 2 ≤ Pn n c := by
    rw [← sum_choose_fk_sq n c]
    exact sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
  calc |∑ k ∈ Ico 3 (n - 2), fk n c (n - k) * fk n c k * kraw n h k|
      ≤ ∑ k ∈ Ico 3 (n - 2), |fk n c (n - k) * fk n c k * kraw n h k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Ico 3 (n - 2), B / 2 * ((n.choose k : ℝ) * fk n c (n - k) ^ 2
          + (n.choose k : ℝ) * fk n c k ^ 2) := by
        apply sum_le_sum; intro k hk; rw [mem_Ico] at hk
        rw [abs_mul, abs_mul]
        have h1 := hK k hk.1 (by omega)
        have h2 : 2 * (|fk n c (n - k)| * |fk n c k|) ≤ fk n c (n - k) ^ 2 + fk n c k ^ 2 := by
          nlinarith [sq_nonneg (|fk n c (n - k)| - |fk n c k|), sq_abs (fk n c (n - k)),
            sq_abs (fk n c k)]
        have hc : (0 : ℝ) ≤ n.choose k := by positivity
        have hp : 0 ≤ |fk n c (n - k)| * |fk n c k| := by positivity
        calc |fk n c (n - k)| * |fk n c k| * |kraw n h k|
            ≤ |fk n c (n - k)| * |fk n c k| * (B * (n.choose k : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 hp
          _ = B / 2 * (n.choose k : ℝ) * (2 * (|fk n c (n - k)| * |fk n c k|)) := by ring
          _ ≤ B / 2 * (n.choose k : ℝ) * (fk n c (n - k) ^ 2 + fk n c k ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
    _ = B / 2 * (∑ k ∈ Ico 3 (n - 2), (n.choose k : ℝ) * fk n c (n - k) ^ 2
          + ∑ k ∈ Ico 3 (n - 2), (n.choose k : ℝ) * fk n c k ^ 2) := by
        rw [← sum_add_distrib, mul_sum]
    _ ≤ B / 2 * (Pn n c + Pn n c) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = B * Pn n c := by ring


/-! ### Bounds on the special Walsh levels -/

private lemma fk_sub_one_bound {κ : ℝ} (hκ : 0 < κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → |fk n (κ * Real.sqrt n) (n - 1)| ≤ A / n := by
  obtain ⟨A, hA⟩ := alt_sum_one hκ
  refine ⟨|A|, abs_nonneg _, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := fk_sub_one (κ * Real.sqrt n) hn
  have h2 : |fk n (κ * Real.sqrt n) (n - 1)| * n ≤ |A| := by
    calc |fk n (κ * Real.sqrt n) (n - 1)| * n = |fk n (κ * Real.sqrt n) (n - 1) * n| := by
          rw [abs_mul, abs_of_pos hn0]
      _ ≤ A := by rw [h]; exact hA n hn
      _ ≤ |A| := le_abs_self A
  rwa [le_div_iff₀ hn0]

private lemma fk_sub_two_bound {κ : ℝ} (hκ : 0 < κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 2 ≤ n →
      |fk n (κ * Real.sqrt n) (n - 2)| ≤ A * Real.sqrt n / (n : ℝ) ^ 2 := by
  obtain ⟨A, hA⟩ := alt_sum_two hκ
  refine ⟨2 * |A|, by positivity, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h := fk_sub_two (κ * Real.sqrt n) hn
  have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have h2 : |fk n (κ * Real.sqrt n) (n - 2)| * ((n : ℝ) * ((n : ℝ) - 1)) ≤ |A| * Real.sqrt n := by
    calc |fk n (κ * Real.sqrt n) (n - 2)| * ((n : ℝ) * ((n : ℝ) - 1))
        = |fk n (κ * Real.sqrt n) (n - 2) * ((n : ℝ) * ((n : ℝ) - 1))| := by
          rw [abs_mul, abs_of_pos (show (0:ℝ) < n * (n - 1) by nlinarith)]
      _ ≤ A * Real.sqrt n := by rw [h]; exact hA n (by omega)
      _ ≤ |A| * Real.sqrt n := mul_le_mul_of_nonneg_right (le_abs_self A) hs
  rw [le_div_iff₀ (by positivity)]
  have hf := abs_nonneg (fk n (κ * Real.sqrt n) (n - 2))
  have h3 : |fk n (κ * Real.sqrt n) (n - 2)| * (n : ℝ) ^ 2
      ≤ |fk n (κ * Real.sqrt n) (n - 2)| * (2 * ((n : ℝ) * ((n : ℝ) - 1))) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hf
  linarith

private lemma fk_two_eq {κ : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    fk n (κ * Real.sqrt n) 2 =
      Pn n (κ * Real.sqrt n) * (mu2 n (κ * Real.sqrt n) - 1) / ((n : ℝ) - 1) :=
  fk_two _ hn

private lemma fk_two_bound (κ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    |fk n (κ * Real.sqrt n) 2| ≤ 2 * (1 + κ ^ 2) / n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [fk_two_eq hn]
  have hP0 := Pn_nonneg' n (κ * Real.sqrt n)
  have hP1 := Pn_le_one' n (κ * Real.sqrt n)
  have hm0 := mu2_nonneg n (κ * Real.sqrt n)
  have hm1 := mu2_le κ n
  have hab : |mu2 n (κ * Real.sqrt n) - 1| ≤ 1 + κ ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg κ]
  rw [abs_div, abs_mul, abs_of_nonneg hP0, abs_of_pos (by linarith : (0:ℝ) < n - 1),
    div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : Pn n (κ * Real.sqrt n) * |mu2 n (κ * Real.sqrt n) - 1| ≤ 1 + κ ^ 2 := by
    calc _ ≤ 1 * (1 + κ ^ 2) := mul_le_mul hP1 hab (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 : 0 ≤ Pn n (κ * Real.sqrt n) * |mu2 n (κ * Real.sqrt n) - 1| := by positivity
  nlinarith [sq_nonneg κ]

/-! ### Real-variable error estimates -/

private lemma inv_sq_le {n s : ℝ} (hs0 : 0 < s) (hsn : s ≤ n) : 1 / n ^ 2 ≤ 1 / (n * s) := by
  have hn0 : 0 < n := lt_of_lt_of_le hs0 hsn
  apply one_div_le_one_div_of_le (by positivity)
  rw [sq]; exact mul_le_mul_of_nonneg_left hsn hn0.le

private lemma E1_bd {n s L P μ u M : ℝ} (hn : 2 ≤ n) (hs0 : 0 < s) (hs : s ^ 2 = n)
    (hsn : s ≤ n) (hL : 1 ≤ L) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hM : (1 - μ) ^ 2 ≤ M)
    (hu : u ^ 2 ≤ L ^ 2 * n) :
    |(P * (μ - 1) / (n - 1)) ^ 2 * ((u ^ 2 - n) / 2)
        - P ^ 2 * (((u / s) ^ 2 - 1) * (1 - μ) ^ 2 / (2 * n))| ≤ 8 * M * (L ^ 4 / (n * s)) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hM0 : 0 ≤ M := le_trans (sq_nonneg _) hM
  set D := 1 / (n - 1) ^ 2 - 1 / n ^ 2 with hDdef
  have hD0 : 0 ≤ D := by
    rw [hDdef, sub_nonneg]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hD : D ≤ 8 / n ^ 3 := by
    rw [hDdef, div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [sq_nonneg (n - 2), pow_pos hn0 2, pow_pos hn0 3, pow_pos hn0 4]
  have hid : (P * (μ - 1) / (n - 1)) ^ 2 * ((u ^ 2 - n) / 2)
      - P ^ 2 * (((u / s) ^ 2 - 1) * (1 - μ) ^ 2 / (2 * n))
      = (P ^ 2 * (1 - μ) ^ 2 * D / 2) * (u ^ 2 - n) := by
    rw [hDdef, div_pow u s, hs]
    field_simp
    ring
  rw [hid]
  have habs : |u ^ 2 - n| ≤ n * (1 + L ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg u]
  have hPM : P ^ 2 * (1 - μ) ^ 2 ≤ M := by
    have : P ^ 2 ≤ 1 := by nlinarith
    calc P ^ 2 * (1 - μ) ^ 2 ≤ 1 * (1 - μ) ^ 2 :=
          mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ ≤ M := by rw [one_mul]; exact hM
  have hL2 : 1 + L ^ 2 ≤ 2 * L ^ 4 := by nlinarith [sq_nonneg (L ^ 2 - 1), sq_nonneg L]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc P ^ 2 * (1 - μ) ^ 2 * D / 2 * |u ^ 2 - n| ≤ M * (8 / n ^ 3) / 2 * (n * (1 + L ^ 2)) := by
        apply mul_le_mul _ habs (abs_nonneg _) (by positivity)
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul hPM hD hD0 hM0
    _ = 4 * M * ((1 + L ^ 2) / n ^ 2) := by field_simp; ring
    _ ≤ 4 * M * (2 * L ^ 4 / n ^ 2) := by gcongr
    _ = 8 * M * L ^ 4 * (1 / n ^ 2) := by ring
    _ ≤ 8 * M * L ^ 4 * (1 / (n * s)) := by
        apply mul_le_mul_of_nonneg_left (inv_sq_le hs0 hsn); positivity
    _ = 8 * M * (L ^ 4 / (n * s)) := by ring

private lemma E2_bd {n s L σ f u A : ℝ} (hs0 : 0 < s) (hs : s ^ 2 = n) (hL : 1 ≤ L)
    (hσ : |σ| = 1) (hf : |f| ≤ A / n) (hu : |u| ≤ L * s) :
    |σ * (f ^ 2 * u)| ≤ A ^ 2 * (L ^ 4 / (n * s)) := by
  subst hs
  have hA : 0 ≤ A / s ^ 2 := le_trans (abs_nonneg _) hf
  have hf2 : f ^ 2 ≤ (A / s ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hf 2
  have hL4 : L ≤ L ^ 4 := by nlinarith [sq_nonneg (L ^ 2 - 1), sq_nonneg L, sq_nonneg (L - 1)]
  rw [abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg (sq_nonneg f)]
  calc f ^ 2 * |u| ≤ (A / s ^ 2) ^ 2 * (L * s) :=
        mul_le_mul hf2 hu (abs_nonneg _) (by positivity)
    _ = A ^ 2 * (L / (s ^ 2 * s)) := by field_simp
    _ ≤ A ^ 2 * (L ^ 4 / (s ^ 2 * s)) := by gcongr

private lemma E3_bd {n s L σ f u A : ℝ} (hs0 : 0 < s) (hs : s ^ 2 = n) (hsn : s ≤ n)
    (hL : 1 ≤ L) (hσ : |σ| = 1) (hf : |f| ≤ A * s / n ^ 2) (hu : u ^ 2 ≤ L ^ 2 * n) :
    |σ * (f ^ 2 * ((u ^ 2 - n) / 2))| ≤ A ^ 2 * (L ^ 4 / (n * s)) := by
  have hn0 : 0 < n := lt_of_lt_of_le hs0 hsn
  have hA : 0 ≤ A * s / n ^ 2 := le_trans (abs_nonneg _) hf
  have hf2 : f ^ 2 ≤ (A * s / n ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hf 2
  have habs : |(u ^ 2 - n) / 2| ≤ n * (1 + L ^ 2) / 2 := by
    rw [abs_div, abs_two]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg u]
  have hL2 : (1 + L ^ 2) / 2 ≤ L ^ 4 := by nlinarith [sq_nonneg (L ^ 2 - 1), sq_nonneg L]
  rw [abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg (sq_nonneg f)]
  calc f ^ 2 * |(u ^ 2 - n) / 2| ≤ (A * s / n ^ 2) ^ 2 * (n * (1 + L ^ 2) / 2) :=
        mul_le_mul hf2 habs (abs_nonneg _) (by positivity)
    _ = A ^ 2 * ((1 + L ^ 2) / 2) * (1 / n ^ 2) := by
        rw [div_pow, mul_pow, hs]; field_simp
    _ ≤ A ^ 2 * L ^ 4 * (1 / (n * s)) := by
        apply mul_le_mul _ (inv_sq_le hs0 hsn) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hL2 (sq_nonneg A)
    _ = A ^ 2 * (L ^ 4 / (n * s)) := by ring


private lemma abs_add4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le (a + b + c) d
  have h2 := abs_add_le (a + b) c
  have h3 := abs_add_le a b
  linarith

private lemma mid_le {Ck t L n s P : ℝ} (hCk : 0 < Ck) (hns : 0 < n * s) (ht : |t| ≤ L)
    (hL : 1 ≤ L) (hP1 : P ≤ 1) :
    Ck * (1 + |t|) ^ 3 / (n * s) * P ≤ 8 * Ck * (L ^ 4 / (n * s)) := by
  have h1 : (1 + |t|) ^ 3 ≤ 8 * L ^ 4 := by
    have h2 : (1 + |t|) ^ 3 ≤ (2 * L) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h3 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
    calc (1 + |t|) ^ 3 ≤ (2 * L) ^ 3 := h2
      _ = 8 * L ^ 3 := by ring
      _ ≤ 8 * L ^ 4 := by linarith
  calc Ck * (1 + |t|) ^ 3 / (n * s) * P ≤ Ck * (1 + |t|) ^ 3 / (n * s) * 1 :=
        mul_le_mul_of_nonneg_left hP1 (by positivity)
    _ = Ck * (1 + |t|) ^ 3 / (n * s) := mul_one _
    _ ≤ Ck * (8 * L ^ 4) / (n * s) := by gcongr
    _ = 8 * Ck * (L ^ 4 / (n * s)) := by ring

private lemma assemble_q2 {q P μ σ d Mid f1 f2 u s n L A1 A2 B M : ℝ}
    (hq : q = P ^ 2 + (P * (μ - 1) / (n - 1)) ^ 2 * ((u ^ 2 - n) / 2) + Mid
      + σ * (f2 ^ 2 * ((u ^ 2 - n) / 2)) + σ * (f1 ^ 2 * u) + σ * d ^ 2)
    (hn : 2 ≤ n) (hs0 : 0 < s) (hs : s ^ 2 = n) (hsn : s ≤ n) (hL : 1 ≤ L) (hP0 : 0 ≤ P)
    (hP1 : P ≤ 1) (hM : (1 - μ) ^ 2 ≤ M) (hus : |u| ≤ L * s) (hσ : |σ| = 1)
    (hf1 : |f1| ≤ A1 / n) (hf2 : |f2| ≤ A2 * s / n ^ 2) (hMid : |Mid| ≤ B) :
    |q - (P ^ 2 + P ^ 2 * (((u / s) ^ 2 - 1) * (1 - μ) ^ 2 / (2 * n)) + σ * d ^ 2)|
      ≤ 8 * M * (L ^ 4 / (n * s)) + A1 ^ 2 * (L ^ 4 / (n * s)) + A2 ^ 2 * (L ^ 4 / (n * s))
        + B := by
  have hu2 : u ^ 2 ≤ L ^ 2 * n := by
    rw [← hs, ← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hus 2
  have e1 := E1_bd hn hs0 hs hsn hL hP0 hP1 hM hu2
  have e2 := E2_bd (f := f1) hs0 hs hL hσ hf1 hus
  have e3 := E3_bd (f := f2) hs0 hs hsn hL hσ hf2 hu2
  have key : q - (P ^ 2 + P ^ 2 * (((u / s) ^ 2 - 1) * (1 - μ) ^ 2 / (2 * n)) + σ * d ^ 2)
      = ((P * (μ - 1) / (n - 1)) ^ 2 * ((u ^ 2 - n) / 2)
          - P ^ 2 * (((u / s) ^ 2 - 1) * (1 - μ) ^ 2 / (2 * n)))
        + σ * (f1 ^ 2 * u) + σ * (f2 ^ 2 * ((u ^ 2 - n) / 2)) + Mid := by
    rw [hq]; ring
  rw [key]
  have := abs_add4 ((P * (μ - 1) / (n - 1)) ^ 2 * ((u ^ 2 - n) / 2)
          - P ^ 2 * (((u / s) ^ 2 - 1) * (1 - μ) ^ 2 / (2 * n)))
        (σ * (f1 ^ 2 * u)) (σ * (f2 ^ 2 * ((u ^ 2 - n) / 2))) Mid
  linarith

private lemma q2_core {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ x y : SignVec n,
      |((n : ℝ) - 2 * hamming x y) / Real.sqrt n| ≤ Real.log n →
      |q2 (κ * Real.sqrt n) x y - (Pn n (κ * Real.sqrt n) ^ 2
          + Pn n (κ * Real.sqrt n) ^ 2 * (((((n : ℝ) - 2 * hamming x y) / Real.sqrt n) ^ 2 - 1)
              * (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (2 * n))
          + (-1 : ℝ) ^ hamming x y * dn n (κ * Real.sqrt n) ^ 2)|
        ≤ C * (Real.log n ^ 4 / (n * Real.sqrt n)) := by
  obtain ⟨Ck, Nk, hCk, hK⟩ := kraw_decay
  obtain ⟨A1, hA1, hf1⟩ := fk_sub_one_bound hκ
  obtain ⟨A2, hA2, hf2⟩ := fk_sub_two_bound hκ
  refine ⟨8 * (1 + κ ^ 2) ^ 2 + A1 ^ 2 + A2 ^ 2 + 8 * Ck, by positivity, max 6 ⌈Nk⌉₊,
    fun n hn x y ht => ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hnk : Nk ≤ n :=
    le_trans (Nat.le_ceil Nk) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hh : hamming x y ≤ n := hamming_le x y
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
  have hsn : Real.sqrt n ≤ n := by nlinarith
  have hL1 : 1 ≤ Real.log n := log_ge_one (by omega)
  have hus : |(n : ℝ) - 2 * hamming x y| ≤ Real.log n * Real.sqrt n := by
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0] at ht; exact ht
  have hP0 := Pn_nonneg' n (κ * Real.sqrt n)
  have hP1 := Pn_le_one' n (κ * Real.sqrt n)
  have hMid : |∑ k ∈ Ico 3 (n - 2), fk n (κ * Real.sqrt n) k ^ 2 * kraw n (hamming x y) k|
      ≤ 8 * Ck * (Real.log n ^ 4 / (n * Real.sqrt n)) := by
    refine le_trans (mid_sq_bound (κ * Real.sqrt n)
      (Ck * (1 + |((n : ℝ) - 2 * hamming x y) / Real.sqrt n|) ^ 3 / (n * Real.sqrt n))
      (by positivity) fun k hk1 hk2 => hK n (hamming x y) k hnk hh hk1 hk2
        (hus.trans_eq (mul_comm _ _))) ?_
    exact mid_le hCk (by positivity) ht hL1 hP1
  have hA := assemble_q2 (q := q2 (κ * Real.sqrt n) x y)
    (f1 := fk n (κ * Real.sqrt n) (n - 1)) (f2 := fk n (κ * Real.sqrt n) (n - 2))
    (by rw [q2_split _ x y hn6, fk_two_eq (by omega), kraw_two hh, kraw_one hh])
    (by linarith) hs0 hs2 hsn hL1 hP0 hP1 (one_sub_mu2_sq_le κ n) hus
    (abs_neg_one_pow (hamming x y)) (hf1 n (by omega)) (hf2 n (by omega)) hMid
  refine le_trans hA (le_of_eq ?_)
  ring

private lemma assemble_par {q P d σ f2 g2 u s n L A2 κ B : ℝ}
    (hq : q = (1 + σ) * (P * d) + (1 + σ) * (g2 * f2 * ((u ^ 2 - n) / 2)) + B)
    (hs0 : 0 < s) (hs : s ^ 2 = n) (hL : 1 ≤ L) (hσ : |σ| = 1) (hu2 : u ^ 2 ≤ L ^ 2 * n)
    (hg2 : |g2| ≤ A2 * s / n ^ 2) (hf2 : |f2| ≤ 2 * (1 + κ ^ 2) / n) :
    |q - (1 + σ) * (P * d)| ≤ 4 * A2 * (1 + κ ^ 2) * (L ^ 4 / (n * s)) + |B| := by
  have hn0 : 0 < n := by rw [← hs]; positivity
  have h1σ : |1 + σ| ≤ 2 := by
    calc |1 + σ| ≤ |1| + |σ| := abs_add_le _ _
      _ = 2 := by rw [hσ, abs_one]; norm_num
  have hK : |(u ^ 2 - n) / 2| ≤ n * (1 + L ^ 2) / 2 := by
    rw [abs_div, abs_two]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg u]
  have hL2 : 1 + L ^ 2 ≤ 2 * L ^ 4 := by nlinarith [sq_nonneg (L ^ 2 - 1), sq_nonneg L]
  have hA2 : 0 ≤ A2 * s / n ^ 2 := le_trans (abs_nonneg _) hg2
  have hA2' : 0 ≤ A2 := by
    have : 0 ≤ A2 * s := by
      have := mul_nonneg hA2 (sq_nonneg n)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    exact nonneg_of_mul_nonneg_left this hs0
  have hT : |(1 + σ) * (g2 * f2 * ((u ^ 2 - n) / 2))|
      ≤ 2 * (A2 * s / n ^ 2 * (2 * (1 + κ ^ 2) / n) * (n * (1 + L ^ 2) / 2)) := by
    rw [abs_mul, abs_mul, abs_mul]
    gcongr
  have hE : 2 * (A2 * s / n ^ 2 * (2 * (1 + κ ^ 2) / n) * (n * (1 + L ^ 2) / 2))
      = 2 * A2 * (1 + κ ^ 2) * (1 + L ^ 2) * (1 / (n * s)) := by
    subst hs; field_simp
  have hF : 2 * A2 * (1 + κ ^ 2) * (1 + L ^ 2) * (1 / (n * s))
      ≤ 4 * A2 * (1 + κ ^ 2) * (L ^ 4 / (n * s)) := by
    have : 0 ≤ 2 * A2 * (1 + κ ^ 2) * (1 / (n * s)) := by positivity
    calc 2 * A2 * (1 + κ ^ 2) * (1 + L ^ 2) * (1 / (n * s))
        = 2 * A2 * (1 + κ ^ 2) * (1 / (n * s)) * (1 + L ^ 2) := by ring
      _ ≤ 2 * A2 * (1 + κ ^ 2) * (1 / (n * s)) * (2 * L ^ 4) :=
          mul_le_mul_of_nonneg_left hL2 this
      _ = 4 * A2 * (1 + κ ^ 2) * (L ^ 4 / (n * s)) := by ring
  have key : q - (1 + σ) * (P * d) = (1 + σ) * (g2 * f2 * ((u ^ 2 - n) / 2)) + B := by
    rw [hq]; ring
  rw [key]
  have := abs_add_le ((1 + σ) * (g2 * f2 * ((u ^ 2 - n) / 2))) B
  linarith

private lemma q2par_core {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ x y : SignVec n,
      |((n : ℝ) - 2 * hamming x y) / Real.sqrt n| ≤ Real.log n →
      |q2par (κ * Real.sqrt n) x y - (1 + (-1 : ℝ) ^ hamming x y) *
          (Pn n (κ * Real.sqrt n) * dn n (κ * Real.sqrt n))|
        ≤ C * (Real.log n ^ 4 / (n * Real.sqrt n)) := by
  obtain ⟨Ck, Nk, hCk, hK⟩ := kraw_decay
  obtain ⟨A2, hA2, hf2⟩ := fk_sub_two_bound hκ
  refine ⟨4 * A2 * (1 + κ ^ 2) + 8 * Ck, by positivity, max 6 ⌈Nk⌉₊,
    fun n hn x y ht => ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hnk : Nk ≤ n :=
    le_trans (Nat.le_ceil Nk) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hh : hamming x y ≤ n := hamming_le x y
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
  have hL1 : 1 ≤ Real.log n := log_ge_one (by omega)
  have hus : |(n : ℝ) - 2 * hamming x y| ≤ Real.log n * Real.sqrt n := by
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0] at ht; exact ht
  have hu2 : ((n : ℝ) - 2 * hamming x y) ^ 2 ≤ Real.log n ^ 2 * n := by
    have := pow_le_pow_left₀ (abs_nonneg _) hus 2
    rwa [sq_abs, mul_pow, hs2] at this
  have hP0 := Pn_nonneg' n (κ * Real.sqrt n)
  have hP1 := Pn_le_one' n (κ * Real.sqrt n)
  have hMid : |∑ k ∈ Ico 3 (n - 2), fk n (κ * Real.sqrt n) (n - k) * fk n (κ * Real.sqrt n) k
      * kraw n (hamming x y) k| ≤ 8 * Ck * (Real.log n ^ 4 / (n * Real.sqrt n)) := by
    refine le_trans (mid_par_bound (κ * Real.sqrt n)
      (Ck * (1 + |((n : ℝ) - 2 * hamming x y) / Real.sqrt n|) ^ 3 / (n * Real.sqrt n))
      (by positivity) fun k hk1 hk2 => hK n (hamming x y) k hnk hh hk1 hk2
        (hus.trans_eq (mul_comm _ _))) ?_
    exact mid_le hCk (by positivity) ht hL1 hP1
  have hA := assemble_par (q := q2par (κ * Real.sqrt n) x y)
    (by rw [q2par_split _ x y hn6, kraw_two hh]) hs0 hs2 hL1
    (abs_neg_one_pow (hamming x y)) hu2 (hf2 n (by omega)) (fk_two_bound κ (by omega))
  refine le_trans hA ?_
  have := hMid
  nlinarith


/-! ### Final assembly -/

private lemma P_lower {κ Pκ : ℝ} (hP : 0 < Pκ)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Pκ / 2 ≤ Pn n (κ * Real.sqrt n) := by
  have := hDML.eventually (lt_mem_nhds (half_lt_self hP))
  obtain ⟨N, hN⟩ := eventually_atTop.1 this
  exact ⟨N, fun n hn => (hN n hn).le⟩

private lemma Y_bound {t μ M L n : ℝ} (hn : 0 < n) (ht : |t| ≤ L) (hL : 1 ≤ L)
    (hM : (1 - μ) ^ 2 ≤ M) : |(t ^ 2 - 1) * (1 - μ) ^ 2 / (2 * n)| ≤ M * (L ^ 4 / n) := by
  have hM0 : 0 ≤ M := le_trans (sq_nonneg _) hM
  have ht2 : t ^ 2 ≤ L ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have h1 : |t ^ 2 - 1| ≤ 2 * L ^ 4 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t, sq_nonneg (L ^ 2 - 1)]
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (1 - μ)), abs_of_pos (by positivity : (0:ℝ) < 2 * n)]
  calc |t ^ 2 - 1| * (1 - μ) ^ 2 / (2 * n) ≤ (2 * L ^ 4) * M / (2 * n) := by gcongr
    _ = M * (L ^ 4 / n) := by field_simp

private lemma ratio_bound {q qp P d σ n G E K1 K2 a : ℝ} (hn : 0 < n) (hq : q = P ^ 2 + G)
    (hqp : qp = (1 + σ) * (P * d) + E) (hσ : |σ| = 1) (hP : 0 < P) (ha : 1 ≤ a * P)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hG : |G| ≤ P ^ 2 / 2) (hE : |E| ≤ K1 / n)
    (hdG : |d * G| ≤ K2 / n) :
    |qp / q - (1 + σ) * (d / P)| ≤ (2 * K1 * a ^ 2 + 4 * K2 * a ^ 3) / n := by
  have hGl := (abs_le.1 hG).1
  have hq0 : P ^ 2 / 2 ≤ q := by rw [hq]; linarith
  have hqpos : 0 < q := lt_of_lt_of_le (by positivity) hq0
  have hX : qp / q - (1 + σ) * (d / P) = (E - (1 + σ) * (d * G) / P) / q := by
    have hq' : q ≠ 0 := hqpos.ne'
    field_simp
    rw [hqp, hq]; ring
  rw [hX, abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
  have h1σ : |1 + σ| ≤ 2 := by
    calc |1 + σ| ≤ |1| + |σ| := abs_add_le _ _
      _ = 2 := by rw [hσ, abs_one]; norm_num
  have hnum : |E - (1 + σ) * (d * G) / P| ≤ K1 / n + 2 * (K2 / n) / P := by
    have h0 := abs_add_le E (-((1 + σ) * (d * G) / P))
    rw [abs_neg, ← sub_eq_add_neg] at h0
    refine le_trans h0 ?_
    rw [abs_div, abs_mul, abs_of_pos hP]
    gcongr
  have ha0 : 0 < a := by
    by_contra h; push_neg at h; nlinarith
  have hinvP : 1 / P ≤ a := by rw [div_le_iff₀ hP]; linarith
  have h2 : 2 * (K2 / n) / P ≤ 2 * K2 * a / n := by
    have e : 2 * (K2 / n) / P = 2 * K2 / n * (1 / P) := by ring
    rw [e]
    calc 2 * K2 / n * (1 / P) ≤ 2 * K2 / n * a := mul_le_mul_of_nonneg_left hinvP (by positivity)
      _ = 2 * K2 * a / n := by ring
  have haP2 : 1 ≤ (a * P) ^ 2 := one_le_pow₀ ha
  have h3 : K1 / n + 2 * K2 * a / n ≤ (2 * K1 * a ^ 2 + 4 * K2 * a ^ 3) / n * (P ^ 2 / 2) := by
    have e1 : K1 / n + 2 * K2 * a / n = (K1 + 2 * K2 * a) / n := by ring
    have e2 : (2 * K1 * a ^ 2 + 4 * K2 * a ^ 3) / n * (P ^ 2 / 2)
        = (K1 * (a * P) ^ 2 + 2 * K2 * a * (a * P) ^ 2) / n := by ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ hn.le
    have i1 := mul_le_mul_of_nonneg_left haP2 hK1
    have i2 := mul_le_mul_of_nonneg_left haP2 (by positivity : (0:ℝ) ≤ 2 * K2 * a)
    linarith
  calc |E - (1 + σ) * (d * G) / P| ≤ K1 / n + 2 * (K2 / n) / P := hnum
    _ ≤ K1 / n + 2 * K2 * a / n := by linarith
    _ ≤ (2 * K1 * a ^ 2 + 4 * K2 * a ^ 3) / n * (P ^ 2 / 2) := h3
    _ ≤ (2 * K1 * a ^ 2 + 4 * K2 * a ^ 3) / n * q :=
        mul_le_mul_of_nonneg_left hq0 (by positivity)


/-! ### The wide range -/

private lemma D_bounds {n : ℝ} (hn : 2 ≤ n) :
    0 ≤ 1 / (n - 1) ^ 2 - 1 / n ^ 2 ∧ 1 / (n - 1) ^ 2 - 1 / n ^ 2 ≤ 8 / n ^ 3 := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  constructor
  · rw [sub_nonneg]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  · rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [sq_nonneg (n - 2), pow_pos hn0 2, pow_pos hn0 3, pow_pos hn0 4]

private lemma le_mul_aP {X a P n : ℝ} (hX : 0 ≤ X) (hn : 0 < n) (ha : 1 ≤ a * P) :
    X / n ≤ X * a ^ 2 * P ^ 2 / n := by
  apply div_le_div_of_nonneg_right _ hn.le
  have h1 : 1 ≤ (a * P) ^ 2 := one_le_pow₀ ha
  calc X = X * 1 := (mul_one X).symm
    _ ≤ X * (a * P) ^ 2 := mul_le_mul_of_nonneg_left h1 hX
    _ = X * a ^ 2 * P ^ 2 := by ring

private lemma wide_T1 {P μ u n M : ℝ} (hn : 2 ≤ n) (hM : (1 - μ) ^ 2 ≤ M) (hu : u ^ 2 ≤ n ^ 2) :
    (P * (μ - 1) / (n - 1)) ^ 2 * ((u ^ 2 - n) / 2)
      ≤ P ^ 2 * (1 - μ) ^ 2 * u ^ 2 / (2 * n ^ 2) + 4 * M * P ^ 2 / n := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hM0 : 0 ≤ M := le_trans (sq_nonneg _) hM
  obtain ⟨hD0, hD⟩ := D_bounds hn
  have hid : (P * (μ - 1) / (n - 1)) ^ 2 * ((u ^ 2 - n) / 2)
      = P ^ 2 * (1 - μ) ^ 2 * u ^ 2 / (2 * n ^ 2)
        + P ^ 2 * (1 - μ) ^ 2 / 2 * (u ^ 2 * (1 / (n - 1) ^ 2 - 1 / n ^ 2))
        - P ^ 2 * (1 - μ) ^ 2 / 2 * (n / (n - 1) ^ 2) := by
    field_simp; ring
  have h1 : 0 ≤ P ^ 2 * (1 - μ) ^ 2 / 2 * (n / (n - 1) ^ 2) := by positivity
  have h2 : P ^ 2 * (1 - μ) ^ 2 / 2 * (u ^ 2 * (1 / (n - 1) ^ 2 - 1 / n ^ 2))
      ≤ 4 * M * P ^ 2 / n := by
    calc P ^ 2 * (1 - μ) ^ 2 / 2 * (u ^ 2 * (1 / (n - 1) ^ 2 - 1 / n ^ 2))
        ≤ P ^ 2 * M / 2 * (n ^ 2 * (8 / n ^ 3)) := by
          apply mul_le_mul _ (mul_le_mul hu hD hD0 (sq_nonneg n)) (by positivity)
            (by positivity)
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hM (sq_nonneg P)
      _ = 4 * M * P ^ 2 / n := by field_simp; ring
  rw [hid]
  linarith only [h1, h2]

private lemma wide_T2 {Mid P u n ε ε' Cw a : ℝ} (hn0 : 0 < n) (hP0 : 0 < P) (ha : 1 ≤ a * P)
    (hε' : ε' ≤ ε * P) (hMid : |Mid| ≤ (ε' * u ^ 2 / n ^ 2 + |Cw| / n) * P) :
    Mid ≤ ε * P ^ 2 * u ^ 2 / n ^ 2 + |Cw| * a * P ^ 2 / n := by
  have h0 := le_abs_self Mid
  have hu0 : 0 ≤ u ^ 2 / n ^ 2 := by positivity
  have i1 : ε' * P * (u ^ 2 / n ^ 2) ≤ ε * P ^ 2 * (u ^ 2 / n ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ hu0
    have := mul_le_mul_of_nonneg_right hε' hP0.le
    linarith [this, show ε * P * P = ε * P ^ 2 by ring]
  have i2 : |Cw| * P * (1 / n) ≤ |Cw| * a * P ^ 2 * (1 / n) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : P ≤ a * P ^ 2 := by
      have := mul_le_mul_of_nonneg_left ha hP0.le
      linarith [this, show P * (a * P) = a * P ^ 2 by ring]
    calc |Cw| * P ≤ |Cw| * (a * P ^ 2) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |Cw| * a * P ^ 2 := by ring
  have e1 : (ε' * u ^ 2 / n ^ 2 + |Cw| / n) * P
      = ε' * P * (u ^ 2 / n ^ 2) + |Cw| * P * (1 / n) := by ring
  have e2 : ε * P ^ 2 * u ^ 2 / n ^ 2 + |Cw| * a * P ^ 2 / n
      = ε * P ^ 2 * (u ^ 2 / n ^ 2) + |Cw| * a * P ^ 2 * (1 / n) := by ring
  rw [e2]; rw [e1] at hMid; linarith only [h0, hMid, i1, i2]

private lemma wide_T3 {σ f2 u s n A2 a P : ℝ} (hn : 2 ≤ n) (hs : s ^ 2 = n) (ha : 1 ≤ a * P)
    (hu : u ^ 2 ≤ n ^ 2) (hσ : |σ| = 1) (hf2 : |f2| ≤ A2 * s / n ^ 2) :
    σ * (f2 ^ 2 * ((u ^ 2 - n) / 2)) ≤ A2 ^ 2 * a ^ 2 * P ^ 2 / n := by
  have hn0 : 0 < n := by linarith
  refine le_trans (le_abs_self _) ?_
  refine le_trans ?_ (le_mul_aP (sq_nonneg A2) hn0 ha)
  have hA : 0 ≤ A2 * s / n ^ 2 := le_trans (abs_nonneg _) hf2
  have hf2' : f2 ^ 2 ≤ (A2 * s / n ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hf2 2
  have hK : |(u ^ 2 - n) / 2| ≤ n ^ 2 := by
    rw [abs_div, abs_two, div_le_iff₀ (by norm_num), abs_le]
    constructor <;> nlinarith only [hu, sq_nonneg u, hn, hn0]
  rw [abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg (sq_nonneg f2)]
  calc f2 ^ 2 * |(u ^ 2 - n) / 2| ≤ (A2 * s / n ^ 2) ^ 2 * n ^ 2 :=
        mul_le_mul hf2' hK (abs_nonneg _) (by positivity)
    _ = A2 ^ 2 / n := by rw [div_pow, mul_pow, hs]; field_simp

private lemma wide_T4 {σ f1 u n A1 a P : ℝ} (hn0 : 0 < n) (ha : 1 ≤ a * P)
    (hu : u ^ 2 ≤ n ^ 2) (hσ : |σ| = 1) (hf1 : |f1| ≤ A1 / n) :
    σ * (f1 ^ 2 * u) ≤ A1 ^ 2 * a ^ 2 * P ^ 2 / n := by
  refine le_trans (le_abs_self _) ?_
  refine le_trans ?_ (le_mul_aP (sq_nonneg A1) hn0 ha)
  have hA : 0 ≤ A1 / n := le_trans (abs_nonneg _) hf1
  have hf1' : f1 ^ 2 ≤ (A1 / n) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hf1 2
  have hu' : |u| ≤ n := by
    rw [← sq_abs] at hu
    exact (pow_le_pow_iff_left₀ (abs_nonneg u) hn0.le (by norm_num)).1 hu
  rw [abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg (sq_nonneg f1)]
  calc f1 ^ 2 * |u| ≤ (A1 / n) ^ 2 * n := mul_le_mul hf1' hu' (abs_nonneg _) (by positivity)
    _ = A1 ^ 2 / n := by field_simp

private lemma wide_T5 {σ d s n Cd a P : ℝ} (hn0 : 0 < n) (hs : s ^ 2 = n) (ha : 1 ≤ a * P)
    (hσ : |σ| = 1) (hd : |d| ≤ |Cd| / s) :
    σ * d ^ 2 ≤ Cd ^ 2 * a ^ 2 * P ^ 2 / n := by
  refine le_trans (le_abs_self _) ?_
  refine le_trans ?_ (le_mul_aP (sq_nonneg Cd) hn0 ha)
  rw [abs_mul, hσ, one_mul, abs_of_nonneg (sq_nonneg d)]
  have := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rwa [sq_abs, div_pow, sq_abs, hs] at this

private lemma assemble_wide {q P μ σ d Mid f1 f2 u s n A1 A2 Cd M ε ε' Cw a : ℝ}
    (hq : q = P ^ 2 + (P * (μ - 1) / (n - 1)) ^ 2 * ((u ^ 2 - n) / 2) + Mid
      + σ * (f2 ^ 2 * ((u ^ 2 - n) / 2)) + σ * (f1 ^ 2 * u) + σ * d ^ 2)
    (hn : 2 ≤ n) (hs : s ^ 2 = n) (hP0 : 0 < P) (ha : 1 ≤ a * P)
    (hε' : ε' ≤ ε * P) (hM : (1 - μ) ^ 2 ≤ M) (hu : u ^ 2 ≤ n ^ 2) (hσ : |σ| = 1)
    (hf1 : |f1| ≤ A1 / n) (hf2 : |f2| ≤ A2 * s / n ^ 2) (hd : |d| ≤ |Cd| / s)
    (hMid : |Mid| ≤ (ε' * u ^ 2 / n ^ 2 + |Cw| / n) * P) :
    q ≤ P ^ 2 * (1 + (1 - μ) ^ 2 * u ^ 2 / (2 * n ^ 2) + ε * u ^ 2 / n ^ 2
      + (4 * M + |Cw| * a + (A2 ^ 2 + A1 ^ 2 + Cd ^ 2) * a ^ 2) / n) := by
  have hn0 : 0 < n := by linarith
  have hT1 := wide_T1 (P := P) hn hM hu
  have hT2 := wide_T2 hn0 hP0 ha hε' hMid
  have hT3 := wide_T3 hn hs ha hu hσ hf2
  have hT4 := wide_T4 hn0 ha hu hσ hf1
  have hT5 := wide_T5 hn0 hs ha hσ hd
  have expand : P ^ 2 * (1 + (1 - μ) ^ 2 * u ^ 2 / (2 * n ^ 2) + ε * u ^ 2 / n ^ 2
      + (4 * M + |Cw| * a + (A2 ^ 2 + A1 ^ 2 + Cd ^ 2) * a ^ 2) / n)
      = P ^ 2 + (P ^ 2 * (1 - μ) ^ 2 * u ^ 2 / (2 * n ^ 2) + 4 * M * P ^ 2 / n)
        + (ε * P ^ 2 * u ^ 2 / n ^ 2 + |Cw| * a * P ^ 2 / n)
        + A2 ^ 2 * a ^ 2 * P ^ 2 / n + A1 ^ 2 * a ^ 2 * P ^ 2 / n
        + Cd ^ 2 * a ^ 2 * P ^ 2 / n := by ring
  rw [expand, hq]
  linarith only [hT1, hT2, hT3, hT4, hT5]

/-- Lemma 4.7(i). -/
theorem pair_expansion {κ Pκ : ℝ} (hκ : 0 < κ) (hP : 0 < Pκ)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ)) :
    ∃ C N₀ : ℝ, ∀ n : ℕ, N₀ ≤ n → ∀ x y : SignVec n,
      |((n : ℝ) - 2 * hamming x y) / Real.sqrt n| ≤ Real.log n →
      |q2 (κ * Real.sqrt n) x y - Pn n (κ * Real.sqrt n) ^ 2 *
          (1 + ((((n : ℝ) - 2 * hamming x y) / Real.sqrt n) ^ 2 - 1) *
                (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (2 * n)
             + (-1 : ℝ) ^ hamming x y * rhon n (κ * Real.sqrt n) ^ 2)|
        ≤ C * Pn n (κ * Real.sqrt n) ^ 2 * Real.log n ^ 4 / (n * Real.sqrt n) := by
  obtain ⟨C, hC, N₀, hcore⟩ := q2_core hκ
  obtain ⟨Nd, hNd⟩ := P_lower hP hDML
  refine ⟨C * (2 / Pκ) ^ 2, ((max N₀ Nd : ℕ) : ℝ), fun n hn x y ht => ?_⟩
  have hn' : max N₀ Nd ≤ n := by exact_mod_cast hn
  have hc := hcore n (le_trans (le_max_left _ _) hn') x y ht
  have hPl : Pκ / 2 ≤ Pn n (κ * Real.sqrt n) := hNd n (le_trans (le_max_right _ _) hn')
  have hPpos : 0 < Pn n (κ * Real.sqrt n) := by linarith
  have e : ∀ Y : ℝ, Pn n (κ * Real.sqrt n) ^ 2 *
      (1 + Y + (-1 : ℝ) ^ hamming x y * rhon n (κ * Real.sqrt n) ^ 2)
      = Pn n (κ * Real.sqrt n) ^ 2 + Pn n (κ * Real.sqrt n) ^ 2 * Y
        + (-1 : ℝ) ^ hamming x y * dn n (κ * Real.sqrt n) ^ 2 := by
    intro Y; unfold rhon; field_simp
  rw [e]
  refine le_trans hc ?_
  have ha : 1 ≤ 2 / Pκ * Pn n (κ * Real.sqrt n) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hP]; linarith
  have ha2 : 1 ≤ (2 / Pκ * Pn n (κ * Real.sqrt n)) ^ 2 := one_le_pow₀ ha
  have hX : 0 ≤ Real.log n ^ 4 / (n * Real.sqrt n) := by positivity
  calc C * (Real.log n ^ 4 / (n * Real.sqrt n))
      = C * 1 * (Real.log n ^ 4 / (n * Real.sqrt n)) := by ring
    _ ≤ C * (2 / Pκ * Pn n (κ * Real.sqrt n)) ^ 2 * (Real.log n ^ 4 / (n * Real.sqrt n)) := by
        gcongr
    _ = C * (2 / Pκ) ^ 2 * Pn n (κ * Real.sqrt n) ^ 2 * Real.log n ^ 4 / (n * Real.sqrt n) := by
        ring

/-- Lemma 4.7(ii). -/
theorem pair_parity {κ Pκ : ℝ} (hκ : 0 < κ) (hP : 0 < Pκ)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ)) :
    ∃ C N₀ : ℝ, ∀ n : ℕ, N₀ ≤ n → ∀ x y : SignVec n,
      |((n : ℝ) - 2 * hamming x y) / Real.sqrt n| ≤ Real.log n →
      |q2par (κ * Real.sqrt n) x y / q2 (κ * Real.sqrt n) x y
          - (1 + (-1 : ℝ) ^ hamming x y) * rhon n (κ * Real.sqrt n)| ≤ C / n := by
  obtain ⟨C1, hC1, N1, hcore1⟩ := q2_core hκ
  obtain ⟨C2, hC2, N2, hcore2⟩ := q2par_core hκ
  obtain ⟨Cd, hCd⟩ := abs_dn_le
  obtain ⟨Nd, hNd⟩ := P_lower hP hDML
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (1 + κ ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨KG, hKGdef⟩ : ∃ KG : ℝ, KG = C1 + M + Cd ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = 2 / Pκ := ⟨_, rfl⟩
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = 4096 * C2 := ⟨_, rfl⟩
  obtain ⟨K2, hK2def⟩ : ∃ K2 : ℝ, K2 = 4096 * |Cd| * KG := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 32768 * KG / Pκ ^ 2 + 1 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have hKG0 : 0 ≤ KG := by rw [hKGdef]; positivity
  have hK10 : 0 ≤ K1 := by rw [hK1def]; positivity
  have hK20 : 0 ≤ K2 := by rw [hK2def]; positivity
  have hT0 : 0 < T := by rw [hTdef]; positivity
  refine ⟨2 * K1 * a ^ 2 + 4 * K2 * a ^ 3,
    ((max (max N1 N2) (max Nd (max 6 ⌈T ^ 2⌉₊)) : ℕ) : ℝ), fun n hn x y ht => ?_⟩
  have hn' : max (max N1 N2) (max Nd (max 6 ⌈T ^ 2⌉₊)) ≤ n := by exact_mod_cast hn
  have hn1 : N1 ≤ n := by omega
  have hn2 : N2 ≤ n := by omega
  have hnd : Nd ≤ n := by omega
  have hn6 : 6 ≤ n := by omega
  have hnT : T ^ 2 ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈T ^ 2⌉₊ ≤ n by omega))
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have hn0 : (0 : ℝ) < n := by linarith
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hs1 : 1 ≤ Real.sqrt n := by rw [Real.le_sqrt (by norm_num) hn0.le]; linarith
  have hsT : T ≤ Real.sqrt n := by
    have := Real.sqrt_le_sqrt hnT
    rwa [Real.sqrt_sq hT0.le] at this
  have hL1 : 1 ≤ Real.log n := log_ge_one (by omega)
  have hL4 : Real.log n ^ 4 ≤ 4096 * Real.sqrt n := log_pow_four_le (by linarith)
  have hPl : Pκ / 2 ≤ Pn n (κ * Real.sqrt n) := hNd n hnd
  have hPpos : 0 < Pn n (κ * Real.sqrt n) := by linarith
  have hP1 := Pn_le_one' n (κ * Real.sqrt n)
  have hσ : |(-1 : ℝ) ^ hamming x y| = 1 := abs_neg_one_pow _
  have hd : |dn n (κ * Real.sqrt n)| ≤ |Cd| / Real.sqrt n :=
    le_trans (hCd n (κ * Real.sqrt n) (by omega))
      (div_le_div_of_nonneg_right (le_abs_self Cd) hs0.le)
  have hd2 : dn n (κ * Real.sqrt n) ^ 2 ≤ Cd ^ 2 / n := by
    have := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rwa [sq_abs, div_pow, sq_abs, hs2] at this
  have hc1 := hcore1 n hn1 x y ht
  have hc2 := hcore2 n hn2 x y ht
  have hY := Y_bound hn0 ht hL1 (one_sub_mu2_sq_le κ n)
  rw [← hMdef] at hY
  -- the deviation `G = q2 - P²`
  set G := q2 (κ * Real.sqrt n) x y - Pn n (κ * Real.sqrt n) ^ 2 with hGdef
  have hLn : 0 ≤ Real.log n ^ 4 / n := by positivity
  have hGb : |G| ≤ KG * (Real.log n ^ 4 / n) := by
    have e : G = (q2 (κ * Real.sqrt n) x y - (Pn n (κ * Real.sqrt n) ^ 2
          + Pn n (κ * Real.sqrt n) ^ 2 * (((((n : ℝ) - 2 * hamming x y) / Real.sqrt n) ^ 2 - 1)
              * (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (2 * n))
          + (-1 : ℝ) ^ hamming x y * dn n (κ * Real.sqrt n) ^ 2))
        + Pn n (κ * Real.sqrt n) ^ 2 * (((((n : ℝ) - 2 * hamming x y) / Real.sqrt n) ^ 2 - 1)
              * (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (2 * n))
        + (-1 : ℝ) ^ hamming x y * dn n (κ * Real.sqrt n) ^ 2 := by rw [hGdef]; ring
    rw [e]
    have i1 := abs_add_le (q2 (κ * Real.sqrt n) x y - (Pn n (κ * Real.sqrt n) ^ 2
          + Pn n (κ * Real.sqrt n) ^ 2 * (((((n : ℝ) - 2 * hamming x y) / Real.sqrt n) ^ 2 - 1)
              * (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (2 * n))
          + (-1 : ℝ) ^ hamming x y * dn n (κ * Real.sqrt n) ^ 2))
        (Pn n (κ * Real.sqrt n) ^ 2 * (((((n : ℝ) - 2 * hamming x y) / Real.sqrt n) ^ 2 - 1)
              * (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (2 * n)))
    have i2 := abs_add_le ((q2 (κ * Real.sqrt n) x y - (Pn n (κ * Real.sqrt n) ^ 2
          + Pn n (κ * Real.sqrt n) ^ 2 * (((((n : ℝ) - 2 * hamming x y) / Real.sqrt n) ^ 2 - 1)
              * (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (2 * n))
          + (-1 : ℝ) ^ hamming x y * dn n (κ * Real.sqrt n) ^ 2))
        + Pn n (κ * Real.sqrt n) ^ 2 * (((((n : ℝ) - 2 * hamming x y) / Real.sqrt n) ^ 2 - 1)
              * (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (2 * n)))
        ((-1 : ℝ) ^ hamming x y * dn n (κ * Real.sqrt n) ^ 2)
    have j1 : |Pn n (κ * Real.sqrt n) ^ 2 * (((((n : ℝ) - 2 * hamming x y) / Real.sqrt n) ^ 2 - 1)
              * (1 - mu2 n (κ * Real.sqrt n)) ^ 2 / (2 * n))| ≤ M * (Real.log n ^ 4 / n) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hP2 : Pn n (κ * Real.sqrt n) ^ 2 ≤ 1 := pow_le_one₀ hPpos.le hP1
      calc _ ≤ 1 * M * (Real.log n ^ 4 / n) := by
            rw [mul_assoc]; exact mul_le_mul hP2 hY (abs_nonneg _) zero_le_one
        _ = _ := by ring
    have j2 : |(-1 : ℝ) ^ hamming x y * dn n (κ * Real.sqrt n) ^ 2|
        ≤ Cd ^ 2 * (Real.log n ^ 4 / n) := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg (sq_nonneg _)]
      refine le_trans hd2 ?_
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact div_le_div_of_nonneg_right (one_le_pow₀ hL1) hn0.le
    have j3 : C1 * (Real.log n ^ 4 / (n * Real.sqrt n)) ≤ C1 * (Real.log n ^ 4 / n) := by
      apply mul_le_mul_of_nonneg_left _ hC1
      apply div_le_div_of_nonneg_left (by positivity) hn0
      exact le_mul_of_one_le_right hn0.le hs1
    rw [hKGdef]
    linarith only [i1, i2, j1, j2, j3, hc1]
  have hLs : Real.log n ^ 4 / n ≤ 4096 / Real.sqrt n := by
    rw [div_le_div_iff₀ hn0 hs0]
    calc Real.log n ^ 4 * Real.sqrt n ≤ 4096 * Real.sqrt n * Real.sqrt n :=
          mul_le_mul_of_nonneg_right hL4 hs0.le
      _ = 4096 * n := by rw [mul_assoc, ← sq, hs2]
  have hGP : |G| ≤ Pn n (κ * Real.sqrt n) ^ 2 / 2 := by
    have i1 : KG * (Real.log n ^ 4 / n) ≤ KG * (4096 / Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hLs hKG0
    have i2 : KG * (4096 / Real.sqrt n) ≤ KG * (4096 / T) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hT0 hsT) hKG0
    have i3 : KG * (4096 / T) ≤ Pκ ^ 2 / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ hT0 (by norm_num), hTdef]
      have e : Pκ ^ 2 * (32768 * KG / Pκ ^ 2 + 1) = 32768 * KG + Pκ ^ 2 := by field_simp
      have := sq_nonneg Pκ
      linarith only [e, this]
    have i4 : Pκ ^ 2 / 8 ≤ Pn n (κ * Real.sqrt n) ^ 2 / 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hPl 2
      have e : (Pκ / 2) ^ 2 = Pκ ^ 2 / 4 := by ring
      linarith only [h1, e]
    linarith only [hGb, i1, i2, i3, i4]
  have hE : |q2par (κ * Real.sqrt n) x y - (1 + (-1 : ℝ) ^ hamming x y) *
      (Pn n (κ * Real.sqrt n) * dn n (κ * Real.sqrt n))| ≤ K1 / n := by
    refine le_trans hc2 ?_
    rw [hK1def]
    calc C2 * (Real.log n ^ 4 / (n * Real.sqrt n))
        ≤ C2 * (4096 * Real.sqrt n / (n * Real.sqrt n)) := by
          apply mul_le_mul_of_nonneg_left _ hC2
          exact div_le_div_of_nonneg_right hL4 (by positivity)
      _ = 4096 * C2 / n := by field_simp
  have hdG : |dn n (κ * Real.sqrt n) * G| ≤ K2 / n := by
    rw [abs_mul]
    calc |dn n (κ * Real.sqrt n)| * |G| ≤ (|Cd| / Real.sqrt n) * (KG * (4096 / Real.sqrt n)) :=
          mul_le_mul hd (le_trans hGb (mul_le_mul_of_nonneg_left hLs hKG0)) (abs_nonneg _)
            (by positivity)
      _ = 4096 * |Cd| * KG / (Real.sqrt n * Real.sqrt n) := by field_simp
      _ = K2 / n := by rw [hK2def, ← sq, hs2]
  have ha : 1 ≤ a * Pn n (κ * Real.sqrt n) := by
    rw [hadef, div_mul_eq_mul_div, le_div_iff₀ hP]; linarith
  have := ratio_bound (q := q2 (κ * Real.sqrt n) x y) (qp := q2par (κ * Real.sqrt n) x y)
    (G := G) (E := q2par (κ * Real.sqrt n) x y - (1 + (-1 : ℝ) ^ hamming x y) *
      (Pn n (κ * Real.sqrt n) * dn n (κ * Real.sqrt n)))
    hn0 (by rw [hGdef]; ring) (by ring) hσ hPpos ha hK10 hK20 hGP hE hdG
  unfold rhon
  exact this

/-- Lemma 4.7, wide range (used in Lemma 3.1 for `log n ≤ |t| ≤ δ√n`):
`q_n(t) ≤ P²(1 + (1 − μ₂)² t²/(2n) + ε t²/n + C/n)` for `|t| ≤ δ√n`. -/
theorem pair_upper_wide {κ Pκ : ℝ} (hκ : 0 < κ) (hP : 0 < Pκ)
    (hDML : Tendsto (fun n : ℕ => Pn n (κ * Real.sqrt n)) atTop (𝓝 Pκ)) :
    ∀ ε > 0, ∃ δ > 0, ∃ C N₀ : ℝ, ∀ n : ℕ, N₀ ≤ n → ∀ x y : SignVec n,
      |(n : ℝ) - 2 * hamming x y| ≤ δ * n →
      q2 (κ * Real.sqrt n) x y ≤ Pn n (κ * Real.sqrt n) ^ 2 *
        (1 + (1 - mu2 n (κ * Real.sqrt n)) ^ 2 * ((n : ℝ) - 2 * hamming x y) ^ 2 / (2 * (n : ℝ) ^ 2)
           + ε * ((n : ℝ) - 2 * hamming x y) ^ 2 / (n : ℝ) ^ 2 + C / n) := by
  intro ε hε
  obtain ⟨Nd, hNd⟩ := P_lower hP hDML
  obtain ⟨δ₀, hδ₀, Cw, Nw, hKw⟩ := kraw_decay_wide (ε * Pκ / 2) (by positivity)
  obtain ⟨A1, hA1, hf1⟩ := fk_sub_one_bound hκ
  obtain ⟨A2, hA2, hf2⟩ := fk_sub_two_bound hκ
  obtain ⟨Cd, hCd⟩ := abs_dn_le
  refine ⟨δ₀, hδ₀, 4 * (1 + κ ^ 2) ^ 2 + |Cw| * (2 / Pκ) + (A2 ^ 2 + A1 ^ 2 + Cd ^ 2) * (2 / Pκ) ^ 2,
    ((max (max Nd 6) ⌈Nw⌉₊ : ℕ) : ℝ), fun n hn x y hu => ?_⟩
  have hn' : max (max Nd 6) ⌈Nw⌉₊ ≤ n := by exact_mod_cast hn
  have hnd : Nd ≤ n := by omega
  have hn6 : 6 ≤ n := by omega
  have hnw : Nw ≤ n :=
    le_trans (Nat.le_ceil Nw) (by exact_mod_cast (show ⌈Nw⌉₊ ≤ n by omega))
  have hh : hamming x y ≤ n := hamming_le x y
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have hn0 : (0 : ℝ) < n := by linarith
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hPl : Pκ / 2 ≤ Pn n (κ * Real.sqrt n) := hNd n hnd
  have hPpos : 0 < Pn n (κ * Real.sqrt n) := by linarith
  have hP1 := Pn_le_one' n (κ * Real.sqrt n)
  have hhR : (hamming x y : ℝ) ≤ n := by exact_mod_cast hh
  have hu2 : ((n : ℝ) - 2 * hamming x y) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ hamming x y := Nat.cast_nonneg _
    nlinarith
  have hd : |dn n (κ * Real.sqrt n)| ≤ |Cd| / Real.sqrt n :=
    le_trans (hCd n (κ * Real.sqrt n) (by omega))
      (div_le_div_of_nonneg_right (le_abs_self Cd) hs0.le)
  have ha : 1 ≤ 2 / Pκ * Pn n (κ * Real.sqrt n) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hP]; linarith
  have hε' : ε * Pκ / 2 ≤ ε * Pn n (κ * Real.sqrt n) := by
    have := mul_le_mul_of_nonneg_left hPl hε.le
    linarith [this, show ε * (Pκ / 2) = ε * Pκ / 2 by ring]
  have hMid : |∑ k ∈ Ico 3 (n - 2), fk n (κ * Real.sqrt n) k ^ 2 * kraw n (hamming x y) k|
      ≤ (ε * Pκ / 2 * ((n : ℝ) - 2 * hamming x y) ^ 2 / (n : ℝ) ^ 2 + |Cw| / n)
        * Pn n (κ * Real.sqrt n) := by
    apply mid_sq_bound _ _ (by positivity)
    intro k hk1 hk2
    refine le_trans (hKw n (hamming x y) k hnw hh hk1 hk2 (by exact_mod_cast hu)) ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have := div_le_div_of_nonneg_right (le_abs_self Cw) hn0.le
    linarith
  exact assemble_wide (q := q2 (κ * Real.sqrt n) x y)
    (by rw [q2_split _ x y hn6, fk_two_eq (by omega), kraw_two hh, kraw_one hh])
    (by linarith) hs2 hPpos ha hε' (one_sub_mu2_sq_le κ n) hu2
    (abs_neg_one_pow (hamming x y)) (hf1 n (by omega)) (hf2 n (by omega)) hd hMid

end SBPParity
