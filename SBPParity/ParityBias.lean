/-
Lemma `l:parity` (ii), exact part: `d_n = 0` for odd `n`, and the closed form of `d_n`
for even `n`. (The limits `√n |d_n| → 2φ(κ)` and `m ρ_n² → w` are not formalized here.)
-/
import SBPParity.Defs

open Finset
open scoped BigOperators Classical

namespace SBPParity


/-- Number of coordinates equal to `-1`. -/
private def negCount {n : ℕ} (ε : SignVec n) : Finset (Fin n) := univ.filter fun i => ε i = -1

private lemma sgn_eq {n : ℕ} (ε : SignVec n) : sgn ε = (-1 : ℝ) ^ (negCount ε).card := by
  unfold sgn negCount
  have h : ∀ i, ε i = if ε i = -1 then -1 else 1 := by
    intro i
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  have : (∏ i, ε i : ℤˣ) = (-1 : ℤˣ) ^ (univ.filter fun i => ε i = -1).card := by
    conv_lhs => rw [Finset.prod_congr rfl (fun i _ => h i)]
    rw [Finset.prod_ite]
    simp
  rw [this]
  simp

private lemma sumS_eq {n : ℕ} (ε : SignVec n) : sumS ε = (n : ℝ) - 2 * (negCount ε).card := by
  unfold sumS negCount
  have h : ∀ i, (((ε i : ℤˣ) : ℤ) : ℝ) = if ε i = -1 then -1 else 1 := by
    intro i
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_ite]
  have := Finset.filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n)))
    (fun i => ε i = -1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, card_univ, Fintype.card_fin] at this ⊢
  have h2 : (((univ.filter fun i => ¬ ε i = -1).card : ℕ) : ℝ)
      = n - (univ.filter fun i => ε i = -1).card := by
    rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
  rw [h2]; ring

/-- The window sum, grouped by the number `k` of coordinates equal to `-1`. -/
private lemma window_sum (n : ℕ) (c : ℝ) :
    ∑ ε ∈ window n c, sgn ε =
      ∑ k ∈ range (n + 1), if |(n : ℝ) - 2 * k| ≤ c then (-1 : ℝ) ^ k * (n.choose k : ℝ) else 0 := by
  unfold window
  rw [Finset.sum_filter]
  let U : Finset (Fin n) → SignVec n := fun s i => if i ∈ s then -1 else 1
  have hT : ∀ s : Finset (Fin n), negCount (U s) = s := by
    intro s; ext i; simp [negCount, U]
  have hU : ∀ ε : SignVec n, U (negCount ε) = ε := by
    intro ε; funext i
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [negCount, U, h]
  have step : ∑ ε : SignVec n, (if |sumS ε| ≤ c then sgn ε else 0) =
      ∑ s : Finset (Fin n), (if |(n : ℝ) - 2 * s.card| ≤ c then (-1 : ℝ) ^ s.card else 0) := by
    refine Finset.sum_nbij' negCount U (by simp) (by simp) (fun ε _ => hU ε) (fun s _ => hT s) ?_
    intro ε _
    rw [sumS_eq, sgn_eq]
  rw [step, ← Finset.powerset_univ]
  rw [Finset.sum_powerset_apply_card
    (fun k => if |(n : ℝ) - 2 * k| ≤ c then (-1 : ℝ) ^ k else 0)]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [mul_comm]

/-- Partial alternating sums of binomial coefficients. -/
private lemma partial_alt (m j : ℕ) :
    ∑ k ∈ range (j + 1), (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) = (-1) ^ j * (m.choose j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

private lemma sgn_neg {n : ℕ} (hn : Odd n) (ε : SignVec n) : sgn (-ε) = - sgn ε := by
  unfold sgn
  have : (∏ i, (-ε) i : ℤˣ) = -(∏ i, ε i) := by
    have e : ∀ i, (-ε) i = (-1 : ℤˣ) * ε i := fun i => by simp
    simp only [e, Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
      hn.neg_one_pow]
    simp
  rw [this]; push_cast; ring

private lemma sumS_neg {n : ℕ} (ε : SignVec n) : sumS (-ε) = - sumS ε := by
  unfold sumS
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- Lemma `l:parity` (ii): `d_n = 0` for odd `n`. -/
theorem dn_odd {n : ℕ} (hn : Odd n) (c : ℝ) : dn n c = 0 := by
  unfold dn
  suffices h : ∑ ε ∈ window n c, sgn ε = 0 by rw [h]; simp
  have key : ∑ ε ∈ window n c, sgn ε = ∑ ε ∈ window n c, - sgn ε := by
    refine Finset.sum_nbij' (fun ε => -ε) (fun ε => -ε) ?_ ?_ (by simp) (by simp) ?_
    · intro ε hε; simpa [window, sumS_neg] using hε
    · intro ε hε; simpa [window, sumS_neg] using hε
    · intro ε _; rw [sgn_neg hn]; ring
  rw [Finset.sum_neg_distrib] at key
  linarith

/-- Lemma `l:parity` (ii): for even `n ≥ 1`, if `K` is the largest even integer with
`K ≤ c` and `b = (n + K)/2`, then `d_n = (−1)^b 2^{1−n} C(n−1, b)`. -/
theorem dn_even {n : ℕ} (hn : Even n) (hn0 : 0 < n) {K : ℕ} (hK : Even K) {c : ℝ}
    (hc₁ : (K : ℝ) ≤ c) (hc₂ : c < K + 2) :
    dn n c = 2 * (-1 : ℝ) ^ ((n + K) / 2) * ((n - 1).choose ((n + K) / 2) : ℝ) / 2 ^ n := by
  unfold dn
  rw [window_sum]
  obtain ⟨p, rfl⟩ := hn
  obtain ⟨q, rfl⟩ := hK
  have hb : (p + p + (q + q)) / 2 = p + q := by omega
  rw [hb]
  congr 1
  obtain ⟨m, hm⟩ : ∃ m, p + p = m + 1 := ⟨p + p - 1, by omega⟩
  have hmm : p + p - 1 = m := by omega
  rw [hmm]
  -- membership in the window
  have hP : ∀ k : ℕ, |((p + p : ℕ) : ℝ) - 2 * k| ≤ c ↔ (p ≤ k + q ∧ k ≤ p + q) := by
    intro k
    push_cast at hc₁ hc₂ ⊢
    rw [abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      have a1 : (p : ℝ) < k + q + 1 := by linarith
      have a2 : (k : ℝ) < p + q + 1 := by linarith
      have a1' : p < k + q + 1 := by exact_mod_cast a1
      have a2' : k < p + q + 1 := by exact_mod_cast a2
      omega
    · rintro ⟨h1, h2⟩
      have a1 : (p : ℝ) ≤ k + q := by exact_mod_cast h1
      have a2 : (k : ℝ) ≤ p + q := by exact_mod_cast h2
      constructor <;> linarith
  simp_rw [hP]
  by_cases hq : p ≤ q
  · -- window is everything
    have hall : ∀ k ∈ range (p + p + 1), (p ≤ k + q ∧ k ≤ p + q) := by
      intro k hk; rw [mem_range] at hk; omega
    rw [Finset.sum_congr rfl (fun k hk => if_pos (hall k hk))]
    have h0 : ∑ k ∈ range (p + p + 1), (-1 : ℝ) ^ k * ((p + p).choose k : ℝ) = 0 := by
      have := Int.alternating_sum_range_choose (n := p + p)
      rw [if_neg (by omega)] at this
      exact_mod_cast this
    rw [h0, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · push_neg at hq
    obtain ⟨a', ha⟩ : ∃ a', p = a' + 1 + q := ⟨p - q - 1, by omega⟩
    rw [← Finset.sum_filter]
    have hfil : (range (p + p + 1)).filter (fun k => p ≤ k + q ∧ k ≤ p + q) = Ico (a' + 1) (p + q + 1) := by
      ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [hfil, Finset.sum_Ico_eq_sub _ (by omega)]
    rw [hm, partial_alt m (p + q), partial_alt m a',
      Nat.choose_symm_of_eq_add (show m = a' + (p + q) by omega)]
    have hs : (-1 : ℝ) ^ a' = -(-1) ^ (p + q) := by
      rw [show p + q = a' + (2 * q + 1) by omega, pow_add, pow_succ, pow_mul]
      simp
    rw [hs]; ring

end SBPParity
