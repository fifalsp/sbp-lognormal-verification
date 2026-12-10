/-
Elementary binomial estimates for the pair expansion: the point bound
`C(n,k)/2ⁿ ≤ C/√n`, the bound `|d_n| ≤ C/√n`, and two alternating sums over the window.
-/
import SBPParity.Defs
import SBPParity.ParityBias

open Finset Filter
open scoped BigOperators Classical

namespace SBPParity

private def negC {n : ℕ} (ε : SignVec n) : Finset (Fin n) := univ.filter fun i => ε i = -1

private lemma sgn_eq2 {n : ℕ} (ε : SignVec n) : sgn ε = (-1 : ℝ) ^ (negC ε).card := by
  unfold sgn negC
  have h : ∀ i, ε i = if ε i = -1 then -1 else 1 := by
    intro i
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  have : (∏ i, ε i : ℤˣ) = (-1 : ℤˣ) ^ (univ.filter fun i => ε i = -1).card := by
    conv_lhs => rw [Finset.prod_congr rfl (fun i _ => h i)]
    rw [Finset.prod_ite]
    simp
  rw [this]
  simp

private lemma sumS_eq2 {n : ℕ} (ε : SignVec n) : sumS ε = (n : ℝ) - 2 * (negC ε).card := by
  unfold sumS negC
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

private lemma window_sum_g (n : ℕ) (c : ℝ) (g : ℝ → ℝ) :
    ∑ ε ∈ window n c, sgn ε * g (sumS ε) =
      ∑ k ∈ range (n + 1), if |(n : ℝ) - 2 * k| ≤ c then
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * g ((n : ℝ) - 2 * k) else 0 := by
  unfold window
  rw [Finset.sum_filter]
  let U : Finset (Fin n) → SignVec n := fun s i => if i ∈ s then -1 else 1
  have hT : ∀ s : Finset (Fin n), negC (U s) = s := by
    intro s; ext i; simp [negC, U]
  have hU : ∀ ε : SignVec n, U (negC ε) = ε := by
    intro ε; funext i
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [negC, U, h]
  have step : ∑ ε : SignVec n, (if |sumS ε| ≤ c then sgn ε * g (sumS ε) else 0) =
      ∑ s : Finset (Fin n), (if |(n : ℝ) - 2 * s.card| ≤ c then
        (-1 : ℝ) ^ s.card * g ((n : ℝ) - 2 * s.card) else 0) := by
    refine Finset.sum_nbij' negC U (by simp) (by simp) (fun ε _ => hU ε) (fun s _ => hT s) ?_
    intro ε _
    rw [sumS_eq2, sgn_eq2]
  rw [step, ← Finset.powerset_univ]
  rw [Finset.sum_powerset_apply_card
    (fun k => if |(n : ℝ) - 2 * k| ≤ c then (-1 : ℝ) ^ k * g ((n : ℝ) - 2 * k) else 0)]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- Central binomial squared bound. -/
private lemma cb_sq (m : ℕ) : ((2 * m).choose m : ℝ) ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : ((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ)
        = 2 * (2 * m + 1) * ((2 * m).choose m : ℝ) := by
      have := Nat.succ_mul_centralBinom_succ m
      simp only [Nat.centralBinom_eq_two_mul_choose] at this
      exact_mod_cast this
    set X : ℝ := ((2 * (m + 1)).choose (m + 1) : ℝ)
    set Y : ℝ := ((2 * m).choose m : ℝ)
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hY : 0 ≤ Y := by positivity
    have key : ((m : ℝ) + 1) ^ 2 * (X ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) + 1))
        ≤ ((m : ℝ) + 1) ^ 2 * 16 ^ (m + 1) := by
      have e1 : ((m : ℝ) + 1) ^ 2 * (X ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) + 1))
          = 4 * (2 * m + 1) * (2 * m + 3) * (Y ^ 2 * (2 * m + 1)) := by
        push_cast
        have : ((m : ℝ) + 1) ^ 2 * X ^ 2 = (2 * (2 * m + 1) * Y) ^ 2 := by
          rw [← h]; ring
        calc ((m : ℝ) + 1) ^ 2 * (X ^ 2 * (2 * ((m : ℝ) + 1) + 1))
            = (((m : ℝ) + 1) ^ 2 * X ^ 2) * (2 * ((m : ℝ) + 1) + 1) := by ring
          _ = _ := by rw [this]; ring
      rw [e1]
      have hpos : 0 ≤ 4 * (2 * (m : ℝ) + 1) * (2 * m + 3) := by positivity
      calc 4 * (2 * (m : ℝ) + 1) * (2 * m + 3) * (Y ^ 2 * (2 * m + 1))
          ≤ 4 * (2 * (m : ℝ) + 1) * (2 * m + 3) * 16 ^ m := mul_le_mul_of_nonneg_left ih hpos
        _ ≤ ((m : ℝ) + 1) ^ 2 * 16 ^ (m + 1) := by
          have e16 : (16 : ℝ) ^ (m + 1) = 16 * 16 ^ m := by ring
          rw [e16]
          have : 0 ≤ (16 : ℝ) ^ m := by positivity
          nlinarith [this]
    exact le_of_mul_le_mul_left key (by positivity)

private lemma central_pt (j : ℕ) :
    (((2 * j).choose j : ℝ) / 2 ^ (2 * j)) ^ 2 * (2 * j + 1) ≤ 1 := by
  have h := cb_sq j
  have h16 : ((2 : ℝ) ^ (2 * j)) ^ 2 = 16 ^ j := by
    rw [← pow_mul, show 2 * j * 2 = 4 * j by ring, pow_mul]; norm_num
  rw [div_pow, h16, div_mul_eq_mul_div, div_le_one (by positivity)]
  exact h

private lemma sq_to_inv {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) {N : ℝ} (hN : (n : ℝ) ≤ N)
    (h : x ^ 2 * N ≤ 1) : x ≤ 1 / Real.sqrt n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  rw [le_div_iff₀ hs]
  have h1 : (x * Real.sqrt n) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hn'.le]
    nlinarith [sq_nonneg x]
  have h2 : 0 ≤ x * Real.sqrt n := by positivity
  nlinarith

private lemma pt_le {n : ℕ} (k : ℕ) (hn : 1 ≤ n) : (n.choose k : ℝ) / 2 ^ n ≤ 1 / Real.sqrt n := by
  have hle : (n.choose k : ℝ) ≤ (n.choose (n / 2) : ℝ) := by exact_mod_cast Nat.choose_le_middle k n
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  refine le_trans (div_le_div_of_nonneg_right hle h2.le) ?_
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have : 2 * m / 2 = m := by omega
    rw [this]
    refine sq_to_inv (by positivity) hn (N := 2 * m + 1) (by push_cast; linarith) ?_
    exact central_pt m
  · have : (2 * m + 1) / 2 = m := by omega
    rw [this]
    have e : ((2 * m + 1).choose m : ℝ) / 2 ^ (2 * m + 1)
        = ((2 * (m + 1)).choose (m + 1) : ℝ) / 2 ^ (2 * (m + 1)) := by
      have h1 : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ,
          Nat.choose_symm_half]; ring
      rw [h1]; push_cast
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ]
      field_simp
      ring
    rw [e]
    refine sq_to_inv (by positivity) hn (N := 2 * ((m + 1 : ℕ) : ℝ) + 1) (by push_cast; linarith) ?_
    exact central_pt (m + 1)

theorem binom_pt_le : ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ n → (n.choose k : ℝ) / 2 ^ n ≤ C / Real.sqrt n :=
  ⟨1, one_pos, fun _ k hn => pt_le k hn⟩

theorem abs_dn_le : ∃ C : ℝ, ∀ (n : ℕ) (c : ℝ), 1 ≤ n → |dn n c| ≤ C / Real.sqrt n := by
  refine ⟨2, fun n c hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have hnn : 0 ≤ 2 / Real.sqrt n := by positivity
  by_cases hodd : Odd n
  · rw [dn_odd hodd]; simpa using hnn
  have heven : Even n := Nat.not_odd_iff_even.mp hodd
  by_cases hc : c < 0
  · have : window n c = ∅ := by
      unfold window
      rw [Finset.filter_eq_empty_iff]
      intro ε _
      have := abs_nonneg (sumS ε)
      linarith
    unfold dn; rw [this]; simpa using hnn
  push_neg at hc
  have hn2 : 2 ≤ n := by
    obtain ⟨p, rfl⟩ := heven; omega
  set K : ℕ := 2 * ⌊c / 2⌋₊ with hK
  have h1 : (K : ℝ) ≤ c := by
    have := Nat.floor_le (show 0 ≤ c / 2 by positivity)
    rw [hK]; push_cast; linarith
  have h2 : c < K + 2 := by
    have := Nat.lt_floor_add_one (c / 2)
    rw [hK]; push_cast; linarith
  rw [dn_even heven (by omega) (K := K) ⟨⌊c / 2⌋₊, by omega⟩ h1 h2]
  have h2n : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hb : |2 * (-1 : ℝ) ^ ((n + K) / 2) * ((n - 1).choose ((n + K) / 2) : ℝ) / 2 ^ n|
      = ((n - 1).choose ((n + K) / 2) : ℝ) / 2 ^ (n - 1) := by
    have e : 2 * (-1 : ℝ) ^ ((n + K) / 2) * ((n - 1).choose ((n + K) / 2) : ℝ) / 2 ^ n
        = (-1 : ℝ) ^ ((n + K) / 2) * (((n - 1).choose ((n + K) / 2) : ℝ) / 2 ^ (n - 1)) := by
      rw [h2n]; field_simp
    rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
  rw [hb]
  have hp := pt_le (n := n - 1) ((n + K) / 2) (by omega)
  refine le_trans hp ?_
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have hs1 : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1
  have hle : Real.sqrt n ≤ 2 * Real.sqrt ((n - 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hn1.le]
    have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith
  rw [div_le_div_iff₀ hs1 hs]
  nlinarith

private lemma reduce_k (n : ℕ) (c : ℝ) (g : ℝ → ℝ) :
    (∑ ε ∈ window n c, sgn ε * g (sumS ε)) / 2 ^ n =
      ∑ k ∈ range (n + 1), if |(n : ℝ) - 2 * k| ≤ c then
        (-1 : ℝ) ^ k * ((n.choose k : ℝ) * g ((n : ℝ) - 2 * k) / 2 ^ n) else 0 := by
  rw [window_sum_g, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

private lemma small_case (n : ℕ) (c : ℝ) (g : ℝ → ℝ) (M : ℝ)
    (hM : ∀ k : ℕ, k ≤ n → |g ((n : ℝ) - 2 * k)| ≤ M) :
    |(∑ ε ∈ window n c, sgn ε * g (sumS ε)) / 2 ^ n| ≤ M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (Nat.zero_le _))
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [window_sum_g, abs_div, abs_of_pos h2, div_le_iff₀ h2]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * M = 2 ^ n * M := by
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast Nat.sum_range_choose n
  calc _ ≤ ∑ k ∈ range (n + 1), (n.choose k : ℝ) * M := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ n := by rw [mem_range] at hk; omega
        split_ifs
        · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (hM k hk') (by positivity)
        · simp; positivity
    _ = 2 ^ n * M := this
    _ = M * 2 ^ n := by ring

private lemma abel_alt (x : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    |∑ k ∈ Icc a b, (-1 : ℝ) ^ k * x k - (-1 : ℝ) ^ b * x b / 2|
      ≤ |x a| / 2 + (∑ k ∈ Ico a b, |x (k + 1) - x k|) / 2 := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton, Ico_self, sum_empty]
    have : (-1 : ℝ) ^ a * x a - (-1 : ℝ) ^ a * x a / 2 = (-1 : ℝ) ^ a * x a / 2 := by ring
    rw [this, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    norm_num
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hab]
    have e : ∑ k ∈ Icc a b, (-1 : ℝ) ^ k * x k + (-1 : ℝ) ^ (b + 1) * x (b + 1)
          - (-1 : ℝ) ^ (b + 1) * x (b + 1) / 2
        = (∑ k ∈ Icc a b, (-1 : ℝ) ^ k * x k - (-1 : ℝ) ^ b * x b / 2)
          + (-1 : ℝ) ^ b * (x b - x (b + 1)) / 2 := by
      rw [pow_succ]; ring
    rw [e]
    have h3 : |(-1 : ℝ) ^ b * (x b - x (b + 1)) / 2| = |x (b + 1) - x b| / 2 := by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
      norm_num
    calc _ ≤ |∑ k ∈ Icc a b, (-1 : ℝ) ^ k * x k - (-1 : ℝ) ^ b * x b / 2|
          + |(-1 : ℝ) ^ b * (x b - x (b + 1)) / 2| := abs_add_le _ _
      _ ≤ _ := by rw [h3]; linarith

private lemma alt_core (n : ℕ) (c B D : ℝ) (x : ℕ → ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hx : ∀ k, k ≤ n → |(n : ℝ) - 2 * k| ≤ c → |x k| ≤ B)
    (hd : ∀ k, k + 1 ≤ n → |(n : ℝ) - 2 * k| ≤ c → |(n : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)| ≤ c →
      |x (k + 1) - x k| ≤ D) :
    |∑ k ∈ range (n + 1), if |(n : ℝ) - 2 * k| ≤ c then (-1 : ℝ) ^ k * x k else 0| ≤ B + c * D := by
  rw [← Finset.sum_filter]
  set s := (range (n + 1)).filter (fun k : ℕ => |(n : ℝ) - 2 * k| ≤ c) with hs
  have hmem : ∀ k, k ∈ s ↔ k ≤ n ∧ |(n : ℝ) - 2 * k| ≤ c := by
    intro k; simp [hs, Nat.lt_succ_iff]
  have hcD : 0 ≤ c * D := mul_nonneg hc hD
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h]; simp; linarith
  · set a := s.min' h with ha_def
    set b := s.max' h with hb_def
    have ha : a ∈ s := Finset.min'_mem s h
    have hb : b ∈ s := Finset.max'_mem s h
    have hab : a ≤ b := Finset.min'_le s b hb
    rw [hmem] at ha hb
    have hconv : ∀ k, a ≤ k → k ≤ b → k ∈ s := by
      intro k h1 h2
      rw [hmem]
      refine ⟨by omega, ?_⟩
      have e1 : (a : ℝ) ≤ k := by exact_mod_cast h1
      have e2 : (k : ℝ) ≤ b := by exact_mod_cast h2
      have := abs_le.mp ha.2
      have := abs_le.mp hb.2
      rw [abs_le]; constructor <;> linarith
    have hs' : s = Icc a b := by
      ext k
      simp only [mem_Icc]
      constructor
      · intro hk; exact ⟨Finset.min'_le s k hk, Finset.le_max' s k hk⟩
      · rintro ⟨h1, h2⟩; exact hconv k h1 h2
    rw [hs']
    have hA := abel_alt x a b hab
    have hxa := hx a ha.1 ha.2
    have hxb := hx b hb.1 hb.2
    have hsum : ∑ k ∈ Ico a b, |x (k + 1) - x k| ≤ ((b - a : ℕ) : ℝ) * D := by
      have := Finset.sum_le_card_nsmul (Ico a b) (fun k => |x (k + 1) - x k|) D (by
        intro k hk
        rw [mem_Ico] at hk
        have k1 : k ∈ s := hconv k (by omega) (by omega)
        have k2 : k + 1 ∈ s := hconv (k + 1) (by omega) (by omega)
        rw [hmem] at k1 k2
        exact hd k k2.1 k1.2 k2.2)
      simpa using this
    have hlen : ((b - a : ℕ) : ℝ) ≤ c := by
      rw [Nat.cast_sub hab]
      have := abs_le.mp ha.2
      have := abs_le.mp hb.2
      linarith
    have hS : |∑ k ∈ Icc a b, (-1 : ℝ) ^ k * x k|
        ≤ |∑ k ∈ Icc a b, (-1 : ℝ) ^ k * x k - (-1 : ℝ) ^ b * x b / 2|
          + |(-1 : ℝ) ^ b * x b / 2| := by
      calc _ = |(∑ k ∈ Icc a b, (-1 : ℝ) ^ k * x k - (-1 : ℝ) ^ b * x b / 2)
              + (-1 : ℝ) ^ b * x b / 2| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have hb2 : |(-1 : ℝ) ^ b * x b / 2| = |x b| / 2 := by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; norm_num
    have hmul : ((b - a : ℕ) : ℝ) * D ≤ c * D := mul_le_mul_of_nonneg_right hlen hD
    linarith

private lemma diff_core (n k : ℕ) (hk : k + 1 ≤ n) (g : ℝ → ℝ) (s : ℝ) (hs : s = (n : ℝ) - 2 * k) :
    ((n.choose (k + 1) : ℝ) * g ((n : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) / 2 ^ n
        - (n.choose k : ℝ) * g ((n : ℝ) - 2 * k) / 2 ^ n) * (2 * ((k : ℝ) + 1))
      = (n.choose k : ℝ) / 2 ^ n * (((n : ℝ) + s) * g (s - 2) - ((n : ℝ) - s + 2) * g s) := by
  have hQ : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (n.choose k : ℝ) * ((n : ℝ) - k) := by
    have := Nat.choose_succ_right_eq n k
    have h2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub (by omega)]
    rw [← h2]; exact_mod_cast this
  have e : (n : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) = s - 2 := by rw [hs]; push_cast; ring
  rw [e]
  have h1 : ((n.choose (k + 1) : ℝ) * g (s - 2) / 2 ^ n - (n.choose k : ℝ) * g ((n : ℝ) - 2 * k) / 2 ^ n)
        * (2 * ((k : ℝ) + 1))
      = (2 * ((n.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) * g (s - 2)
          - 2 * ((k : ℝ) + 1) * (n.choose k : ℝ) * g ((n : ℝ) - 2 * k)) / 2 ^ n := by
    ring
  rw [h1, hQ, ← hs]
  have : (n : ℝ) - s + 2 = 2 * ((k : ℝ) + 1) := by rw [hs]; ring
  rw [this]
  have : (n : ℝ) + s = 2 * ((n : ℝ) - k) := by rw [hs]; ring
  rw [this]
  ring

private lemma diff_finish {Δ p N L t M : ℝ} (ht : 0 < t) (hL : t ^ 2 / 2 ≤ L) (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / t) (hN : |N| ≤ M) (h : Δ * L = p * N) : |Δ| ≤ 2 * M / t ^ 3 := by
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h1 : |Δ| * L = p * |N| := by
    have := congrArg abs h
    rwa [abs_mul, abs_mul, abs_of_pos hLpos, abs_of_nonneg hp0] at this
  have h2 : p * |N| ≤ M / t := by
    calc p * |N| ≤ (1 / t) * M := mul_le_mul hp hN (abs_nonneg _) (by positivity)
      _ = M / t := by ring
  have h3 : |Δ| * (t ^ 2 / 2) ≤ M / t :=
    le_trans (mul_le_mul_of_nonneg_left hL (abs_nonneg _)) (h1 ▸ h2)
  have h4 : |Δ| * (t ^ 2 / 2) * t ≤ M := by
    have := mul_le_mul_of_nonneg_right h3 ht.le
    rwa [div_mul_cancel₀ _ ht.ne'] at this
  rw [le_div_iff₀ (by positivity)]
  have : |Δ| * t ^ 3 = 2 * (|Δ| * (t ^ 2 / 2) * t) := by ring
  linarith

private lemma large_case {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (hn : 4 * κ ^ 2 + 4 ≤ (n : ℝ))
    (g : ℝ → ℝ) (Bg Mg : ℝ)
    (hg : ∀ s : ℝ, |s| ≤ κ * Real.sqrt n → |g s| ≤ Bg)
    (hN : ∀ s : ℝ, |s| ≤ κ * Real.sqrt n →
      |((n : ℝ) + s) * g (s - 2) - ((n : ℝ) - s + 2) * g s| ≤ Mg) :
    |(∑ ε ∈ window n (κ * Real.sqrt n), sgn ε * g (sumS ε)) / 2 ^ n|
      ≤ Bg / Real.sqrt n + κ * Real.sqrt n * (2 * Mg / Real.sqrt n ^ 3) := by
  have hn0 : (0 : ℝ) < n := by nlinarith [sq_nonneg κ]
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by nlinarith [sq_nonneg κ]
    exact_mod_cast this
  set t := Real.sqrt n with ht_def
  have ht : 0 < t := Real.sqrt_pos.mpr hn0
  have htsq : t ^ 2 = n := Real.sq_sqrt hn0.le
  have ht1 : 1 ≤ t := by
    rw [ht_def]; rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
  have ht2 : 2 * κ ≤ t := by
    rw [ht_def]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith))
  have hB0 : 0 ≤ Bg := le_trans (abs_nonneg _) (hg 0 (by simp; positivity))
  have hM0 : 0 ≤ Mg := le_trans (abs_nonneg _) (hN 0 (by simp; positivity))
  rw [reduce_k]
  refine alt_core n (κ * t) (Bg / t) (2 * Mg / t ^ 3)
    (fun k => (n.choose k : ℝ) * g ((n : ℝ) - 2 * k) / 2 ^ n) (by positivity) (by positivity)
    (by positivity) ?_ ?_ |>.trans (le_of_eq rfl)
  · intro k hk hc
    have hp := pt_le (n := n) k hn1
    have hp0 : 0 ≤ (n.choose k : ℝ) / 2 ^ n := by positivity
    have : (n.choose k : ℝ) * g ((n : ℝ) - 2 * k) / 2 ^ n
        = (n.choose k : ℝ) / 2 ^ n * g ((n : ℝ) - 2 * k) := by ring
    simp only [this]
    rw [abs_mul, abs_of_nonneg hp0]
    calc _ ≤ 1 / t * Bg := mul_le_mul hp (hg _ hc) (abs_nonneg _) (by positivity)
      _ = Bg / t := by ring
  · intro k hk hc1 hc2
    have hp := pt_le (n := n) k hn1
    have hp0 : 0 ≤ (n.choose k : ℝ) / 2 ^ n := by positivity
    have hdc := diff_core n k hk g ((n : ℝ) - 2 * k) rfl
    have hL : t ^ 2 / 2 ≤ 2 * ((k : ℝ) + 1) := by
      have := abs_le.mp hc1
      rw [htsq]
      nlinarith
    exact diff_finish ht hL hp0 hp (hN _ hc1) hdc

private lemma sqrt_facts {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ Real.sqrt n ∧ Real.sqrt n ^ 2 = n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, Real.sq_sqrt hn0.le⟩
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (by exact_mod_cast hn)

private lemma abs_le_n {n k : ℕ} (hk : k ≤ n) : |(n : ℝ) - 2 * k| ≤ n := by
  have : (k : ℝ) ≤ n := by exact_mod_cast hk
  have : (0 : ℝ) ≤ k := by positivity
  rw [abs_le]; constructor <;> linarith

theorem alt_sum_one {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(∑ ε ∈ window n (κ * Real.sqrt n), sgn ε * sumS ε) / 2 ^ n| ≤ C := by
  refine ⟨κ + 4 * κ * (κ + 1) ^ 2 + (4 * κ ^ 2 + 4), fun n hn => ?_⟩
  by_cases hl : 4 * κ ^ 2 + 4 ≤ (n : ℝ)
  · obtain ⟨ht1, htsq⟩ := sqrt_facts hn
    set t := Real.sqrt n with ht_def
    have ht : 0 < t := by linarith
    have H := large_case hκ hl (fun s => s) (κ * t) ((2 * κ ^ 2 + 4 * κ + 2) * t ^ 2)
      (fun s hs => hs) (by
        intro s hs
        beta_reduce
        have hn_eq : (n : ℝ) = t ^ 2 := htsq.symm
        rw [hn_eq]
        have hb := abs_le.mp hs
        have hs2 : s ^ 2 ≤ κ ^ 2 * t ^ 2 := by nlinarith
        have hkt : κ * t ≤ κ * t ^ 2 := by nlinarith
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg s, sq_nonneg κ, mul_nonneg hκ.le (sq_nonneg t)])
    refine le_trans H ?_
    have e : κ * t / t + κ * t * (2 * ((2 * κ ^ 2 + 4 * κ + 2) * t ^ 2) / t ^ 3)
        = κ + 4 * κ * (κ + 1) ^ 2 := by
      field_simp; ring
    rw [e]
    nlinarith [sq_nonneg κ]
  · push_neg at hl
    refine le_trans (small_case n _ (fun s => s) (4 * κ ^ 2 + 4) ?_) ?_
    · intro k hk
      exact le_trans (abs_le_n hk) hl.le
    · have : 0 ≤ κ + 4 * κ * (κ + 1) ^ 2 := by positivity
      linarith

theorem alt_sum_two {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(∑ ε ∈ window n (κ * Real.sqrt n), sgn ε * (sumS ε ^ 2 - n)) / 2 ^ n| ≤ C * Real.sqrt n := by
  refine ⟨(κ ^ 2 + 1) + 2 * κ * (2 * κ ^ 3 + 6 * κ ^ 2 + 10 * κ + 6)
      + ((4 * κ ^ 2 + 4) ^ 2 + (4 * κ ^ 2 + 4)), fun n hn => ?_⟩
  obtain ⟨ht1, htsq⟩ := sqrt_facts hn
  set t := Real.sqrt n with ht_def
  have ht : 0 < t := by linarith
  have hC1 : 0 ≤ (κ ^ 2 + 1) + 2 * κ * (2 * κ ^ 3 + 6 * κ ^ 2 + 10 * κ + 6) := by positivity
  by_cases hl : 4 * κ ^ 2 + 4 ≤ (n : ℝ)
  · have H := large_case hκ hl (fun s => s ^ 2 - (n : ℝ)) ((κ ^ 2 + 1) * t ^ 2)
      ((2 * κ ^ 3 + 6 * κ ^ 2 + 10 * κ + 6) * t ^ 3)
      (by
        intro s hs
        beta_reduce
        have hn_eq : (n : ℝ) = t ^ 2 := htsq.symm
        rw [hn_eq]
        have hb := abs_le.mp hs
        have hs2 : s ^ 2 ≤ κ ^ 2 * t ^ 2 := by nlinarith
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg s, sq_nonneg κ])
      (by
        intro s hs
        beta_reduce
        have hn_eq : (n : ℝ) = t ^ 2 := htsq.symm
        rw [hn_eq]
        have hb := abs_le.mp hs
        have hs2 : s ^ 2 ≤ κ ^ 2 * t ^ 2 := by nlinarith
        have hs3 : |s ^ 3| ≤ (κ * t) ^ 3 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hs 3
        have hs3' := abs_le.mp hs3
        have ht2 : t ^ 2 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
        have hk2 : κ ^ 2 * t ^ 2 ≤ κ ^ 2 * t ^ 3 :=
          mul_le_mul_of_nonneg_left ht2 (sq_nonneg κ)
        have hk1 : κ * t ≤ κ * t ^ 3 := by nlinarith [sq_nonneg t, mul_pos hκ ht]
        have hst : -(κ * t * t ^ 2) ≤ s * t ^ 2 ∧ s * t ^ 2 ≤ κ * t * t ^ 2 := by
          constructor <;> nlinarith [sq_nonneg t]
        have e : ((t ^ 2 + s) * ((s - 2) ^ 2 - t ^ 2) - (t ^ 2 - s + 2) * (s ^ 2 - t ^ 2))
            = 2 * s ^ 3 - 6 * s ^ 2 - 6 * (s * t ^ 2) + 6 * t ^ 2 + 4 * s := by ring
        rw [e, abs_le]
        have c3 : (κ * t) ^ 3 = κ ^ 3 * t ^ 3 := by ring
        have c4 : κ * t * t ^ 2 = κ * t ^ 3 := by ring
        have c5 : κ ^ 3 * t ^ 3 ≥ 0 := by positivity
        rw [c3] at hs3'
        rw [c4] at hst
        have p1 : 0 ≤ κ ^ 2 * t ^ 3 := by positivity
        have p2 : 0 ≤ κ * t ^ 3 := by positivity
        have p3 : 0 ≤ t ^ 3 := by positivity
        have p4 : 0 ≤ t ^ 2 := by positivity
        have p5 : 0 ≤ s ^ 2 := sq_nonneg s
        constructor <;> linarith [hs3'.1, hs3'.2, hst.1, hst.2, hs2, hk2, hk1, ht2, hb.1, hb.2])
    refine le_trans H ?_
    have e : (κ ^ 2 + 1) * t ^ 2 / t + κ * t * (2 * ((2 * κ ^ 3 + 6 * κ ^ 2 + 10 * κ + 6) * t ^ 3) / t ^ 3)
        = ((κ ^ 2 + 1) + 2 * κ * (2 * κ ^ 3 + 6 * κ ^ 2 + 10 * κ + 6)) * t := by
      field_simp
    rw [e]
    have : 0 ≤ (4 * κ ^ 2 + 4) ^ 2 + (4 * κ ^ 2 + 4) := by positivity
    nlinarith
  · push_neg at hl
    refine le_trans (small_case n _ (fun s => s ^ 2 - (n : ℝ)) ((4 * κ ^ 2 + 4) ^ 2 + (4 * κ ^ 2 + 4)) ?_) ?_
    · intro k hk
      beta_reduce
      have h1 := abs_le_n hk
      have h0 : (0 : ℝ) ≤ n := by positivity
      have hs := abs_le.mp h1
      have hs2 : ((n : ℝ) - 2 * k) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      have hn2 : (n : ℝ) ^ 2 ≤ (4 * κ ^ 2 + 4) ^ 2 := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((n : ℝ) - 2 * k)]
    · have : 0 ≤ (4 * κ ^ 2 + 4) ^ 2 + (4 * κ ^ 2 + 4) := by positivity
      nlinarith

end SBPParity
