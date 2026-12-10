/-
Lemma 4.7 (`l:pair`), exact part: the Walsh–Krawtchouk expansion of `q_n(t)` and of
`𝔼[π(g)σ(X₁) 𝟙(both)]`, the low and high Walsh levels of the window indicator, and the
exact second-moment formula `𝔼Z² = 2ⁿ ∑ₕ C(n,h) q(h)^m`.
-/
import SBPParity.PairDefs

open Finset
open scoped BigOperators Classical

namespace SBPParity

/-! ### Helper lemmas: Walsh analysis on `{±1}ⁿ` -/

private lemma uval_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma chi_mul_self {n : ℕ} (S : Finset (Fin n)) (ε : SignVec n) :
    chi S ε * chi S ε = 1 := by
  unfold chi; rw [← Finset.prod_mul_distrib]; simp [uval_mul_self]

private lemma chi_mul_apply {n : ℕ} (S : Finset (Fin n)) (s ε : SignVec n) :
    chi S (s * ε) = chi S s * chi S ε := by
  unfold chi; rw [← Finset.prod_mul_distrib]; simp [Pi.mul_apply, Units.val_mul, Int.cast_mul]

/-- Walsh coefficient. -/
private noncomputable def hat {n : ℕ} (F : SignVec n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ ε, F ε * chi S ε) / 2 ^ n

private lemma kernel {n : ℕ} (ε η : SignVec n) :
    ∑ S : Finset (Fin n), chi S ε * chi S η = if ε = η then 2 ^ n else 0 := by
  have : ∑ S : Finset (Fin n), chi S ε * chi S η =
      ∏ i, (1 + ((ε i : ℤ) : ℝ) * ((η i : ℤ) : ℝ)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold chi; rw [Finset.prod_mul_distrib]
  rw [this]
  split_ifs with h
  · subst h; simp only [uval_mul_self]; norm_num
  · obtain ⟨i, hi⟩ : ∃ i, ε i ≠ η i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases Int.units_eq_one_or (ε i) with h1 | h1 <;>
      rcases Int.units_eq_one_or (η i) with h2 | h2 <;> simp_all

private lemma inversion {n : ℕ} (F : SignVec n → ℝ) (η : SignVec n) :
    F η = ∑ S : Finset (Fin n), hat F S * chi S η := by
  have h2 : (2:ℝ) ^ n ≠ 0 := by positivity
  calc F η = ∑ ε, F ε / 2 ^ n * (if ε = η then 2 ^ n else 0) := by
        simp [h2]
    _ = ∑ ε, F ε / 2 ^ n * ∑ S : Finset (Fin n), chi S ε * chi S η := by simp_rw [kernel]
    _ = ∑ ε, ∑ S : Finset (Fin n), F ε * chi S ε / 2 ^ n * chi S η := by
        refine sum_congr rfl fun ε _ => ?_; rw [mul_sum]
        refine sum_congr rfl fun S _ => ?_; ring
    _ = ∑ S : Finset (Fin n), ∑ ε, F ε * chi S ε / 2 ^ n * chi S η := sum_comm
    _ = _ := by
        refine sum_congr rfl fun S _ => ?_; rw [hat, sum_div, sum_mul]

private lemma walsh_conv {n : ℕ} (H F : SignVec n → ℝ) (s : SignVec n) :
    (∑ ε, H ε * F (s * ε)) / 2 ^ n = ∑ S : Finset (Fin n), hat H S * hat F S * chi S s := by
  calc (∑ ε, H ε * F (s * ε)) / 2 ^ n
      = (∑ ε, ∑ S : Finset (Fin n), H ε * chi S ε * (hat F S * chi S s)) / 2 ^ n := by
        congr 1; refine sum_congr rfl fun ε _ => ?_
        rw [inversion F (s * ε), mul_sum]; refine sum_congr rfl fun S _ => ?_
        rw [chi_mul_apply]; ring
    _ = ∑ S : Finset (Fin n), (∑ ε, H ε * chi S ε) / 2 ^ n * (hat F S * chi S s) := by
        rw [sum_comm, sum_div]; refine sum_congr rfl fun S _ => ?_; rw [← sum_mul, mul_div_right_comm]
    _ = _ := by
        refine sum_congr rfl fun S _ => ?_; simp only [hat]; ring

private lemma sumS_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : SignVec n) :
    sumS (ε ∘ σ) = sumS ε := by
  unfold sumS; exact Equiv.sum_comp σ (fun i => ((ε i : ℤ) : ℝ))

private lemma chi_map {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (ε : SignVec n) :
    chi (S.map σ.toEmbedding) ε = chi S (ε ∘ σ) := by
  unfold chi; rw [Finset.prod_map]; rfl

private lemma hat_winF_map {n : ℕ} (c : ℝ) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    hat (winF c) (S.map σ.toEmbedding) = hat (winF c) S := by
  unfold hat; congr 1
  simp_rw [chi_map]
  let e : SignVec n ≃ SignVec n := Equiv.arrowCongr σ.symm (Equiv.refl ℤˣ)
  have he : ∀ ε, e ε = ε ∘ σ := fun ε => by
    ext i; simp [e, Equiv.arrowCongr_apply]
  rw [← Equiv.sum_comp e (fun η => winF c η * chi S η)]
  refine sum_congr rfl fun ε _ => ?_
  simp only [he]
  congr 1; unfold winF; rw [sumS_perm]

private lemma exists_perm_map {n : ℕ} (S T : Finset (Fin n)) (h : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = T := by
  have hc : Fintype.card {x // x ∈ S} = Fintype.card {x // x ∈ T} := by simp [h]
  let e : {x // x ∈ S} ≃ {x // x ∈ T} := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    rw [Finset.mem_map] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    exact Equiv.extendSubtype_mem e i hi
  · simp [h]

private lemma card_Tk {n k : ℕ} (hk : k ≤ n) :
    (univ.filter fun i : Fin n => i.val < k).card = k := by
  calc _ = ((univ.filter fun i : Fin n => i.val < k).map Fin.valEmbedding).card := (card_map _).symm
    _ = (range k).card := by
      congr 1; ext m
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
    _ = k := card_range k

private lemma hat_winF {n : ℕ} (c : ℝ) (S : Finset (Fin n)) : hat (winF c) S = fk n c S.card := by
  have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
  obtain ⟨σ, hσ⟩ := exists_perm_map S (univ.filter fun i : Fin n => i.val < S.card)
    (by rw [card_Tk hS])
  rw [← hat_winF_map c σ S, hσ]; rfl

open Polynomial in
private lemma coeff_one_sub_X_pow (h j : ℕ) :
    ((1 - X : ℝ[X]) ^ h).coeff j = (-1) ^ j * (h.choose j : ℝ) := by
  induction h generalizing j with
  | zero => cases j <;> simp [coeff_one]
  | succ h ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    cases j with
    | zero => simp [ih]
    | succ j =>
      rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ]; push_cast; ring

open Polynomial in
private lemma chi_sum_card {n : ℕ} (s : SignVec n) (k : ℕ) :
    ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card = k), chi S s =
      kraw n (univ.filter (fun i => s i = -1)).card k := by
  set h := (univ.filter (fun i => s i = -1)).card with hh
  set P : ℝ[X] := ∏ i, (1 + C (((s i : ℤ) : ℝ)) * X) with hP
  have hP1 : P = ∑ S : Finset (Fin n), C (chi S s) * X ^ S.card := by
    rw [hP, prod_one_add, powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_const, chi, map_prod]
  have hP2 : P = (1 - X) ^ h * (1 + X) ^ (n - h) := by
    rw [hP, ← prod_filter_mul_prod_filter_not univ (fun i => s i = -1)]
    congr 1
    · rw [prod_congr rfl (g := fun _ => 1 - X), prod_const]
      intro i hi; rw [mem_filter] at hi; rw [hi.2]; simp [sub_eq_add_neg]
    · have hc : (univ.filter (fun i => ¬ s i = -1)).card = n - h := by
        have := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n)))
          (fun i => s i = -1)
        simp only [card_univ, Fintype.card_fin] at this
        omega
      rw [prod_congr rfl (g := fun _ => 1 + X), prod_const, hc]
      intro i hi; rw [mem_filter] at hi
      rcases Int.units_eq_one_or (s i) with h1 | h1
      · rw [h1]; simp
      · exact absurd h1 hi.2
  have hcoef1 : P.coeff k =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card = k), chi S s := by
    rw [hP1, finset_sum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [sum_ite, sum_const_zero, add_zero]
    refine sum_congr ?_ fun _ _ => rfl
    ext S; simp [eq_comm]
  have hcoef2 : P.coeff k = kraw n h k := by
    rw [hP2, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    unfold kraw
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_one_add_X_pow, coeff_one_sub_X_pow]
  rw [← hcoef1, hcoef2]

/-- Grouping a Walsh sum by the level `|S|`. -/
private lemma sum_by_card {n : ℕ} (g : ℕ → ℝ) (s : SignVec n) :
    ∑ S : Finset (Fin n), g S.card * chi S s =
      ∑ k ∈ range (n + 1), g k * kraw n (univ.filter (fun i => s i = -1)).card k := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (n + 1)) (g := Finset.card)]
  · refine sum_congr rfl fun k _ => ?_
    rw [← chi_sum_card, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [(mem_filter.1 hS).2]
  · intro S _
    have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    exact mem_range.2 (by omega)

private lemma hamming_eq {n : ℕ} (x y : SignVec n) :
    hamming x y = (univ.filter (fun i => (x * y) i = -1)).card := by
  unfold hamming
  congr 1; ext i
  simp only [mem_filter, mem_univ, true_and, Pi.mul_apply]
  rcases Int.units_eq_one_or (x i) with h1 | h1 <;>
    rcases Int.units_eq_one_or (y i) with h2 | h2 <;> simp [h1, h2]

private lemma q2_conv {n : ℕ} (c : ℝ) (x y : SignVec n) :
    q2 c x y = (∑ ε, winF c ε * winF c ((x * y) * ε)) / 2 ^ n := by
  unfold q2
  congr 1
  rw [Finset.natCast_card_filter]
  rw [← Equiv.sum_comp (Equiv.mulRight x) (fun ε => winF c ε * winF c (x * y * ε))]
  refine sum_congr rfl fun g _ => ?_
  have h1 : sumS (g * x) = ip g x := by
    unfold sumS ip; simp [Pi.mul_apply, Units.val_mul, Int.cast_mul]
  have h2 : sumS (x * y * (g * x)) = ip g y := by
    unfold sumS ip
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Units.val_mul, Int.cast_mul]
    linear_combination (((g i : ℤ) : ℝ) * ((y i : ℤ) : ℝ)) * uval_mul_self (x i)
  simp only [Equiv.coe_mulRight, winF, h1, h2]
  split_ifs <;> simp_all

private lemma sgn_eq_chi {n : ℕ} (ε : SignVec n) : sgn ε = chi univ ε := by
  unfold sgn chi; push_cast; rfl

private lemma sgn_mul {n : ℕ} (g x : SignVec n) : sgn (g * x) = sgn g * sgn x := by
  rw [sgn_eq_chi, sgn_eq_chi, sgn_eq_chi, chi_mul_apply]

private lemma hat_sgn {n : ℕ} (H : SignVec n → ℝ) (S : Finset (Fin n)) :
    hat (fun ε => sgn ε * H ε) S = hat H Sᶜ := by
  unfold hat; congr 1
  refine sum_congr rfl fun ε _ => ?_
  have h1 : sgn ε = chi S ε * chi Sᶜ ε := by
    rw [sgn_eq_chi]; unfold chi; rw [prod_mul_prod_compl]
  simp only [h1]
  linear_combination (H ε * chi Sᶜ ε) * chi_mul_self S ε

private lemma q2par_conv {n : ℕ} (c : ℝ) (x y : SignVec n) :
    q2par c x y = (∑ ε, (sgn ε * winF c ε) * winF c ((x * y) * ε)) / 2 ^ n := by
  unfold q2par
  congr 1
  rw [sum_filter]
  rw [← Equiv.sum_comp (Equiv.mulRight x)
    (fun ε => (sgn ε * winF c ε) * winF c (x * y * ε))]
  refine sum_congr rfl fun g _ => ?_
  have h1 : sumS (g * x) = ip g x := by
    unfold sumS ip; simp [Pi.mul_apply, Units.val_mul, Int.cast_mul]
  have h2 : sumS (x * y * (g * x)) = ip g y := by
    unfold sumS ip
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Units.val_mul, Int.cast_mul]
    linear_combination (((g i : ℤ) : ℝ) * ((y i : ℤ) : ℝ)) * uval_mul_self (x i)
  simp only [Equiv.coe_mulRight, winF, h1, h2, sgn_mul]
  split_ifs <;> simp_all

private lemma sumS_eq_chi {n : ℕ} (ε : SignVec n) : sumS ε = ∑ i, chi {i} ε := by
  unfold sumS chi; simp

private lemma sumS_sq_eq {n : ℕ} (ε : SignVec n) :
    sumS ε ^ 2 = n + ∑ i, ∑ j ∈ univ.erase i, chi {i, j} ε := by
  unfold sumS; rw [sq, sum_mul_sum]
  have : ∀ i : Fin n, ∑ j, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) =
      1 + ∑ j ∈ univ.erase i, chi {i, j} ε := by
    intro i; rw [← add_sum_erase _ _ (mem_univ i), uval_mul_self]; congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [chi, prod_pair (ne_of_mem_erase hj).symm]
  simp_rw [this]; rw [sum_add_distrib]; simp

private lemma hat_lin {n : ℕ} (H : SignVec n → ℝ) :
    (∑ ε, H ε * sumS ε) / 2 ^ n = ∑ i, hat H {i} := by
  simp only [hat]; rw [← sum_div]; congr 1
  simp_rw [sumS_eq_chi, mul_sum]; exact sum_comm

private lemma hat_sq {n : ℕ} (H : SignVec n → ℝ) :
    (∑ ε, H ε * sumS ε ^ 2) / 2 ^ n =
      n * hat H ∅ + ∑ i, ∑ j ∈ univ.erase i, hat H {i, j} := by
  have e1 : ∑ ε, H ε * sumS ε ^ 2 =
      n * ∑ ε, H ε * chi ∅ ε + ∑ i, ∑ j ∈ univ.erase i, ∑ ε, H ε * chi {i, j} ε := by
    simp_rw [sumS_sq_eq, mul_add, sum_add_distrib, mul_sum]
    congr 1
    · refine sum_congr rfl fun ε _ => ?_; simp [chi]; ring
    · rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
  simp only [hat]; rw [e1, add_div, mul_div_assoc]; congr 1
  rw [sum_div]; refine sum_congr rfl fun i _ => ?_; rw [sum_div]

private lemma sum_winF_mul {n : ℕ} (c : ℝ) (f : SignVec n → ℝ) :
    ∑ ε, winF c ε * f ε = ∑ ε ∈ window n c, f ε := by
  rw [window, sum_filter]; refine sum_congr rfl fun ε _ => ?_; unfold winF; split_ifs <;> simp

private lemma sum_hamming {n : ℕ} (x : SignVec n) (Ψ : ℕ → ℝ) :
    ∑ y, Ψ (hamming x y) = ∑ h ∈ range (n + 1), (n.choose h : ℝ) * Ψ h := by
  have h1 : ∑ y, Ψ (hamming x y) = ∑ T : Finset (Fin n), Ψ T.card := by
    apply Finset.sum_nbij' (fun y => univ.filter fun i => x i ≠ y i)
      (fun T i => if i ∈ T then -x i else x i)
    · intros; simp
    · intros; simp
    · intro y _; funext i
      by_cases h : x i = y i
      · simp [h]
      · simp only [mem_filter, mem_univ, true_and]
        rcases Int.units_eq_one_or (x i) with h1 | h1 <;>
          rcases Int.units_eq_one_or (y i) with h2 | h2 <;> simp_all
    · intro T _; ext i
      by_cases hi : i ∈ T
      · simp only [mem_filter, mem_univ, true_and, hi, if_true, iff_true]
        rcases Int.units_eq_one_or (x i) with h1 | h1 <;> simp [h1]
      · simp [hi]
    · intro y _; rfl
  rw [h1]
  have := sum_powerset_apply_card Ψ (x := (univ : Finset (Fin n)))
  rw [powerset_univ] at this
  rw [this]; simp [nsmul_eq_mul]

/-! ### Main results -/

theorem q2_walsh {n : ℕ} (c : ℝ) (x y : SignVec n) :
    q2 c x y = ∑ k ∈ range (n + 1), fk n c k ^ 2 * kraw n (hamming x y) k := by
  rw [q2_conv, walsh_conv, hamming_eq, ← sum_by_card]
  refine sum_congr rfl fun S _ => ?_
  rw [hat_winF, sq]

theorem q2par_walsh {n : ℕ} (c : ℝ) (x y : SignVec n) :
    q2par c x y = ∑ k ∈ range (n + 1), fk n c (n - k) * fk n c k * kraw n (hamming x y) k := by
  rw [q2par_conv, walsh_conv, hamming_eq]
  convert sum_by_card (fun k => fk n c (n - k) * fk n c k) (x * y) using 1
  refine sum_congr rfl fun S _ => ?_
  rw [hat_sgn, hat_winF, hat_winF, card_compl, Fintype.card_fin]

theorem fk_zero (n : ℕ) (c : ℝ) : fk n c 0 = Pn n c := by
  unfold fk Pn window
  congr 1
  rw [natCast_card_filter]
  refine sum_congr rfl fun ε _ => ?_
  simp [chi, winF]

theorem fk_self (n : ℕ) (c : ℝ) : fk n c n = dn n c := by
  unfold fk dn window
  congr 1
  rw [sum_filter]
  refine sum_congr rfl fun ε _ => ?_
  have : (univ.filter fun i : Fin n => i.val < n) = univ := by ext i; simp
  rw [this, ← sgn_eq_chi]
  unfold winF; split_ifs <;> simp

theorem fk_odd {n k : ℕ} (c : ℝ) (hk : Odd k) (hkn : k ≤ n) : fk n c k = 0 := by
  set T := univ.filter fun i : Fin n => i.val < k with hT
  set A := ∑ ε : SignVec n, winF c ε * chi T ε with hA
  have key : A = -A := by
    conv_lhs => rw [hA, ← Equiv.sum_comp (Equiv.neg (SignVec n))]
    rw [hA, ← sum_neg_distrib]
    refine sum_congr rfl fun ε _ => ?_
    have h1 : winF c (-ε) = winF c ε := by
      unfold winF sumS; simp [sum_neg_distrib, abs_neg]
    have h2 : chi T (-ε) = - chi T ε := by
      unfold chi; simp only [Pi.neg_apply, Units.val_neg, Int.cast_neg]
      rw [prod_neg, hT, card_Tk hkn, hk.neg_one_pow]; ring
    simp only [Equiv.neg_apply, h1, h2]; ring
  have hA0 : A = 0 := by linarith
  unfold fk; rw [← hT, ← hA, hA0, zero_div]

theorem fk_two {n : ℕ} (c : ℝ) (hn : 2 ≤ n) :
    fk n c 2 = Pn n c * (mu2 n c - 1) / ((n : ℝ) - 1) := by
  have hsq := hat_sq (n := n) (winF c)
  have h0 : hat (n := n) (winF c) ∅ = Pn n c := by rw [hat_winF, card_empty, fk_zero]
  have h2 : ∀ i : Fin n, ∑ j ∈ univ.erase i, hat (winF c) {i, j} = ((n:ℝ) - 1) * fk n c 2 := by
    intro i
    rw [sum_congr rfl (g := fun _ => fk n c 2), sum_const, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
    · simp
    · intro j hj; rw [hat_winF, card_pair (ne_of_mem_erase hj).symm]
  simp only [h2, h0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_winF_mul] at hsq
  have hn1 : (n:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n:ℝ) ≠ 0 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2n : (2:ℝ) ^ n ≠ 0 := by positivity
  unfold mu2
  by_cases hW : (window n c).card = 0
  · have hE : window n c = ∅ := card_eq_zero.1 hW
    have hP : Pn n c = 0 := by unfold Pn; rw [hW]; simp
    rw [hE, sum_empty, zero_div, hP] at hsq
    rw [hP, zero_mul, zero_div]
    have : (n:ℝ) * (((n:ℝ) - 1) * fk n c 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hn0
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' hn1
      · exact h'
  · unfold Pn at hsq ⊢
    have hW' : ((window n c).card : ℝ) ≠ 0 := by exact_mod_cast hW
    field_simp
    field_simp at hsq
    linear_combination (-1) * hsq

theorem fk_sub_one {n : ℕ} (c : ℝ) (hn : 1 ≤ n) :
    fk n c (n - 1) * n = (∑ ε ∈ window n c, sgn ε * sumS ε) / 2 ^ n := by
  have hl := hat_lin (n := n) (fun ε => sgn ε * winF c ε)
  have h1 : ∀ i : Fin n, hat (fun ε => sgn ε * winF c ε) {i} = fk n c (n - 1) := by
    intro i; rw [hat_sgn, hat_winF, card_compl, card_singleton, Fintype.card_fin]
  simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  rw [mul_comm, ← hl, ← sum_winF_mul]
  congr 1; refine sum_congr rfl fun ε _ => ?_; ring

theorem fk_sub_two {n : ℕ} (c : ℝ) (hn : 2 ≤ n) :
    fk n c (n - 2) * ((n : ℝ) * ((n : ℝ) - 1)) =
      (∑ ε ∈ window n c, sgn ε * (sumS ε ^ 2 - n)) / 2 ^ n := by
  have hsq := hat_sq (n := n) (fun ε => sgn ε * winF c ε)
  have h0 : hat (n := n) (fun ε => sgn ε * winF c ε) ∅ = dn n c := by
    rw [hat_sgn, hat_winF, compl_empty, card_univ, Fintype.card_fin, fk_self]
  have h2 : ∀ i : Fin n, ∑ j ∈ univ.erase i, hat (fun ε => sgn ε * winF c ε) {i, j} =
      ((n:ℝ) - 1) * fk n c (n - 2) := by
    intro i
    rw [sum_congr rfl (g := fun _ => fk n c (n - 2)), sum_const, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
    · simp
    · intro j hj
      rw [hat_sgn, hat_winF, card_compl, card_pair (ne_of_mem_erase hj).symm, Fintype.card_fin]
  simp only [h2, h0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq
  have e : (∑ ε ∈ window n c, sgn ε * (sumS ε ^ 2 - n)) =
      (∑ ε : SignVec n, sgn ε * winF c ε * sumS ε ^ 2) - n * ∑ ε ∈ window n c, sgn ε := by
    have e2 : (∑ ε : SignVec n, sgn ε * winF c ε * sumS ε ^ 2) =
        ∑ ε ∈ window n c, sgn ε * sumS ε ^ 2 := by
      rw [← sum_winF_mul]; exact sum_congr rfl fun ε _ => by ring
    rw [e2, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ε _ => by ring
  rw [e, sub_div, hsq]; unfold dn; ring

/-- Parseval: `∑ₖ C(n,k) f̂ₖ² = 𝔼 f² = P_{κ,n}`. -/
theorem sum_choose_fk_sq (n : ℕ) (c : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * fk n c k ^ 2 = Pn n c := by
  have h := walsh_conv (n := n) (winF c) (winF c) 1
  have hchi : ∀ S : Finset (Fin n), chi S (1 : SignVec n) = 1 := by intro S; simp [chi]
  simp only [one_mul, hchi, mul_one, hat_winF] at h
  have hP : (∑ ε : SignVec n, winF c ε * winF c ε) / 2 ^ n = Pn n c := by
    unfold Pn window; rw [natCast_card_filter]; congr 1
    refine sum_congr rfl fun ε _ => ?_; unfold winF; split_ifs <;> simp
  have hc := sum_powerset_apply_card (fun k => fk n c k ^ 2) (x := (univ : Finset (Fin n)))
  rw [powerset_univ] at hc
  rw [← hP, h]
  simp only [← sq, hc, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem kraw_zero (n h : ℕ) : kraw n h 0 = 1 := by
  unfold kraw; simp

theorem kraw_one {n h : ℕ} (hh : h ≤ n) : kraw n h 1 = (n : ℝ) - 2 * h := by
  unfold kraw; simp [sum_range_succ]; rw [Nat.cast_sub hh]; ring

theorem kraw_two {n h : ℕ} (hh : h ≤ n) : kraw n h 2 = (((n : ℝ) - 2 * h) ^ 2 - n) / 2 := by
  unfold kraw; simp [sum_range_succ, Nat.cast_choose_two]; rw [Nat.cast_sub hh]; ring

/-- `|Kₖ(h)| ≤ C(n,k)`. -/
theorem abs_kraw_le (n h k : ℕ) (hh : h ≤ n) : |kraw n h k| ≤ (n.choose k : ℝ) := by
  unfold kraw
  calc |∑ j ∈ range (k+1), (-1 : ℝ) ^ j * (h.choose j : ℝ) * ((n-h).choose (k-j) : ℝ)|
      ≤ ∑ j ∈ range (k+1), |(-1 : ℝ) ^ j * (h.choose j : ℝ) * ((n-h).choose (k-j) : ℝ)| :=
        abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ range (k+1), (h.choose j : ℝ) * ((n-h).choose (k-j) : ℝ) := by
        refine sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; simp
    _ = (n.choose k : ℝ) := by
        have := Nat.add_choose_eq h (n - h) k
        rw [Nat.add_sub_cancel' hh, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
        rw [this]; push_cast; rfl

/-- The exact second moment: `𝔼Z² = 2ⁿ ∑ₕ C(n,h) q(h)^m`, with `q(h) = ∑ₖ f̂ₖ² Kₖ(h)`. -/
theorem secondMoment_eq {m n : ℕ} (c : ℝ) :
    (∑ G : Fin m → SignVec n, (Z c G : ℝ) ^ 2) / 2 ^ (n * m) =
      2 ^ n * ∑ h ∈ range (n + 1),
        (n.choose h : ℝ) * (∑ k ∈ range (n + 1), fk n c k ^ 2 * kraw n h k) ^ m := by
  have hZ : ∀ G : Fin m → SignVec n, (Z c G : ℝ) ^ 2 =
      ∑ x, ∑ y, ∏ j, (if |ip (G j) x| ≤ c ∧ |ip (G j) y| ≤ c then (1:ℝ) else 0) := by
    intro G
    unfold Z; rw [natCast_card_filter, sq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [prod_boole, ite_zero_mul_ite_zero, one_mul]
    congr 1; simp only [mem_univ, true_implies, forall_and]
  have hrow : ∀ x y : SignVec n, ∑ G : Fin m → SignVec n,
      ∏ j, (if |ip (G j) x| ≤ c ∧ |ip (G j) y| ≤ c then (1:ℝ) else 0) = (2 ^ n * q2 c x y) ^ m := by
    intro x y
    rw [← Fintype.prod_sum (fun (_ : Fin m) (g : SignVec n) =>
      if |ip g x| ≤ c ∧ |ip g y| ≤ c then (1:ℝ) else 0)]
    rw [prod_const, card_univ, Fintype.card_fin]
    congr 1
    unfold q2; rw [natCast_card_filter]; field_simp
  have h2n : (2:ℝ) ^ n ≠ 0 := by positivity
  calc (∑ G : Fin m → SignVec n, (Z c G : ℝ) ^ 2) / 2 ^ (n * m)
      = (∑ x : SignVec n, ∑ y : SignVec n, (2 ^ n * q2 c x y) ^ m) / 2 ^ (n * m) := by
        congr 1; simp_rw [hZ]; rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun y _ => hrow x y
    _ = ∑ x : SignVec n, ∑ y : SignVec n, q2 c x y ^ m := by
        rw [sum_div]; refine sum_congr rfl fun x _ => ?_; rw [sum_div]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_pow, pow_mul]; field_simp
    _ = ∑ x : SignVec n, ∑ h ∈ range (n+1),
          (n.choose h : ℝ) * (∑ k ∈ range (n + 1), fk n c k ^ 2 * kraw n h k) ^ m := by
        refine sum_congr rfl fun x _ => ?_
        simp_rw [q2_walsh]
        exact sum_hamming x (fun h => (∑ k ∈ range (n + 1), fk n c k ^ 2 * kraw n h k) ^ m)
    _ = _ := by rw [sum_const, card_univ]; simp [nsmul_eq_mul]

end SBPParity
