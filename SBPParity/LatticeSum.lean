/-
Riemann sums of a Gaussian along one parity class of `h`, used in the second-moment limit
(Lemma 3.1): the terms with even `h` and those with odd `h` each give one half of the integral.
-/
import SBPParity.GaussFacts

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace SBPParity

/-! ### Sum–integral comparison along an arithmetic progression -/

/-- For an antitone `A`, `∫_c^{c+sN} A ≤ s ∑_{k<N} A(c+sk) ≤ ∫_c^{c+sN} A + s(A(c) − A(c+sN))`. -/
private lemma antitone_sum_integral {A : ℝ → ℝ} (hA : Antitone A) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    ∀ N : ℕ, (∫ x in c..c + s * N, A x) ≤ ∑ k ∈ range N, s * A (c + s * k) ∧
      ∑ k ∈ range N, s * A (c + s * k) ≤
        (∫ x in c..c + s * N, A x) + s * (A c - A (c + s * N)) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have hadd : (∫ x in c..c + s * ((N + 1 : ℕ) : ℝ), A x) =
        (∫ x in c..c + s * N, A x) + ∫ x in c + s * N..c + s * ((N + 1 : ℕ) : ℝ), A x :=
      (intervalIntegral.integral_add_adjacent_intervals hA.intervalIntegrable
        hA.intervalIntegrable).symm
    have hle : c + s * N ≤ c + s * ((N + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have hlen : c + s * ((N + 1 : ℕ) : ℝ) - (c + s * N) = s := by push_cast; ring
    have h1 : s * A (c + s * ((N + 1 : ℕ) : ℝ)) ≤
        ∫ x in c + s * N..c + s * ((N + 1 : ℕ) : ℝ), A x := by
      have := intervalIntegral.integral_mono_on (μ := volume)
        (f := fun _ => A (c + s * ((N + 1 : ℕ) : ℝ))) (g := A) hle intervalIntegrable_const hA.intervalIntegrable (fun x hx => hA hx.2)
      rwa [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
    have h2 : (∫ x in c + s * N..c + s * ((N + 1 : ℕ) : ℝ), A x) ≤ s * A (c + s * N) := by
      have := intervalIntegral.integral_mono_on (μ := volume) (f := A)
        (g := fun _ => A (c + s * N)) hle hA.intervalIntegrable intervalIntegrable_const (fun x hx => hA hx.1)
      rwa [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
    rw [sum_range_succ, hadd]
    obtain ⟨ih1, ih2⟩ := ih
    constructor <;> linarith

/-- The antitone part of a function that is decreasing on `[0, ∞)`, cut off at `L`. -/
private noncomputable def Acut (G : ℝ → ℝ) (L x : ℝ) : ℝ :=
  if x ≤ 0 then G 0 else if x ≤ L then G x else 0

private lemma Acut_nonneg {G : ℝ → ℝ} (hG0 : ∀ x, 0 ≤ G x) (L x : ℝ) : 0 ≤ Acut G L x := by
  unfold Acut
  split_ifs
  · exact hG0 _
  · exact hG0 _
  · exact le_refl _

private lemma Acut_antitone {G : ℝ → ℝ} (hG0 : ∀ x, 0 ≤ G x) (hGa : AntitoneOn G (Set.Ici 0))
    (L : ℝ) : Antitone (Acut G L) := by
  intro x y hxy
  unfold Acut
  split_ifs <;>
  first
  | exact le_refl _
  | exact hG0 _
  | (exfalso; linarith)
  | exact hGa (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)

private lemma integral_Acut {G : ℝ → ℝ} (hG0 : ∀ x, 0 ≤ G x) (hGa : AntitoneOn G (Set.Ici 0))
    {L c b : ℝ} (hL : 0 ≤ L) (hc : c ≤ 0) (hb : L ≤ b) :
    ∫ x in c..b, Acut G L x = -c * G 0 + ∫ x in (0 : ℝ)..L, G x := by
  have hA := Acut_antitone hG0 hGa L
  have s1 : (∫ x in c..0, Acut G L x) + (∫ x in (0 : ℝ)..b, Acut G L x) =
      ∫ x in c..b, Acut G L x :=
    intervalIntegral.integral_add_adjacent_intervals hA.intervalIntegrable hA.intervalIntegrable
  have s2 : (∫ x in (0 : ℝ)..L, Acut G L x) + (∫ x in L..b, Acut G L x) =
      ∫ x in (0 : ℝ)..b, Acut G L x :=
    intervalIntegral.integral_add_adjacent_intervals hA.intervalIntegrable hA.intervalIntegrable
  have e1 : ∫ x in c..0, Acut G L x = ∫ x in c..0, G 0 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hc] at hx
    simp [Acut, hx.2]
  have e2 : ∫ x in (0 : ℝ)..L, Acut G L x = ∫ x in (0 : ℝ)..L, G x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hL] at hx
    simp only [Acut]
    split_ifs with h1 h2 <;>
    first
    | rfl
    | (rw [le_antisymm h1 hx.1])
    | exact absurd hx.2 h2
  have e3 : ∫ x in L..b, Acut G L x = ∫ x in L..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine ae_of_all _ (fun x hx => ?_)
    rw [Set.uIoc_of_le hb] at hx
    simp only [Acut]
    rw [if_neg (by linarith [hx.1]), if_neg (by linarith [hx.1])]
  rw [← s1, ← s2, e1, e2, e3]
  simp

/-- Sum–integral comparison for an even function that decreases on `[0, ∞)`, truncated to
`[−L, L]`, along the progression `c + s k`, `k < N`, which covers `[−L, L]`. -/
private lemma unimodal_sum {G : ℝ → ℝ} (hGc : Continuous G) (hG0 : ∀ x, 0 ≤ G x)
    (hGe : ∀ x, G (-x) = G x) (hGa : AntitoneOn G (Set.Ici 0)) {L s c : ℝ} (hL : 0 ≤ L)
    (hs : 0 ≤ s) {N : ℕ} (hc : c ≤ -L) (hcN : L ≤ c + s * N) :
    |∑ k ∈ range N, s * (if |c + s * k| ≤ L then G (c + s * k) else 0)
        - ∫ x in (-L)..L, G x| ≤ s * G 0 := by
  have hA : Antitone (Acut G L) := Acut_antitone hG0 hGa L
  have hB : Antitone (fun x => -Acut G L (-x)) :=
    fun x y hxy => neg_le_neg (hA (neg_le_neg hxy))
  have hdec : ∀ x, (if |x| ≤ L then G x else 0) = Acut G L x + Acut G L (-x) - G 0 := by
    intro x
    simp only [Acut]
    split_ifs <;>
    first
    | ring1
    | (rw [hGe]; ring1)
    | (exfalso; linarith)
    | (exfalso; have := abs_le.mp ‹|x| ≤ L›; linarith)
    | (exfalso; exact ‹¬|x| ≤ L› (abs_le.mpr ⟨by linarith, by linarith⟩))
    | (obtain rfl : x = 0 := by linarith
       ring1)
  obtain ⟨a1, a2⟩ := antitone_sum_integral hA hs c N
  obtain ⟨b1, b2⟩ := antitone_sum_integral hB hs c N
  have iA : ∫ x in c..c + s * N, Acut G L x = -c * G 0 + ∫ x in (0 : ℝ)..L, G x :=
    integral_Acut hG0 hGa hL (by linarith) hcN
  have iB : ∫ x in c..c + s * N, -Acut G L (-x) =
      -((c + s * N) * G 0 + ∫ x in (0 : ℝ)..L, G x) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (Acut G L),
      integral_Acut (c := -(c + s * N)) (b := -c) hG0 hGa hL (by linarith) (by linarith)]
    ring
  have iG : ∫ x in (-L)..L, G x = 2 * ∫ x in (0 : ℝ)..L, G x := by
    have s1 : (∫ x in (-L)..0, G x) + (∫ x in (0 : ℝ)..L, G x) = ∫ x in (-L)..L, G x :=
      intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable _ _)
        (hGc.intervalIntegrable _ _)
    have s2 : ∫ x in (-L)..0, G x = ∫ x in (0 : ℝ)..L, G x := by
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := L) G
      simp only [hGe, neg_zero] at h
      exact h.symm
    rw [← s1, s2]; ring
  have hsum : ∑ k ∈ range N, s * (if |c + s * k| ≤ L then G (c + s * k) else 0)
      = ∑ k ∈ range N, s * Acut G L (c + s * k) -
        ∑ k ∈ range N, s * -Acut G L (-(c + s * k)) - s * N * G 0 := by
    have hconst : ∑ k ∈ range N, s * G 0 = s * N * G 0 := by
      simp only [sum_const, card_range, nsmul_eq_mul]; ring
    rw [← hconst, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    rw [hdec]; ring
  have hAc : Acut G L c = G 0 := by simp [Acut, show c ≤ 0 by linarith]
  have hAcN : Acut G L (-(c + s * N)) = G 0 := by
    unfold Acut; rw [if_pos (by linarith)]
  have p1 : 0 ≤ s * Acut G L (c + s * N) := mul_nonneg hs (Acut_nonneg hG0 L _)
  have p2 : 0 ≤ s * Acut G L (-c) := mul_nonneg hs (Acut_nonneg hG0 L _)
  rw [hsum, iG, abs_le]
  rw [iA] at a1 a2
  rw [hAc] at a2
  rw [iB] at b1 b2
  rw [hAcN] at b2
  constructor <;> linarith

/-! ### The Gaussian weight -/

/-- `G_b(x) = φ(x) e^{2b²(x² − 1)}`. -/
private noncomputable def Gb (b x : ℝ) : ℝ := phi x * Real.exp (2 * b ^ 2 * (x ^ 2 - 1))

private lemma phi_eq' (x : ℝ) : phi x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [phi, gaussianPDFReal]

private lemma phi_neg (x : ℝ) : phi (-x) = phi x := by
  rw [phi_eq', phi_eq', neg_sq]

private lemma Gb_cont (b : ℝ) : Continuous (Gb b) := by
  have : Gb b = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
      Real.exp (2 * b ^ 2 * (x ^ 2 - 1)) := by
    funext x; rw [Gb, phi_eq']
  rw [this]; fun_prop

private lemma Gb_cont_param (x : ℝ) : Continuous (fun b => Gb b x) := by
  unfold Gb; fun_prop

private lemma Gb_nonneg (b x : ℝ) : 0 ≤ Gb b x :=
  mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (Real.exp_pos _).le

private lemma Gb_neg (b x : ℝ) : Gb b (-x) = Gb b x := by
  rw [Gb, Gb, phi_neg, neg_sq]

private lemma Gb_eq (b x : ℝ) : Gb b x =
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2 + 2 * b ^ 2 * (x ^ 2 - 1)) := by
  rw [Gb, phi_eq', Real.exp_add, mul_assoc]

private lemma Gb_antitone {b : ℝ} (hb : 4 * b ^ 2 ≤ 1) : AntitoneOn (Gb b) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Gb_eq, Gb_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply Real.exp_le_exp.mpr
  have hx' : 0 ≤ x := hx
  have h2 : x ^ 2 ≤ y ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ 1 - 4 * b ^ 2)]

private lemma Gb_le {b q x : ℝ} (hbq : 4 * b ^ 2 + 2 * q ≤ 1) :
    Gb b x ≤ Real.exp (-q * x ^ 2) := by
  rw [Gb_eq]
  have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2 + 2 * b ^ 2 * (x ^ 2 - 1))
      ≤ 1 * Real.exp (-x ^ 2 / 2 + 2 * b ^ 2 * (x ^ 2 - 1)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ Real.exp (-q * x ^ 2) := by
        rw [one_mul]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 4 * b ^ 2 - 2 * q) (sq_nonneg x),
          sq_nonneg b]

/-! ### Reindexing one parity class -/

private lemma reindex (n r : ℕ) (hr : r < 2) (hn : 0 < n) (b L : ℝ) :
    ∑ h ∈ (range (n + 1)).filter
        (fun h => h % 2 = r ∧ |(n : ℝ) - 2 * h| ≤ Real.sqrt n * L),
      2 / Real.sqrt n * phi (((n : ℝ) - 2 * h) / Real.sqrt n) *
        Real.exp (2 * b ^ 2 * ((((n : ℝ) - 2 * h) / Real.sqrt n) ^ 2 - 1))
    = 1 / 2 * ∑ k ∈ range ((n - r) / 2 + 1), 4 / Real.sqrt n *
        (if |(2 * (r : ℝ) - n) / Real.sqrt n + 4 / Real.sqrt n * k| ≤ L then
          Gb b ((2 * (r : ℝ) - n) / Real.sqrt n + 4 / Real.sqrt n * k) else 0) := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have key : ∀ k : ℕ, (2 * (r : ℝ) - n) / Real.sqrt n + 4 / Real.sqrt n * k =
      -(((n : ℝ) - 2 * ((2 * k + r : ℕ) : ℝ)) / Real.sqrt n) := by
    intro k; push_cast; ring
  have hiff : ∀ k : ℕ, |(2 * (r : ℝ) - n) / Real.sqrt n + 4 / Real.sqrt n * k| ≤ L ↔
      |(n : ℝ) - 2 * ((2 * k + r : ℕ) : ℝ)| ≤ Real.sqrt n * L := by
    intro k
    rw [key k, abs_neg, abs_div, abs_of_pos hsq, div_le_iff₀ hsq, mul_comm L]
  rw [mul_sum]
  simp only [mul_ite, mul_zero]
  rw [← sum_filter]
  refine sum_nbij' (fun h => h / 2) (fun k => 2 * k + r) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_filter, mem_range] at hh ⊢
    obtain ⟨hlt, hpar, hcond⟩ := hh
    obtain ⟨k, rfl⟩ : ∃ k, h = 2 * k + r := ⟨h / 2, by omega⟩
    have hk : (2 * k + r) / 2 = k := by omega
    rw [hk]
    exact ⟨by omega, (hiff k).mpr hcond⟩
  · intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    obtain ⟨hlt, hcond⟩ := hk
    exact ⟨by omega, by omega, (hiff k).mp hcond⟩
  · intro h hh
    simp only [mem_filter, mem_range] at hh
    dsimp only
    omega
  · intro k _
    dsimp only
    omega
  · intro h hh
    simp only [mem_filter, mem_range] at hh
    obtain ⟨hlt, hpar, hcond⟩ := hh
    obtain ⟨k, rfl⟩ : ∃ k, h = 2 * k + r := ⟨h / 2, by omega⟩
    have hk : (2 * k + r) / 2 = k := by omega
    dsimp only
    rw [hk, key k, Gb_neg, Gb]
    ring

/-! ### Convergence of the truncated integrals -/

private lemma log_le_sqrt_div_two {x : ℝ} (hx : 4096 ≤ x) : Real.log x ≤ Real.sqrt x / 2 := by
  have hx0 : 0 < x := by linarith
  set y := Real.sqrt (Real.sqrt x) with hy
  have hsx : Real.sqrt x = y ^ 2 := by rw [hy, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hlog : Real.log x = 4 * Real.log y := by
    rw [hy, Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx0.le]; ring
  have h64 : (64 : ℝ) ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num) hx0.le).mpr (by norm_num; linarith)
  have hy8 : (8 : ℝ) ≤ y :=
    (Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)).mpr (by norm_num; linarith)
  have hly : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [hlog, hsx]
  nlinarith

/-- `∑_{h ≡ e (mod 2), |n − 2h| ≤ √n log n} (2/√n) φ(t_h) e^{2b²(t_h² − 1)} → e^{−2β²}/(2√(1 − 4β²))`
along `n = N k`, `b = b k → β`, with `t_h = (n − 2h)/√n` (consecutive terms of one parity class
are `4/√n` apart). -/
theorem parity_riemann {β : ℝ} (hβ : 4 * β ^ 2 < 1) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 β)) (e : ℕ) :
    Tendsto (fun k : ℕ => ∑ h ∈ (range (N k + 1)).filter
        (fun h => h % 2 = e % 2 ∧ |(N k : ℝ) - 2 * h| ≤ Real.sqrt (N k) * Real.log (N k)),
      2 / Real.sqrt (N k) * phi (((N k : ℝ) - 2 * h) / Real.sqrt (N k)) *
        Real.exp (2 * b k ^ 2 * ((((N k : ℝ) - 2 * h) / Real.sqrt (N k)) ^ 2 - 1))) atTop
      (𝓝 (Real.exp (-2 * β ^ 2) / (2 * Real.sqrt (1 - 4 * β ^ 2)))) := by
  set a := 1 - 4 * β ^ 2 with ha
  have ha0 : 0 < a := by linarith
  -- eventually `4 b_k² + a/2 ≤ 1`
  have hbig : ∀ᶠ k in atTop, 4 * b k ^ 2 + 2 * (a / 4) ≤ 1 := by
    have h4 : Tendsto (fun k => 4 * b k ^ 2 + 2 * (a / 4)) atTop
        (𝓝 (4 * β ^ 2 + 2 * (a / 4))) := ((hb.pow 2).const_mul 4).add_const _
    exact h4.eventually (eventually_le_nhds (by linarith))
  have hLog : Tendsto (fun k => Real.log (N k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  -- the truncated integrals converge (dominated convergence)
  have hJ : Tendsto (fun k => ∫ x in (-Real.log (N k))..Real.log (N k), Gb (b k) x) atTop
      (𝓝 (∫ x, Gb β x)) := by
    have heq : (fun k => ∫ x in (-Real.log (N k))..Real.log (N k), Gb (b k) x) =
        fun k => ∫ x, (Set.Ioc (-Real.log (N k)) (Real.log (N k))).indicator (Gb (b k)) x := by
      funext k
      rw [intervalIntegral.integral_of_le (by linarith [Real.log_natCast_nonneg (N k)]),
        integral_indicator measurableSet_Ioc]
    rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => Real.exp (-(a / 4) * x ^ 2))
      (Eventually.of_forall fun k => (Gb_cont _).aestronglyMeasurable.indicator measurableSet_Ioc)
      ?_ (integrable_exp_neg_mul_sq (by linarith)) ?_
    · filter_upwards [hbig] with k hk
      refine ae_of_all _ fun x => ?_
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Gb_nonneg _ _)]
      exact Gb_le hk
    · refine ae_of_all _ fun x => ?_
      have hev : ∀ᶠ k in atTop,
          (Set.Ioc (-Real.log (N k)) (Real.log (N k))).indicator (Gb (b k)) x = Gb (b k) x := by
        filter_upwards [hLog.eventually_gt_atTop |x|] with k hk
        rw [Set.indicator_of_mem]
        exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
      exact Tendsto.congr' (hev.mono fun k hk => hk.symm)
        (((Gb_cont_param x).tendsto β).comp hb)
  have hK : ∫ x, Gb β x = Real.exp (-2 * β ^ 2) / Real.sqrt (1 - 4 * β ^ 2) := by
    rw [← integral_exp_sq_gauss hβ, integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [Gb, phi, smul_eq_mul]
  have hlim : Tendsto (fun k => (∫ x in (-Real.log (N k))..Real.log (N k), Gb (b k) x) / 2)
      atTop (𝓝 (Real.exp (-2 * β ^ 2) / (2 * Real.sqrt (1 - 4 * β ^ 2)))) := by
    have h := hJ.div_const 2
    rw [hK] at h
    convert h using 2
    ring
  -- `2/√(N k) → 0`
  have h2 : Tendsto (fun k => 2 / Real.sqrt (N k)) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_inverse_atTop_nhds_zero_nat.comp hN)).const_mul 2
    simp only [Real.sqrt_zero, mul_zero] at h
    refine h.congr (fun k => ?_)
    simp [Real.sqrt_inv, div_eq_mul_inv]
  refine tendsto_of_tendsto_of_dist hlim
    (squeeze_zero' (Eventually.of_forall fun k => dist_nonneg) ?_ h2)
  filter_upwards [hbig, hN.eventually_ge_atTop 4096] with k hk hn
  have hn0 : 0 < N k := by omega
  have hnR : (4096 : ℝ) ≤ N k := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt (N k) := Real.sqrt_pos.mpr (by linarith)
  have hsqsq : Real.sqrt (N k) * Real.sqrt (N k) = N k := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hlog : Real.log (N k) ≤ Real.sqrt (N k) / 2 := log_le_sqrt_div_two hnR
  have hL : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hprod : Real.log (N k) * Real.sqrt (N k) ≤ N k / 2 := by nlinarith
  have hr1 : ((e % 2 : ℕ) : ℝ) ≤ 1 := by
    have : e % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ two_pos)
    exact_mod_cast this
  have hr0 : (0 : ℝ) ≤ ((e % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ 4 / Real.sqrt (N k) := by positivity
  have hc : (2 * ((e % 2 : ℕ) : ℝ) - N k) / Real.sqrt (N k) ≤ -Real.log (N k) := by
    rw [div_le_iff₀ hsq]; nlinarith
  have hNge : (2 * (N k : ℝ) + 2) ≤
      4 * (((N k - e % 2) / 2 + 1 : ℕ) : ℝ) + 2 * ((e % 2 : ℕ) : ℝ) := by
    have : 2 * N k + 2 ≤ 4 * ((N k - e % 2) / 2 + 1) + 2 * (e % 2) := by omega
    exact_mod_cast this
  have hcN : Real.log (N k) ≤ (2 * ((e % 2 : ℕ) : ℝ) - N k) / Real.sqrt (N k) +
      4 / Real.sqrt (N k) * (((N k - e % 2) / 2 + 1 : ℕ) : ℝ) := by
    rw [show (2 * ((e % 2 : ℕ) : ℝ) - N k) / Real.sqrt (N k) +
        4 / Real.sqrt (N k) * (((N k - e % 2) / 2 + 1 : ℕ) : ℝ) =
        (2 * ((e % 2 : ℕ) : ℝ) - N k + 4 * (((N k - e % 2) / 2 + 1 : ℕ) : ℝ)) /
          Real.sqrt (N k) by ring]
    rw [le_div_iff₀ hsq]; nlinarith
  have hU := unimodal_sum (G := Gb (b k)) (L := Real.log (N k)) (s := 4 / Real.sqrt (N k))
    (c := (2 * ((e % 2 : ℕ) : ℝ) - N k) / Real.sqrt (N k)) (N := (N k - e % 2) / 2 + 1)
    (Gb_cont _) (Gb_nonneg _) (Gb_neg _) (Gb_antitone (by linarith)) hL hs hc hcN
  have h0 : Gb (b k) 0 ≤ 1 := by
    have := Gb_le (q := 0) (x := 0) (b := b k) (by linarith)
    simpa using this
  have h4 : 4 / Real.sqrt (N k) * Gb (b k) 0 ≤ 4 / Real.sqrt (N k) :=
    mul_le_of_le_one_right hs h0
  have e2 : 2 / Real.sqrt (N k) = 4 / Real.sqrt (N k) / 2 := by ring
  rw [Real.dist_eq, reindex (N k) (e % 2) (Nat.mod_lt _ two_pos) hn0 (b k) (Real.log (N k))]
  rw [abs_le] at hU ⊢
  constructor <;> linarith [hU.1, hU.2]

end SBPParity
