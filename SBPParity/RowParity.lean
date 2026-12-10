/-
Lemma `l:parity` (i): the effect of one row parity, and `𝔼[Z(G) | π₁,…,π_m] = 𝔼[Z(G)] · M_n`.
-/
import SBPParity.Defs

open Finset
open scoped BigOperators Classical

namespace SBPParity

/-! ### Helper lemmas -/

/-- Reindexing `g ↦ g * x` (pointwise product) preserves cardinalities of filters. -/
private lemma card_filter_mul {n : ℕ} (x : SignVec n) (q : SignVec n → Prop)
    [DecidablePred q] :
    (univ.filter fun g : SignVec n => q (g * x)).card = (univ.filter q).card := by
  apply Finset.card_bij (fun g _ => g * x)
  · intro g hg; simpa using hg
  · intro a _ b _ h; exact mul_right_cancel h
  · intro ε hε; exact ⟨ε * x⁻¹, by simpa using hε, by simp⟩

private lemma ip_eq {n : ℕ} (g x : SignVec n) : ip g x = sumS (g * x) := by
  simp [ip, sumS]

private lemma prod_mul_eq {n : ℕ} (g x : SignVec n) : (∏ i, (g * x) i) = (∏ i, g i) * ∏ i, x i :=
  Finset.prod_mul_distrib

private lemma card_window_row {n : ℕ} (x : SignVec n) (c : ℝ) :
    (univ.filter fun g : SignVec n => |ip g x| ≤ c).card = (window n c).card := by
  simp only [ip_eq]
  exact card_filter_mul x (fun ε => |sumS ε| ≤ c)

private lemma card_row_parity {n : ℕ} (x : SignVec n) (τ : ℤˣ) (c : ℝ) :
    (univ.filter fun g : SignVec n => (∏ i, g i) = τ ∧ |ip g x| ≤ c).card =
      (univ.filter fun ε : SignVec n =>
        (∏ i, ε i) = τ * ∏ i, x i ∧ |sumS ε| ≤ c).card := by
  simp only [ip_eq]
  refine Eq.trans ?_ (card_filter_mul x
    (fun ε : SignVec n => (∏ i, ε i) = τ * ∏ i, x i ∧ |sumS ε| ≤ c))
  congr 1
  apply Finset.filter_congr
  intro g _
  simp only [prod_mul_eq, mul_left_inj]

private lemma real_ite (u s : ℤˣ) :
    (if u = s then (1 : ℝ) else 0) = (1 + ((s : ℤ) : ℝ) * ((u : ℤ) : ℝ)) / 2 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp

private lemma card_window_parity (n : ℕ) (c : ℝ) (s : ℤˣ) :
    ((univ.filter fun ε : SignVec n => (∏ i, ε i) = s ∧ |sumS ε| ≤ c).card : ℝ) =
      (((window n c).card : ℝ) + ((s : ℤ) : ℝ) * ∑ ε ∈ window n c, sgn ε) / 2 := by
  have h : (univ.filter fun ε : SignVec n => (∏ i, ε i) = s ∧ |sumS ε| ≤ c) =
      (window n c).filter fun ε => (∏ i, ε i) = s := by
    unfold window
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro ε _
    exact and_comm
  rw [h, Finset.card_filter]
  push_cast
  simp_rw [real_ite]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
  simp [sgn]

/-- Exactly half of the sign vectors have a given parity (`n ≥ 1`). -/
private lemma card_parity {n : ℕ} (hn : 0 < n) (τ : ℤˣ) :
    ((univ.filter fun g : SignVec n => (∏ i, g i) = τ).card : ℝ) = 2 ^ n / 2 := by
  let x0 : SignVec n := Function.update 1 ⟨0, hn⟩ (-1)
  have hx0 : (∏ i, x0 i) = -1 := by
    simp [x0, Finset.prod_update_of_mem]
  have h1 : (univ.filter fun g : SignVec n => (∏ i, g i) = τ).card =
      (univ.filter fun g : SignVec n => (∏ i, g i) = -τ).card := by
    refine Eq.trans ?_ (card_filter_mul x0 (fun g : SignVec n => (∏ i, g i) = -τ))
    congr 1
    apply Finset.filter_congr
    intro g _
    simp only [prod_mul_eq, hx0]
    constructor
    · intro h; rw [h]; simp
    · intro h
      have := congrArg (fun u => -u) h
      simpa using this
  have h2 : (univ.filter fun g : SignVec n => (∏ i, g i) = τ).card +
      (univ.filter fun g : SignVec n => (∏ i, g i) = -τ).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint]
    · have : (univ.filter fun g : SignVec n => (∏ i, g i) = τ) ∪
          (univ.filter fun g : SignVec n => (∏ i, g i) = -τ) = univ := by
        ext g
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        rcases Int.units_eq_one_or (∏ i, g i) with h | h <;>
          rcases Int.units_eq_one_or τ with h' | h' <;> simp [h, h']
      rw [this]; simp
    · rw [Finset.disjoint_filter]
      intro g _ h h'
      rw [h] at h'
      rcases Int.units_eq_one_or τ with h'' | h'' <;> simp [h''] at h'
  have h3 : (univ.filter fun g : SignVec n => (∏ i, g i) = τ).card * 2 = 2 ^ n := by omega
  have h4 : ((univ.filter fun g : SignVec n => (∏ i, g i) = τ).card : ℝ) * 2 = 2 ^ n := by
    exact_mod_cast h3
  linarith

private lemma sum_pi_prod {m : ℕ} {α : Type*} [Fintype α] (f : Fin m → α → ℝ) :
    ∑ G : Fin m → α, ∏ j, f j (G j) = ∏ j, ∑ g, f j g := by
  have := Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset α)) f
  rw [this]
  simp [Fintype.piFinset_univ]


/-- Lemma `l:parity` (i), first claim: conditionally on `π_j = τ`, the probability that
a fixed `x` satisfies the `j`-th constraint is `P_{κ,n} + σ(x) τ d_n
(= P_{κ,n}(1 + σ(x) τ ρ_n))`. -/
theorem row_cond_prob {n : ℕ} (hn : 0 < n) (x : SignVec n) (τ : ℤˣ) (c : ℝ) :
    ((univ.filter fun g : SignVec n => (∏ i, g i) = τ ∧ |ip g x| ≤ c).card : ℝ) /
        ((univ.filter fun g : SignVec n => (∏ i, g i) = τ).card : ℝ) =
      Pn n c + sgn x * ((τ : ℤ) : ℝ) * dn n c := by
  rw [card_row_parity, card_window_parity, card_parity hn]
  unfold Pn dn
  have : sgn x = (((∏ i, x i : ℤˣ) : ℤ) : ℝ) := rfl
  rw [this]
  push_cast
  field_simp

/-- `𝔼[Z(G)] = 2ⁿ P_{κ,n}^m`. -/
theorem expect_Z (n m : ℕ) (c : ℝ) :
    (∑ G : Fin m → SignVec n, (Z c G : ℝ)) / 2 ^ (n * m) = 2 ^ n * Pn n c ^ m := by
  have hZ : ∀ G : Fin m → SignVec n, (Z c G : ℝ) =
      ∑ x : SignVec n, ∏ j, (if |ip (G j) x| ≤ c then (1 : ℝ) else 0) := by
    intro G
    unfold Z
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_boole]
    simp
  have hx : ∀ x : SignVec n, ∑ G : Fin m → SignVec n,
      ∏ j, (if |ip (G j) x| ≤ c then (1 : ℝ) else 0) = ((window n c).card : ℝ) ^ m := by
    intro x
    rw [sum_pi_prod (fun _ g => if |ip g x| ≤ c then (1 : ℝ) else 0)]
    have h : ∑ g : SignVec n, (if |ip g x| ≤ c then (1 : ℝ) else 0) = (window n c).card := by
      rw [Finset.sum_boole, card_window_row]
    simp [h]
  simp_rw [hZ]
  rw [Finset.sum_comm]
  simp_rw [hx]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, nsmul_eq_mul]
  unfold Pn
  rw [Fintype.card_units_int]
  push_cast
  rw [div_pow, ← pow_mul]
  field_simp

/-- Lemma `l:parity` (i), second claim, in division-free form:
`𝔼[Z(G) | π] = 2ⁿ · ½ (∏ⱼ (P + d πⱼ) + ∏ⱼ (P − d πⱼ))`. -/
theorem condExpect_Z {n m : ℕ} (hn : 0 < n) (c : ℝ) (π : Fin m → ℤˣ) :
    (∑ G ∈ univ.filter (fun G : Fin m → SignVec n => parity G = π), (Z c G : ℝ)) /
        ((univ.filter fun G : Fin m → SignVec n => parity G = π).card : ℝ) =
      2 ^ n * ((∏ j, (Pn n c + dn n c * (((π j : ℤˣ) : ℤ) : ℝ))) +
        ∏ j, (Pn n c - dn n c * (((π j : ℤˣ) : ℤ) : ℝ))) / 2 := by
  -- numerator: swap the sums over `G` and `x`
  have hG : ∀ G : Fin m → SignVec n,
      (if parity G = π then (Z c G : ℝ) else 0) = ∑ x : SignVec n, ∏ j,
        (if (∏ i, G j i) = π j ∧ |ip (G j) x| ≤ c then (1 : ℝ) else 0) := by
    intro G
    have hp : parity G = π ↔ ∀ j, (∏ i, G j i) = π j := by
      unfold parity; exact funext_iff
    unfold Z
    rw [Finset.card_filter]
    push_cast
    simp_rw [Finset.prod_boole, mem_univ, true_implies, forall_and]
    by_cases h : parity G = π
    · have h' := hp.mp h
      simp [h, h']
    · have h' : ¬ ∀ j, (∏ i, G j i) = π j := fun h'' => h (hp.mpr h'')
      simp [h, h']
  have hS : (∑ G ∈ univ.filter (fun G : Fin m → SignVec n => parity G = π), (Z c G : ℝ)) =
      ∑ x : SignVec n, ∏ j,
        ((univ.filter fun g : SignVec n => (∏ i, g i) = π j ∧ |ip g x| ≤ c).card : ℝ) := by
    rw [Finset.sum_filter]
    simp_rw [hG]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_pi_prod (fun j g => if (∏ i, g i) = π j ∧ |ip g x| ≤ c then (1 : ℝ) else 0)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.sum_boole]
  -- denominator
  have hden : ((univ.filter fun G : Fin m → SignVec n => parity G = π).card : ℝ) =
      (2 ^ n / 2) ^ m := by
    have h1 : ((univ.filter fun G : Fin m → SignVec n => parity G = π).card : ℝ) =
        ∑ G : Fin m → SignVec n, ∏ j, (if (∏ i, G j i) = π j then (1 : ℝ) else 0) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [Finset.prod_boole]
      simp [parity, funext_iff]
    rw [h1, sum_pi_prod (fun j (g : SignVec n) => if (∏ i, g i) = π j then (1 : ℝ) else 0)]
    have : ∀ j : Fin m, ∑ g : SignVec n, (if (∏ i, g i) = π j then (1 : ℝ) else 0) = 2 ^ n / 2 :=
      fun j => by rw [Finset.sum_boole, card_parity hn]
    simp [this, div_pow]
  have hrow : ∀ (x : SignVec n) (j : Fin m),
      ((univ.filter fun g : SignVec n => (∏ i, g i) = π j ∧ |ip g x| ≤ c).card : ℝ) =
        2 ^ n / 2 * (Pn n c + sgn x * (((π j : ℤˣ) : ℤ) : ℝ) * dn n c) := by
    intro x j
    have h := row_cond_prob hn x (π j) c
    rw [card_parity hn] at h
    have := (div_eq_iff (by positivity)).mp h
    linarith
  -- fibre sum over the parity of `x`
  set H : ℤˣ → ℝ := fun u => ∏ j, (Pn n c + (((u : ℤ) : ℝ)) * (((π j : ℤˣ) : ℤ) : ℝ) * dn n c)
    with hH
  have hT : ∑ x : SignVec n, H (∏ i, x i) = 2 ^ n / 2 * (H 1 + H (-1)) := by
    rw [← Finset.sum_fiberwise univ (fun x : SignVec n => ∏ i, x i) (fun x => H (∏ i, x i))]
    have hU : (univ : Finset ℤˣ) = {1, -1} := by
      ext u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    have : ∀ u : ℤˣ, ∑ x ∈ univ.filter (fun x : SignVec n => (∏ i, x i) = u), H (∏ i, x i) =
        2 ^ n / 2 * H u := by
      intro u
      rw [Finset.sum_congr rfl (g := fun _ => H u)
        (fun x hx => by rw [(mem_filter.mp hx).2])]
      rw [Finset.sum_const, nsmul_eq_mul, card_parity hn]
    simp_rw [this]
    rw [hU, Finset.sum_pair (by decide), mul_add]
  rw [hS, hden]
  simp_rw [hrow]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ x : SignVec n, (2 ^ n / 2 : ℝ) ^ m * ∏ j, (Pn n c + sgn x *
      (((π j : ℤˣ) : ℤ) : ℝ) * dn n c) = (2 ^ n / 2 : ℝ) ^ m * ∑ x : SignVec n, H (∏ i, x i) :=
    by rw [Finset.mul_sum]; rfl
  have hH1 : H 1 = ∏ j, (Pn n c + dn n c * (((π j : ℤˣ) : ℤ) : ℝ)) :=
    Finset.prod_congr rfl fun j _ => by push_cast; ring
  have hH2 : H (-1) = ∏ j, (Pn n c - dn n c * (((π j : ℤˣ) : ℤ) : ℝ)) :=
    Finset.prod_congr rfl fun j _ => by push_cast; ring
  rw [hsum, hT, hH1, hH2, mul_div_cancel_left₀ _ (by positivity)]
  ring

/-- Lemma `l:parity` (i): `𝔼[Z(G) | π₁,…,π_m] = 𝔼[Z(G)] · M_n` with `ρ = ρ_n`. -/
theorem condExpect_Z_eq_mul_Mn {n m : ℕ} (hn : 0 < n) (c : ℝ) (π : Fin m → ℤˣ)
    (hP : Pn n c ≠ 0) :
    (∑ G ∈ univ.filter (fun G : Fin m → SignVec n => parity G = π), (Z c G : ℝ)) /
        ((univ.filter fun G : Fin m → SignVec n => parity G = π).card : ℝ) =
      (2 ^ n * Pn n c ^ m) * Mn (rhon n c) π := by
  rw [condExpect_Z hn c π]
  have hd : dn n c = rhon n c * Pn n c := by unfold rhon; field_simp
  have hA : ∏ j, (Pn n c + dn n c * (((π j : ℤˣ) : ℤ) : ℝ)) =
      Pn n c ^ m * ∏ j, (1 + rhon n c * (((π j : ℤˣ) : ℤ) : ℝ)) := by
    rw [show ∏ j, (Pn n c + dn n c * (((π j : ℤˣ) : ℤ) : ℝ)) =
      ∏ j, (Pn n c * (1 + rhon n c * (((π j : ℤˣ) : ℤ) : ℝ))) from
      Finset.prod_congr rfl fun j _ => by rw [hd]; ring]
    simp [Finset.prod_mul_distrib]
  have hB : ∏ j, (Pn n c - dn n c * (((π j : ℤˣ) : ℤ) : ℝ)) =
      Pn n c ^ m * ∏ j, (1 - rhon n c * (((π j : ℤˣ) : ℤ) : ℝ)) := by
    rw [show ∏ j, (Pn n c - dn n c * (((π j : ℤˣ) : ℤ) : ℝ)) =
      ∏ j, (Pn n c * (1 - rhon n c * (((π j : ℤˣ) : ℤ) : ℝ))) from
      Finset.prod_congr rfl fun j _ => by rw [hd]; ring]
    simp [Finset.prod_mul_distrib]
  unfold Mn
  rw [hA, hB]
  ring

end SBPParity
