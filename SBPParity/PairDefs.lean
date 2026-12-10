/-
Definitions for the pair expansion (Lemma 4.7, `l:pair`) of the revised paper.

The proof formalized here goes through the Walsh expansion of the window indicator
`f(ε) = 𝟙(|∑ εᵢ| ≤ c)` on `{±1}ⁿ` and Krawtchouk polynomials:
`q_n(t) = ∑ₖ f̂ₖ² Kₖ(h)`, where `h` is the Hamming distance of the two vectors.
-/
import SBPParity.Defs

open Finset
open scoped BigOperators Classical

namespace SBPParity

/-- The Walsh character `χ_S(ε) = ∏_{i ∈ S} εᵢ`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (ε : SignVec n) : ℝ := ∏ i ∈ S, (((ε i : ℤˣ) : ℤ) : ℝ)

/-- The window indicator `f(ε) = 𝟙(|∑ᵢ εᵢ| ≤ c)`. -/
noncomputable def winF {n : ℕ} (c : ℝ) (ε : SignVec n) : ℝ := if |sumS ε| ≤ c then 1 else 0

/-- The level-`k` Walsh coefficient of the window indicator,
`f̂ₖ = 𝔼[f(ε) ε₁ ⋯ εₖ]` (it depends only on `k`, by symmetry). -/
noncomputable def fk (n : ℕ) (c : ℝ) (k : ℕ) : ℝ :=
  (∑ ε : SignVec n, winF c ε * chi (univ.filter fun i : Fin n => i.val < k) ε) / 2 ^ n

/-- The Krawtchouk polynomial `Kₖ(h) = ∑ⱼ (−1)ʲ C(h,j) C(n−h,k−j)`. -/
def kraw (n h k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (h.choose j : ℝ) * ((n - h).choose (k - j) : ℝ)

/-- The Hamming distance `h = #{i : xᵢ ≠ yᵢ}`, so that `⟨x, y⟩ = n − 2h`. -/
def hamming {n : ℕ} (x y : SignVec n) : ℕ := (univ.filter fun i => x i ≠ y i).card

/-- `q_n(t) = ℙ_g(|⟨g, X₁⟩| ≤ c, |⟨g, X₂⟩| ≤ c)` for `g` uniform on `{±1}ⁿ`. -/
noncomputable def q2 {n : ℕ} (c : ℝ) (x y : SignVec n) : ℝ :=
  ((univ.filter fun g : SignVec n => |ip g x| ≤ c ∧ |ip g y| ≤ c).card : ℝ) / 2 ^ n

/-- `𝔼[π(g) σ(X₁) 𝟙(|⟨g, X₁⟩| ≤ c, |⟨g, X₂⟩| ≤ c)]`. -/
noncomputable def q2par {n : ℕ} (c : ℝ) (x y : SignVec n) : ℝ :=
  (∑ g ∈ univ.filter (fun g : SignVec n => |ip g x| ≤ c ∧ |ip g y| ≤ c), sgn g * sgn x) / 2 ^ n

/-- `μ_{2,κ,n} = 𝔼[(∑ εᵢ)²/n ∣ |∑ εᵢ| ≤ c]`, as defined at the start of Section 4. -/
noncomputable def mu2 (n : ℕ) (c : ℝ) : ℝ :=
  (∑ ε ∈ window n c, sumS ε ^ 2) / (n * (window n c).card)

end SBPParity
