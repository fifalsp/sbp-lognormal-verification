/-
Definitions for the row-parity correction in
E. Abbe, S. Li, A. Sly, "Proof of the contiguity conjecture and lognormal limit
for the symmetric perceptron" (revised version).

The disorder is an `m × n` matrix `G` with i.i.d. uniform `±1` entries; we encode
`G` as its list of rows `Fin m → SignVec n`. All probabilities and expectations
over `G` are written as normalised finite sums.
-/
import Mathlib

open Finset
open scoped BigOperators Classical

namespace SBPParity

/-- A sign vector `x ∈ {±1}ⁿ`. -/
abbrev SignVec (n : ℕ) := Fin n → ℤˣ

/-- `σ(x) = ∏ᵢ xᵢ ∈ {±1}`, as a real number. -/
def sgn {n : ℕ} (x : SignVec n) : ℝ := (((∏ i, x i : ℤˣ) : ℤ) : ℝ)

/-- `∑ᵢ εᵢ`. -/
def sumS {n : ℕ} (ε : SignVec n) : ℝ := ∑ i, (((ε i : ℤˣ) : ℤ) : ℝ)

/-- The inner product `⟨g, x⟩ = ∑ᵢ gᵢ xᵢ`. -/
def ip {n : ℕ} (g x : SignVec n) : ℝ := ∑ i, (((g i : ℤˣ) : ℤ) : ℝ) * (((x i : ℤˣ) : ℤ) : ℝ)

/-- The window `{ε : |∑ᵢ εᵢ| ≤ c}`; in the paper `c = κ√n`. -/
noncomputable def window (n : ℕ) (c : ℝ) : Finset (SignVec n) :=
  univ.filter fun ε => |sumS ε| ≤ c

/-- `P_{κ,n} = ℙ(|∑ᵢ εᵢ| ≤ c)` for `ε` uniform on `{±1}ⁿ`. -/
noncomputable def Pn (n : ℕ) (c : ℝ) : ℝ := ((window n c).card : ℝ) / 2 ^ n

/-- `d_n = 𝔼[∏ᵢ εᵢ · 𝟙(|∑ᵢ εᵢ| ≤ c)]`, equation (eq:rho) of the paper. -/
noncomputable def dn (n : ℕ) (c : ℝ) : ℝ := (∑ ε ∈ window n c, sgn ε) / 2 ^ n

/-- `ρ_n = d_n / P_{κ,n}`. -/
noncomputable def rhon (n : ℕ) (c : ℝ) : ℝ := dn n c / Pn n c

/-- The row parities `π_j = ∏ᵢ G_{j,i}`. -/
def parity {m n : ℕ} (G : Fin m → SignVec n) : Fin m → ℤˣ := fun j => ∏ i, G j i

/-- The number of solutions `Z(G) = #{x ∈ {±1}ⁿ : |⟨G_j, x⟩| ≤ c for all j}`. -/
noncomputable def Z {m n : ℕ} (c : ℝ) (G : Fin m → SignVec n) : ℕ :=
  (univ.filter fun x : SignVec n => ∀ j, |ip (G j) x| ≤ c).card

/-- `M_n = ½ (∏ⱼ (1 + ρ πⱼ) + ∏ⱼ (1 − ρ πⱼ))`. -/
noncomputable def Mn {m : ℕ} (ρ : ℝ) (π : Fin m → ℤˣ) : ℝ :=
  ((∏ j, (1 + ρ * (((π j : ℤˣ) : ℤ) : ℝ))) + ∏ j, (1 - ρ * (((π j : ℤˣ) : ℤ) : ℝ))) / 2

/-- `artanh ρ = ½ log((1 + ρ)/(1 − ρ))` (for `|ρ| < 1`). -/
noncomputable def artanh (ρ : ℝ) : ℝ := (1 / 2) * Real.log ((1 + ρ) / (1 - ρ))

/-- `𝓜_w(z) = e^{−w/2} cosh(√w z)`. -/
noncomputable def calM (w z : ℝ) : ℝ := Real.exp (-w / 2) * Real.cosh (Real.sqrt w * z)

end SBPParity
