# Verification code for the symmetric perceptron lognormal paper

Companion code for

> Emmanuel Abbe, Shuangping Li, Allan Sly, *Proof of the Contiguity Conjecture and Lognormal Limit for the Symmetric Perceptron*, arXiv:2102.13069 (revised version, v3).

Lemma numbers refer to v3. The revision corrects the limit law along even `n`, where the row parities of the ±1 matrix contribute an extra factor. It also corrects one computer-assisted step.

The repository has two parts:

1. `lemma411/`: interval-arithmetic verification of the computer-assisted step, Lemma 4.15 (Lemma 4.11 in v2).
2. `SBPParity/`: a Lean 4 / Mathlib formalization of the exact identities behind the row-parity correction.

## 1. Lemma 4.15: interval arithmetic (`lemma411/`)

Plain Python 3, standard library only, about 15 s on 8 cores. See [`lemma411/README.md`](lemma411/README.md).

It computes rigorous upper bounds for `F_{κ,α_c}(x) − F_{κ,α_c}(1/2)` on the grid `[0.1, 4] × [0.005, 0.3]` with step `0.0005`. The results are:

- `< −0.0027` at every grid point;
- `< −0.0099` outside `(0.9, 1.8] × [0.2, 0.3]`;
- the derivative constants used in the proof.

## 2. Lean formalization of the parity identities (`SBPParity/`)

| Lean theorem | Statement | Paper |
|---|---|---|
| `row_cond_prob` | `ℙ(x ∈ S_j(G) ∣ π_j = τ) = P_{κ,n} + σ(x) τ d_n` | Lemma 4.1(i) |
| `expect_Z`, `condExpect_Z`, `condExpect_Z_eq_mul_Mn` | `𝔼Z = 2ⁿ P_{κ,n}^m` and `𝔼[Z ∣ π₁,…,π_m] = 𝔼Z · M_n` | Lemma 4.1(i) |
| `dn_odd`, `dn_even` | `d_n = 0` for odd `n`; `d_n = (−1)^b 2^{1−n} C(n−1, b)` for even `n` | Lemma 4.1(ii) |
| `binom_local_limit`, `sqrt_mul_abs_dn_tendsto` | along even `n`: `√n · \|d_n\| → 2φ(κ)` (from Stirling's formula) | Lemma 4.1(ii) |
| `m_mul_rhon_sq_tendsto` | along even `n`: if `m/n → α` and `P_{κ,n} → P_κ > 0`, then `m ρ_n² → α (2φ(κ)/P_κ)² = w` | Lemma 4.1(ii) |
| `Mn_eq_cosh`, `Mn_ge` | `M_n = (1−ρ²)^{m/2} cosh(artanh(ρ) ∑ⱼ πⱼ) ≥ (1−ρ²)^{m/2}` | Lemma 4.1(iii) |
| `tendsto_cn`, `tendsto_an` | `m ρ² → w`, `ρ → 0` ⇒ `c_n = (1−ρ²)^{m/2} → e^{−w/2}` and `a_n = √m artanh\|ρ\| → √w` | Lemma 4.1(iii) |
| `Mn_mean`, `Mn_sq_mean`, `tendsto_Mn_sq_mean` | for i.i.d. uniform parities: `𝔼M_n = 1`, `𝔼M_n² = ½((1+ρ²)^m + (1−ρ²)^m) → cosh w` | factor `cosh(w)` in the second moment |
| `gaussid_one`, `gaussid_two` | the two Gaussian identities | Lemma 4.8 |
| `calM_mean`, `calM_sq_mean` | `𝔼𝓜_w(N′) = 1`, `𝔼𝓜_w(N′)² = cosh w` | Section 2.3 |

The `±1` matrix is modelled exactly: rows are `Fin n → ℤˣ`, and probabilities and conditional expectations are normalised finite sums. Every theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, and there is no `sorry`. To check this, run `lake env lean AxiomCheck.lean`.

**Classical input taken as a hypothesis:** the de Moivre–Laplace limit `P_{κ,n} → P_κ`, used only in `m_mul_rhon_sq_tendsto`. Mathlib does not yet contain the central limit theorem.

In Lemma 4.1(iii) the paper writes `a_n Π = √m artanh|ρ_n| · (∑ⱼ πⱼ)/√m`. The Lean statement uses `artanh(ρ) ∑ⱼ πⱼ`, which is equivalent because `cosh` is even and `artanh` is odd.

**Not formalized:**
- the rest of the argument: the joint normality of the cycle counts, the pair expansion (Lemma 4.7), and the second-moment estimate (Lemma 3.1);
- Lemma 4.15, which is verified by the interval-arithmetic code in part 1.

### Building

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned in `lean-toolchain` (Lean 4.24.0, Mathlib v4.24.0).

```
lake exe cache get   # downloads prebuilt Mathlib
lake build
```
