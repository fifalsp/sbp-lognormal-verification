# Verification code for the symmetric perceptron lognormal paper

Companion code for

> Emmanuel Abbe, Shuangping Li, Allan Sly, *Proof of the Contiguity Conjecture and Lognormal Limit for the Symmetric Perceptron*, arXiv:2102.13069 (revised version, v3).

Lemma numbers refer to v3. The revision corrects the limit law along even `n`, where the row parities of the ±1 matrix contribute an extra factor. It also corrects one computer-assisted step.

The repository has two parts:

1. `lemma411/`: interval-arithmetic verification of the computer-assisted steps: Lemma 4.15 (Lemma 4.11 in v2), and, in `check_lemma413.py`, two families of explicit bounds in the proof of Lemma 4.13.
2. `SBPParity/`: a Lean 4 / Mathlib formalization of the row-parity correction and of most of the remaining argument, with the classical limit theorems that are not in Mathlib stated as hypotheses.

## 1. Lemma 4.15: interval arithmetic (`lemma411/`)

Plain Python 3, standard library only, about 15 s on 8 cores. See [`lemma411/README.md`](lemma411/README.md).

It computes rigorous upper bounds for `F_{κ,α_c}(x) − F_{κ,α_c}(1/2)` on the grid `[0.1, 4] × [0.005, 0.3]` with step `0.0005`. The results are:

- `< −0.0027` at every grid point;
- `< −0.0099` outside `(0.9, 1.8] × [0.2, 0.3]`;
- the derivative constants used in the proof.

## 2. Lean formalization (`SBPParity/`)

The `±1` matrix is modelled exactly: rows are `Fin n → ℤˣ`, and probabilities and (conditional) expectations are normalised finite sums over all matrices. Every theorem below uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, and there is no `sorry`. To check this, run `lake env lean AxiomCheck.lean` after `lake build`. Classical results that are not in Mathlib are stated as explicit hypotheses of the theorems that use them (see the list after the tables). Below, `𝓜_w(z) = e^{−w/2} cosh(√w z)` (`calM` in the code) denotes the limiting parity factor, which the paper writes out in full.

### 2.1 Row parities (Lemma 4.1, Lemma 4.8)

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

In Lemma 4.1(iii) the paper writes `a_n Π = √m artanh|ρ_n| · (∑ⱼ πⱼ)/√m`. The Lean statement uses `artanh(ρ) ∑ⱼ πⱼ`, which is equivalent because `cosh` is even and `artanh` is odd.

### 2.2 The pair probability (Lemma 4.7)

The Lean proof does not follow the Stirling/lattice-sum argument in the paper. It expands the window indicator `f(ε) = 𝟙(|∑εᵢ| ≤ κ√n)` in the Walsh basis: by symmetry its level-`k` coefficients `f̂_k` depend only on `k`, and Parseval's identity gives `q_n(t) = ∑_k f̂_k² K_k(h)` with the Krawtchouk polynomials `K_k`. The top level `k = n` contributes `(−1)^h d_n²`, which is the parity term.

| Lean theorem | Statement | Paper |
|---|---|---|
| `q2_walsh`, `q2par_walsh` | `q_n(t) = ∑_k f̂_k² K_k(h)` and `𝔼[π(g)σ(X₁) 𝟙(both windows)] = ∑_k f̂_{n−k} f̂_k K_k(h)` | Lemma 4.7 |
| `fk_zero`, `fk_self`, `fk_odd`, `fk_two`, `fk_sub_one`, `fk_sub_two`, `sum_choose_fk_sq` | `f̂_0 = P_{κ,n}`, `f̂_n = d_n`, `f̂_odd = 0`, `f̂_2 = P_{κ,n}(μ₂ − 1)/(n − 1)`, levels `n−1`, `n−2` as alternating sums, `∑_k C(n,k) f̂_k² = P_{κ,n}` | |
| `kraw_symm`, `kraw_rec`, `kraw_orth` | `K_{n−k} = (−1)^h K_k`, three-term recurrence, orthogonality | |
| `kraw_decay`, `kraw_decay_wide` | `\|K_k(h)\| ≤ C(1+\|t\|)³ n^{−3/2} C(n,k)` for `3 ≤ k ≤ n−3`, `\|t\| ≤ log n`; and `≤ (ε t²/n + C/n) C(n,k)` for `\|t\| ≤ δ√n` | |
| `alt_sum_one`, `alt_sum_two`, `abs_dn_le` | the alternating sums for levels `n−1`, `n−2` are `O(1)` and `O(√n)`; `\|d_n\| ≤ C/√n` | |
| `pair_expansion` | `q_n(t) = P²(1 + (t²−1)(1−μ₂)²/(2n) + (−1)^h ρ_n² + O(log⁴n/n^{3/2}))` for `\|t\| ≤ log n` | Lemma 4.7(i) |
| `pair_parity` | `𝔼[π(g)σ(X₁) ∣ both windows] = (1+(−1)^h) ρ_n + O(1/n)` for `\|t\| ≤ log n` | Lemma 4.7(ii) |
| `pair_upper_wide` | `q_n(t) ≤ P²(1 + (1−μ₂)² t²/(2n) + ε t²/n + C/n)` for `\|t\| ≤ δ√n` | bound on `𝒫_t` in the proof of Lemma 3.1 |

### 2.3 The second moment (Lemma 3.1)

| Lean theorem | Statement | Paper |
|---|---|---|
| `secondMoment_eq` | `𝔼Z² = 4ⁿ ∑_h 2^{−n} C(n,h) q(h)^m` (exact) | proof of Lemma 3.1 |
| `binom_local_uniform`, `binom_chernoff` | uniform local de Moivre–Laplace for `\|t\| ≤ log n`; `C(n,h)/2ⁿ ≤ e^{−t²/2}` | |
| `parity_riemann` | the terms with even `h` and with odd `h` each give half of the Gaussian integral | |
| `integral_exp_sq_gauss` | `𝔼 exp(2β²(N² − 1)) = e^{−2β²}/√(1−4β²)` | |
| `second_moment_limit` | `𝔼Z²/(𝔼Z)² → e^{−2β²} cosh(w)/√(1−4β²)` along any subsequence with `m ρ_n² → w` | Lemma 3.1 (unweighted form) |

### 2.4 Consequences (Theorems 2.1–2.5)

| Lean theorem | Statement | Paper |
|---|---|---|
| `log_calM_not_gaussian`, `even_limit_not_lognormal` | for `w > 0`, `log 𝓜_w(N′)` is not Gaussian, and `ξ + log 𝓜_w(N′)` is not Gaussian (assuming Cramér's theorem) | Theorem 2.1 (even `n`) |
| `integral_truncExp`, `integral_truncExp_sq_le`, `tail_uniform`, `integral_exp_lognormal`, `integral_even_limit`, `tendsto_L`, `one_sub_mu2kap`, `wK_eq` | the Gaussian computations in Lemma 4.9 and Section 2; `1 − μ_{2,κ} = 2κφ(κ)/P_κ`, `w = 4β²/κ²` | Lemma 4.9, Section 2 |
| `threshold_upper`, `EZ_growth`, `threshold_lower` | first moment: `ℙ(Z ≥ 1) → 0` above `α_c`; `ℙ(Z ≥ 1) → 1` below `α_c` given the lower tail of `Z/𝔼Z` | Theorem 2.3 |
| `Pstar_eq`, `contiguity_of_UI`, `contiguity` | planted and null models are mutually contiguous, given uniform integrability and the lower tail of `Z/𝔼Z` | Theorem 2.2 |
| `freezing_gap` | `ℙ(E₁) − ℙ(E₁ ∩ E₂) ≥ c√(ℓ/n)` for two solutions at distance `1 ≤ ℓ ≤ δ₂n` | proof of Theorem 2.4 |
| `sum_choose_exp_tendsto`, `Estar_nbrs_eq`, `freezing_planted`, `freezing` | typical solutions have no other solution within distance `δn` (planted model, then null model via contiguity) | Theorem 2.4 |
| `T3_bound`, `convInP_of_secondMoment` | `𝔼T₃² ≤ 3ε`, and the deduction of `Z/(M_n 𝔼Z e^Y) → 1` in probability from the second-moment bounds | Theorem 2.5 |
| `cyc_mean`, `cyc_orth`, `cyc_sq_le` | `𝔼C_k = 0`, `𝔼C_kC_l = 0` (`k ≠ l`), `𝔼C_k² ≤ 2k` | proof of Theorem 2.5 |

### Classical inputs taken as hypotheses

Mathlib does not yet contain the central limit theorem or convergence in distribution. The following are therefore explicit hypotheses, named in each theorem that uses them:

- **de Moivre–Laplace:** `P_{κ,n} → P_κ > 0` (`hDML`), and in `second_moment_limit` also `β_n² = m(1−μ_{2,κ,n})²/(4n) → β²` (`hbeta`).
- **Large deviations for `|t| ≥ δ√n`** (`hLD` in `second_moment_limit`). The paper derives this from Lemma 3.4, whose proof uses the interval-arithmetic computation of part 1, and from the bivariate central limit theorem.
- **Cramér's decomposition theorem** (`CramerDecomposition` in `even_limit_not_lognormal`).
- **Consequences of Theorem 2.1** (`hUI`, `hLow`): uniform integrability and the lower tail of `Z/𝔼Z` under the null model, in `contiguity`, `threshold_lower` and `freezing`.
- **Theorem 2.5** is formalized as a deduction: `convInP_of_secondMoment` assumes the second-moment bounds of Lemma 3.1 for the weighted variable and bounds on `𝔼Y²` and `𝔼(Y − Y_{M₁})²`. These follow from `cyc_orth` and `cyc_sq_le` as in the paper; that last step is not formalized.

**Not formalized:** the joint convergence of the cycle counts (Lemmas 3.2, 3.3, 4.6) and the limits under the planted measures (Lemma 4.9 beyond the Gaussian computations), which need convergence in distribution; Lemma 3.4, which relies on the interval-arithmetic code in part 1.

### Building

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned in `lean-toolchain` (Lean 4.24.0, Mathlib v4.24.0).

```
lake exe cache get   # downloads prebuilt Mathlib
lake build
```
