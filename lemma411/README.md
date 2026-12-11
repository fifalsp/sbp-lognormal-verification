# Verification code for Lemma 4.15 (`l:hypostep3`)

Lemma 4.15 in version 3 of the paper (arXiv:2102.13069); it was Lemma 4.11 in the previous versions, hence the file names.

Plain Python 3 (standard library only; tested with Python 3.9+). Runtime about 15 s on 8 cores.

```
python3 rig_lemma411.py      # computes the upper bounds U(kappa, x) on the grid, writes rig_lemma411_U.bin / _D.txt / _U.txt
python3 rig_final_numbers.py # prints the numbers quoted in the proof
```

Expected output of `rig_final_numbers.py`:

```
number of grid points with U > -0.006: 74511 of 4610391
max U over all grid points: -0.0027855 at k=1.2980 x=0.3000
max U over grid points outside R0=(0.9,1.8]x[0.2,0.3]: -0.0099082 at k=0.9000 x=0.3000
max U over grid points inside R0: -0.0027855 at k=1.2980 x=0.3000
log 4 = 1.386294 <= 1.39 ; max D_i over k_i in (0.9,1.8] = 3.165426 <= 3.17
inside R0:  max U + 0.0005*(1.39+3.17) = -0.0005055
outside R0: max U + 0.0005*(6+6)     = -0.0039082
local constants: max_{cells} U(k_i,x_j) + 0.0005(log((1-x_j)/x_j) + D_i) = -0.0010128 at k=1.3020 x=0.2995
```

The first line shows that the bound -0.006 claimed in the previous versions fails at 74511 grid points. The numbers used in the paper are those printed by `rig_final_numbers.py`. The block labelled `[two-region]` that `rig_lemma411.py` prints at the end of its run refers to an earlier, smaller choice of the region R0 and is not used in the paper.

`check_libm.py` compares the libm functions used (`exp`, `sin`, `cos`, `log1p`, `asin`) with 60-digit `Decimal` values on random arguments in the ranges used; on macOS the largest observed error is 0.66 ulp, well inside the widening of about 4.5 ulp.

## What is computed

`G(kappa, x) = F_{kappa, alpha_c}(x) - F_{kappa, alpha_c}(1/2)` is written as

    G = -log(2) * log(1 - r/P) / log(1 - (1 - P)) + H(x),
    r = P - q_kappa(x) = (2/pi) * int_0^{arcsin sqrt(x)} ( exp(-kappa^2/(2 cos^2 t)) - exp(-kappa^2/(2 sin^2 t)) ) dt,

with `P = P_kappa = erf(kappa/sqrt 2)`. This form has no cancellation, even when `1 - P` is tiny (kappa near 4).

- `P`, `1 - P`, `H(x)` and the per-cell kappa-derivative constants `D_i` are computed in 60-digit `Decimal` arithmetic (`hp.py`) and converted to floats with outward rounding.
- The integral uses the composite trapezoid rule. On each sub-interval, the error term is enclosed by an interval evaluation of the second derivative of the integrand.
- Every floating-point operation is rounded outward with `math.nextafter`. The results of the libm functions `exp`, `log1p`, `sin`, `cos` and `asin` are widened by a further relative `1e-15` (about 4.5 ulp).

**Caveat.** The enclosure assumes that the platform libm is accurate to within that `1e-15` relative widening. macOS libm is accurate to < 1 ulp. For a proof that does not rely on libm, rerun the same computation with a ball-arithmetic library such as Arb / `python-flint` or `mpmath.iv`. The margins (worst case `-0.0005`) are many orders of magnitude larger than any rounding effect.

## Lemma 4.13 (`l:hypostep2.2`)

`check_lemma413.py` (standard library only, single process, under a second) verifies by interval arithmetic with adaptive bisection, in the same floating-point model as `rig_lemma411.py`:

- (A) the bounds `E_kappa(x) <= 1 + c (x - 1/2)^2` on `x in [0.3, 0.5)` for the nine ranges of kappa in the proof, using `(E_kappa(x) - 1)/(x - 1/2)^2 = int_0^1 (1-v)^2 (g''(sv) + g''(-sv)) dv` with `s = 1 - 2x`;
- (B) `L(x)(-log P_kappa) < 0.569 exp(-kappa^2/1.4)` for kappa in `[2.2, 4]` and `x in [0.3, 0.5)`.

```
python3 check_lemma413.py
```
