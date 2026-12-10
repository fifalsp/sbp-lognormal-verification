# Verification code for Lemma 4.11 (`l:hypostep3`)

Plain Python 3 (standard library only; tested with Python 3.9+). Runtime about 15 s on 8 cores.

```
python3 rig_lemma411.py      # computes the upper bounds U(kappa, x) on the grid, writes rig_lemma411_U.bin / _D.txt / _U.txt
python3 rig_final_numbers.py # prints the numbers quoted in the proof
```

Expected output of `rig_final_numbers.py`:

```
max U over all grid points: -0.0027855 at k=1.2980 x=0.3000
max U over grid points outside R0=(0.9,1.8]x[0.2,0.3]: -0.0099082 at k=0.9000 x=0.3000
log 4 = 1.386294 <= 1.39 ; max D_i over k_i in (0.9,1.8] = 3.165426 <= 3.17
inside R0:  max U + 0.0005*(1.39+3.17) = -0.0005055
outside R0: max U + 0.0005*(6+6)     = -0.0039082
```

## What is computed

`G(kappa, x) = F_{kappa, alpha_c}(x) - F_{kappa, alpha_c}(1/2)` is written as

    G = -log(2) * log(1 - r/P) / log(1 - (1 - P)) + H(x),
    r = P - q_kappa(x) = (2/pi) * int_0^{arcsin sqrt(x)} ( exp(-kappa^2/(2 cos^2 t)) - exp(-kappa^2/(2 sin^2 t)) ) dt,

with `P = P_kappa = erf(kappa/sqrt 2)`. This form has no cancellation, even when `1 - P` is tiny (kappa near 4).

- `P`, `1 - P`, `H(x)` and the per-cell kappa-derivative constants `D_i` are computed in 60-digit `Decimal` arithmetic (`hp.py`) and converted to floats with outward rounding.
- The integral uses the composite trapezoid rule. On each sub-interval, the error term is enclosed by an interval evaluation of the second derivative of the integrand.
- Every floating-point operation is rounded outward with `math.nextafter`. The results of the libm functions `exp`, `log1p`, `sin`, `cos` and `asin` are widened by a further relative `1e-15` (about 4.5 ulp).

**Caveat.** The enclosure assumes that the platform libm is accurate to within that `1e-15` relative widening. macOS libm is accurate to < 1 ulp. For a proof that does not rely on libm, rerun the same computation with a ball-arithmetic library such as Arb / `python-flint` or `mpmath.iv`. The margins (worst case `-0.0005`) are many orders of magnitude larger than any rounding effect.
