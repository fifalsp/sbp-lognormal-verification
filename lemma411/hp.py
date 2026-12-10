"""High-precision (60-digit Decimal) erf / exp / log / pi, used for P_kappa, 1 - P_kappa, H(x)
and the kappa-derivative constants in rig_lemma411.py."""
from decimal import Decimal as D, getcontext
getcontext().prec = 60

def _arctan_inv(n):
    # arctan(1/n) by series
    x = D(1) / n
    x2 = x * x
    s, t, k = D(0), x, 1
    while True:
        term = t / k
        if abs(term) < D(10) ** -70:
            break
        s += term if (k // 2) % 2 == 0 else -term
        t *= x2
        k += 2
    return s

PI = 4 * (4 * _arctan_inv(5) - _arctan_inv(239))
SQRT2 = D(2).sqrt()
SQRTPI = PI.sqrt()

def erf(z):
    z = D(z)
    # series erf z = 2/sqrt(pi) sum (-1)^n z^{2n+1}/(n!(2n+1))
    s = D(0); t = z; n = 0; z2 = z * z
    while True:
        term = t / (2 * n + 1)
        s += term
        n += 1
        t = -t * z2 / n
        if abs(t) < D(10) ** -65 and n > 5:
            break
    return 2 / SQRTPI * s

def erfx(x):
    """erf(x/sqrt2) = P(|N|<=x)."""
    return erf(D(x) / SQRT2)

def exp(x):
    return D(x).exp()

def ln(x):
    return D(x).ln()
