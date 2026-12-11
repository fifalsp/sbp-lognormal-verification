"""Rigorous (interval-arithmetic) checks for the proof of Lemma 4.13 (l:hypostep2.2) of
arXiv:2102.13069v3.  Plain Python 3, standard library only, single process.

(A) The bounds on E_kappa(x) used for kappa in [0.41, 2.2]:  with s = 1-2x in (0, 0.4] and
        g(sigma) = (1+sigma)^-2 exp(kappa^2 sigma/(1+sigma)),
    E_kappa(x) = (1/(2s)) int_{-s}^{s} g, hence (Taylor with integral remainder; g(0)=1)
        (E_kappa(x)-1)/(x-1/2)^2 = int_0^1 (1-v)^2 (g''(sv)+g''(-sv)) dv =: psi(kappa, s),
        g''(sigma) = y^4 ((kappa^2 y - 3)^2 - 3) exp(kappa^2 sigma/(1+sigma)),  y = 1/(1+sigma).
    We check psi <= c on each range of kappa of the table, for all s in [0, 0.4].
(B) For kappa in [2.2, 4] and x in [0.3, 0.5), with s = 1-2x,
        L(x)(-log P_kappa) e^{kappa^2/1.4}
          = (log 2/pi) e^{kappa^2/1.4} (e^{-kappa^2/(1+s)} - e^{-kappa^2/(1-s)}) / (sqrt(1-s^2) artanh s)
    is < 0.569.  Near s = 0 the numerator is 2s times an average of
    f'(sigma) = kappa^2 (1+sigma)^-2 e^{-kappa^2/(1+sigma)} over [-s, s], and artanh s >= s.

In (B), on a box [k1,k2] x [s1,s2] with s1 > 0 we use that N(s) = e^{-k^2/(1+s)} - e^{-k^2/(1-s)} is
increasing and D(s) = sqrt(1-s^2) artanh s is increasing (D'(s) = (1 - s artanh s)/sqrt(1-s^2) > 0).

Method: adaptive bisection of boxes in (kappa, s); on each box every quantity is enclosed in
interval arithmetic.  Every float operation is rounded outward with math.nextafter; results of
math.exp are widened by a further relative 1e-15 (as in rig_lemma411.py; see check_libm.py).
artanh is bounded below by its Taylor polynomial (positive terms), so no libm call is needed
there; math.sqrt is correctly rounded (IEEE 754).
"""
import math
from fractions import Fraction as Fr

INF = math.inf
REL = 1e-15
def dn(v): return math.nextafter(v, -INF)
def up(v): return math.nextafter(v, INF)

def add(a, b): return (dn(a[0] + b[0]), up(a[1] + b[1]))
def sub(a, b): return (dn(a[0] - b[1]), up(a[1] - b[0]))
def mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (dn(min(p)), up(max(p)))
def sq(a):
    if a[0] >= 0: return (dn(a[0] * a[0]), up(a[1] * a[1]))
    if a[1] <= 0: return (dn(a[1] * a[1]), up(a[0] * a[0]))
    m = max(-a[0], a[1]); return (0.0, up(m * m))
def recip_pos(a):              # 1/a for a > 0
    assert a[0] > 0
    return (dn(1.0 / a[1]), up(1.0 / a[0]))
def iexp(a):
    lo = math.exp(a[0]); hi = math.exp(a[1])
    return (max(0.0, dn(lo - lo * REL)), up(hi + hi * REL))
def pt(x): return (x, x)

ONE = pt(1.0)
LOG2_OVER_PI_HI = up(up(math.log(2.0) * (1 + 2 * REL)) / math.pi)   # math.pi < pi

def g2(K, sig):
    """enclosure of g''(sigma) for kappa^2 in K, sigma in sig (|sigma| < 1)."""
    onep = add(ONE, sig)                       # 1 + sigma > 0
    y = recip_pos(onep)
    y2 = sq(y); y4 = sq(y2)
    poly = sub(sq(sub(mul(K, y), pt(3.0))), pt(3.0))
    # sigma/(1+sigma) = 1 - y, monotone increasing in sigma: use endpoints
    r_lo = dn(sig[0] / up(1.0 + sig[0])) if sig[0] >= 0 else dn(sig[0] / dn(1.0 + sig[0]))
    r_hi = up(sig[1] / dn(1.0 + sig[1])) if sig[1] >= 0 else up(sig[1] / up(1.0 + sig[1]))
    e = iexp(mul(K, (r_lo, r_hi)))
    return mul(mul(y4, poly), e)

def weights(m):
    """outward enclosures of w_i = int_{i/m}^{(i+1)/m} (1-v)^2 dv."""
    out = []
    for i in range(m):
        w = (Fr(m - i, m) ** 3 - Fr(m - i - 1, m) ** 3) / 3
        out.append((dn(float(w)), up(float(w))))
    return out

W_CACHE = {}
def psi_upper(ka, kb, sa, sb, m):
    """upper bound of psi(kappa, s) over [ka,kb] x [sa,sb]."""
    if m not in W_CACHE: W_CACHE[m] = weights(m)
    W = W_CACHE[m]
    K = (dn(ka * ka), up(kb * kb))
    tot = 0.0
    for i in range(m):
        v0, v1 = i / m, (i + 1) / m            # exact binary fractions for m a power of 2
        t = (dn(sa * v0), up(sb * v1))
        gp = g2(K, t)
        gm = g2(K, (-t[1], -t[0]))
        U = up(gp[1] + gm[1])                  # upper bound of g''(tau) + g''(-tau)
        w = W[i][1] if U >= 0 else W[i][0]
        tot = up(tot + up(U * w))
    return tot

def artanh_lo(s):
    """lower bound of artanh(s), 0 <= s < 1, by a partial sum of the Taylor series."""
    tot, p, k = 0.0, s, 1
    s2 = dn(s * s)
    while True:
        term = dn(p / k)
        if term < 1e-30: break
        tot = dn(tot + term)
        p = dn(p * s2); k += 2
    return tot

def D_lo(s):  # lower bound of sqrt(1-s^2) artanh(s)
    return dn(dn(math.sqrt(dn(1.0 - up(s * s)))) * artanh_lo(s))

def phi_upper(ka, kb, sa, sb):
    """upper bound of (log2/pi) e^{K/1.4} N(s)/D(s) over [ka,kb] x [sa,sb]."""
    K = (dn(ka * ka), up(kb * kb))
    c14 = (dn(1.0 / 1.4), up(1.0 / 1.4))
    if sa == 0.0:
        # N(s)/(2s) <= max_{|sigma|<=sb} f'(sigma),  2s/D(s) <= 2/sqrt(1-sb^2)
        y = (dn(1.0 / up(1.0 + sb)), up(1.0 / dn(1.0 - sb)))
        fpr = mul(mul(K, sq(y)), iexp(mul(K, sub(c14, y))))     # e^{K/1.4} f'(sigma)
        fac = up(2.0 / dn(math.sqrt(dn(1.0 - up(sb * sb)))))
        return up(up(LOG2_OVER_PI_HI * fpr[1]) * fac)
    a1 = sub(c14, (dn(1.0 / up(1.0 + sb)), up(1.0 / dn(1.0 + sb))))   # 1/1.4 - 1/(1+sb)
    a2 = sub(c14, (dn(1.0 / up(1.0 - sb)), up(1.0 / dn(1.0 - sb))))      # 1/1.4 - 1/(1-sb)
    Nup = up(iexp(mul(K, a1))[1] - iexp(mul(K, a2))[0])                  # e^{K/1.4} N(sb), upper
    return up(LOG2_OVER_PI_HI * up(Nup / D_lo(sa)))

def bisect(f, box, target, min_w=(1e-7, 1e-7), maxboxes=10**7):
    """prove f(box) < target (strict) or <= target by adaptive bisection; returns (#boxes, worst)."""
    stack = [box]; n = 0; worst = -INF
    while stack:
        ka, kb, sa, sb = stack.pop(); n += 1
        if n > maxboxes: raise RuntimeError("too many boxes")
        v = f(ka, kb, sa, sb)
        if v <= target:
            worst = max(worst, v); continue
        if kb - ka < min_w[0] and sb - sa < min_w[1]:
            raise RuntimeError("cannot prove on box %r (bound %r)" % ((ka, kb, sa, sb), v))
        if (kb - ka) / 0.02 >= (sb - sa) / 0.05:
            km = 0.5 * (ka + kb); stack += [(ka, km, sa, sb), (km, kb, sa, sb)]
        else:
            sm = 0.5 * (sa + sb); stack += [(ka, kb, sa, sm), (ka, kb, sm, sb)]
    return n, worst

if __name__ == "__main__":
    import time
    t0 = time.time()
    table = [(1.23, 2.0, -0.5), (1.18, 1.23, -0.25), (1.13, 1.18, 0.0), (1.08, 1.13, 0.25),
             (1.0, 1.08, 0.7), (0.86, 1.0, 1.45), (0.6, 0.86, 3.35), (0.41, 0.6, 5.0), (2.0, 2.2, 5.0)]
    print("(A) psi(kappa,s) = (E_kappa(x)-1)/(x-1/2)^2 <= c for s = 1-2x in (0,0.4]")
    for ka, kb, c in table:
        # endpoints of the kappa-ranges are exact decimals; enclose them outward
        n, worst = bisect(lambda a, b, s1, s2: psi_upper(a, b, s1, s2, 64),
                          (dn(ka), up(kb), 0.0, 0.4), dn(c))
        print("   kappa in [%.2f, %.2f]: c = %5.2f   proved with %6d boxes (largest box bound %.5f)"
              % (ka, kb, c, n, worst))
    print("(B) (log2/pi) e^{k^2/1.4} N(s)/(sqrt(1-s^2) artanh s) < 0.569 on [2.2,4] x (0,0.4]")
    n, worst = bisect(phi_upper, (dn(2.2), up(4.0), 0.0, 0.4), dn(0.569))
    print("   proved with %d boxes (largest box bound %.6f)" % (n, worst))
    print("total time %.1f s" % (time.time() - t0))
