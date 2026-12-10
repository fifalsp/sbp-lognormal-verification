"""Rigorous (interval-arithmetic) verification of Lemma 4.15 (l:hypostep3; Lemma 4.11 in earlier versions):
      G(k,x) := F_{k,alpha_c}(x) - F_{k,alpha_c}(1/2) < 0   on [0.1,4] x [0.005,0.3],
on the paper's grid [[0.1,4,0.0005]]_k x [[0.005,0.3,0.0005]]_x.

Representation (no cancellation, works for all kappa):
   G = -log2 * l1/l2 + H(x),   l1 = -log(1 - r/P),  l2 = -log P = -log(1 - Pc),
   Pc = 1-P_k = erfc(k/sqrt2),  r = P_k - q_k(x) = (2/pi) int_0^{asin sqrt x} g(t) dt,
   g(t) = A(t) - B(t),  A = exp(-a sec^2 t),  B = exp(-a csc^2 t),  a = k^2/2.
(The formula for r follows from q'(x) = -(e^{-k^2/(2(1-x))}-e^{-k^2/(2x)})/(pi sqrt(x(1-x))) and the
substitution x = sin^2 t.)

Enclosures:
 * P, Pc, H(x), log((1-x)/x) and the derivative constant D_i: 60-digit Decimal (series erf), converted
   to floats with outward rounding;
 * int g: composite trapezoid rule on float nodes; on each sub-interval the error term -(h^3/12) A''(xi)
   (resp. B'') is enclosed by evaluating A'' = A*2au(2auv-2v-u) (u=sec^2, v=tan^2=u-1) and the analogous
   B'' (u->csc^2, v->cot^2) in interval arithmetic over the whole sub-interval; where a*csc^2 >= 800 we use
   0 <= B <= e^{-800}.  The mismatch between the float node and the true asin(sqrt x_j) is absorbed using
   0 <= g <= 1.
 * every float operation is rounded outward with math.nextafter; libm exp/log1p/sin/cos/asin results are
   additionally widened by a relative 1e-15 (~4.5 ulp; macOS libm is accurate to < 1 ulp, cross-checked
   in check_libm.py).
Grid-to-continuum: for (k,x) in the cell [k_{i-1},k_i] x [x_j,x_{j+1}],
   G(k,x) <= G(k_i,x_j) + 0.0005*log((1-x_j)/x_j) + 0.0005*D_i,
   D_i = sup_{[k_{i-1},k_i]} 2 log2 sqrt(2/pi) e^{-k^2/2} / (-P_k log P_k)
       <= 2 log2 sqrt(2/pi) e^{-k_{i-1}^2/2} / min(-P log P at k_{i-1}, k_i)   (-t log t is concave),
using the paper's one-sided bounds  d/dx G <= log((1-x)/x)  and  d/dk G >= -2log2 sqrt(2/pi)e^{-k^2/2}/(-P log P).
"""
import sys, os, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from decimal import Decimal as D, getcontext
import hp

INF = math.inf
REL = 1e-15
def dn(v): return math.nextafter(v, -INF)
def up(v): return math.nextafter(v, INF)
def fdn(v): return dn(v - abs(v) * REL)
def fup(v): return up(v + abs(v) * REL)
def ddn(d): return dn(float(d))           # Decimal -> float lower bound
def dup(d): return up(float(d))

LOG2_LO, LOG2_HI = fdn(math.log(2.0)), fup(math.log(2.0))
TWO_OVER_PI_LO, TWO_OVER_PI_HI = dn(2.0 / up(math.pi)), up(2.0 / math.pi)   # math.pi < pi < up(math.pi)
H_STEP = 0.0005
H_STEP_UP = up(0.0005)

def mul_pg(p_lo, p_hi, q_lo, q_hi):
    """[p]*[q] with p >= 0."""
    if q_lo >= 0.0: return dn(p_lo * q_lo), up(p_hi * q_hi)
    if q_hi <= 0.0: return dn(p_hi * q_lo), up(p_lo * q_hi)
    return dn(p_hi * q_lo), up(p_hi * q_hi)

def exp_neg(y_lo, y_hi):
    """enclosure of exp(-y) for y in [y_lo, y_hi], y >= 0."""
    lo = max(0.0, fdn(math.exp(-y_hi)))
    hi = fup(math.exp(-y_lo)) if y_lo < 740 else 5e-322
    return lo, hi

def AB_point(t, a_lo, a_hi):
    """enclosures of A(t), B(t) at a float point t in [0, 0.6]."""
    if t == 0.0:
        return exp_neg(a_lo, a_hi), (0.0, 0.0)
    s, c = math.sin(t), math.cos(t)
    s_lo, s_hi, c_lo, c_hi = fdn(s), fup(s), fdn(c), fup(c)
    u1, u2 = dn(1.0 / up(c_hi * c_hi)), up(1.0 / dn(c_lo * c_lo))
    w1, w2 = dn(1.0 / up(s_hi * s_hi)), up(1.0 / dn(s_lo * s_lo))
    A = exp_neg(dn(a_lo * u1), up(a_hi * u2))
    y1 = dn(a_lo * w1)
    B = (0.0, 5e-322) if y1 > 740 else exp_neg(y1, up(a_hi * w2))
    return A, B

def second_deriv(E, a_lo, a_hi, u1, u2):
    """enclosure of E * 2au(2auv - 2v - u), v = u - 1, for u in [u1,u2], E = exp(-au) enclosure."""
    v1, v2 = max(0.0, dn(u1 - 1.0)), up(u2 - 1.0)
    p_lo, p_hi = dn(2.0 * a_lo * u1), up(2.0 * a_hi * u2)        # 2au  (>0)
    X_lo, X_hi = dn(p_lo * v1), up(p_hi * v2)                    # 2auv
    Q_lo = dn(dn(X_lo - 2.0 * v2) - u2)
    Q_hi = up(up(X_hi - 2.0 * v1) - u1)
    pq = mul_pg(p_lo, p_hi, Q_lo, Q_hi)
    return mul_pg(E[0], E[1], pq[0], pq[1])

def sub_integrals(t1, t2, A1, A2, B1, B2, a_lo, a_hi):
    """enclosures of int_{t1}^{t2} A and int_{t1}^{t2} B (0 <= t1 < t2 <= 0.6)."""
    h_lo, h_hi = dn(t2 - t1), up(t2 - t1)
    h3_lo, h3_hi = dn(dn(dn(h_lo * h_lo) * h_lo) / 12.0), up(up(up(h_hi * h_hi) * h_hi) / 12.0)
    s_lo, s_hi = fdn(math.sin(t1)), fup(math.sin(t2))
    c_lo, c_hi = fdn(math.cos(t2)), fup(math.cos(t1))
    # A part
    u1, u2 = dn(1.0 / up(c_hi * c_hi)), up(1.0 / dn(c_lo * c_lo))
    EA = exp_neg(dn(a_lo * u1), up(a_hi * u2))
    App = second_deriv(EA, a_lo, a_hi, u1, u2)
    eA = mul_pg(h3_lo, h3_hi, App[0], App[1])
    TA_lo = dn(dn(h_lo * dn(A1[0] + A2[0])) * 0.5); TA_hi = up(up(h_hi * up(A1[1] + A2[1])) * 0.5)
    IA = (dn(TA_lo - eA[1]), up(TA_hi - eA[0]))
    # B part
    w1 = dn(1.0 / up(s_hi * s_hi))
    if t1 == 0.0 or dn(a_lo * w1) > 800.0:
        if dn(a_lo * w1) <= 800.0:
            raise ValueError("first sub-interval too long for B<=e^-800")
        IB = (0.0, up(h_hi * 1e-300))
    else:
        w2 = up(1.0 / dn(s_lo * s_lo))
        EB = exp_neg(dn(a_lo * w1), up(a_hi * w2))
        Bpp = second_deriv(EB, a_lo, a_hi, w1, w2)
        eB = mul_pg(h3_lo, h3_hi, Bpp[0], Bpp[1])
        TB_lo = dn(dn(h_lo * dn(B1[0] + B2[0])) * 0.5); TB_hi = up(up(h_hi * up(B1[1] + B2[1])) * 0.5)
        IB = (max(0.0, dn(TB_lo - eB[1])), up(TB_hi - eB[0]))
    return IA, IB

# ---- x grid (exact decimals) and derived data ----
XS = [D(50 + 5 * j) / D(10000) for j in range(591)]            # 0.005 ... 0.3
XF = [float(x) for x in XS]
TT = [math.asin(math.sqrt(x)) for x in XF]                      # float nodes
TH_LO = [fdn(math.asin(dn(math.sqrt(dn(x))))) for x in XF]
TH_HI = [fup(math.asin(up(math.sqrt(up(x))))) for x in XF]
getcontext().prec = 60
H_LO, H_HI, LX_HI = [], [], []
for x in XS:
    Hd = -x * x.ln() - (1 - x) * (1 - x).ln()
    H_LO.append(ddn(Hd)); H_HI.append(dup(Hd))
    LX_HI.append(dup(((1 - x) / x).ln()))

def build_nodes(a, hmax):
    """float nodes: 0, the x-grid nodes TT, refined so that every gap <= hmax; the first gap [0,t1]
    is chosen with a*csc^2(t1) > 800."""
    t1 = math.asin(math.sqrt(a / 900.0)) if a < 900.0 else 0.5   # a/sin^2(t1) = 900 > 800
    t1 = min(t1, hmax, TT[0] * 0.5)
    nodes = [0.0, t1]
    marks = {}
    prev = t1
    for j, t in enumerate(TT):
        n = max(1, int(math.ceil((t - prev) / hmax)))
        for m in range(1, n):
            nodes.append(prev + (t - prev) * m / n)
        nodes.append(t)
        marks[len(nodes) - 1] = j
        prev = t
    return nodes, marks

def G_upper_on_xgrid(kd, hmax=5e-4):
    """kd: Decimal kappa.  Returns list of (G_lo, G_hi) at x_j, plus P, Pc enclosures."""
    getcontext().prec = 60
    Pd = hp.erfx(kd)
    Pcd = 1 - Pd
    P_lo, P_hi = ddn(Pd), dup(Pd)
    Pc_lo, Pc_hi = ddn(Pcd), dup(Pcd)
    kf = float(kd)
    k_lo, k_hi = dn(kf), up(kf)
    a_lo, a_hi = dn(dn(k_lo * k_lo) * 0.5), up(up(k_hi * k_hi) * 0.5)
    nodes, marks = build_nodes(float(kd) ** 2 / 2, hmax)
    # check the first sub-interval condition
    l2_lo, l2_hi = fdn(-math.log1p(-Pc_lo)), fup(-math.log1p(-Pc_hi))
    SA_lo = SA_hi = SB_lo = SB_hi = 0.0
    Aprev, Bprev = AB_point(nodes[0], a_lo, a_hi)
    out = [None] * len(TT)
    for idx in range(1, len(nodes)):
        t1, t2 = nodes[idx - 1], nodes[idx]
        Acur, Bcur = AB_point(t2, a_lo, a_hi)
        IA, IB = sub_integrals(t1, t2, Aprev, Acur, Bprev, Bcur, a_lo, a_hi)
        SA_lo, SA_hi = dn(SA_lo + IA[0]), up(SA_hi + IA[1])
        SB_lo, SB_hi = dn(SB_lo + IB[0]), up(SB_hi + IB[1])
        Aprev, Bprev = Acur, Bcur
        j = marks.get(idx)
        if j is not None:
            I_lo, I_hi = dn(SA_lo - SB_hi), up(SA_hi - SB_lo)
            I_lo = dn(I_lo + min(0.0, dn(TH_LO[j] - t2)))
            I_hi = up(I_hi + max(0.0, up(TH_HI[j] - t2)))
            r_lo, r_hi = max(0.0, dn(TWO_OVER_PI_LO * I_lo)), up(TWO_OVER_PI_HI * I_hi)
            rho_lo, rho_hi = dn(r_lo / P_hi), up(r_hi / P_lo)
            l1_lo, l1_hi = fdn(-math.log1p(-rho_lo)), fup(-math.log1p(-rho_hi))
            X_lo = dn(dn(LOG2_LO * l1_lo) / l2_hi)
            X_hi = up(up(LOG2_HI * l1_hi) / l2_lo)
            out[j] = (dn(H_LO[j] - X_hi), up(H_HI[j] - X_lo))
    return out, (P_lo, P_hi), (Pc_lo, Pc_hi)

def D_const(k0, k1):
    """Decimal upper bound for sup over [k0,k1] of 2 log2 sqrt(2/pi) e^{-k^2/2}/(-P log P)."""
    getcontext().prec = 60
    def mPlogP(k):
        p = hp.erfx(k); return -p * p.ln()
    num = 2 * D(2).ln() * (2 / hp.PI).sqrt() * (-(k0 * k0) / 2).exp()
    return dup(num / min(mPlogP(k0), mPlogP(k1)) * (1 + D(10) ** -30))

def work(i_range):
    res = []
    for i in i_range:
        kd = D(1000 + 5 * i) / D(10000)
        Gs, Pint, Pcint = G_upper_on_xgrid(kd)
        if i == 0:
            Di = None
        else:
            Di = D_const(D(1000 + 5 * (i - 1)) / D(10000), kd)
        res.append((i, [g[1] for g in Gs], [g[0] for g in Gs], Di))
    return res

if __name__ == "__main__":
    import multiprocessing as mp
    t0 = time.time()
    NK = 7801
    chunks = [range(s, min(NK, s + 50)) for s in range(0, NK, 50)]
    nproc = max(1, (os.cpu_count() or 2) - 1)
    U = {}; L = {}; Dd = {}
    with mp.Pool(nproc) as pool:
        for res in pool.imap_unordered(work, chunks):
            for i, Uh, Ul, Di in res:
                U[i] = Uh; L[i] = Ul; Dd[i] = Di
    # ---- checks ----
    hx = H_STEP_UP
    maxU = (-INF, None, None)
    maxM = (-INF, None, None)       # local constants
    maxM_out = (-INF, None, None)   # two-region constants: outside R0 uses 6+6
    maxM_in = (-INF, None, None)    # inside R0 uses 1.13 + 3
    maxD_R0 = -INF
    maxU_outR0 = (-INF, None, None)
    for i in range(1, NK):
        kd = D(1000 + 5 * i) / D(10000)
        inR0_k = D("1.0005") <= kd <= D("1.6")
        if inR0_k:
            maxD_R0 = max(maxD_R0, Dd[i])
        for j in range(590):               # corners x_j = 0.005..0.2995
            u = U[i][j]
            if u > maxU[0]: maxU = (u, float(kd), XF[j])
            m = up(up(u + up(hx * LX_HI[j])) + up(hx * Dd[i]))
            if m > maxM[0]: maxM = (m, float(kd), XF[j])
            inR0 = inR0_k and XS[j] >= D("0.245")
            if inR0:
                m2 = up(u + up(hx * up(1.13 + 3.0)))
                if m2 > maxM_in[0]: maxM_in = (m2, float(kd), XF[j])
            else:
                if u > maxU_outR0[0]: maxU_outR0 = (u, float(kd), XF[j])
                m2 = up(u + up(hx * 12.0))
                if m2 > maxM_out[0]: maxM_out = (m2, float(kd), XF[j])
    # also the x=0.3 column (j=590) and the full grid max, for reporting
    maxU_all = max((U[i][j], float(D(1000 + 5 * i) / D(10000)), XF[j]) for i in range(NK) for j in range(591))
    maxwidth = max(U[i][j] - L[i][j] for i in range(NK) for j in range(591))
    print("Rigorous enclosures computed for", NK, "x", 591, "grid points; max enclosure width %.2e" % maxwidth)
    print("max over full grid of upper bound U(k,x) >= G(k,x): %.7f at k=%.4f x=%.4f" % maxU_all)
    print("max over cell corners of U: %.7f at k=%.4f x=%.4f" % maxU)
    print("[local constants]   max over cells of U + 0.0005*(log((1-x_j)/x_j) + D_i) = %.7f at k=%.4f x=%.4f" % maxM)
    print("[two-region]  earlier choice R0 = [1,1.6]x[0.245,0.3], not used in the paper (see rig_final_numbers.py):")
    print("    max U at corners outside R0 = %.7f at k=%.4f x=%.4f  (need < -0.006)" % maxU_outR0)
    print("    max (U + 0.006) outside R0   = %.7f" % maxM_out[0])
    print("    max (U + 0.0005*(1.13+3)) inside R0 = %.7f at k=%.4f x=%.4f" % maxM_in)
    print("    sup of D on [1,1.6] (rigorous, max of D_i) = %.6f  (need <= 3);  log(0.755/0.245) = %.6f (need <= 1.13)"
          % (maxD_R0, dup((D("0.755") / D("0.245")).ln())))
    print("max D_i over all cells = %.6f  (paper's global bound: 6)" % max(v for v in Dd.values() if v is not None))
    import array
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "rig_lemma411_U.bin"), "wb") as f:
        arr = array.array("d", [U[i][j] for i in range(NK) for j in range(591)])
        arr.tofile(f)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "rig_lemma411_D.txt"), "w") as f:
        for i in range(1, NK):
            f.write("%d %r\n" % (i, Dd[i]))
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "rig_lemma411_U.txt"), "w") as f:
        f.write("# i kappa max_j U(kappa,x_j)  argmax_x  U(kappa,0.3)  D_i\n")
        for i in range(NK):
            j = max(range(591), key=lambda t: U[i][t])
            f.write("%d %.4f %.9f %.4f %.9f %s\n" % (i, float(D(1000 + 5 * i) / D(10000)), U[i][j], XF[j], U[i][590], Dd[i]))
    print("total time %.1f s" % (time.time() - t0))
