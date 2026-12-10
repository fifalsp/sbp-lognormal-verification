"""Numbers quoted in the proof of Lemma 4.15 (l:hypostep3) in version 3 of the paper (from the rigorous bounds U >= G)."""
import sys, os, math, array
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
here = os.path.dirname(os.path.abspath(__file__))
NK, NX = 7801, 591
U = array.array("d"); U.fromfile(open(os.path.join(here, "rig_lemma411_U.bin"), "rb"), NK * NX)
Dd = {int(l.split()[0]): float(l.split()[1]) for l in open(os.path.join(here, "rig_lemma411_D.txt"))}
k = lambda i: 0.1 + 0.0005 * i
x = lambda j: 0.005 + 0.0005 * j
inR0 = lambda i, j: 1601 <= i <= 3400 and j >= 390      # k_i in (0.9,1.8], x_j in [0.2,0.3]
assert abs(k(1601) - 0.9005) < 1e-12 and abs(k(3400) - 1.8) < 1e-12 and abs(x(390) - 0.2) < 1e-12
allmax = max((U[i*NX+j], k(i), x(j)) for i in range(NK) for j in range(NX))
outmax = max((U[i*NX+j], k(i), x(j)) for i in range(NK) for j in range(NX) if not inR0(i, j))
inmax = max((U[i*NX+j], k(i), x(j)) for i in range(NK) for j in range(NX) if inR0(i, j))
cnt = sum(1 for i in range(NK) for j in range(NX) if U[i*NX+j] > -0.006)
print("number of grid points with U > -0.006:", cnt, "of", NK*NX)
print("max U over all grid points: %.7f at k=%.4f x=%.4f" % allmax)
print("max U over grid points outside R0=(0.9,1.8]x[0.2,0.3]: %.7f at k=%.4f x=%.4f" % outmax)
print("max U over grid points inside R0: %.7f at k=%.4f x=%.4f" % inmax)
cx, ck = 1.39, 3.17
print("log 4 = %.6f <= %.2f ; max D_i over k_i in (0.9,1.8] = %.6f <= %.2f" % (math.log(4), cx, max(Dd[i] for i in range(1601, 3401)), ck))
print("inside R0:  max U + 0.0005*(%.2f+%.2f) = %.7f" % (cx, ck, inmax[0] + 0.0005 * (cx + ck)))
print("outside R0: max U + 0.0005*(6+6)     = %.7f" % (outmax[0] + 0.006))
# local-constant variant
LX = lambda j: math.log((1 - x(j)) / x(j))
m = max((U[i*NX+j] + 0.0005 * (LX(j) + Dd[i]), k(i), x(j)) for i in range(1, NK) for j in range(NX - 1))
print("local constants: max_{cells} U(k_i,x_j) + 0.0005(log((1-x_j)/x_j) + D_i) = %.7f at k=%.4f x=%.4f" % m)
