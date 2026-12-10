"""Empirical check of the libm accuracy assumed in rig_lemma411.py (results widened by 1e-15 relative,
~4.5 ulp): compare math.exp/log1p/sin/cos/asin with 60-digit Decimal on random arguments in the ranges used."""
import sys, os, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from decimal import Decimal as D, getcontext
getcontext().prec = 60
def dsin(x):
    x = D(x); s = D(0); t = x; n = 1
    while abs(t) > D(10) ** -70:
        s += t; t = -t * x * x / ((n + 1) * (n + 2)); n += 2
    return s
def dcos(x):
    x = D(x); s = D(0); t = D(1); n = 0
    while abs(t) > D(10) ** -70:
        s += t; t = -t * x * x / ((n + 1) * (n + 2)); n += 2
    return s
def dasin(y):
    y = D(y); t = D(math.asin(float(y)))
    for _ in range(6):
        t = t - (dsin(t) - y) / dcos(t)
    return t
random.seed(1)
worst = {}
def rec(name, approx, exact):
    rel = abs((D(approx) - exact) / exact) if exact != 0 else abs(D(approx))
    ulp = D(math.ulp(float(exact)))
    e = float(abs(D(approx) - exact) / ulp)
    worst[name] = max(worst.get(name, 0), e)
for _ in range(20000):
    y = random.uniform(0, 745); rec("exp(-y)", math.exp(-y), (-D(y)).exp())
    t = random.uniform(0, 0.6); rec("sin", math.sin(t), dsin(t)); rec("cos", math.cos(t), dcos(t))
    z = random.uniform(1e-6, 0.999); rec("log1p(-z)", math.log1p(-z), (1 - D(z)).ln())
    w = random.uniform(0.07, 0.55); rec("asin", math.asin(w), dasin(w))
for k, v in worst.items():
    print(f"{k:10s}: max error {v:.3f} ulp (widening used: >= 4.5 ulp)")
