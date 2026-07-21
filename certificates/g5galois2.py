#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
Degree-5 weighted-lift Keller map — v2 (fast architecture).

Seed p(w) = 2w - 5w^4 (c = 3, kappa = -6, a = -5/4, b = -1, rescale y->4y):
    u = 1 + 4xy,  g = 1 - 5xy - x^2 z,
    G5 = ( (3u + u^2 - 4u^5 g^3)/x^2,  (3 + 2u - 5u^4 g^3)/x,  x*g )

Speedups vs v1:
  * det J over the sparse ring ZZ[x,y,z] (Expr-based 3x3 det was the hog);
  * fiber quintic via the STRUCTURAL COLLAPSE: on the fiber (g = C/x)
        E1 = x^3(3U+U^2) - 4C^3 U^5 - A x^5,   E2 = x^3(3+2U) - 5C^3 U^4 - B x^4,
        R1 := (5*E1 - 4*U*E2)/x^3 = -3U^2 + 3U + 4B x U - 5A x^2   (quadratic in U!)
    (exact division by x^3; the collapse is the recipe identity 5c*q5 = 4*p4,
     i.e. q' = w p'/c makes top coefficients proportional). Then
    Res_U(R1, E2) is a 6x6 Sylvester -> instant quintic.
"""
import functools
print = functools.partial(print, flush=True)
import sympy as sp
from collections import Counter
import time

t0 = time.time()

# ---------- ring construction ----------
Rng, X, Y, Z = sp.ring("x y z", sp.ZZ)
ur = 1 + 4*X*Y
gr = 1 - 5*X*Y - X**2*Z
num1r = 3*ur + ur**2 - 4*ur**5*gr**3
num2r = 3 + 2*ur - 5*ur**4*gr**3
q1, r1 = num1r.div(X**2)
q2, r2 = num2r.div(X)
G1r, G2r, G3r = q1, q2, X*gr

print("=== (A) construction sanity ===")
print(f"  [{'PASS' if (r1 == 0 and r2 == 0) else 'FAIL'}] polynomial: x^2 | num1 ({r1 == 0}), x | num2 ({r2 == 0})")

d = {}
for nm, g in (('1', G1r), ('2', G2r), ('3', G3r)):
    d[nm] = [g.diff(v) for v in (X, Y, Z)]
detr = (d['1'][0]*(d['2'][1]*d['3'][2] - d['2'][2]*d['3'][1])
        - d['1'][1]*(d['2'][0]*d['3'][2] - d['2'][2]*d['3'][0])
        + d['1'][2]*(d['2'][0]*d['3'][1] - d['2'][1]*d['3'][0]))
print(f"  det JG = {detr}   (constant: {'PASS' if detr.is_ground else 'FAIL'})")

degs = tuple(g.degree() if hasattr(g, 'degree') else None for g in (G1r, G2r, G3r))
# total degree for sparse poly: max sum of exponents
def tdeg(p):
    return max(sum(m) for m in p.monoms())
print(f"  total degrees = {tuple(tdeg(g) for g in (G1r, G2r, G3r))} (expect (17,16,4))")
print(f"  deg_z G1 = {G1r.degree(Z)} (not z-linear)")
print(f"  [{time.time()-t0:.1f}s]")
print()

# ---------- Expr versions (for lambdify / substitutions) ----------
x, y, z = sp.symbols('x y z')
A, B, C = sp.symbols('A B C')
G1e = G1r.as_expr(x, y, z)
G2e = G2r.as_expr(x, y, z)
G3e = G3r.as_expr(x, y, z)
G = [G1e, G2e, G3e]

# mu_3 collision certificate
w3 = sp.Rational(-1, 2) + sp.sqrt(3)*sp.I/2
im1 = tuple(g.subs({x: 1, y: 0, z: 0}) for g in G)
im2 = tuple(sp.simplify(sp.expand(g.subs({x: w3**2, y: 0, z: w3**2 - 1}))) for g in G)
okcol = (im1 == (0, 0, 1)) and all(sp.simplify(im2[i] - im1[i]) == 0 for i in range(3))
print(f"  [{'PASS' if okcol else 'FAIL'}] collision G(1,0,0) = G(w^2,0,w^2-1) = {im1}, w = e^(2pi i/3)")
print(f"  [{time.time()-t0:.1f}s]")
print()

print("=== (B) fiber quintic via collapsed resultant ===")
U = sp.symbols('U')
E1 = sp.expand(x**3*(3*U + U**2) - 4*C**3*U**5 - A*x**5)
E2 = sp.expand(x**3*(3 + 2*U) - 5*C**3*U**4 - B*x**4)
R1times = sp.expand(5*E1 - 4*U*E2)
R1q, R1rem = sp.div(R1times, x**3, x)
print(f"  [{'PASS' if R1rem == 0 else 'FAIL'}] x^3 | (5E1 - 4U*E2);  R1 = {sp.expand(R1q)}")
R1 = sp.expand(R1q)
res = sp.expand(sp.resultant(R1, E2, U))
print(f"  Res_U(R1, E2) computed [{time.time()-t0:.1f}s]")
# strip x-powers, take primitive part w.r.t. x (content in Z[A,B,C])
Pq = sp.Poly(res, x)
# remove factor x^k
monoms = Pq.all_coeffs()[::-1]  # from x^0 upward
k = 0
while monoms[k] == 0:
    k += 1
stripped = sum(monoms[k+i]*x**i for i in range(len(monoms)-k))
Ps = sp.Poly(sp.expand(stripped), x)
cont = sp.gcd_list(Ps.all_coeffs())
quintic = sp.expand(sp.cancel(Ps.as_expr()/cont))
print(f"  res = x^{k} * ({sp.factor(cont)}) * quintic")
Pq5 = sp.Poly(quintic, x)
n = Pq5.degree()
coeffs = Pq5.all_coeffs()
print(f"  quintic (deg_x = {n}):")
for i, cf in enumerate(coeffs):
    print(f"    x^{n-i}: {sp.factor(cf)}")
print(f"  depressed (no x^{n-1})? {'YES' if sp.simplify(coeffs[1]) == 0 else 'NO'}")
lead = sp.expand(coeffs[0])
print(f"  [{time.time()-t0:.1f}s]")
print()

print("=== (B2) fiber over image of (1,1,1): expect 5 points ===")
tgt = [g.subs({x: 1, y: 1, z: 1}) for g in G]
print(f"  G(1,1,1) = {tuple(tgt)}")
q_spec = sp.Poly(quintic.subs({A: tgt[0], B: tgt[1], C: tgt[2]}), x)
print(f"  specialized quintic degree: {q_spec.degree()}")
xr_ok = (q_spec.eval(1) == 0)
print(f"  x = 1 is a root exactly: {xr_ok}")
nr = q_spec.nroots(n=25)
print(f"  quintic roots ~ {[complex(r) for r in nr]}")
print(f"  distinct roots: {len(set(nr))}")
# EXACT fiber count: solutions of (E1s, E2s) with x != 0, via Rabinowitsch trick.
# Each such (x,u) reconstructs a unique genuine preimage (y=(u-1)/(4x), z from
# gamma=C/x; back-substitution G(x,y,z)=(A,B,C) is an identity, checked in (B)).
T = sp.symbols('T')
E1s = E1.subs({A: tgt[0], B: tgt[1], C: tgt[2]})
E2s = E2.subs({A: tgt[0], B: tgt[1], C: tgt[2]})
gb = sp.groebner([E1s, E2s, x*T - 1], U, T, x, order='lex')
# number of solutions (with multiplicity) = dim of quotient ring = number of
# standard monomials under the leading-monomial staircase
import itertools
lms = [sp.Poly(g, U, T, x).monoms()[0] for g in gb.exprs]  # lex => first monom is LM
def quotient_dim(lms, nvars=3):
    bounds = []
    for v in range(nvars):
        pure = [e[v] for e in lms if all(e[w] == 0 for w in range(nvars) if w != v)]
        if not pure:
            return None  # not zero-dimensional
        bounds.append(min(pure))
    return sum(1 for e in itertools.product(*[range(b) for b in bounds])
               if not any(all(e[v] >= le[v] for v in range(nvars)) for le in lms))
dim = quotient_dim(lms)
print(f"  EXACT #solutions with x != 0 (Groebner quotient dim): {dim} (expect 5)")
print(f"  [{time.time()-t0:.1f}s]")
print()

print("=== (C) monodromy: disc square-class ===")
nfac = [f for f, m in sp.factor_list(quintic)[1] if sp.degree(f, x) > 0]
okirr = (len(nfac) == 1 and sp.degree(nfac[0], x) == 5)
print(f"  [{'PASS' if okirr else 'FAIL'}] quintic irreducible over Q(A,B,C)")
D = sp.expand(sp.discriminant(Pq5.as_expr(), x))
Df = sp.factor_list(D)
odd = [f for f, m in Df[1] if m % 2 == 1 and f.free_symbols]
print(f"  disc factors (deg, mult): {[(sp.total_degree(f), m) for f, m in Df[1]]}")
print(f"  disc is a SQUARE in C(A,B,C): {len(odd) == 0}")
if odd:
    sqclass = sp.expand(sp.Mul(*odd))
    ratio_lead = sp.factor_list(sp.expand(sqclass*lead))
    lead_match = all(m % 2 == 0 for f, m in ratio_lead[1] if f.free_symbols)
    print(f"  square-class = const * lead * (square)? {lead_match}")
    print(f"  => not in A5; candidates: F20, S5")
else:
    print(f"  => in A5; candidates: D5, A5")
print(f"  [{time.time()-t0:.1f}s]")
print()

print("=== (C2) rational specializations: sympy galois_group ===")
try:
    from sympy.polys.numberfields.galoisgroups import galois_group
    HAVE_GG = True
except Exception:
    HAVE_GG = False
names = {120: 'S5', 60: 'A5', 20: 'F20', 10: 'D5', 5: 'C5'}
for (av, bv, cv) in [(1, 1, 2), (3, 5, 7), (-1, 2, 3), (2, -3, 1)]:
    qs = sp.Poly(quintic.subs({A: av, B: bv, C: cv}), x)
    if qs.degree() != 5:
        print(f"  (A,B,C)=({av},{bv},{cv}): degenerate deg {qs.degree()}, skip")
        continue
    fl = qs.factor_list()[1]
    if not (len(fl) == 1 and fl[0][1] == 1 and sp.degree(fl[0][0], x) == 5):
        print(f"  (A,B,C)=({av},{bv},{cv}): reducible over Q, skip")
        continue
    tag = ""
    if HAVE_GG:
        try:
            gg, _ = galois_group(qs.as_expr(), x)
            o = int(gg.order())
            tag = f"galois_group order {o} = {names.get(o, '?')}"
        except Exception as e:
            tag = f"(galois_group failed: {type(e).__name__}: {e})"
    ds = sp.discriminant(qs.as_expr(), x)
    print(f"  (A,B,C)=({av},{bv},{cv}): disc square/Q: {bool(sp.sqrt(ds).is_rational)}, {tag}")
print(f"  [{time.time()-t0:.1f}s]")
print()

print("=== (D) F_p fiber statistics (Chebotarev) ===")
f1 = sp.lambdify((x, y, z), G1e, modules='math')
f2 = sp.lambdify((x, y, z), G2e, modules='math')
f3 = sp.lambdify((x, y, z), G3e, modules='math')
profiles = {
    'S5 ': {0: .3667, 1: .3750, 2: .1667, 3: .0833, 5: .0083},
    'A5 ': {0: .4000, 1: .2500, 2: .3333, 5: .0167},
    'F20': {0: .2000, 1: .7500, 5: .0500},
    'D5 ': {0: .4000, 1: .5000, 5: .1000},
}
for p in (31, 61):
    cnt = Counter()
    for xi in range(p):
        for yi in range(p):
            for zi in range(p):
                im = (int(f1(xi, yi, zi)) % p, int(f2(xi, yi, zi)) % p,
                      int(f3(xi, yi, zi)) % p)
                cnt[im] += 1
    sizes = Counter(cnt.values())
    total = p**3
    sizes[0] = total - sum(sizes.values())
    obs = {sz: sizes[sz]/total for sz in sorted(sizes)}
    print(f"  p={p}: observed " + ", ".join(f"{sz}:{fr:.4f}" for sz, fr in obs.items()))
    best = None
    for name, prof in profiles.items():
        dd = sum(abs(obs.get(sz, 0) - prof.get(sz, 0)) for sz in set(obs) | set(prof))
        print(f"    L1 vs {name}: {dd:.4f}")
        if best is None or dd < best[1]:
            best = (name, dd)
    print(f"    -> closest profile: {best[0].strip()}")
print(f"  [{time.time()-t0:.1f}s]")
