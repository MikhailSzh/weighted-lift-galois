#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
Galois geometry of the PUBLIC degree-4 Keller counterexample (Gallagher weighted-lift,
seed p = w - 2w^3), jacobianfun.org. Our radical lemma allows only A4 or S4 as its
monodromy; this script decides WHICH -- nobody has computed this publicly.

Map (explicit form from the page):
    u = 1 + 3xy,  gamma = 1 - 4xy - x^2 z
    G = ( (2u + u^2 - 3 u^4 gamma^2)/x^2,  (1 + u - 2 u^3 gamma^2)/x,  x*gamma )

Steps:
  (A) sanity: G is polynomial, det JG == -6, degrees (12,11,4), collision
      G(1,0,0) = G(-1,0,2) = (0,0,1);
  (B) fiber quartic: on the fiber over (a,b,c), gamma = c/x, so
        E1 = x^2(2u+u^2) - 3c^2 u^4 - a x^4 = 0
        E2 = x^2(1+u)   - 2c^2 u^3 - b x^3 = 0
      Res_u(E1,E2) -> minimal polynomial of x over C(a,b,c) (up to junk factors);
  (C) monodromy: irreducibility (transitive), discriminant of the quartic --
      square in C(a,b,c) <=> A4, non-square <=> S4; plus rational specializations
      (sympy galois_group if available, else disc+resolvent-cubic by hand);
  (D) F_p fiber statistics (Chebotarev): A4 predicts fiber sizes {4,1,0} with
      freq (1/12, 8/12, 3/12) and NO size-2 fibers; S4 predicts size-2 freq 1/4.
"""
import sympy as sp
from collections import Counter
import time

t0 = time.time()
x, y, z = sp.symbols('x y z')
a, b, c = sp.symbols('a b c')

u = 1 + 3*x*y
gam = 1 - 4*x*y - x**2*z
num1 = sp.expand(2*u + u**2 - 3*u**4*gam**2)
num2 = sp.expand(1 + u - 2*u**3*gam**2)
G3 = sp.expand(x*gam)
G1 = sp.cancel(num1 / x**2)
G2 = sp.cancel(num2 / x)
G = [sp.expand(G1), sp.expand(G2), G3]

print("=== (A) sanity ===")
okA_poly = all(g.is_polynomial(x, y, z) for g in G)
print(f"  [{'PASS' if okA_poly else 'FAIL'}] G polynomial (x^2 | num1, x | num2)")

vars3 = (x, y, z)
J = sp.Matrix(3, 3, lambda i, j: sp.diff(G[i], vars3[j]))
detJ = sp.expand(J.det())
okA_det = (detJ == -6)
print(f"  [{'PASS' if okA_det else 'FAIL'}] det JG == -6  (got {detJ if okA_det else sp.simplify(detJ)})")

degs = tuple(sp.total_degree(g) for g in G)
okA_deg = (degs == (12, 11, 4))
print(f"  [{'PASS' if okA_deg else 'FAIL'}] total degrees = {degs} (want (12,11,4))")

p1 = tuple(g.subs({x: 1, y: 0, z: 0}) for g in G)
p2 = tuple(g.subs({x: -1, y: 0, z: 2}) for g in G)
okA_col = (p1 == p2 == (0, 0, 1))
print(f"  [{'PASS' if okA_col else 'FAIL'}] G(1,0,0) = {p1}, G(-1,0,2) = {p2} (collision at (0,0,1))")

okA_zdeg = (sp.degree(G[0], z) >= 2)
print(f"  [{'PASS' if okA_zdeg else 'FAIL'}] NOT z-linear: deg_z G1 = {sp.degree(G[0], z)} "
      f"(explains our z-linear-hunt vacuum)")
print(f"  [{time.time()-t0:.1f}s]")
print()

print("=== (B) fiber quartic via Res_u ===")
U = sp.symbols('U')
E1 = sp.expand(x**2*(2*U + U**2) - 3*c**2*U**4 - a*x**4)
E2 = sp.expand(x**2*(1 + U) - 2*c**2*U**3 - b*x**3)
R = sp.resultant(E1, E2, U)
R = sp.expand(R)
fl = sp.factor_list(R)
print("  factor_list of Res_u(E1,E2):")
quartic = None
for fac, mult in fl[1]:
    dx = sp.degree(fac, x)
    print(f"    deg_x={dx}, mult={mult}: {sp.expand(fac) if dx <= 1 else '(big)'}")
    if dx == 4:
        quartic = sp.expand(fac)
if quartic is None:
    # maybe it didn't factor into a clean quartic; take primitive part after removing x^k
    print("  no degree-4 factor found -- full resultant kept")
    quartic = R
Pq = sp.Poly(quartic, x)
coeffs = Pq.all_coeffs()
print(f"  quartic (deg_x = {Pq.degree()}):")
print(f"    lead    = {sp.factor(coeffs[0])}")
for i, cf in enumerate(coeffs[1:], start=1):
    print(f"    x^{Pq.degree()-i}: {sp.factor(cf)}")
okB_dep = (len(coeffs) >= 2 and sp.simplify(coeffs[1]) == 0)
print(f"  depressed (no x^3 term)? {'YES' if okB_dep else 'NO'}")
# spot-check at the collision target (0,0,1): roots should include x=1, x=-1,
# and the leading coefficient should drop (2 leaves escaped -> Jelonek-type locus)
q_spec = quartic.subs({a: 0, b: 0, c: 1})
print(f"  at (a,b,c)=(0,0,1): {sp.factor(q_spec)}")
print(f"    roots: {sp.solve(q_spec, x)}   lead vanishes: {coeffs[0].subs({a:0,b:0,c:1}) == 0}")
print(f"  [{time.time()-t0:.1f}s]")
print()

print("=== (C) monodromy: A4 vs S4 ===")
# transitivity = irreducibility over Q(a,b,c)
irr = sp.factor_list(quartic, x)  # over Q(a,b,c) treating a,b,c as params? use factor_list on all vars
nfac4 = [f for f, m in sp.factor_list(quartic)[1] if sp.degree(f, x) > 0]
okC_irr = (len(nfac4) == 1 and sp.degree(nfac4[0], x) == 4)
print(f"  [{'PASS' if okC_irr else 'FAIL'}] quartic irreducible over Q(a,b,c) "
      f"(factors with x: {[(sp.degree(f,x)) for f in nfac4]})")

D = sp.discriminant(Pq.as_expr(), x)
D = sp.factor(D)
print(f"  disc factored: {D}")
# square in C(a,b,c) <=> every non-constant factor has even multiplicity
Df = sp.factor_list(sp.expand(sp.discriminant(Pq.as_expr(), x)))
odd_facs = [(f, m) for f, m in Df[1] if m % 2 == 1 and f.free_symbols]
is_square = (len(odd_facs) == 0)
print(f"  disc is a SQUARE in C(a,b,c): {is_square}")
print(f"  => generic (geometric) monodromy = {'A4' if is_square else 'S4'}"
      f"   (radical lemma excludes C4, V4, D4)")
print(f"  [{time.time()-t0:.1f}s]")
print()

print("=== (C2) rational specializations (arithmetic cross-check) ===")
try:
    from sympy.polys.numberfields.galoisgroups import galois_group
    HAVE_GG = True
except Exception:
    HAVE_GG = False
for (av, bv, cv) in [(1, 1, 2), (2, -1, 1), (3, 5, 7), (-1, 2, 3)]:
    qs = sp.Poly(quartic.subs({a: av, b: bv, c: cv}), x)
    if qs.degree() != 4:
        print(f"  (a,b,c)=({av},{bv},{cv}): degenerate (deg {qs.degree()}), skip")
        continue
    irr_s = len([f for f, m in qs.factor_list()[1]]) == 1
    ds = sp.discriminant(qs.as_expr(), x)
    is_sq = bool(sp.sqrt(ds).is_rational)
    tag = ""
    if HAVE_GG and irr_s:
        try:
            gg, alt = galois_group(qs.as_expr(), x)
            tag = f"  galois_group: {gg}"
        except Exception as e:
            tag = f"  (galois_group failed: {e})"
    print(f"  (a,b,c)=({av},{bv},{cv}): irreducible/Q: {irr_s}, disc={ds}, "
          f"disc square/Q: {bool(is_sq)}{tag}")
print(f"  [{time.time()-t0:.1f}s]")
print()

print("=== (D) F_p fiber statistics (Chebotarev) ===")
G1e, G2e, G3e = G
G1_0 = sp.expand(G1e.subs(x, 0))   # values on the x=0 plane
G2_0 = sp.expand(G2e.subs(x, 0))
print(f"  on x=0: G1 = {G1_0}, G2 = {G2_0}, G3 = 0")
f1 = sp.lambdify((x, y, z), G1e, modules='math')
f2 = sp.lambdify((x, y, z), G2e, modules='math')
f3 = sp.lambdify((x, y, z), G3e, modules='math')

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
    covered = sum(sizes.values())
    sizes[0] = total - covered   # empty fibers
    print(f"  p={p}: fiber-size histogram (fraction of base points):")
    for sz in sorted(sizes):
        fr = sizes[sz] / total
        print(f"    size {sz}: {sizes[sz]:7d}  ({fr:.4f})")
    s2 = sizes.get(2, 0) / total
    verdict = "S4-like (size-2 present ~1/4)" if s2 > 0.10 else \
              "A4-like (size-2 absent)" if s2 < 0.02 else "ambiguous"
    print(f"    A4 predicts (0,1,4) = (0.250, 0.667, 0.083), size2 = 0")
    print(f"    S4 predicts (0,1,2,4) = (0.375, 0.333, 0.250, 0.042)")
    print(f"    -> {verdict}")
print(f"  [{time.time()-t0:.1f}s]")
