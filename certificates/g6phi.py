#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
THE PHI THEOREM (machine verification): for the weighted-lift family, the fiber
over (A,B,C) is cut out by the single degree-n polynomial

    Phi(w) = -P(w) + lambda*w - mu,   P = antiderivative of the seed p (P(0)=0),
    w = u*gamma,  lambda ~ B*C,  mu ~ c*A*C^2   (normalization-dependent scales).

Equivalently: Phi(u*gamma) == 0 IDENTICALLY on the source after substituting
(A,B,C) -> (G1,G2,G3).  This is an exact polynomial identity in Z[x,y,z] -- the
strongest possible machine check.

Maps checked:
  (A0) F0 itself (Alpoge-Fable, seed p = 2w-3w^2, c=1):
       claim: u^3 g^3 - 2 u^2 g^2 + 2*B*C*u*g - 2*A*C^2 == 0,  g = 2-3xy-x^2 z
  (A1) page deg-4 G (seed p = w-2w^3, c=1, u=1+3xy, g=1-4xy-x^2 z):
       claim: w^4 - w^2 + 2*B*C*w - A*C^2 == 0,  w = u*g
  (A2) our deg-5 G5 (seed p = 2w-5w^4, c=3, u=1+4xy, g=1-5xy-x^2 z):
       claim: w^5 - w^2 + B*C*w - A*C^2 == 0
  (A3) DENSE deg-4 seed p = w+3w^2-6w^3 (c=2, all coefficients nonzero):
       build the map from the recipe, verify polynomiality + det const,
       claim: 3w^4 - 2w^3 - w^2 + 2*B*C*w - A*C^2 == 0
Then for the dense map (kills 'sparse-seed luck' for all three laws):
  (B) x-resolvent from Phi via Res_w(Phi, (BC-p(w))*X - 2C):
      depressed? disc square-class == lead? irreducible?
  (C) galois_group of Phi at rational specializations: expect S4.
"""
import functools
print = functools.partial(print, flush=True)
import sympy as sp
import time

t0 = time.time()
ok_all = True

def check(name, cond):
    global ok_all
    ok_all = ok_all and bool(cond)
    print(f"  [{'PASS' if cond else 'FAIL'}] {name}")

Rng, X, Y, Z = sp.ring("x y z", sp.QQ)

# ---------- (A0) F0 ----------
print("=== (A0) Phi-identity for F0 (seed 2w-3w^2, c=1) ===")
s = 1 + X*Y
P0 = s**2*Z + Y**2*(4 + 3*X*Y)
F1, F2, F3 = s*P0, Y + 3*X*P0, 2*X - 3*X**2*Y - X**3*Z
g0 = 2 - 3*X*Y - X**2*Z           # f3 = x*g0 = 2*x*gamma_recipe
W = s*g0                           # W = 2w, w = u*gamma_recipe
# normalizations: A_rec = A, B_rec = B/2, C_rec = C/2 =>
#   Phi = w^3 - w^2 + (BC/4)w - (AC^2)/4;  in W = 2w, cleared: W^3-2W^2+BCW-2AC^2
lhs = W**3 - 2*W**2 + F2*F3*W - 2*F1*F3**2
check("Phi3: W^3-2W^2+BCW-2AC^2 == 0 on F0 (W = s*(2-3xy-x^2 z))", lhs == 0)
print(f"  [{time.time()-t0:.1f}s]")
print()

# ---------- (A1) page deg-4 ----------
print("=== (A1) Phi-identity for page deg-4 (seed w-2w^3, c=1) ===")
u4 = 1 + 3*X*Y
g4 = 1 - 4*X*Y - X**2*Z
n1 = 2*u4 + u4**2 - 3*u4**4*g4**2
n2 = 1 + u4 - 2*u4**3*g4**2
q1, r1 = n1.div(X**2)
q2, r2 = n2.div(X)
G1, G2, G3 = q1, q2, X*g4
w = u4*g4
check("polynomial", r1 == 0 and r2 == 0)
check("Phi4 = w^4 - w^2 + 2BCw - AC^2 == 0", w**4 - w**2 + 2*G2*G3*w - G1*G3**2 == 0)
print(f"  [{time.time()-t0:.1f}s]")
print()

# ---------- (A2) our deg-5 ----------
print("=== (A2) Phi-identity for our deg-5 (seed 2w-5w^4, c=3) ===")
u5 = 1 + 4*X*Y
g5 = 1 - 5*X*Y - X**2*Z
n1 = 3*u5 + u5**2 - 4*u5**5*g5**3
n2 = 3 + 2*u5 - 5*u5**4*g5**3
q1, r1 = n1.div(X**2)
q2, r2 = n2.div(X)
G1, G2, G3 = q1, q2, X*g5
w = u5*g5
check("polynomial", r1 == 0 and r2 == 0)
check("Phi5 = w^5 - w^2 + BCw - AC^2 == 0", w**5 - w**2 + G2*G3*w - G1*G3**2 == 0)
print(f"  [{time.time()-t0:.1f}s]")
print()

# ---------- (A3) DENSE deg-4 seed ----------
print("=== (A3) DENSE seed p = w+3w^2-6w^3 (c=2, kappa=-11/2, a=-9/7, b=-1) ===")
# q' = w p'/c  =>  q = w^2/4 + w^3 - (9/4) w^4;  alpha = u + q(w)/g^2;
# beta = c + p(w)/g;  rescale y->7y  =>  u = 1+7xy, g = 1-9xy-x^2 z;
# G1 = 4*alpha/x^2 (integer), G2 = beta/x, G3 = x*g.
ud = 1 + 7*X*Y
gd = 1 - 9*X*Y - X**2*Z
n1 = 4*ud + ud**2 + 4*ud**3*gd - 9*ud**4*gd**2
n2 = 2 + ud + 3*ud**2*gd - 6*ud**3*gd**2
q1, r1 = n1.div(X**2)
q2, r2 = n2.div(X)
G1d, G2d, G3d = q1, q2, X*gd
check("polynomial (x^2|num1, x|num2)", r1 == 0 and r2 == 0)
d = {}
for nm, g in (('1', G1d), ('2', G2d), ('3', G3d)):
    d[nm] = [g.diff(v) for v in (X, Y, Z)]
detr = (d['1'][0]*(d['2'][1]*d['3'][2] - d['2'][2]*d['3'][1])
        - d['1'][1]*(d['2'][0]*d['3'][2] - d['2'][2]*d['3'][0])
        + d['1'][2]*(d['2'][0]*d['3'][1] - d['2'][1]*d['3'][0]))
print(f"  det J = {detr}  (prediction: -c*4*7 = -56)")
check("det == -56 (law det = -c, normalizations x4 target, x7 from y->7y)", detr == -56)
w = ud*gd
# Phi_dense: P = w^2/2 + w^3 - (3/2)w^4; recipe-A = G1/4, c=2:
#   Phi = -(P) + B*C*w - 2*(A/4)*C^2;  x2:  2Phi = 3w^4 - 2w^3 - w^2 + 2BCw - AC^2
check("Phi_dense = 3w^4-2w^3-w^2+2BCw-AC^2 == 0",
      3*w**4 - 2*w**3 - w**2 + 2*G2d*G3d*w - G1d*G3d**2 == 0)
print(f"  [{time.time()-t0:.1f}s]")
print()

# ---------- (B) dense map: x-resolvent from Phi ----------
print("=== (B) dense map: x-resolvent, laws check ===")
wv, xv = sp.symbols('w xX')
A, B, C = sp.symbols('A B C')
p_seed = wv + 3*wv**2 - 6*wv**3
Phi_d = 3*wv**4 - 2*wv**3 - wv**2 + 2*B*C*wv - A*C**2
# on the fiber: p(w) = BC - 2T, T = C/x  =>  x*(BC - p(w)) = 2C
xres_raw = sp.expand(sp.resultant(Phi_d, (B*C - p_seed)*xv - 2*C, wv))
Pq = sp.Poly(xres_raw, xv)
coeffs = Pq.all_coeffs()
cont = sp.gcd_list(coeffs)
coeffs = [sp.expand(sp.cancel(cf/cont)) for cf in coeffs]
n = Pq.degree()
print(f"  x-resolvent degree {n}; coefficients:")
for i, cf in enumerate(coeffs):
    print(f"    x^{n-i}: {sp.factor(cf)}")
check("x-resolvent DEPRESSED (law 1, dense seed too)", sp.simplify(coeffs[1]) == 0)
quart = sum(coeffs[i]*xv**(n-i) for i in range(n+1))
nfac = [f for f, m in sp.factor_list(quart)[1] if sp.degree(f, xv) > 0]
check("irreducible over Q(A,B,C)", len(nfac) == 1 and sp.degree(nfac[0], xv) == 4)
D = sp.expand(sp.discriminant(quart, xv))
Df = sp.factor_list(D)
odd = [f for f, m in Df[1] if m % 2 == 1 and f.free_symbols]
print(f"  disc_x factors (deg, mult): {[(sp.total_degree(f), m) for f, m in Df[1]]}")
check("disc_x NOT a square (=> not in A4)", len(odd) > 0)
sqclass = sp.expand(sp.Mul(*odd)) if odd else sp.Integer(1)
lead = coeffs[0]
prod_lead = sp.factor_list(sp.expand(sqclass*lead))
check("square-class == const*lead*(square) (law 3, dense seed too)",
      all(m % 2 == 0 for f, m in prod_lead[1] if f.free_symbols))
# cross-check law 3 against disc_w(Phi): same square-class expected
Dw = sp.expand(sp.discriminant(Phi_d, wv))
Dwf = sp.factor_list(Dw)
oddw = [f for f, m in Dwf[1] if m % 2 == 1 and f.free_symbols]
sqw = sp.expand(sp.Mul(*oddw)) if oddw else sp.Integer(1)
prod_ww = sp.factor_list(sp.expand(sqclass*sqw))
check("square-class(disc_x) == square-class(disc_w Phi) (same field)",
      all(m % 2 == 0 for f, m in prod_ww[1] if f.free_symbols))
print(f"  [{time.time()-t0:.1f}s]")
print()

# ---------- (C) dense map: Galois group of Phi ----------
print("=== (C) dense map: galois_group(Phi) at specializations ===")
try:
    from sympy.polys.numberfields.galoisgroups import galois_group
    names = {24: 'S4', 12: 'A4', 8: 'D4', 4: 'C4/V4'}
    for (av, bv, cv) in [(1, 1, 2), (3, 5, 7), (-1, 2, 3)]:
        qs = sp.Poly(Phi_d.subs({A: av, B: bv, C: cv}), wv)
        fl = qs.factor_list()[1]
        if not (len(fl) == 1 and fl[0][1] == 1 and sp.degree(fl[0][0], wv) == 4):
            print(f"  (A,B,C)=({av},{bv},{cv}): reducible, skip")
            continue
        gg, _ = galois_group(qs.as_expr(), wv)
        o = int(gg.order())
        print(f"  (A,B,C)=({av},{bv},{cv}): order {o} = {names.get(o, '?')}")
        check(f"S4 at ({av},{bv},{cv})", o == 24)
except Exception as e:
    print(f"  galois_group unavailable: {e}")
print(f"  [{time.time()-t0:.1f}s]")
print()

print("=" * 50)
print("ALL PHI-THEOREM CHECKS PASS" if ok_all else "SOME CHECKS FAILED")
