#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
GENERAL machine proof of the determinant law for the weighted-lift family:

    det J(Fp) = b*c   (recipe normalization),  for ARBITRARY seed p.

Technique: the seed argument w = u*gamma is replaced by an independent symbol ws;
p(ws), q(ws) stay abstract Functions; differentiation is done by the explicit
chain rule  D_var E = dE/dvar|_{ws fixed} + dE/dws * dw/dvar;  the recipe
constraint q'(ws) = ws*p'(ws)/c is substituted after differentiation, and the
relation ws = u*gamma at the very end.  No seed conditions (p(0), p(1), int p)
are used anywhere: they control polynomiality, not the determinant.

  (1) 2D certificate: J2 = d(V~,T~)/d(v,t) == -b*c*gamma^2 where
      V~ = c*gamma + p(w), T~ = u*gamma^2 + q(w)  (invariant coordinates);
      with the triangularization det J = -J2/gamma^2 (hand proof) => det = bc.
  (2) full 3D certificate: det J(Fp) == b*c directly in (x,y,z).
  (3) instance cross-check against the four measured determinants.
"""
import functools
print = functools.partial(print, flush=True)
import sympy as sp
import time

t0 = time.time()
ws = sp.symbols('ws')
a, b, c = sp.symbols('a b c')
p = sp.Function('p')
q = sp.Function('q')
dp = p(ws).diff(ws)
dq = q(ws).diff(ws)

print("=== (1) 2D certificate: J2 == -b*c*gamma^2, symbolic seed ===")
v, t = sp.symbols('v t')
u = 1 + v
gam = 1 + a*v + b*t
w = u*gam
Vt = c*gam + p(ws)
Tt = u*gam**2 + q(ws)

def DD(E, var):
    return sp.diff(E, var) + sp.diff(E, ws)*sp.diff(w, var)

J2 = DD(Vt, v)*DD(Tt, t) - DD(Vt, t)*DD(Tt, v)
J2 = J2.subs(dq, ws*dp/c).subs(ws, w)
ok1 = sp.simplify(sp.expand(J2 + b*c*gam**2)) == 0
print(f"  [{'PASS' if ok1 else 'FAIL'}] J2 == -b*c*gamma^2 for arbitrary seed p")
print(f"  [{time.time()-t0:.1f}s]")
print()

print("=== (2) full 3D certificate: det J(Fp) == b*c, symbolic seed ===")
x, y, z = sp.symbols('x y z')
u3 = 1 + x*y
g3 = 1 + a*x*y + b*x**2*z
w3 = u3*g3
F = [(u3 + q(ws)/g3**2)/x**2,
     (c + p(ws)/g3)/x,
     x*g3]
vars3 = (x, y, z)

def DD3(E, var):
    return sp.diff(E, var) + sp.diff(E, ws)*sp.diff(w3, var)

J = sp.Matrix(3, 3, lambda i, j: DD3(F[i], vars3[j]))
detJ = J.det()
detJ = detJ.subs(dq, ws*dp/c).subs(ws, w3)
detJ = sp.simplify(sp.expand(detJ))
ok2 = sp.simplify(detJ - b*c) == 0
print(f"  [{'PASS' if ok2 else 'FAIL'}] det J == b*c   (got: {detJ})")
print(f"  [{time.time()-t0:.1f}s]")
print()

print("=== (3) instance cross-check: bc * normalization = measured dets ===")
rows = [
    ("F0         ", sp.Rational(-1, 2), 1, 4,  -2),
    ("deg-4 page ", -1,                 1, 6,  -6),
    ("deg-5 ours ", -1,                 3, 12, -36),
    ("dense deg-4", -1,                 2, 28, -56),
]
ok3 = True
for name, bv, cv, scale, measured in rows:
    pred = bv*cv*scale
    good = (pred == measured)
    ok3 = ok3 and good
    print(f"  [{'PASS' if good else 'FAIL'}] {name}: b*c*scale = ({bv})*({cv})*{scale} = {pred} vs measured {measured}")
print()
print("=" * 50)
print("DET LAW det = b*c PROVEN (symbolic seed)" if (ok1 and ok2 and ok3)
      else "SOME CHECKS FAILED")
