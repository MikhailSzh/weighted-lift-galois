#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""
Generate Jc2proofs/PhiIdentities.lean: the four Phi-identities of the paper as
explicit polynomial identities over an arbitrary commutative ring.

v2 (low-memory): the previous version closed each identity with a single
`ring`, which must internally expand W^n for a degree-~25 polynomial — that
blew Lean's heap on the 4 GB VM.  Now each instance is an application of a
small hand-written schema lemma (proved once with opaque atoms, trivial cost)
whose obligations are *stepwise* products of already-expanded polynomials:
  t2 = W*W, t4 = t2*t2, t5 = t4*W, ...
Each `by ring` obligation multiplies two expanded polynomials — peak memory
stays small.  All intermediate expansions are precomputed and verified here
in sympy before emission.
"""
import sympy as sp

x, y, z = sp.symbols('x y z')


def poly_str(e):
    s = sp.StrPrinter({'order': 'lex'}).doprint(sp.expand(e))
    return s.replace('**', '^')


def fmt(e, indent):
    """pretty-print an expanded polynomial with line breaks"""
    s = poly_str(e)
    out, line, limit = [], ' ' * indent, 74
    for tok in s.split(' '):
        if len(line) + len(tok) + 1 > limit:
            out.append(line)
            line = ' ' * (indent + 2) + tok
        else:
            line = line + (' ' if line.strip() else '') + tok
    out.append(line)
    return '\n'.join(out)


maps = []

# F0 (seed 2w-3w^2, c=1): W^3 - 2W^2 + B*C*W - 2*(A*C^2) = 0
s0 = 1 + x*y
P0 = s0**2*z + y**2*(4 + 3*x*y)
F1, F2, F3 = sp.expand(s0*P0), sp.expand(y + 3*x*P0), sp.expand(2*x - 3*x**2*y - x**3*z)
W0 = sp.expand(s0*(2 - 3*x*y - x**2*z))
maps.append(dict(name='phi_F0', c='F₀ (seed 2w−3w², det −2)', schema='phi3_schema',
                 A=F1, B=F2, C=F3, W=W0, shape='cubic'))

# page deg-4 (seed w-2w^3): W^4 - W^2 + 2*(B*C*W) - A*C^2 = 0
u4 = 1 + 3*x*y
g4 = 1 - 4*x*y - x**2*z
maps.append(dict(name='phi_deg4', c='degree-4 (seed w−2w³, det −6)', schema='phi4_schema',
                 A=sp.cancel(sp.expand(2*u4 + u4**2 - 3*u4**4*g4**2)/x**2),
                 B=sp.cancel(sp.expand(1 + u4 - 2*u4**3*g4**2)/x),
                 C=sp.expand(x*g4), W=sp.expand(u4*g4), shape='quartic'))

# our deg-5 (seed 2w-5w^4): W^5 - W^2 + B*C*W - A*C^2 = 0
u5 = 1 + 4*x*y
g5 = 1 - 5*x*y - x**2*z
maps.append(dict(name='phi_deg5', c='degree-5 (seed 2w−5w⁴, det −36; new map)', schema='phi5_schema',
                 A=sp.cancel(sp.expand(3*u5 + u5**2 - 4*u5**5*g5**3)/x**2),
                 B=sp.cancel(sp.expand(3 + 2*u5 - 5*u5**4*g5**3)/x),
                 C=sp.expand(x*g5), W=sp.expand(u5*g5), shape='quintic'))

# dense deg-4 (seed w+3w^2-6w^3, c=2): 3*W^4 - 2*W^3 - W^2 + 2*(B*C*W) - A*C^2 = 0
ud = 1 + 7*x*y
gd = 1 - 9*x*y - x**2*z
maps.append(dict(name='phi_dense', c='dense degree-4 (seed w+3w²−6w³, det −56)', schema='phi4d_schema',
                 A=sp.cancel(sp.expand(4*ud + ud**2 + 4*ud**3*gd - 9*ud**4*gd**2)/x**2),
                 B=sp.cancel(sp.expand(2 + ud + 3*ud**2*gd - 6*ud**3*gd**2)/x),
                 C=sp.expand(x*gd), W=sp.expand(ud*gd), shape='dense'))

SCHEMAS = '''
/-! ### Assembly schemas
Proved once with opaque atoms; every `ring` here is atomic and instant.
The instances below discharge the hypotheses on concrete expanded
polynomials, one small multiplication at a time. -/

theorem phi3_schema (w a b c t2 t3 s2 s3 : R)
    (h2 : w * w = t2) (h3 : t2 * w = t3)
    (hs2 : b * c * w = s2) (hs3 : a * c ^ 2 = s3)
    (hz : t3 - 2 * t2 + s2 - 2 * s3 = 0) :
    w ^ 3 - 2 * w ^ 2 + b * c * w - 2 * (a * c ^ 2) = 0 := by
  have e2 : w ^ 2 = t2 := by rw [← h2]; ring
  have e3 : w ^ 3 = t3 := by rw [← h3, ← h2]; ring
  rw [e3, e2, hs2, hs3]; exact hz

theorem phi4_schema (w a b c t2 t4 s2 s3 : R)
    (h2 : w * w = t2) (h4 : t2 * t2 = t4)
    (hs2 : b * c * w = s2) (hs3 : a * c ^ 2 = s3)
    (hz : t4 - t2 + 2 * s2 - s3 = 0) :
    w ^ 4 - w ^ 2 + 2 * (b * c * w) - a * c ^ 2 = 0 := by
  have e2 : w ^ 2 = t2 := by rw [← h2]; ring
  have e4 : w ^ 4 = t4 := by rw [← h4, ← h2]; ring
  rw [e4, e2, hs2, hs3]; exact hz

theorem phi5_schema (w a b c t2 t4 t5 s2 s3 : R)
    (h2 : w * w = t2) (h4 : t2 * t2 = t4) (h5 : t4 * w = t5)
    (hs2 : b * c * w = s2) (hs3 : a * c ^ 2 = s3)
    (hz : t5 - t2 + s2 - s3 = 0) :
    w ^ 5 - w ^ 2 + b * c * w - a * c ^ 2 = 0 := by
  have e2 : w ^ 2 = t2 := by rw [← h2]; ring
  have e5 : w ^ 5 = t5 := by rw [← h5, ← h4, ← h2]; ring
  rw [e5, e2, hs2, hs3]; exact hz

theorem phi4d_schema (w a b c t2 t3 t4 s2 s3 : R)
    (h2 : w * w = t2) (h3 : t2 * w = t3) (h4 : t3 * w = t4)
    (hs2 : b * c * w = s2) (hs3 : a * c ^ 2 = s3)
    (hz : 3 * t4 - 2 * t3 - t2 + 2 * s2 - s3 = 0) :
    3 * w ^ 4 - 2 * w ^ 3 - w ^ 2 + 2 * (b * c * w) - a * c ^ 2 = 0 := by
  have e2 : w ^ 2 = t2 := by rw [← h2]; ring
  have e3 : w ^ 3 = t3 := by rw [← h3, ← h2]; ring
  have e4 : w ^ 4 = t4 := by rw [← h4, ← h3, ← h2]; ring
  rw [e4, e3, e2, hs2, hs3]; exact hz
'''

hdr = '''/-
L3: the Φ-identities of the four instances (Theorem A of
note-weighted-lift.md), stated over an arbitrary commutative ring with the
G-components fully expanded (exact division precomputed).  Machine-generated
by jc2/gen_lean_phi.py — do not edit by hand.
-/
import Mathlib.Tactic.Ring

/- the larger instances exceed the default budgets: `ring`'s monomial-list
   recursion needs deep maxRecDepth on ~1000-term intermediate products, and
   elaboration of the ~50-term literals needs extra heartbeats -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Jc2

variable {R : Type*} [CommRing R] (x y z : R)
''' + SCHEMAS + '\n'

def P(e):
    return '(' + poly_str(e) + ')'


blocks = []
for m in maps:
    A, B, C, W = m['A'], m['B'], m['C'], m['W']
    T2 = sp.expand(W*W)
    S2 = sp.expand(B*C*W)
    S3 = sp.expand(A*C**2)
    obls = [('h2', f"{P(W)} * {P(W)} = {P(T2)}")]
    if m['shape'] == 'cubic':
        T3 = sp.expand(T2*W)
        args, hz = [W, A, B, C, T2, T3, S2, S3], T3 - 2*T2 + S2 - 2*S3
        stmt = 'W^3 - 2*W^2 + B*Cc*W - 2*(A*Cc^2)'
        obls.append(('h3', f"{P(T2)} * {P(W)} = {P(T3)}"))
        hz_str = f"{P(T3)} - 2*{P(T2)} + {P(S2)} - 2*{P(S3)} = 0"
    elif m['shape'] == 'quartic':
        T4 = sp.expand(T2*T2)
        args, hz = [W, A, B, C, T2, T4, S2, S3], T4 - T2 + 2*S2 - S3
        stmt = 'W^4 - W^2 + 2*(B*Cc*W) - A*Cc^2'
        obls.append(('h4', f"{P(T2)} * {P(T2)} = {P(T4)}"))
        hz_str = f"{P(T4)} - {P(T2)} + 2*{P(S2)} - {P(S3)} = 0"
    elif m['shape'] == 'quintic':
        T4 = sp.expand(T2*T2)
        T5 = sp.expand(T4*W)
        args, hz = [W, A, B, C, T2, T4, T5, S2, S3], T5 - T2 + S2 - S3
        stmt = 'W^5 - W^2 + B*Cc*W - A*Cc^2'
        obls.append(('h4', f"{P(T2)} * {P(T2)} = {P(T4)}"))
        obls.append(('h5', f"{P(T4)} * {P(W)} = {P(T5)}"))
        hz_str = f"{P(T5)} - {P(T2)} + {P(S2)} - {P(S3)} = 0"
    else:  # dense
        T3 = sp.expand(T2*W)
        T4 = sp.expand(T3*W)
        args, hz = [W, A, B, C, T2, T3, T4, S2, S3], 3*T4 - 2*T3 - T2 + 2*S2 - S3
        stmt = '3*W^4 - 2*W^3 - W^2 + 2*(B*Cc*W) - A*Cc^2'
        obls.append(('h3', f"{P(T2)} * {P(W)} = {P(T3)}"))
        obls.append(('h4', f"{P(T3)} * {P(W)} = {P(T4)}"))
        hz_str = f"3*{P(T4)} - 2*{P(T3)} - {P(T2)} + 2*{P(S2)} - {P(S3)} = 0"
    obls.append(('hs2', f"{P(B)} * {P(C)} * {P(W)} = {P(S2)}"))
    obls.append(('hs3', f"{P(A)} * {P(C)} ^ 2 = {P(S3)}"))
    obls.append(('hz', hz_str))
    assert sp.expand(hz) == 0, m['name'] + ': hz not identically zero!'
    print(m['name'], 'terms:', [len(sp.Add.make_args(sp.expand(t))) for t in args[4:]])

    # one private lemma per obligation: separate declarations keep peak
    # elaboration memory small and localize any failure
    lems = []
    for suf, st in obls:
        out, line, limit = [], '    ', 74
        for tok in st.split(' '):
            if len(line) + len(tok) + 1 > limit:
                out.append(line)
                line = '      ' + tok
            else:
                line = line + (' ' if line.strip() else '') + tok
        out.append(line)
        lems.append(f"private lemma {m['name']}_{suf} :\n" + '\n'.join(out)
                    + " := by ring\n")

    # instance statement: substitute expanded polynomials into the template
    eq = stmt
    for nm, val in (('A', A), ('B', B), ('Cc', C), ('W', W)):
        eq = eq.replace(nm, P(val))
    out, line, limit = [], '      ', 74
    for tok in eq.split(' '):
        if len(line) + len(tok) + 1 > limit:
            out.append(line)
            line = '        ' + tok
        else:
            line = line + (' ' if line.strip() else '') + tok
    out.append(line)
    eq_fmt = '\n'.join(out)

    arg_lines = '\n'.join('    ' + P(a) for a in args)
    obl = ' '.join(f"({m['name']}_{suf} x y z)" for suf, _ in obls)
    block = ('\n'.join(lems) + '\n'
             + f"/-- Φ-identity for the {m['c']} map. -/\n"
             f"theorem {m['name']} :\n"
             + eq_fmt + "\n      = (0 : R) :=\n"
             + f"  {m['schema']}\n" + arg_lines + "\n    " + obl + "\n")
    blocks.append(block)

out = hdr + '\n'.join(blocks) + '\nend Jc2\n'
with open(r'C:\Users\Misha\jc2\lean-src\PhiIdentities.lean', 'w', encoding='utf-8') as f:
    f.write(out)
print("written PhiIdentities.lean,", len(out), "chars")
