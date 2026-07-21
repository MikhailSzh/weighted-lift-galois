/-
L4: the determinant law of the weighted-lift family — 2D core (audit item 18;
NOTES.md «Закон детерминанта ДОКАЗАН: det = bc»).

Setting: weight-0 invariants v = xy, t = x²z; u = 1 + v, γ = 1 + a·v + b·t,
w = u·γ.  The family map sends the invariant plane to itself via
  Ṽ = βγ = c·γ + p(w),   T̃ = αγ² = u·γ² + q(w),
where the seed pair (p, q) satisfies the recipe relation c·q′(X) = X·p′(X)
(the ONLY property used — the seed is otherwise arbitrary).

THEOREM (2D core): the Jacobian of (v,t) ↦ (Ṽ,T̃) is
  J₂ = ∂ᵥṼ·∂ₜT̃ − ∂ₜṼ·∂ᵥT̃ = −b·c·γ².
The full 3D law det J = b·c follows by the hand triangularization
x ↦ xγ over the invariant plane (det = −J₂/γ², sign from the antidiagonal
coordinate permutation) — see NOTES.md; the cancellation mechanism, i.e. the
entire mathematical content, is this 2D identity.

Formalized over an arbitrary commutative ring R in MvPolynomial (Fin 2) R
with v = X 0, t = X 1; p(w) is `Polynomial.aeval w p`, partials are `pderiv`,
and the chain rule is Mathlib's `Derivation.comp_aeval_eq`.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Jc2

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- **Determinant law, 2D core.**  For any seed pair `p q : R[X]` with
`c·q′ = X·p′` and any `a b c : R`, writing `u = 1 + v`, `γ = 1 + a·v + b·t`,
`w = u·γ` in `R[v,t]`:

  `∂ᵥ(c·γ + p(w)) · ∂ₜ(u·γ² + q(w)) − ∂ₜ(c·γ + p(w)) · ∂ᵥ(u·γ² + q(w))
     = −b·c·γ²`.

In particular the Jacobian of the induced invariant-plane map is `−b·c·γ²`
identically, with no condition on the seed beyond the recipe relation. -/
theorem det_two_core (a b c : R) (p q : Polynomial R)
    (hseed : Polynomial.C c * Polynomial.derivative q
           = Polynomial.X * Polynomial.derivative p) :
    pderiv (0 : Fin 2)
        (C c * (1 + C a * X 0 + C b * X 1)
          + Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1)) p)
      * pderiv (1 : Fin 2)
        ((1 + X 0) * (1 + C a * X 0 + C b * X 1) ^ 2
          + Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1)) q)
    - pderiv (1 : Fin 2)
        (C c * (1 + C a * X 0 + C b * X 1)
          + Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1)) p)
      * pderiv (0 : Fin 2)
        ((1 + X 0) * (1 + C a * X 0 + C b * X 1) ^ 2
          + Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1)) q)
    = - C b * C c * (1 + C a * X 0 + C b * X 1) ^ 2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  -- partials of the building blocks u, γ, w = u·γ
  have hU0 : pderiv (0 : Fin 2) (1 + X 0 : MvPolynomial (Fin 2) R) = 1 := by
    simp [map_add, pderiv_one]
  have hU1 : pderiv (1 : Fin 2) (1 + X 0 : MvPolynomial (Fin 2) R) = 0 := by
    simp [map_add, pderiv_one, pderiv_X_of_ne h01]
  have hG0 : pderiv (0 : Fin 2)
      (1 + C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) R) = C a := by
    simp [map_add, pderiv_one, pderiv_C_mul, pderiv_X_of_ne h10]
  have hG1 : pderiv (1 : Fin 2)
      (1 + C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) R) = C b := by
    simp [map_add, pderiv_one, pderiv_C_mul, pderiv_X_of_ne h01]
  have hW0 : pderiv (0 : Fin 2)
      ((1 + X 0) * (1 + C a * X 0 + C b * X 1) : MvPolynomial (Fin 2) R)
      = (1 + C a * X 0 + C b * X 1) + (1 + X 0) * C a := by
    rw [pderiv_mul, hU0, hG0, one_mul]
  have hW1 : pderiv (1 : Fin 2)
      ((1 + X 0) * (1 + C a * X 0 + C b * X 1) : MvPolynomial (Fin 2) R)
      = (1 + X 0) * C b := by
    rw [pderiv_mul, hU1, hG1, zero_mul, zero_add]
  -- chain rule (Derivation.comp_aeval_eq) for p(w), q(w)
  have hp0 : pderiv (0 : Fin 2)
      (Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1)) p)
      = Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1))
          (Polynomial.derivative p)
        * ((1 + C a * X 0 + C b * X 1) + (1 + X 0) * C a) := by
    rw [Derivation.comp_aeval_eq, smul_eq_mul, hW0]
  have hp1 : pderiv (1 : Fin 2)
      (Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1)) p)
      = Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1))
          (Polynomial.derivative p)
        * ((1 + X 0) * C b) := by
    rw [Derivation.comp_aeval_eq, smul_eq_mul, hW1]
  have hq0 : pderiv (0 : Fin 2)
      (Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1)) q)
      = Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1))
          (Polynomial.derivative q)
        * ((1 + C a * X 0 + C b * X 1) + (1 + X 0) * C a) := by
    rw [Derivation.comp_aeval_eq, smul_eq_mul, hW0]
  have hq1 : pderiv (1 : Fin 2)
      (Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1)) q)
      = Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1))
          (Polynomial.derivative q)
        * ((1 + X 0) * C b) := by
    rw [Derivation.comp_aeval_eq, smul_eq_mul, hW1]
  -- the seed relation, transported through aeval at w
  have hc : C c * Polynomial.aeval
        ((1 + X 0) * (1 + C a * X 0 + C b * X 1) : MvPolynomial (Fin 2) R)
        (Polynomial.derivative q)
      = ((1 + X 0) * (1 + C a * X 0 + C b * X 1))
        * Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1))
            (Polynomial.derivative p) := by
    have h := congrArg
      (Polynomial.aeval
        ((1 + X 0) * (1 + C a * X 0 + C b * X 1) : MvPolynomial (Fin 2) R))
      hseed
    simpa [map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq] using h
  -- the four Jacobian entries
  have e1 : pderiv (0 : Fin 2)
      (C c * (1 + C a * X 0 + C b * X 1)
        + Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1)) p)
      = C c * C a
        + Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1))
            (Polynomial.derivative p)
          * ((1 + C a * X 0 + C b * X 1) + (1 + X 0) * C a) := by
    rw [map_add, pderiv_C_mul, hG0, hp0]
  have e3 : pderiv (1 : Fin 2)
      (C c * (1 + C a * X 0 + C b * X 1)
        + Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1)) p)
      = C c * C b
        + Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1))
            (Polynomial.derivative p)
          * ((1 + X 0) * C b) := by
    rw [map_add, pderiv_C_mul, hG1, hp1]
  have e4 : pderiv (0 : Fin 2)
      ((1 + X 0) * (1 + C a * X 0 + C b * X 1) ^ 2
        + Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1)) q)
      = (1 + C a * X 0 + C b * X 1) ^ 2
        + 2 * (1 + X 0) * (1 + C a * X 0 + C b * X 1) * C a
        + Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1))
            (Polynomial.derivative q)
          * ((1 + C a * X 0 + C b * X 1) + (1 + X 0) * C a) := by
    rw [map_add, pderiv_mul, pow_two, pderiv_mul, hU0, hG0, hq0]
    ring
  have e2 : pderiv (1 : Fin 2)
      ((1 + X 0) * (1 + C a * X 0 + C b * X 1) ^ 2
        + Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1)) q)
      = 2 * (1 + X 0) * (1 + C a * X 0 + C b * X 1) * C b
        + Polynomial.aeval ((1 + X 0) * (1 + C a * X 0 + C b * X 1))
            (Polynomial.derivative q)
          * ((1 + X 0) * C b) := by
    rw [map_add, pderiv_mul, pow_two, pderiv_mul, hU1, hG1, hq1]
    ring
  -- assemble: the p′-terms cancel pairwise; the seed relation kills the rest
  rw [e1, e2, e3, e4]
  linear_combination
    (-(C b * (1 + C a * X 0 + C b * X 1)) : MvPolynomial (Fin 2) R) * hc

end Jc2
