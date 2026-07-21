/-
L5: Theorem A core — the antiderivative-resolvent chain (audit item L5;
NOTES.md «Φ-ТЕОРЕМА»).

For a weighted-lift map with seed pair (p, q) subject to the recipe relation
c·q′ = X·p′, the invariant-frame fiber over a target (A, B, C) with C ≠ 0 is
in EXACT BIJECTION with the simple roots of the resolvent

  Φ(w) = B·C·w − (w·p(w) − c·q(w)) − c·A·C²,

the bijection being (x, y, z) ↦ w = u·γ with u = 1 + x·y, γ = 1 + a·x·y + b·x²·z.
(When the seed is normalized by q(0) = 0 the middle term is the antiderivative:
w·p(w) − c·q(w) = ∫₀ʷ p; we work with the general form, which differs from it by
the constant c·q(0), absorbable into A.)

The fiber is taken in the cleared form
  x·γ = C,   c·γ + p(w) = B·C,   u·γ² + q(w) = A·C² ;
for C ≠ 0 this is equivalent to the rational form (α/x², β/x, x·γ) = (A, B, C)
of the family map, because x·γ = C ≠ 0 makes the two clearing multiplications
(by x·γ and by (x·γ)²) invertible.

Everything is over an arbitrary field K.  The only property of the seed used is
the recipe relation, through Φ′ = C(B·C) − p: the value of Φ′ at a fiber point
is c·γ ≠ 0 — at once the "simple root" condition and the Jelonek escape
mechanism (multiple roots of Φ are exactly the fiber points pushed to infinity).
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Set.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 800000

namespace Jc2

variable {K : Type*} [Field K]

/-- The resolvent Φ of the weighted-lift map with parameters `(c, p, q)` over
the target `(A, B, C)`:  `Φ = C(B·C)·X − (X·p − c·q) − C(c·A·C²)`. -/
noncomputable def resolvent (c A B C : K) (p q : Polynomial K) : Polynomial K :=
  Polynomial.C (B * C) * Polynomial.X - (Polynomial.X * p - Polynomial.C c * q)
    - Polynomial.C (c * A * C ^ 2)

/-- The invariant-frame fiber of the weighted-lift map with data
`(a, b, c, p, q)` over the target `(A, B, C)`, in cleared polynomial form. -/
def fiberSet (a b c A B C : K) (p q : Polynomial K) : Set (K × K × K) :=
  {P | P.1 * (1 + a * (P.1 * P.2.1) + b * (P.1 ^ 2 * P.2.2)) = C
    ∧ c * (1 + a * (P.1 * P.2.1) + b * (P.1 ^ 2 * P.2.2))
        + p.eval ((1 + P.1 * P.2.1)
            * (1 + a * (P.1 * P.2.1) + b * (P.1 ^ 2 * P.2.2))) = B * C
    ∧ (1 + P.1 * P.2.1) * (1 + a * (P.1 * P.2.1) + b * (P.1 ^ 2 * P.2.2)) ^ 2
        + q.eval ((1 + P.1 * P.2.1)
            * (1 + a * (P.1 * P.2.1) + b * (P.1 ^ 2 * P.2.2))) = A * C ^ 2}

/-- The set of simple roots of the resolvent. -/
def simpleRoots (c A B C : K) (p q : Polynomial K) : Set K :=
  {w | (resolvent c A B C p q).eval w = 0
    ∧ (Polynomial.derivative (resolvent c A B C p q)).eval w ≠ 0}

/-- Under the recipe relation `c·q′ = X·p′` the derivative of the resolvent
collapses to `Φ′ = C(B·C) − p`. -/
theorem derivative_resolvent (c A B C : K) (p q : Polynomial K)
    (hseed : Polynomial.C c * Polynomial.derivative q
           = Polynomial.X * Polynomial.derivative p) :
    Polynomial.derivative (resolvent c A B C p q)
      = Polynomial.C (B * C) - p := by
  unfold resolvent
  rw [map_sub, map_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_C,
    map_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C_mul]
  linear_combination hseed

theorem eval_resolvent (c A B C w₀ : K) (p q : Polynomial K) :
    (resolvent c A B C p q).eval w₀
      = B * C * w₀ - (w₀ * p.eval w₀ - c * q.eval w₀) - c * A * C ^ 2 := by
  unfold resolvent
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

/-- **Fiber → simple root.**  The invariant `w = u·γ` of a fiber point is a
simple root of the resolvent: `Φ(w) = 0` is `(−w)`·(second equation) plus
`c`·(third equation), and `Φ′(w) = c·γ ≠ 0` because `x·γ = C ≠ 0`. -/
theorem fiber_mapsTo_simpleRoots (a b c A B C : K) (p q : Polynomial K)
    (hc : c ≠ 0) (hC : C ≠ 0)
    (hseed : Polynomial.C c * Polynomial.derivative q
           = Polynomial.X * Polynomial.derivative p) :
    Set.MapsTo
      (fun P : K × K × K =>
        (1 + P.1 * P.2.1) * (1 + a * (P.1 * P.2.1) + b * (P.1 ^ 2 * P.2.2)))
      (fiberSet a b c A B C p q) (simpleRoots c A B C p q) := by
  rintro ⟨x, y, z⟩ ⟨h1, h2, h3⟩
  have hγ : (1 + a * (x * y) + b * (x ^ 2 * z)) ≠ 0 := by
    intro h
    rw [h, mul_zero] at h1
    exact hC h1.symm
  show (resolvent c A B C p q).eval
        ((1 + x * y) * (1 + a * (x * y) + b * (x ^ 2 * z))) = 0
    ∧ (Polynomial.derivative (resolvent c A B C p q)).eval
        ((1 + x * y) * (1 + a * (x * y) + b * (x ^ 2 * z))) ≠ 0
  constructor
  · rw [eval_resolvent]
    linear_combination
      (-((1 + x * y) * (1 + a * (x * y) + b * (x ^ 2 * z)))) * h2 + c * h3
  · rw [derivative_resolvent c A B C p q hseed]
    have hval : (Polynomial.C (B * C) - p).eval
          ((1 + x * y) * (1 + a * (x * y) + b * (x ^ 2 * z)))
        = c * (1 + a * (x * y) + b * (x ^ 2 * z)) := by
      simp only [Polynomial.eval_sub, Polynomial.eval_C]
      linear_combination -h2
    rw [hval]
    exact mul_ne_zero hc hγ

/-- **Injectivity.**  On the fiber, `w` determines the point: `w` recovers `γ`
through the second equation, then `x` through the first, then `y`, then `z`. -/
theorem fiber_injOn_w (a b c A B C : K) (p q : Polynomial K)
    (hb : b ≠ 0) (hc : c ≠ 0) (hC : C ≠ 0) :
    Set.InjOn
      (fun P : K × K × K =>
        (1 + P.1 * P.2.1) * (1 + a * (P.1 * P.2.1) + b * (P.1 ^ 2 * P.2.2)))
      (fiberSet a b c A B C p q) := by
  rintro ⟨x₁, y₁, z₁⟩ ⟨h1, h2, _h3⟩ ⟨x₂, y₂, z₂⟩ ⟨k1, k2, _k3⟩ hw
  have hw' : (1 + x₁ * y₁) * (1 + a * (x₁ * y₁) + b * (x₁ ^ 2 * z₁))
           = (1 + x₂ * y₂) * (1 + a * (x₂ * y₂) + b * (x₂ ^ 2 * z₂)) := hw
  have hγ₂ : (1 + a * (x₂ * y₂) + b * (x₂ ^ 2 * z₂)) ≠ 0 := by
    intro h
    rw [h, mul_zero] at k1
    exact hC k1.symm
  have hx₂ : x₂ ≠ 0 := by
    intro h
    rw [h, zero_mul] at k1
    exact hC k1.symm
  have hpw : p.eval ((1 + x₁ * y₁) * (1 + a * (x₁ * y₁) + b * (x₁ ^ 2 * z₁)))
           = p.eval ((1 + x₂ * y₂) * (1 + a * (x₂ * y₂) + b * (x₂ ^ 2 * z₂))) := by
    rw [hw']
  have hγ : (1 + a * (x₁ * y₁) + b * (x₁ ^ 2 * z₁))
          = (1 + a * (x₂ * y₂) + b * (x₂ ^ 2 * z₂)) :=
    mul_left_cancel₀ hc (by linear_combination h2 - k2 - hpw)
  rw [hγ] at h1 hw'
  have hx : x₁ = x₂ := mul_right_cancel₀ hγ₂ (h1.trans k1.symm)
  have hu : (1 + x₁ * y₁) = (1 + x₂ * y₂) := mul_right_cancel₀ hγ₂ hw'
  have hy : y₁ = y₂ := mul_left_cancel₀ hx₂ (by linear_combination hu - y₁ * hx)
  rw [hx, hy] at hγ
  have hz : z₁ = z₂ :=
    mul_left_cancel₀ (mul_ne_zero hb (pow_ne_zero 2 hx₂)) (by linear_combination hγ)
  rw [hx, hy, hz]

/-- **Surjectivity.**  Every simple root `w₀` of the resolvent is hit by the
explicit fiber point `(C/γ₀, (w₀−γ₀)/C, γ₀(γ₀(γ₀−1) − a(w₀−γ₀))/(b·C²))`,
where `γ₀ = (B·C − p(w₀))/c = Φ′(w₀)/c ≠ 0`. -/
theorem fiber_surjOn_simpleRoots (a b c A B C : K) (p q : Polynomial K)
    (hb : b ≠ 0) (hc : c ≠ 0) (hC : C ≠ 0)
    (hseed : Polynomial.C c * Polynomial.derivative q
           = Polynomial.X * Polynomial.derivative p) :
    Set.SurjOn
      (fun P : K × K × K =>
        (1 + P.1 * P.2.1) * (1 + a * (P.1 * P.2.1) + b * (P.1 ^ 2 * P.2.2)))
      (fiberSet a b c A B C p q) (simpleRoots c A B C p q) := by
  rintro w₀ ⟨hroot, hsimple⟩
  set γ₀ : K := (B * C - p.eval w₀) / c with hγdef
  have hcγ : c * γ₀ = B * C - p.eval w₀ := by
    rw [hγdef]
    field_simp
  have hγ₀ : γ₀ ≠ 0 := by
    intro h
    apply hsimple
    rw [derivative_resolvent c A B C p q hseed]
    simp only [Polynomial.eval_sub, Polynomial.eval_C]
    rw [h, mul_zero] at hcγ
    exact hcγ.symm
  have hroot' : B * C * w₀ - (w₀ * p.eval w₀ - c * q.eval w₀) - c * A * C ^ 2
      = 0 := by
    rw [← eval_resolvent]
    exact hroot
  set x₀ : K := C / γ₀ with hx₀def
  set y₀ : K := (w₀ - γ₀) / C with hy₀def
  set z₀ : K := γ₀ * (γ₀ * (γ₀ - 1) - a * (w₀ - γ₀)) / (b * C ^ 2) with hz₀def
  have hγpt : 1 + a * (x₀ * y₀) + b * (x₀ ^ 2 * z₀) = γ₀ := by
    rw [hx₀def, hy₀def, hz₀def]
    field_simp
    ring
  have hwpt : (1 + x₀ * y₀) * (1 + a * (x₀ * y₀) + b * (x₀ ^ 2 * z₀)) = w₀ := by
    rw [hx₀def, hy₀def, hz₀def]
    field_simp
    ring
  have hug2 : (1 + x₀ * y₀) * (1 + a * (x₀ * y₀) + b * (x₀ ^ 2 * z₀)) ^ 2
      = w₀ * γ₀ := by
    rw [hx₀def, hy₀def, hz₀def]
    field_simp
    ring
  have hmem : (x₀, y₀, z₀) ∈ fiberSet a b c A B C p q := by
    show x₀ * (1 + a * (x₀ * y₀) + b * (x₀ ^ 2 * z₀)) = C
      ∧ c * (1 + a * (x₀ * y₀) + b * (x₀ ^ 2 * z₀))
          + p.eval ((1 + x₀ * y₀) * (1 + a * (x₀ * y₀) + b * (x₀ ^ 2 * z₀)))
        = B * C
      ∧ (1 + x₀ * y₀) * (1 + a * (x₀ * y₀) + b * (x₀ ^ 2 * z₀)) ^ 2
          + q.eval ((1 + x₀ * y₀) * (1 + a * (x₀ * y₀) + b * (x₀ ^ 2 * z₀)))
        = A * C ^ 2
    refine ⟨?_, ?_, ?_⟩
    · rw [hγpt, hx₀def]
      field_simp
    · rw [hwpt, hγpt]
      linear_combination hcγ
    · rw [hug2, hwpt]
      apply mul_left_cancel₀ hc
      linear_combination hroot' + w₀ * hcγ
  exact ⟨(x₀, y₀, z₀), hmem, hwpt⟩

/-- **Theorem A, core chain.**  Over any field, for any seed pair with
`c·q′ = X·p′` and any target `(A, B, C)` with `b, c, C ≠ 0`, the map
`(x, y, z) ↦ w = u·γ` is a bijection between the invariant-frame fiber and
the simple roots of the resolvent `Φ`. -/
theorem fiber_bijOn_simpleRoots (a b c A B C : K) (p q : Polynomial K)
    (hb : b ≠ 0) (hc : c ≠ 0) (hC : C ≠ 0)
    (hseed : Polynomial.C c * Polynomial.derivative q
           = Polynomial.X * Polynomial.derivative p) :
    Set.BijOn
      (fun P : K × K × K =>
        (1 + P.1 * P.2.1) * (1 + a * (P.1 * P.2.1) + b * (P.1 ^ 2 * P.2.2)))
      (fiberSet a b c A B C p q) (simpleRoots c A B C p q) :=
  ⟨fiber_mapsTo_simpleRoots a b c A B C p q hc hC hseed,
   fiber_injOn_w a b c A B C p q hb hc hC,
   fiber_surjOn_simpleRoots a b c A B C p q hb hc hC hseed⟩

end Jc2
