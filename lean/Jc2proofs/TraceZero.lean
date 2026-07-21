/-
L2: the Lagrange-interpolation identity behind the depressed-resolvent law
(Theorem C(i) of note-weighted-lift.md; audit item 6b):

  For distinct w_1, ..., w_n in a field F, n ≥ 2:
      ∑_i (∏_{j ≠ i} (w_i − w_j))⁻¹  =  0.

Paper use: Σ_fiber x = −cC · Σ_i 1/Φ′(w_i) = 0 (for monic-normalized
separable Φ, Φ′(w_i) = ∏_{j≠i}(w_i − w_j)).

Route: take the coefficient at degree `s.card − 1` in Mathlib's
`Lagrange.sum_basis : ∑ i ∈ s, basis s v i = 1`; each summand contributes its
leading coefficient (`Lagrange.leadingCoeff_basis`), the right side
contributes 0.
-/
import Mathlib.LinearAlgebra.Lagrange

open Polynomial Finset

namespace Jc2

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

/-- **The trace identity**: for `s.card ≥ 2` distinct nodes,
`∑_i (∏_{j≠i} (v i − v j))⁻¹ = 0`. -/
theorem sum_inv_prod_sub_eq_zero (s : Finset ι) (v : ι → F)
    (hv : Set.InjOn v s) (h2 : 2 ≤ s.card) :
    ∑ i ∈ s, (∏ j ∈ s.erase i, (v i - v j))⁻¹ = 0 := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hco := congrArg (fun p : F[X] => p.coeff (s.card - 1))
    (Lagrange.sum_basis hv hne)
  simp only [finsetSum_coeff, coeff_one] at hco
  rw [if_neg (by omega : ¬ s.card - 1 = 0)] at hco
  calc ∑ i ∈ s, (∏ j ∈ s.erase i, (v i - v j))⁻¹
      = ∑ i ∈ s, (Lagrange.basis s v i).coeff (s.card - 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Lagrange.leadingCoeff_basis hv hi, Polynomial.leadingCoeff,
          Lagrange.natDegree_basis hv hi]
    _ = 0 := hco

end Jc2
