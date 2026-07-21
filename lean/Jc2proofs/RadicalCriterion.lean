/-
L1: sharp group-theoretic criterion of the radical lemma (Theorem D,
note-weighted-lift.md; audit item 22).

Main statement (`radical_criterion`):
  (∃ M, H ≤ M ∧ M ≠ ⊤ ∧ commutator G ≤ M) ↔ H ⊔ commutator G ≠ ⊤.

The condition `commutator G ≤ M` is equivalent to "M is normal with abelian
quotient": normality is `sup_commutator_normal`-style automatic, and the
abelian-quotient equivalence is `quotient_comm_of_commutator_le` /
`commutator_le_of_quotient_comm` below.  Mathematical use: for an étale
dominant self-map of ℂ^N with monodromy G and point stabilizer H, radical
closedness of the pulled-back field forbids such M; hence G = H ⊔ [G,G].
-/
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Group

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Any subgroup containing the commutator subgroup is normal. -/
theorem normal_of_commutator_le' (M : Subgroup G) (h : commutator G ≤ M) :
    M.Normal := by
  constructor
  intro n hn g
  have hc : ⁅g, n⁆ ∈ M :=
    h (commutator_mem_commutator (mem_top g) (mem_top n))
  have hx : g * n * g⁻¹ = ⁅g, n⁆ * n := by group
  rw [hx]
  exact mul_mem hc hn

/-- In particular `H ⊔ [G,G]` is normal. -/
theorem sup_commutator_normal (H : Subgroup G) : (H ⊔ commutator G).Normal :=
  normal_of_commutator_le' _ le_sup_right

/-- If `commutator G ≤ M` then `G ⧸ M` is abelian. -/
theorem quotient_comm_of_commutator_le (M : Subgroup G) [M.Normal]
    (h : commutator G ≤ M) : ∀ a b : G ⧸ M, a * b = b * a := by
  intro a b
  refine QuotientGroup.induction_on a fun x => ?_
  refine QuotientGroup.induction_on b fun y => ?_
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have hgrp : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by group
  rw [hgrp]
  exact h (commutator_mem_commutator (mem_top _) (mem_top _))

/-- If `G ⧸ M` is abelian then `commutator G ≤ M`. -/
theorem commutator_le_of_quotient_comm (M : Subgroup G) [M.Normal]
    (hab : ∀ a b : G ⧸ M, a * b = b * a) : commutator G ≤ M := by
  rw [commutator_def, Subgroup.commutator_le]
  intro x _ y _
  have h1 : (QuotientGroup.mk' M) ⁅x, y⁆ = 1 := by
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hab _ _)
  have h2 : ⁅x, y⁆ ∈ (QuotientGroup.mk' M).ker := h1
  rwa [QuotientGroup.ker_mk'] at h2

/-- **The criterion** (Theorem D, sharp form): there is a proper subgroup
above `H` that is normal with abelian quotient (equivalently: contains the
commutator subgroup) iff `H ⊔ [G,G] ≠ ⊤`.  Étale maps forbid the left side,
so their monodromy `G` with point stabilizer `H` satisfies `G = H ⊔ [G,G]`. -/
theorem radical_criterion (H : Subgroup G) :
    (∃ M : Subgroup G, H ≤ M ∧ M ≠ ⊤ ∧ commutator G ≤ M) ↔
      H ⊔ commutator G ≠ ⊤ := by
  constructor
  · rintro ⟨M, hHM, hM, hcomm⟩ htop
    exact hM (top_le_iff.mp (htop ▸ sup_le hHM hcomm))
  · intro h
    exact ⟨H ⊔ commutator G, le_sup_left, h, le_sup_right⟩

/-- In an abelian group the commutator subgroup is trivial. -/
theorem commutator_eq_bot_of_comm {A : Type*} [CommGroup A] :
    commutator A = ⊥ := by
  rw [commutator_def, eq_bot_iff, Subgroup.commutator_le]
  intro x _ y _
  rw [Subgroup.mem_bot]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm x y)

/-- Corollary: in a nontrivial abelian group every proper subgroup `H`
violates the criterion — étale maps admit no nontrivial abelian monodromy. -/
theorem abelian_monodromy_trivial {A : Type*} [CommGroup A]
    (H : Subgroup A) (hH : H ≠ ⊤) :
    H ⊔ commutator A ≠ ⊤ := by
  rw [commutator_eq_bot_of_comm, sup_bot_eq]
  exact hH
