/-
L6 — the UFD divisor core of the radical-closedness lemma (Theorem D, §6 of
note-weighted-lift.md).

Geometric setting of the note: F : ℂᴺ → ℂᴺ dominant étale, K₀ = F*ℂ(target) ⊆
L = ℂ(source), h ∈ L with hᵐ = F*θ ∈ K₀.  Factor θ = unit · ∏ fᵢ^{eᵢ} into
primes on the target (eᵢ ∈ ℤ, since θ is a rational function).  Two geometric
inputs enter as hypotheses here, exactly as the note derives them:
  (i)  étaleness ⇒ every pullback gᵢ = F*fᵢ is squarefree
       (all ramification indices are 1);
  (ii) quasi-finiteness + dominance ⇒ distinct fᵢ share no pullback
       component, i.e. the gᵢ are pairwise without common prime factors.
Primes with unit pullback are absorbed into the constant beforehand, so the
gᵢ may be assumed non-units.

This file proves the remaining algebra over an arbitrary UFD S with fraction
field K — "comparing multiplicities in div(hᵐ) = F*div(θ)": if
hᵐ = u · ∏ gᵢ^{eᵢ} in K with gᵢ as above, then m ∣ eᵢ for every i, and
h = w · ∏ gᵢ^{eᵢ/m} for a unit w of S with wᵐ = u.  In the application
S = ℂ[x₁,…,x_N] this exhibits h as const · F*(∏ fᵢ^{eᵢ/m}) ∈ K₀, i.e. K₀ is
radically closed in L, which is the radical lemma.
-/
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 800000

namespace Jc2

open UniqueFactorizationMonoid

/-! ### Counting prime multiplicities in a UFD -/

section Counting

variable {S : Type*} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]
  [NormalizationMonoid S] [DecidableEq S]

private lemma count_nf_pow (q : S) {x : S} (hx : x ≠ 0) (n : ℕ) :
    Multiset.count q (normalizedFactors (x ^ n)) =
      n * Multiset.count q (normalizedFactors x) := by
  induction n with
  | zero => simp [normalizedFactors_one]
  | succ n ih =>
    rw [pow_succ, normalizedFactors_mul (pow_ne_zero n hx) hx, Multiset.count_add, ih]
    ring

private lemma count_nf_prod {ι : Type*} (q : S) (t : Finset ι) (f : ι → S)
    (hf : ∀ i ∈ t, f i ≠ 0) :
    Multiset.count q (normalizedFactors (∏ i ∈ t, f i)) =
      ∑ i ∈ t, Multiset.count q (normalizedFactors (f i)) := by
  classical
  revert hf
  refine Finset.cons_induction_on t ?_ ?_
  · intro _
    simp [normalizedFactors_one]
  · intro a r har ih hf
    have hfa : f a ≠ 0 := hf a (by simp)
    have hfr : ∀ i ∈ r, f i ≠ 0 := fun i hi => hf i (by simp [Finset.mem_cons, hi])
    have hprod : (∏ i ∈ r, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfr
    rw [Finset.prod_cons, Finset.sum_cons,
      normalizedFactors_mul hfa hprod, Multiset.count_add, ih hfr]

end Counting

/-! ### The descent theorem -/

section Main

variable {S : Type*} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]
variable {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K]

/-- **The UFD divisor core of the radical lemma** (Theorem D, §6 of the note).
If `h ^ m = u * ∏ gᵢ ^ eᵢ` in the fraction field of a UFD `S`, where the `gᵢ`
are squarefree non-units pairwise sharing no prime factor and `eᵢ : ℤ`, then
`m` divides every `eᵢ`, and `h = w * ∏ gᵢ ^ (eᵢ / m)` for a unit `w` of `S`
with `w ^ m = u`.

Geometrically the `gᵢ` are the étale — hence reduced — pullbacks of the prime
divisors of the target function `θ`, pairwise without common components by
quasi-finiteness, and the conclusion is the explicit `m`-th root
`h = const · F*(∏ fᵢ^{eᵢ/m})`: the pulled-back function field is radically
closed. -/
theorem radical_descent {m : ℕ} (hm : 0 < m) {ι : Type*} (s : Finset ι)
    (g : ι → S) (e : ι → ℤ) (u : Sˣ)
    (hsq : ∀ i ∈ s, Squarefree (g i))
    (hnu : ∀ i ∈ s, ¬IsUnit (g i))
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ q : S, Prime q → q ∣ g i → ¬q ∣ g j)
    (h : K)
    (hh : h ^ m = algebraMap S K (u : S) * ∏ i ∈ s, algebraMap S K (g i) ^ e i) :
    (∀ i ∈ s, (m : ℤ) ∣ e i) ∧
      ∃ w : S, IsUnit w ∧ w ^ m = (u : S) ∧
        h = algebraMap S K w * ∏ i ∈ s, algebraMap S K (g i) ^ (e i / m) := by
  classical
  letI : StrongNormalizationMonoid S := UniqueFactorizationMonoid.strongNormalizationMonoid
  have hinj : Function.Injective (algebraMap S K) := IsFractionRing.injective S K
  have hm' : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
  have hg0 : ∀ i ∈ s, g i ≠ 0 := fun i hi => (hsq i hi).ne_zero
  have hgK0 : ∀ i ∈ s, algebraMap S K (g i) ≠ 0 := fun i hi =>
    (map_ne_zero_iff _ hinj).mpr (hg0 i hi)
  have hu0 : (u : S) ≠ 0 := u.ne_zero
  have huK0 : algebraMap S K (u : S) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hu0
  have hprodK0 : (∏ i ∈ s, algebraMap S K (g i) ^ e i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hgK0 i hi)
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm.ne'] at hh
    exact mul_ne_zero huK0 hprodK0 hh.symm
  -- integral numerator and denominator: `Int.toNat` keeps the relevant sign
  -- and silently discards the other, so no filtering by sign is needed
  set N : S := ∏ i ∈ s, g i ^ (e i).toNat with hN_def
  set D : S := ∏ i ∈ s, g i ^ (-e i).toNat with hD_def
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hg0 i hi)
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hg0 i hi)
  have hNK0 : algebraMap S K N ≠ 0 := (map_ne_zero_iff _ hinj).mpr hN0
  have hDK0 : algebraMap S K D ≠ 0 := (map_ne_zero_iff _ hinj).mpr hD0
  have hsplit : (∏ i ∈ s, algebraMap S K (g i) ^ e i) =
      algebraMap S K N / algebraMap S K D := by
    rw [hN_def, hD_def, map_prod, map_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [map_pow, map_pow, ← zpow_natCast (algebraMap S K (g j)) (e j).toNat,
      ← zpow_natCast (algebraMap S K (g j)) (-e j).toNat, ← zpow_sub₀ (hgK0 j hj)]
    congr 1
    omega
  -- a fraction representation h = a / b and the master equation in S
  obtain ⟨a, b, hbmem, hab⟩ := IsFractionRing.div_surjective (A := S) h
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hbmem
  have hbK0 : algebraMap S K b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb0
  have ha0 : a ≠ 0 := by
    intro a0
    rw [a0, map_zero, zero_div] at hab
    exact hh0 hab.symm
  have hcross : algebraMap S K a ^ m * algebraMap S K D =
      algebraMap S K (u : S) * algebraMap S K N * algebraMap S K b ^ m := by
    have hKeq : algebraMap S K a ^ m / algebraMap S K b ^ m =
        algebraMap S K (u : S) * algebraMap S K N / algebraMap S K D := by
      rw [← div_pow, hab, hh, hsplit, ← mul_div_assoc]
    exact (div_eq_div_iff (pow_ne_zero m hbK0) hDK0).mp hKeq
  have hE : a ^ m * D = (u : S) * N * b ^ m := by
    apply hinj
    simp only [map_mul, map_pow]
    exact hcross
  -- Part 1: divisibility, by counting a prime factor q of g i on both sides
  have hdvd : ∀ i ∈ s, (m : ℤ) ∣ e i := by
    intro i hi
    obtain ⟨q, hq⟩ := exists_mem_normalizedFactors (hg0 i hi) (hnu i hi)
    have hqprime : Prime q := prime_of_normalized_factor q hq
    have hqdvd : q ∣ g i := dvd_of_mem_normalizedFactors hq
    have hcgi : Multiset.count q (normalizedFactors (g i)) = 1 :=
      Multiset.count_eq_one_of_mem
        ((squarefree_iff_nodup_normalizedFactors (hg0 i hi)).mp (hsq i hi)) hq
    have hcgj : ∀ j ∈ s, j ≠ i → Multiset.count q (normalizedFactors (g j)) = 0 := by
      intro j hj hji
      refine Multiset.count_eq_zero_of_notMem fun hmem => ?_
      exact hcop i hi j hj hji.symm q hqprime hqdvd (dvd_of_mem_normalizedFactors hmem)
    have hcntN : Multiset.count q (normalizedFactors N) = (e i).toNat := by
      have hsum : ∑ j ∈ s, Multiset.count q (normalizedFactors (g j ^ (e j).toNat)) =
          ∑ j ∈ s, (e j).toNat * Multiset.count q (normalizedFactors (g j)) :=
        Finset.sum_congr rfl fun j hj => count_nf_pow q (hg0 j hj) _
      have hz : ∀ j ∈ s, j ≠ i →
          (e j).toNat * Multiset.count q (normalizedFactors (g j)) = 0 :=
        fun j hj hji => by rw [hcgj j hj hji, mul_zero]
      rw [hN_def, count_nf_prod q s (fun j => g j ^ (e j).toNat)
          (fun j hj => pow_ne_zero _ (hg0 j hj)), hsum,
        Finset.sum_eq_single_of_mem i hi hz, hcgi, mul_one]
    have hcntD : Multiset.count q (normalizedFactors D) = (-e i).toNat := by
      have hsum : ∑ j ∈ s, Multiset.count q (normalizedFactors (g j ^ (-e j).toNat)) =
          ∑ j ∈ s, (-e j).toNat * Multiset.count q (normalizedFactors (g j)) :=
        Finset.sum_congr rfl fun j hj => count_nf_pow q (hg0 j hj) _
      have hz : ∀ j ∈ s, j ≠ i →
          (-e j).toNat * Multiset.count q (normalizedFactors (g j)) = 0 :=
        fun j hj hji => by rw [hcgj j hj hji, mul_zero]
      rw [hD_def, count_nf_prod q s (fun j => g j ^ (-e j).toNat)
          (fun j hj => pow_ne_zero _ (hg0 j hj)), hsum,
        Finset.sum_eq_single_of_mem i hi hz, hcgi, mul_one]
    have hkey : Multiset.count q (normalizedFactors (a ^ m * D)) =
        Multiset.count q (normalizedFactors ((u : S) * N * b ^ m)) := by rw [hE]
    rw [normalizedFactors_mul (pow_ne_zero m ha0) hD0, Multiset.count_add,
      count_nf_pow q ha0 m,
      normalizedFactors_mul (mul_ne_zero hu0 hN0) (pow_ne_zero m hb0),
      Multiset.count_add,
      normalizedFactors_mul hu0 hN0, Multiset.count_add,
      normalizedFactors_of_isUnit u.isUnit, Multiset.count_zero, zero_add,
      count_nf_pow q hb0 m, hcntN, hcntD] at hkey
    -- hkey : m * count(a) + (-e i).toNat = (e i).toNat + m * count(b)
    refine ⟨(Multiset.count q (normalizedFactors a) : ℤ) -
      (Multiset.count q (normalizedFactors b) : ℤ), ?_⟩
    have hcast := congrArg (Nat.cast (R := ℤ)) hkey
    simp only [Nat.cast_add, Nat.cast_mul] at hcast
    have hei : ((e i).toNat : ℤ) - ((-e i).toNat : ℤ) = e i := by omega
    linear_combination -hcast - hei
  refine ⟨hdvd, ?_⟩
  -- Part 2: the explicit m-th root
  set T : K := ∏ i ∈ s, algebraMap S K (g i) ^ (e i / m) with hT_def
  have hT0 : T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hgK0 i hi)
  have hTm : T ^ m = ∏ i ∈ s, algebraMap S K (g i) ^ e i := by
    rw [hT_def, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j hj => ?_
    obtain ⟨d, hd⟩ := hdvd j hj
    rw [hd, Int.mul_ediv_cancel_left d hm',
      ← zpow_natCast (algebraMap S K (g j) ^ d) m, ← zpow_mul]
    congr 1
    exact Int.mul_comm d (m : ℤ)
  set t : K := h / T with ht_def
  have htm : t ^ m = algebraMap S K (u : S) := by
    rw [ht_def, div_pow, hh, hTm, mul_div_cancel_right₀ _ hprodK0]
  -- t is integral over S (its m-th power is), hence comes from S
  have htint : IsIntegral S (t ^ m) := by
    rw [htm]; exact isIntegral_algebraMap
  obtain ⟨w, hw⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hm htint
  have hwm : w ^ m = (u : S) := by
    apply hinj
    rw [map_pow, hw, htm]
  have hwunit : IsUnit w := by
    have h1m : m - 1 + 1 = m := Nat.sub_add_cancel hm
    refine IsUnit.of_mul_eq_one (w ^ (m - 1) * ((u⁻¹ : Sˣ) : S)) ?_
    calc w * (w ^ (m - 1) * ((u⁻¹ : Sˣ) : S))
        = w ^ (m - 1) * w * ((u⁻¹ : Sˣ) : S) := by ring
      _ = w ^ m * ((u⁻¹ : Sˣ) : S) := by rw [← pow_succ, h1m]
      _ = (u : S) * ((u⁻¹ : Sˣ) : S) := by rw [hwm]
      _ = 1 := u.mul_inv
  refine ⟨w, hwunit, hwm, ?_⟩
  rw [hw, ht_def]
  exact (div_mul_cancel₀ h hT0).symm

end Main

end Jc2
