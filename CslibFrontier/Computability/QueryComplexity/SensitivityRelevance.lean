/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.OneSided
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Computability.QueryComplexity.Monotone
import CslibFrontier.Foundations.Combinatorics.SetFamily.MarkedPairs

/-!
# The number of relevant coordinates in terms of certificate complexity

For every relevant coordinate choose a sensitive edge and a certificate at each endpoint.
Record the bits fixed by the true certificate as signed literals and reverse the signs for
the false certificate. Every true certificate conflicts with every false one. On a chosen
edge there is exactly one conflicting variable, namely the label of the edge. This gives
a set-pair system with distinct singleton intersections, even for nonmonotone functions.

The local bound below implies an order improvement over [Wellens2022], Theorem 3.15, and
answers the monotone sensitivity question in §5. In particular
the number of relevant variables is O(4^s / √s) for monotone functions of sensitivity s.
Wegener's monotone address function as described there gives the matching order of growth.
The constants are not optimized.

For a uniform bound C on both certificate sizes there is also an earlier route through
Tuza's singleton-intersection inequality [Talbot2003], Theorem 3. Give all positive sets
a common new point, all negative sets another, then pad each to size C + 1 with private
points. The resulting intersecting family still witnesses all the singletons. Here only
the sum of the two sizes at each edge is bounded.

## Main results

* `card_le_choose_of_certificate_edges` needs one short pair of certificates per coordinate.
* `card_relevant_le_choose_of_certificateComplexityFor` applies to arbitrary Boolean functions.
* `card_relevant_le_choose_of_certificateComplexity` specializes to symmetric certificate
  complexity.
* `card_relevant_le_choose_of_sensitivity` applies to monotone Boolean functions.

## References

* [J. Talbot, *The number of k-intersections of an intersecting family of r-sets*][Talbot2003],
  Theorem 3 (Tuza).
* [J. Wellens, *Relationships between the number of inputs and other complexity measures of
  Boolean functions*][Wellens2022], Theorem 3.15 and §5.
-/

public section

namespace Cslib.QueryComplexity

open Finset BitString Function Cslib.ForMathlib.Finset

variable {n : ℕ} {f : BooleanFunction n} {s : Finset (Fin n)} {k : ℕ}

-- A positive and a negative certificate must specify opposite bits somewhere.
private theorem literal_conflict {x y : BitString n} {S T : Finset (Fin n)}
    (hx : f x = true) (hy : f y = false) (hS : IsCertificate f x S)
    (hT : IsCertificate f y T) :
    ¬ Disjoint (S.image fun j => (j, x j)) (T.image fun j => (j, !y j)) := by
  obtain ⟨j, hj, hne⟩ := hS.exists_mem_inter_ne hT (by simp [hx, hy])
  have he : (!y j) = x j := Bool.not_eq_iff.mpr hne
  exact not_disjoint_iff.mpr ⟨(j, x j), mem_image.mpr ⟨j, (mem_inter.mp hj).2, rfl⟩,
    mem_image.mpr ⟨j, (mem_inter.mp hj).1, by rw [he]⟩⟩

-- On a sensitive edge there is only one possible coordinate of conflict.
private theorem literal_inter {x y : BitString n} {S T : Finset (Fin n)} {i : Fin n}
    (hx : f x = true) (hy : f y = false) (hS : IsCertificate f x S)
    (hT : IsCertificate f y T) (he : ∀ j, j ≠ i → x j = y j) :
    (S.image fun j => (j, x j)) ∩ (T.image fun j => (j, !y j)) = {(i, x i)} := by
  have hsub : ∀ p ∈ (S.image fun j => (j, x j)) ∩ (T.image fun j => (j, !y j)),
      p = (i, x i) := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_inter.mp hp).1
    obtain ⟨b, _, hab⟩ := mem_image.mp (mem_inter.mp hp).2
    obtain ⟨hba, hn⟩ := Prod.mk.inj hab
    subst a
    by_cases h : b = i
    · rw [h]
    · rw [he b h] at hn
      exact (Bool.not_ne_self _ hn).elim
  obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp (literal_conflict hx hy hS hT)
  have hm := mem_inter.mpr ⟨hp, hp'⟩
  exact Subset.antisymm (fun q hq => mem_singleton.mpr (hsub q hq))
    (singleton_subset_iff.mpr ((hsub p hm) ▸ hm))

/-- A local certificate bound for arbitrary Boolean functions. Each coordinate in s has
a sensitive edge whose endpoints admit certificates of combined size at most k. -/
theorem card_le_choose_of_certificate_edges
    (h : ∀ i ∈ s, ∃ x y : BitString n, f x = true ∧ f y = false ∧
      (∀ j, j ≠ i → x j = y j) ∧ certificateComplexityAt f x + certificateComplexityAt f y ≤ k) :
    #s ≤ 30 * k.choose (k / 2) := by
  choose! x y hx hy he hc using h
  choose S hS hs using fun i => exists_isCertificate_card_eq f (x i)
  choose T hT ht using fun i => exists_isCertificate_card_eq f (y i)
  let p (i : Fin n) := (i, x i i)
  let A (z : Fin n × Bool) := (S z.1).image fun j => (j, x z.1 j)
  let B (z : Fin n × Bool) := (T z.1).image fun j => (j, !y z.1 j)
  have hp : Injective p := fun _ _ e => congrArg Prod.fst e
  rw [← card_image_of_injective s hp]
  apply card_le_choose_of_singleton_inter (A := A) (B := B)
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact literal_inter (hx i hi) (hy i hi) (hS i) (hT i) (he i hi)
  · intro z hz w hw _
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    exact literal_conflict (hx i hi) (hy j hj) (hS i) (hT j)
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    have ha : #(A (p i)) ≤ #(S i) := card_image_le
    have hb : #(B (p i)) ≤ #(T i) := card_image_le
    rw [hs] at ha
    rw [ht] at hb
    exact (Nat.add_le_add ha hb).trans (hc i hi)

/-- The sum of the one-sided certificate complexities controls the number of relevant
variables for every Boolean function. -/
theorem card_relevant_le_choose_of_certificateComplexityFor
    (hk : certificateComplexityFor f true + certificateComplexityFor f false ≤ k)
    (h : ∀ i ∈ s, ∃ x, IsSensitiveCoord f x i) :
    #s ≤ 30 * k.choose (k / 2) := by
  apply card_le_choose_of_certificate_edges (f := f)
  intro i hi
  obtain ⟨x, hx⟩ := h i hi
  let y := update x i (!x i)
  have hne : f y ≠ f x := hx
  have he (j) (hj : j ≠ i) : y j = x j := update_of_ne hj _ _
  have hb (a b : BitString n) (ha : f a = true) (hb : f b = false) :=
    (Nat.add_le_add (certificateComplexityAt_le_certificateComplexityFor ha)
      (certificateComplexityAt_le_certificateComplexityFor hb)).trans hk
  cases hfx : f x with
  | false =>
    have hy : f y = true := by
      cases hfy : f y
      · exact (hne (hfy.trans hfx.symm)).elim
      · rfl
    exact ⟨y, x, hy, hfx, he, hb y x hy hfx⟩
  | true =>
    have hy : f y = false := by
      cases hfy : f y
      · rfl
      · exact (hne (hfy.trans hfx.symm)).elim
    exact ⟨x, y, hfx, hy, fun j hj => (he j hj).symm, hb x y hfx hy⟩

/-- For an arbitrary Boolean function, at most a constant times the middle layer on
twice its certificate complexity many bits can be relevant. -/
theorem card_relevant_le_choose_of_certificateComplexity (f : BooleanFunction n)
    (h : ∀ i ∈ s, ∃ x, IsSensitiveCoord f x i) :
    #s ≤ 30 * (2 * certificateComplexity f).choose (certificateComplexity f) := by
  have hk : certificateComplexityFor f true + certificateComplexityFor f false ≤
      2 * certificateComplexity f := by
    rw [Nat.two_mul]
    exact Nat.add_le_add (certificateComplexityFor_le_certificateComplexity f true)
      (certificateComplexityFor_le_certificateComplexity f false)
  simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using
    card_relevant_le_choose_of_certificateComplexityFor hk h

/-- The sensitivity case of the order-of-growth conjecture for monotone functions in
[Wellens2022], §5. -/
theorem card_relevant_le_choose_of_sensitivity (hf : Monotone f)
    (h : ∀ i ∈ s, ∃ x, IsSensitiveCoord f x i) :
    #s ≤ 30 * (2 * sensitivity f).choose (sensitivity f) := by
  simpa only [certificateComplexity_eq_sensitivity_of_monotone hf] using
    card_relevant_le_choose_of_certificateComplexity f h

end Cslib.QueryComplexity
