/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, next to `Convexity.StdSimplex.total_of_fintype`)

public import CslibFrontier.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

/-!
# Standard simplex points from finite weight functions

On a finite index type, nonnegative coordinates summing to one determine a point of the
standard simplex. `Convexity.StdSimplex.ofFintype` accepts the ordinary finite sum and its
weights reduce to the original coordinates. For a uniform distribution on a finite subset,
`subBarycenter_weights_apply` gives the mass of a coordinate both on and off the subset, and
`Cslib.ForMathlib.Convexity.StdSimplex.sum_support_weights` expresses normalization as a finite
sum over the support subtype.
-/

namespace Convexity.StdSimplex

variable {R X : Type*} [AddCommMonoid R] [One R] [LE R] [Fintype X]

/-- The point of the standard simplex with the given coordinate weights. -/
@[expose] public noncomputable def ofFintype (w : X → R) (hn : ∀ x, 0 ≤ w x)
    (hs : ∑ x, w x = 1) : StdSimplex R X where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg := hn
  total := (Finsupp.sum_fintype _ _ fun _ => rfl).trans hs

@[simp] public theorem weights_ofFintype (w : X → R) (hn : ∀ x, 0 ≤ w x)
    (hs : ∑ x, w x = 1) (x : X) : (ofFintype w hn hs).weights x = w x := rfl

/-- The barycenter of a nonempty finite set gives every member equal weight. -/
public theorem subBarycenter_weights_apply {K M : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (S : Finset M) (hS : S.Nonempty) (m : M) [Decidable (m ∈ S)] :
    (subBarycenter (K := K) S hS).weights m = if m ∈ S then (S.card : K)⁻¹ else 0 := by
  classical
  simp [weights_subBarycenter, Finsupp.single_apply]

section Barycenter

variable {K I Y : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype I] [Nonempty I]

/-- The weights of the uniform average of a finite family of simplex points. -/
public theorem weights_barycenter_iConvexComb (p : I → StdSimplex K Y) :
    ((barycenter (K := K)).iConvexComb p).weights =
      (Fintype.card I : K)⁻¹ • ∑ i, (p i).weights := by
  classical
  simp [Convexity.iConvexComb, Finsupp.sum_mapDomain_index, add_smul, Finsupp.sum_fintype,
    weights_barycenter_apply, Finset.smul_sum]

/-- Expectation under a uniform average of simplex points is the average of expectations. -/
public theorem sum_barycenter_iConvexComb (p : I → StdSimplex K Y) (f : Y → K) :
    ((barycenter (K := K)).iConvexComb p).weights.sum (fun y w => w * f y) =
      (Fintype.card I : K)⁻¹ * ∑ i, (p i).weights.sum (fun y w => w * f y) := by
  rw [weights_barycenter_iConvexComb, Finsupp.sum_smul_index' (fun _ => zero_mul _),
    ← Finsupp.sum_finsetSum_index
      (fun _ => by rw [smul_zero, zero_mul]) (fun _ _ _ => by rw [smul_add, add_mul]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun y _ => by rw [smul_eq_mul, mul_assoc]

end Barycenter

end Convexity.StdSimplex

namespace Cslib.ForMathlib.Convexity.StdSimplex

/-- The weights of a standard simplex point sum to `1` over its finite support subtype. -/
public theorem sum_support_weights {R X : Type*} [AddCommMonoid R] [One R]
    [LE R] (p : _root_.Convexity.StdSimplex R X) :
    ∑ x : {x // x ∈ p.weights.support}, p.weights x.val = 1 := by
  rw [Finset.univ_eq_attach,
    Finset.sum_attach (s := p.weights.support) (f := fun x => p.weights x)]
  simpa [Finsupp.sum] using p.total

end Cslib.ForMathlib.Convexity.StdSimplex
