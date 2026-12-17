/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SpectralPorts
public import CslibFrontier.Foundations.Geometry.CAT0.FiniteTables
public import CslibFrontier.Probability.LampChart.LampClass

/-!
# The Hadamard class of tensor price metrics over a field

The complete CAT(0) metric spaces whose distances are tensor prices over a field `K` form a
class of Hadamard spaces. Prices are closed under pull-backs, nonnegative multiples and pointwise
limits, so the class is closed under positive rescaling, closed convex subsets, isometric
equivalence and pointed ultralimits over any ultrafilter on an index type. In an ultralimit,
every finite distance table is a limit of finite tables of the factors, and the prices on a
finite set form a closed set.

The field ports condition `Cslib.PartyTensor.HasPorts K` is equivalent to ports of the nonempty
members of this class, through `Cslib.PartyTensor.hasPorts_iff_metricPorts`. In this form,
results about classes of Hadamard spaces without ports apply to the field.

## Main definitions

* `Cslib.PartyTensor.fieldPriceClass`: the complete CAT(0) spaces whose distances are prices
  over `K`.

## Main results

* `Cslib.PartyTensor.fieldPriceClass_closedUnderUltralimits`: closure under pointed ultralimits
  over any ultrafilter on an index type.
* `Cslib.PartyTensor.fieldPriceClass_isometryInvariant`: invariance under isometric equivalence.
* `Cslib.PartyTensor.hasPorts_iff_fieldPriceClass`: field ports are ports of the nonempty
  members of the class.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 2.2 and Theorem 6.1][OpenAI2026HamiltonianPermanent], at source revision
  `3344da59991ed94f9ba711217b29c1d760badfa6`.
-/

public section

namespace Cslib.PartyTensor

open CAT0 Probability.LampChart

/-- All complete CAT(0) metric spaces whose distances are tensor prices over the field, with the
closure operations of a Hadamard class. -/
@[expose] def fieldPriceClass (K : Type) [Field K] : HadamardClass where
  Mem X _ := CompleteCAT0Space X ∧ IsPrice K (dist : X → X → ℝ)
  cat0 _ _ h := h.1
  rescale X _ c _ h := by
    let := h.1
    refine ⟨inferInstance, ?_⟩
    exact (h.2.smul (Fact.out : 0 < c).le).comp (Rescaled.val (c := c))
  convex X _ S h hs hm := by
    let := h.1
    refine ⟨{ toCompleteSpace := hs.completeSpace_coe
              exists_mid := fun x y => ?_ }, h.2.comp (Subtype.val : S → X)⟩
    obtain ⟨m, hmS, hmp⟩ := hm x x.property y y.property
    exact ⟨⟨m, hmS⟩, fun z => hmp z.val⟩
  ultralimit X _ o h := by
    let (i : ℕ) : CompleteCAT0Space (X i) := (h i).1
    exact ⟨inferInstance, fun n f => HadamardClass.table_mem_of_ultralimit _ o isClosed_closure
      (.of_forall fun i => (h i).2 n) f⟩

/-- The field price class is closed under every pointed ultralimit. -/
theorem fieldPriceClass_closedUnderUltralimits (K : Type) [Field K] :
    (fieldPriceClass K).ClosedUnderUltralimits := by
  intro I ω X _ o h
  let (i : I) : CompleteCAT0Space (X i) := (h i).1
  exact ⟨inferInstance, fun n f => HadamardClass.table_mem_of_ultralimit ω o isClosed_closure
    (.of_forall fun i => (h i).2 n) f⟩

/-- Membership in the field price class is invariant under isometric equivalence. -/
theorem fieldPriceClass_isometryInvariant (K : Type) [Field K] :
    (fieldPriceClass K).IsometryInvariant := by
  intro X Y _ _ e h
  obtain ⟨cX, hx⟩ := h
  refine ⟨{ toCompleteSpace := e.completeSpace_iff.mp inferInstance
            exists_mid := fun a b => ?_ }, ?_⟩
  · obtain ⟨m, hm⟩ := CompleteCAT0Space.exists_mid (e.symm a) (e.symm b)
    refine ⟨e m, fun z => ?_⟩
    simpa only [← e.symm.dist_eq z (e m), ← e.symm.dist_eq z a,
      ← e.symm.dist_eq z b, ← e.symm.dist_eq a b, e.symm_apply_apply] using hm (e.symm z)
  · simpa only [e.symm.dist_eq] using hx.comp e.symm

/-- The field and the class of its nonempty Hadamard price spaces have the same port graphs and
constants. -/
theorem hasPorts_iff_fieldPriceClass (K : Type) [Field K] :
    HasPorts K ↔ RotationMap.HasPorts (fun i : Member (fieldPriceClass K) => i.Y) := by
  rw [hasPorts_iff_metricPorts.{0} K]
  constructor <;> rintro ⟨D, dD, nD, b, hb, h⟩ <;> refine ⟨D, dD, nD, b, hb, fun n => ?_⟩
  · obtain ⟨V, fV, nV, G, hv, hG⟩ := h n
    refine ⟨V, fV, nV, G, hv, fun i => ?_⟩
    exact hG { Carrier := i.Y, cat0 := i.mem.1, isPrice := i.mem.2 }
  · obtain ⟨V, fV, nV, G, hv, hG⟩ := h n
    refine ⟨V, fV, nV, G, hv, fun X f => ?_⟩
    let i : Member (fieldPriceClass K) :=
      ⟨X.Carrier, ⟨X.cat0, X.isPrice⟩, ⟨f (Classical.arbitrary V)⟩⟩
    exact hG i f

end Cslib.PartyTensor
