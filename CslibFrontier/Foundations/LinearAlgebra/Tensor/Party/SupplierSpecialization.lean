/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierPlacement
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierPolynomial
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierTransport

/-!
# Specialization of exterior supplier values at zero

Consider supplier maps `f i + t • g i` that depend affinely on a parameter `t` over an infinite
field. If the placed exterior value of their images is at most `b` at every nonzero `t`, it is
at most `b` at `t = 0` as well, provided the images at zero span the target. The ranks of the
maps may drop at zero.

Each copied sector of the images is equivalent to the sector tensor of the copied maps
themselves, whose entries are polynomial in `t`. A uniform bound on the prices of these
tensors at nonzero parameters therefore passes to the special fiber
(`Cslib.PartyTensor.exteriorSectorTensor_price_le_at_zero`).

## Main results

* `Cslib.PartyTensor.SpectralSpace.supplierValue_range_le_at_zero`: a uniform bound on the
  placed exterior value of the images at nonzero parameters bounds the value at zero.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.PartyTensor.SpectralSpace

variable {K E X : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X)

/-- The specialization at zero for an enumerated family of finite-dimensional suppliers, at
fixed sites and biases. -/
private theorem supplierExteriorValue_range_le_at_zero [Infinite K] {n : ℕ} {M : Fin n → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)]
    (z : Fin n → X) (θ : Fin n → ℝ) (f g : ∀ i, M i →ₗ[K] E) {b : ℝ}
    (hb : ∀ t : K, t ≠ 0 → supplierExteriorValue (fun i => (f i + t • g i).range)
      (S.point z) (S.delta (univ.image z)) θ ≤ b)
    (hA : ⨆ i, (f i).range = ⊤) :
    supplierExteriorValue (fun i => (f i).range) (S.point z) (S.delta (univ.image z)) θ ≤ b := by
  let P := S.toPricedSpace
  have := SupplierSectorIndex.nonempty_of_spanning hA
  refine ciSup_le fun w => ?_
  let k := w.copies
  let p := w.degree
  let vol := topVolume K (Fin k → E)
  let c := ∑ i, θ i * (p i : ℝ)
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr w.copies_pos
  let U (t : K) := exteriorSectorTensor
    (fun i => (f i).compLeft (Fin k) + t • (g i).compLeft (Fin k)) p vol
  have he (t : K) : AntisymmRel (· ≤ ·) (U t)
      (supplierSector (fun i => (f i + t • g i).range) k p vol) :=
    exteriorSectorTensor_compLeft_equiv_supplierSector _ (fun i => f i + t • g i)
      (fun _ => rfl) k p vol
  have ht (t : K) (ht : t ≠ 0) (hne : ∃ x, (U t).entry x ≠ 0) :
      P.price z (U t) ≤ b * k - c := by
    let w' : SupplierSectorIndex (fun i => (f i + t • g i).range) :=
      ⟨k, w.copies_pos, p,
        ((CoveredBy.single (he t).1).exists_entry_ne_zero hne.choose_spec).choose_spec⟩
    have hs := (w'.score_le_value (r := S.delta (univ.image z)) _ (S.point z) θ).trans (hb t ht)
    change (P.price z (supplierSector _ k p vol) + c) / k ≤ b at hs
    rw [div_le_iff₀ hk] at hs
    rw [P.price_congr z (he t)]
    linarith
  have hrel := exteriorSectorTensor_compLeft_equiv_supplierSector _ f (fun _ => rfl) k p vol
  have hprice := exteriorSectorTensor_price_le_at_zero P z
    (fun i => (f i).compLeft (Fin k)) (fun i => (g i).compLeft (Fin k)) p vol ht
    ((CoveredBy.single hrel.2).exists_entry_ne_zero w.nonzero.choose_spec).choose_spec
  change (P.price z (supplierSector (fun i => (f i).range) k p vol) + c) / k ≤ b
  rw [div_le_iff₀ hk, ← P.price_congr z hrel]
  linarith

omit [FiniteDimensional K E] in
/-- Restricting an affine family of maps to a finite-dimensional domain keeps every image. -/
private theorem exists_restriction {N : Type*} [AddCommGroup N] [Module K N]
    (f g : N →ₗ[K] E) :
    ∃ s : (f.prod g).range →ₗ[K] N, ∀ t : K, ((f + t • g).comp s).range = (f + t • g).range := by
  obtain ⟨s, hs⟩ := (f.prod g).rangeRestrict.exists_rightInverse_of_surjective
    (f.prod g).range_rangeRestrict
  refine ⟨s, fun t => le_antisymm (LinearMap.range_comp_le_range _ _) ?_⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨(f.prod g).rangeRestrict x, ?_⟩
  have h := LinearMap.congr_fun hs ((f.prod g).rangeRestrict x)
  have h₁ : f (s _) = f x := congrArg (fun y => Prod.fst y.val) h
  have h₂ : g (s _) = g x := congrArg (fun y => Prod.snd y.val) h
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, h₁, h₂]

/-- Let `f i + t • g i` be supplier maps depending affinely on a parameter `t` in an infinite
field, whose images at `t = 0` span the target. If the placed exterior value of their images is
at most `b` at every nonzero parameter, it is at most `b` at zero. -/
theorem supplierValue_range_le_at_zero [Infinite K] {I : Type} [Fintype I] [DecidableEq I]
    {N : I → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
    (f g : ∀ i, N i →ₗ[K] E) (lab : I → X × ℝ) {b : ℝ}
    (hb : ∀ t : K, t ≠ 0 → S.supplierValue (fun i => (f i + t • g i).range) lab ≤ b)
    (hA : ⨆ i, (f i).range = ⊤) : S.supplierValue (fun i => (f i).range) lab ≤ b := by
  choose s hs using fun i => exists_restriction (f i) (g i)
  have h₀ (i : I) : ((f i).comp (s i)).range = (f i).range := by
    simpa only [zero_smul, add_zero] using hs i 0
  have hₜ (t : K) (i : I) :
      ((f i).comp (s i) + t • (g i).comp (s i)).range = (f i + t • g i).range := by
    rw [← LinearMap.smul_comp, ← LinearMap.add_comp, hs]
  let e := (Fintype.equivFin I).symm
  rw [← funext h₀, S.supplierValue_eq_enumeration e]
  refine S.supplierExteriorValue_range_le_at_zero _ _ (fun i => (f (e i)).comp (s (e i)))
    (fun i => (g (e i)).comp (s (e i))) (fun t ht => ?_) ?_
  · have := hb t ht
    rw [← funext (hₜ t), S.supplierValue_eq_enumeration e] at this
    exact this
  · simpa only [h₀] using (e.surjective.iSup_comp fun i => (f i).range).trans hA

end Cslib.PartyTensor.SpectralSpace
