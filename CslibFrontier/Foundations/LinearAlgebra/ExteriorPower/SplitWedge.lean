/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/LinearAlgebra/ExteriorPower/WedgePairing.lean`)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Splitting the exterior degree of jointly spanning maps

Suppose two linear maps together span the target. Its degree-`d` exterior power is the
image of a direct sum of tensor products, one for each of the `d + 1` splits of the
degree. The images of the degree-one subspaces commute as submodules of the exterior
algebra because their generators anticommute. The binomial theorem on submodules then
gives surjectivity, including when the two images overlap or a degree is zero.

## Main definitions

* `Cslib.ForMathlib.exteriorPower.splitWedgeMap`: the wedge map for one split of the degree.
* `Cslib.ForMathlib.exteriorPower.mergeWedgeMap`: the map from the direct sum over the splits.

## Main results

* `Cslib.ForMathlib.exteriorPower.mergeWedgeMap_surjective`: the merged map is onto for jointly
  spanning inputs.
* `Cslib.ForMathlib.exteriorPower.exists_splitWedgeMap_sum` expands an input in bases of the split
  factors.

## Computation rules

* `Cslib.ForMathlib.exteriorPower.splitWedgeMap_tmul`: a pure tensor maps to the wedge of its two
  images.
* `Cslib.ForMathlib.exteriorPower.mergeWedgeMap_lof`: on one summand, the merged map is the split
  wedge map.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open TensorProduct Finset
open scoped DirectSum

namespace Cslib.ForMathlib.exteriorPower

open _root_.exteriorPower

variable {K E X Y : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

private theorem commute_linear_images (A B : Submodule K E) :
    Commute (A.map (ExteriorAlgebra.ι K)) (B.map (ExteriorAlgebra.ι K)) := by
  have h (U V : Submodule K E) : U.map (ExteriorAlgebra.ι K) * V.map (ExteriorAlgebra.ι K) ≤
      V.map (ExteriorAlgebra.ι K) * U.map (ExteriorAlgebra.ι K) := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)]
    exact Submodule.neg_mem _ (Submodule.mul_mem_mul ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩)
  exact le_antisymm (h A B) (h B A)

private theorem pow_sup_split {M : Type*} [Ring M] [Algebra K M] {U V : Submodule K M}
    (h : Commute U V) (d : ℕ) :
    (U ⊔ V) ^ d = ⨆ i : Fin (d + 1), U ^ (i : ℕ) * V ^ (d - i) := by
  have hsum (s : Finset ℕ) (f : ℕ → Submodule K M) : s.sum f = s.sup f := rfl
  rw [← Submodule.add_eq_sup, h.add_pow, hsum]
  have hterm (i : ℕ) (hi : i ∈ range (d + 1)) :
      U ^ i * V ^ (d - i) * (d.choose i : Submodule K M) = U ^ i * V ^ (d - i) := by
    rw [natCast_eq_one (Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hi))).ne', mul_one]
  refine le_antisymm (Finset.sup_le fun i hi => ?_) (iSup_le fun i => ?_)
  · rw [hterm i hi]
    exact le_iSup (fun j : Fin (d + 1) => U ^ (j : ℕ) * V ^ (d - j)) ⟨i, mem_range.mp hi⟩
  · have hi := mem_range.mpr i.isLt
    exact (hterm i hi).ge.trans (Finset.le_sup (f := fun m =>
      U ^ m * V ^ (d - m) * (d.choose m : Submodule K M)) hi)

private theorem exterior_image_power (f : X →ₗ[K] E) (k : ℕ) :
    (⋀[K]^k X).map (ExteriorAlgebra.map f).toLinearMap =
      (f.range.map (ExteriorAlgebra.ι K)) ^ k := by
  change Submodule.map _ ((ExteriorAlgebra.ι K).range ^ k) = _
  rw [Submodule.map_pow, ExteriorAlgebra.ι_range_map_map]

/-- Merge two supplier inputs of complementary degrees into one input of total degree
`d`, after mapping both suppliers into the common target. -/
noncomputable def splitWedgeMap (f : X →ₗ[K] E) (g : Y →ₗ[K] E) (d : ℕ)
    (i : Fin (d + 1)) :
    (⋀[K]^(i : ℕ) X) ⊗[K] (⋀[K]^(d - i) Y) →ₗ[K] ⋀[K]^d E :=
  let e := LinearEquiv.ofEq (⋀[K]^((i : ℕ) + (d - i)) E) (⋀[K]^d E)
    (by rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)])
  e.toLinearMap.comp (TensorProduct.lift ((_root_.exteriorPower.wedge K E i (d - i)).compl₁₂
    (_root_.exteriorPower.map i f) (_root_.exteriorPower.map (d - i) g)))

/-- A pure tensor in a single degree split maps to the wedge of its two images. -/
theorem splitWedgeMap_tmul (f : X →ₗ[K] E) (g : Y →ₗ[K] E) (d : ℕ) (i : Fin (d + 1))
    (x : ⋀[K]^(i : ℕ) X) (y : ⋀[K]^(d - i) Y) :
    (splitWedgeMap f g d i (x ⊗ₜ[K] y) : ExteriorAlgebra K E) =
      ExteriorAlgebra.map f x * ExteriorAlgebra.map g y := by
  change (map _ f x : ExteriorAlgebra K E) * map _ g y = _
  simp

/-- The sum over all degree splits of the linear wedge maps for two suppliers. -/
noncomputable def mergeWedgeMap (f : X →ₗ[K] E) (g : Y →ₗ[K] E) (d : ℕ) :
    (⨁ i : Fin (d + 1), (⋀[K]^(i : ℕ) X) ⊗[K] (⋀[K]^(d - i) Y)) →ₗ[K] ⋀[K]^d E :=
  DirectSum.toModule K _ _ (splitWedgeMap f g d)

/-- On the summand of a given degree split, the merged map is the corresponding wedge map. -/
@[simp] theorem mergeWedgeMap_lof (f : X →ₗ[K] E) (g : Y →ₗ[K] E) (d : ℕ)
    (i : Fin (d + 1)) (t : (⋀[K]^(i : ℕ) X) ⊗[K] (⋀[K]^(d - i) Y)) :
    mergeWedgeMap f g d (DirectSum.lof K _ _ i t) = splitWedgeMap f g d i t := by
  simpa only [mergeWedgeMap] using (DirectSum.toModule_lof (φ := splitWedgeMap f g d) K i t)

/-- If two supplier images span a space, every exterior input is a sum of wedges of
their inputs over the `d+1` degree splits [OpenAI2026HamiltonianPermanent, Section 8]. -/
theorem mergeWedgeMap_surjective (f : X →ₗ[K] E) (g : Y →ₗ[K] E) (hfg : f.range ⊔ g.range = ⊤)
    (d : ℕ) : Function.Surjective (mergeWedgeMap f g d) := by
  let U := f.range.map (ExteriorAlgebra.ι K)
  let V := g.range.map (ExteriorAlgebra.ι K)
  let L := mergeWedgeMap f g d
  let M := L.range.map (⋀[K]^d E).subtype
  have he : (⋀[K]^d E) = (U ⊔ V) ^ d := by
    change _ = (f.range.map _ ⊔ g.range.map _) ^ d
    rw [← Submodule.map_sup, hfg, Submodule.map_top]
  have hle : (⋀[K]^d E) ≤ M := by
    rw [he, pow_sup_split (commute_linear_images f.range g.range)]
    apply iSup_le
    intro i
    rw [← exterior_image_power f, ← exterior_image_power g]
    apply Submodule.mul_le.mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    let t := (⟨x, hx⟩ : ⋀[K]^(i : ℕ) X) ⊗ₜ[K] (⟨y, hy⟩ : ⋀[K]^(d - i) Y)
    refine ⟨splitWedgeMap f g d i t, ⟨DirectSum.lof K _ _ i t, ?_⟩, ?_⟩
    · exact mergeWedgeMap_lof f g d i t
    · exact splitWedgeMap_tmul f g d i _ _
  apply LinearMap.range_eq_top.mp
  apply Submodule.map_injective_of_injective (⋀[K]^d E).subtype_injective
  rw [Submodule.map_top, Submodule.range_subtype]
  exact le_antisymm (by rintro _ ⟨a, _, rfl⟩; exact a.property) hle

open Module in
/-- Every merged input is a sum of the split-sector basis wedges. One local coefficient
matrix for each split suffices. -/
theorem exists_splitWedgeMap_sum (f : X →ₗ[K] E) (g : Y →ₗ[K] E) (hfg : f.range ⊔ g.range = ⊤)
    (d : ℕ) {α β : Fin (d + 1) → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (a : ∀ i, Basis (α i) K (⋀[K]^(i : ℕ) X))
    (b : ∀ i, Basis (β i) K (⋀[K]^(d - i) Y)) (x : ⋀[K]^d E) :
    ∃ c : ∀ i, α i × β i → K, x = ∑ i, ∑ j : α i × β i,
      c i j • splitWedgeMap f g d i (a i j.1 ⊗ₜ[K] b i j.2) := by
  obtain ⟨t, rfl⟩ := mergeWedgeMap_surjective f g hfg d x
  let B (i) := (a i).tensorProduct (b i)
  refine ⟨fun i => (B i).repr (t i), ?_⟩
  calc
    mergeWedgeMap f g d t = ∑ i, splitWedgeMap f g d i (t i) := by
      conv_lhs => rw [← DirectSum.sum_univ_of t]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => mergeWedgeMap_lof f g d i (t i))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have h := congrArg (splitWedgeMap f g d i) ((B i).sum_repr (t i)).symm
      simpa only [map_sum, map_smul, B, Basis.tensorProduct_apply'] using h

end Cslib.ForMathlib.exteriorPower
