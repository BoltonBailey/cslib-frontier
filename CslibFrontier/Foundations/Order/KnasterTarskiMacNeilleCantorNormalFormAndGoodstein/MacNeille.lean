/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.CompleteLattice.Basic

import Mathlib.Order.Bounds.Lattice
import Mathlib.Order.Completion

/-!
# Dedekind–MacNeille Normal-Cut Completion

H. M. MacNeille's (1937) normal cuts `MacNeilleCut P` (`lower = lowerBounds upper` and
`upper = upperBounds lower`), their computable `CompleteLattice` structure via Mathlib's
`completeLatticeOfInf`, `gc_upperBounds_lowerBounds`, and `lowerBounds_iUnion`, the
sup/inf-preserving join- and meet-dense principal embedding `macNeillePrincipal`, and the universal
characterization up to unique `OrderIso`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Order.KnasterTarskiAndGoodstein

universe u v

/-- Normal cut `(lower, upper)` of a preorder `P` satisfying `lower = lowerBounds upper` and
`upper = upperBounds lower`. -/
@[ext]
structure MacNeilleCut (P : Type u) [Preorder P] where
  /-- Lower cut `L ⊆ P`. -/
  lower : Set P
  /-- Upper cut `U ⊆ P`. -/
  upper : Set P
  /-- Normality of lower cut: `lower = lowerBounds upper`. -/
  lower_eq : lower = lowerBounds upper
  /-- Normality of upper cut: `upper = upperBounds lower`. -/
  upper_eq : upper = upperBounds lower

-- `lower_eq` and `upper_eq` cycle under contextual `simp` in auto-generated `mk` lemmas.
attribute [nolint simpNF] MacNeilleCut.mk.injEq MacNeilleCut.mk.sizeOf_spec

private theorem MacNeilleCut.ext_lower {P : Type u} [Preorder P] {C₁ C₂ : MacNeilleCut P}
    (h : C₁.lower = C₂.lower) : C₁ = C₂ :=
  MacNeilleCut.ext h (by rw [C₁.upper_eq, C₂.upper_eq, h])

/-- Computable `CompleteLattice` on Dedekind–MacNeille normal cuts `MacNeilleCut P`. -/
instance instCompleteLatticeMacNeilleCut (P : Type u) [Preorder P] :
    CompleteLattice (MacNeilleCut P) :=
  letI : PartialOrder (MacNeilleCut P) :=
    { le C₁ C₂ := C₁.lower ⊆ C₂.lower
      le_refl _ := Set.Subset.rfl
      le_trans _ _ _ := Set.Subset.trans
      le_antisymm _ _ h₁ h₂ := by exact MacNeilleCut.ext_lower (Set.Subset.antisymm h₁ h₂) }
  letI : InfSet (MacNeilleCut P) :=
    { sInf S :=
        ⟨⋂ C ∈ S, C.lower, upperBounds (⋂ C ∈ S, C.lower), by
          have hL : (⋂ C ∈ S, C.lower) = lowerBounds (⋃ C ∈ S, C.upper) := by
            simp only [lowerBounds_iUnion, MacNeilleCut.lower_eq]
          rw [hL]
          exact (gc_upperBounds_lowerBounds.u_l_u_eq_u (OrderDual.toDual (⋃ C ∈ S, C.upper))).symm,
          rfl⟩ }
  completeLatticeOfInf (MacNeilleCut P) fun S => by
    exact ⟨fun C hCS _ hx => Set.mem_iInter.mp (Set.mem_iInter.mp hx C) hCS,
      fun _ hD _ hx => Set.mem_iInter.mpr fun C => Set.mem_iInter.mpr fun hCS => hD hCS hx⟩

private def toDedekindIso (P : Type u) [Preorder P] : MacNeilleCut P ≃o DedekindCut P where
  toFun C := ⟨C.lower, C.upper, C.upper_eq.symm, C.lower_eq.symm⟩
  invFun D := ⟨D.left, D.right, D.lowerBounds_right.symm, D.upperBounds_left.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := DedekindCut.left_subset_left_iff.symm

/-- Order on `MacNeilleCut P` is antitone inclusion of upper cuts. -/
theorem macNeilleCut_le_iff_upper {P : Type u} [Preorder P]
    (C₁ C₂ : MacNeilleCut P) : C₁ ≤ C₂ ↔ C₂.upper ⊆ C₁.upper :=
  (toDedekindIso P).map_rel_iff.symm.trans DedekindCut.right_subset_right_iff.symm

/-- Principal Dedekind–MacNeille cut `x ↦ ({y | y ≤ x}, {z | x ≤ z})`. -/
@[expose] def macNeillePrincipal {P : Type u} [Preorder P] (x : P) : MacNeilleCut P where
  lower := {y : P | y ≤ x}
  upper := {z : P | x ≤ z}
  lower_eq := Set.ext fun _ => ⟨fun hy ⦃_⦄ hz => hy.trans hz, fun h => h le_rfl⟩
  upper_eq := Set.ext fun _ => ⟨fun hz ⦃_⦄ hy => hy.trans hz, fun h => h le_rfl⟩

private theorem toDedekindIso_principal {P : Type u} [Preorder P] (x : P) :
    toDedekindIso P (macNeillePrincipal x) = DedekindCut.principal x :=
  DedekindCut.ext rfl

section PartialOrderProperties

variable {P : Type u} [PartialOrder P]

private theorem macNeillePrincipal_le_cut_iff (x : P) (C : MacNeilleCut P) :
    macNeillePrincipal x ≤ C ↔ x ∈ C.lower := by
  rw [← (toDedekindIso P).map_rel_iff, toDedekindIso_principal, DedekindCut.principal_le_iff]
  rfl

private theorem cut_le_macNeillePrincipal_iff (C : MacNeilleCut P) (x : P) :
    C ≤ macNeillePrincipal x ↔ x ∈ C.upper := by
  rw [← (toDedekindIso P).map_rel_iff, toDedekindIso_principal, DedekindCut.le_principal_iff]
  rfl

/-- `macNeillePrincipal` reflects and preserves order. -/
theorem macNeillePrincipal_le_iff (x y : P) :
    macNeillePrincipal x ≤ macNeillePrincipal y ↔ x ≤ y := by
  rw [← (toDedekindIso P).map_rel_iff, toDedekindIso_principal, toDedekindIso_principal,
    DedekindCut.principal_le_principal]

/-- `macNeillePrincipal` is injective on any partial order. -/
theorem macNeillePrincipal_injective :
    Function.Injective (macNeillePrincipal (P := P)) := fun _ _ h =>
  DedekindCut.principal_inj.mp
    (by simpa only [toDedekindIso_principal] using congrArg (toDedekindIso P) h)

/-- `macNeillePrincipal` preserves existing least upper bounds. -/
theorem macNeillePrincipal_sSup_of_isLUB {S : Set P} {a : P}
    (ha : IsLUB S a) : sSup (macNeillePrincipal '' S) = macNeillePrincipal a :=
  IsLUB.sSup_eq ⟨by rintro _ ⟨x, hx, rfl⟩; exact (macNeillePrincipal_le_iff x a).mpr (ha.1 hx),
    fun C hC => (macNeillePrincipal_le_cut_iff a C).mpr <| C.lower_eq ▸ fun _ hz =>
      ha.2 fun x hx => (C.lower_eq ▸ (macNeillePrincipal_le_cut_iff x C).mp
        (hC (Set.mem_image_of_mem _ hx))) hz⟩

/-- `macNeillePrincipal` preserves existing greatest lower bounds. -/
theorem macNeillePrincipal_sInf_of_isGLB {S : Set P} {b : P}
    (hb : IsGLB S b) : sInf (macNeillePrincipal '' S) = macNeillePrincipal b :=
  IsGLB.sInf_eq ⟨by rintro _ ⟨x, hx, rfl⟩; exact (macNeillePrincipal_le_iff b x).mpr (hb.1 hx),
    fun C hC => (cut_le_macNeillePrincipal_iff C b).mpr <| C.upper_eq ▸ fun _ hy =>
      hb.2 fun x hx => (C.upper_eq ▸ (cut_le_macNeillePrincipal_iff C x).mp
        (hC (Set.mem_image_of_mem _ hx))) hy⟩

/-- Join-density of principal cuts in `MacNeilleCut P`. -/
theorem macNeilleCut_eq_sSup_lower (C : MacNeilleCut P) :
    C = sSup (macNeillePrincipal '' C.lower) :=
  (toDedekindIso P).injective <| by
    rw [(toDedekindIso P).map_sSup, iSup_image]
    simp_rw [toDedekindIso_principal]
    exact (DedekindCut.biSup_principal_left (toDedekindIso P C)).symm

/-- Meet-density of principal cuts in `MacNeilleCut P`. -/
theorem macNeilleCut_eq_sInf_upper (C : MacNeilleCut P) :
    C = sInf (macNeillePrincipal '' C.upper) :=
  (toDedekindIso P).injective <| by
    rw [(toDedekindIso P).map_sInf, iInf_image]
    simp_rw [toDedekindIso_principal]
    exact (DedekindCut.biInf_principal_right (toDedekindIso P C)).symm

end PartialOrderProperties

/-- Predicate characterizing a Dedekind–MacNeille completion `(L, e)` of `P`: order-embedding that
is simultaneously join-dense and meet-dense. -/
@[expose] def IsMacNeilleCompletion {P : Type u} {L : Type v} [PartialOrder P]
    [CompleteLattice L] (e : P → L) : Prop :=
  (∀ x y : P, e x ≤ e y ↔ x ≤ y) ∧
    (∀ z : L, z = sSup (e '' {x : P | e x ≤ z})) ∧
    (∀ z : L, z = sInf (e '' {x : P | z ≤ e x}))

section Universal

variable {P : Type u} {L : Type v} [PartialOrder P] [CompleteLattice L]

/-- Computable canonical `OrderIso` `MacNeilleCut P ≃o L` for any Dedekind–MacNeille completion. -/
def macNeilleUniversalOrderIso (e : P → L) (he : IsMacNeilleCompletion e) :
    MacNeilleCut P ≃o L where
  toFun C := sSup (e '' C.lower)
  invFun z :=
    { lower := {x : P | e x ≤ z}
      upper := {y : P | z ≤ e y}
      lower_eq := Set.ext fun x => ⟨fun hx ⦃y⦄ hy => (he.1 x y).mp (hx.trans hy),
        fun h => he.2.2 z ▸ le_sInf (by rintro _ ⟨y, hy, rfl⟩; exact (he.1 x y).mpr (h hy))⟩
      upper_eq := Set.ext fun y => ⟨fun hy ⦃x⦄ hx => (he.1 x y).mp (hx.trans hy),
        fun h => he.2.1 z ▸ sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact (he.1 x y).mpr (h hx))⟩ }
  left_inv C := MacNeilleCut.ext_lower <| Set.ext fun x => by
    let f := OrderEmbedding.ofMapLEIff e he.1
    change f x ≤ DedekindCut.factorEmbedding f (toDedekindIso P C) ↔ x ∈ (toDedekindIso P C).left
    rw [← DedekindCut.factorEmbedding_principal f x, (DedekindCut.factorEmbedding f).map_rel_iff,
      DedekindCut.principal_le_iff]
  right_inv z := (he.2.1 z).symm
  map_rel_iff' := ((toDedekindIso P).toOrderEmbedding.trans
    (DedekindCut.factorEmbedding (OrderEmbedding.ofMapLEIff e he.1))).map_rel_iff

/-- `macNeilleUniversalOrderIso` commutes with the principal embedding `macNeillePrincipal`. -/
theorem macNeilleUniversalOrderIso_principal (e : P → L) (he : IsMacNeilleCompletion e) (x : P) :
    macNeilleUniversalOrderIso e he (macNeillePrincipal x) = e x := by
  change DedekindCut.factorEmbedding (OrderEmbedding.ofMapLEIff e he.1)
    (toDedekindIso P (macNeillePrincipal x)) = e x
  rw [toDedekindIso_principal, DedekindCut.factorEmbedding_principal]
  rfl

/-- H. M. MacNeille's universal characterization of the normal-cut completion (1937, `iff`). -/
theorem isMacNeilleCompletion_iff_existsUnique_orderIso (e : P → L) :
    IsMacNeilleCompletion e ↔
      ∃! Φ : MacNeilleCut P ≃o L, ∀ x : P, Φ (macNeillePrincipal x) = e x := by
  have hcomp_sSup : ∀ (Φ : MacNeilleCut P ≃o L), (∀ x, Φ (macNeillePrincipal x) = e x) →
      ∀ C : MacNeilleCut P, Φ C = sSup (e '' C.lower) := fun Φ hΦ C => by
    conv_lhs => rw [macNeilleCut_eq_sSup_lower C]
    rw [Φ.map_sSup, iSup_image, sSup_image]
    simp_rw [hΦ]
  refine ⟨fun he => ⟨macNeilleUniversalOrderIso e he, macNeilleUniversalOrderIso_principal e he,
    fun Ψ hΨ => RelIso.ext fun C =>
      (hcomp_sSup Ψ hΨ C).trans (hcomp_sSup _ (macNeilleUniversalOrderIso_principal e he) C).symm⟩,
    fun ⟨Φ, hΦ, _⟩ => ⟨fun x y => by rw [← hΦ x, ← hΦ y, Φ.map_rel_iff, macNeillePrincipal_le_iff],
      fun z => ?_, fun z => ?_⟩⟩
  · have hset : {x : P | e x ≤ z} = (Φ.symm z).lower := Set.ext fun x => by
      simp only [Set.mem_ofPred_eq, ← hΦ x, ← macNeillePrincipal_le_cut_iff,
        ← Φ.le_symm_apply]
    rw [hset, ← hcomp_sSup Φ hΦ (Φ.symm z), Φ.apply_symm_apply]
  · have hset : {x : P | z ≤ e x} = (Φ.symm z).upper := Set.ext fun x => by
      simp only [Set.mem_ofPred_eq, ← hΦ x, ← cut_le_macNeillePrincipal_iff,
        ← Φ.symm_apply_le]
    conv_lhs => rw [← Φ.apply_symm_apply z, macNeilleCut_eq_sInf_upper (Φ.symm z)]
    rw [hset, Φ.map_sInf, iInf_image, sInf_image]
    simp_rw [hΦ]

end Universal

end Cslib.Order.KnasterTarskiAndGoodstein
