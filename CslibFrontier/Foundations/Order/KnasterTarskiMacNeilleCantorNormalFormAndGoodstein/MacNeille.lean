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

import Batteries.Linter.Simp
import Mathlib.Order.Bounds.Lattice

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

/-- Order on `MacNeilleCut P` is antitone inclusion of upper cuts. -/
theorem macNeilleCut_le_iff_upper {P : Type u} [Preorder P]
    (C₁ C₂ : MacNeilleCut P) : C₁ ≤ C₂ ↔ C₂.upper ⊆ C₁.upper := by
  change C₁.lower ⊆ C₂.lower ↔ C₂.upper ⊆ C₁.upper
  exact ⟨fun h => C₂.upper_eq ▸ C₁.upper_eq ▸ upperBounds_mono_set h,
    fun h => C₁.lower_eq ▸ C₂.lower_eq ▸ lowerBounds_mono_set h⟩

/-- Principal Dedekind–MacNeille cut `x ↦ ({y | y ≤ x}, {z | x ≤ z})`. -/
@[expose] def macNeillePrincipal {P : Type u} [Preorder P] (x : P) : MacNeilleCut P where
  lower := {y : P | y ≤ x}
  upper := {z : P | x ≤ z}
  lower_eq := Set.ext fun _ => ⟨fun hy ⦃_⦄ hz => hy.trans hz, fun h => h le_rfl⟩
  upper_eq := Set.ext fun _ => ⟨fun hz ⦃_⦄ hy => hy.trans hz, fun h => h le_rfl⟩

section PartialOrderProperties

variable {P : Type u} [PartialOrder P]

private theorem macNeillePrincipal_le_cut_iff (x : P) (C : MacNeilleCut P) :
    macNeillePrincipal x ≤ C ↔ x ∈ C.lower := by
  change {y : P | y ≤ x} ⊆ C.lower ↔ x ∈ C.lower
  refine ⟨fun h => h le_rfl, fun hx w hw => ?_⟩
  rw [C.lower_eq] at hx ⊢
  exact fun _ hu => hw.trans (hx hu)

private theorem cut_le_macNeillePrincipal_iff (C : MacNeilleCut P) (x : P) :
    C ≤ macNeillePrincipal x ↔ x ∈ C.upper := by
  rw [macNeilleCut_le_iff_upper]
  refine ⟨fun h => h le_rfl, fun hx w hw => ?_⟩
  rw [C.upper_eq] at hx ⊢
  exact fun _ hl => (hx hl).trans hw

/-- `macNeillePrincipal` reflects and preserves order. -/
theorem macNeillePrincipal_le_iff (x y : P) :
    macNeillePrincipal x ≤ macNeillePrincipal y ↔ x ≤ y :=
  macNeillePrincipal_le_cut_iff x (macNeillePrincipal y)

/-- `macNeillePrincipal` is injective on any partial order. -/
theorem macNeillePrincipal_injective :
    Function.Injective (macNeillePrincipal (P := P)) :=
  fun x y hxy =>
    le_antisymm ((macNeillePrincipal_le_iff x y).mp hxy.le)
      ((macNeillePrincipal_le_iff y x).mp hxy.ge)

/-- `macNeillePrincipal` preserves existing least upper bounds. -/
theorem macNeillePrincipal_sSup_of_isLUB {S : Set P} {a : P}
    (ha : IsLUB S a) : sSup (macNeillePrincipal '' S) = macNeillePrincipal a := by
  refine IsLUB.sSup_eq ⟨?_, fun C hC => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (macNeillePrincipal_le_iff x a).mpr (ha.left hx)
  · rw [macNeillePrincipal_le_cut_iff, C.lower_eq]
    intro z hz
    exact ha.right fun x hx =>
      (C.lower_eq ▸ (macNeillePrincipal_le_cut_iff x C).mp (hC (Set.mem_image_of_mem _ hx))) hz

/-- `macNeillePrincipal` preserves existing greatest lower bounds. -/
theorem macNeillePrincipal_sInf_of_isGLB {S : Set P} {b : P}
    (hb : IsGLB S b) : sInf (macNeillePrincipal '' S) = macNeillePrincipal b := by
  refine IsGLB.sInf_eq ⟨?_, fun C hC => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (macNeillePrincipal_le_iff b x).mpr (hb.left hx)
  · rw [cut_le_macNeillePrincipal_iff, C.upper_eq]
    intro y hy
    exact hb.right fun x hx =>
      (C.upper_eq ▸ (cut_le_macNeillePrincipal_iff C x).mp (hC (Set.mem_image_of_mem _ hx))) hy

/-- Join-density of principal cuts in `MacNeilleCut P`. -/
theorem macNeilleCut_eq_sSup_lower (C : MacNeilleCut P) :
    C = sSup (macNeillePrincipal '' C.lower) := by
  refine (IsLUB.sSup_eq ⟨?_, fun D hD => ?_⟩).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact (macNeillePrincipal_le_cut_iff x C).mpr hx
  · intro x hx
    exact (macNeillePrincipal_le_cut_iff x D).mp (hD (Set.mem_image_of_mem _ hx))

/-- Meet-density of principal cuts in `MacNeilleCut P`. -/
theorem macNeilleCut_eq_sInf_upper (C : MacNeilleCut P) :
    C = sInf (macNeillePrincipal '' C.upper) := by
  refine (IsGLB.sInf_eq ⟨?_, fun D hD => (macNeilleCut_le_iff_upper D C).mpr fun z hz => ?_⟩).symm
  · rintro _ ⟨z, hz, rfl⟩
    exact (cut_le_macNeillePrincipal_iff C z).mpr hz
  · exact (cut_le_macNeillePrincipal_iff D z).mp (hD (Set.mem_image_of_mem _ hz))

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

private theorem mem_lower_of_le_sSup {e : P → L} (he : ∀ x y : P, e x ≤ e y ↔ x ≤ y)
    {C : MacNeilleCut P} {x : P} (hx : e x ≤ sSup (e '' C.lower)) : x ∈ C.lower := by
  rw [C.lower_eq]
  intro y hy
  have hsup_le : sSup (e '' C.lower) ≤ e y := sSup_le <| by
    rintro _ ⟨w, hw, rfl⟩
    exact (he w y).mpr ((C.upper_eq ▸ hy) hw)
  exact (he x y).mp (hx.trans hsup_le)

/-- Computable canonical `OrderIso` `MacNeilleCut P ≃o L` for any Dedekind–MacNeille completion. -/
def macNeilleUniversalOrderIso (e : P → L) (he : IsMacNeilleCompletion e) :
    MacNeilleCut P ≃o L where
  toFun C := sSup (e '' C.lower)
  invFun z :=
    { lower := {x : P | e x ≤ z}
      upper := {y : P | z ≤ e y}
      lower_eq := Set.ext fun x =>
        ⟨fun hx ⦃y⦄ hy => (he.left x y).mp (hx.trans hy), fun h => by
          rw [he.right.right z]
          refine le_sInf ?_
          rintro _ ⟨y, hy, rfl⟩
          exact (he.left x y).mpr (h hy)⟩
      upper_eq := Set.ext fun y =>
        ⟨fun hy ⦃x⦄ hx => (he.left x y).mp (hx.trans hy), fun h => by
          rw [he.right.left z]
          refine sSup_le ?_
          rintro _ ⟨x, hx, rfl⟩
          exact (he.left x y).mpr (h hx)⟩ }
  left_inv C := by
    exact MacNeilleCut.ext_lower <| Set.ext fun _ =>
      ⟨mem_lower_of_le_sSup he.left, fun hx => le_sSup (Set.mem_image_of_mem e hx)⟩
  right_inv z := by exact (he.right.left z).symm
  map_rel_iff' := by
    exact ⟨fun h _ hx => mem_lower_of_le_sSup he.left
        ((le_sSup (Set.mem_image_of_mem e hx)).trans h),
      fun h => sSup_le_sSup (Set.image_mono h)⟩

/-- `macNeilleUniversalOrderIso` commutes with the principal embedding `macNeillePrincipal`. -/
theorem macNeilleUniversalOrderIso_principal (e : P → L) (he : IsMacNeilleCompletion e) (x : P) :
    macNeilleUniversalOrderIso e he (macNeillePrincipal x) = e x := by
  refine le_antisymm (sSup_le ?_) (le_sSup (Set.mem_image_of_mem e (le_rfl : x ≤ x)))
  rintro _ ⟨y, hy, rfl⟩
  exact (he.left y x).mpr hy

/-- H. M. MacNeille's universal characterization of the normal-cut completion (1937, `iff`). -/
theorem isMacNeilleCompletion_iff_existsUnique_orderIso (e : P → L) :
    IsMacNeilleCompletion e ↔
      ∃! Φ : MacNeilleCut P ≃o L, ∀ x : P, Φ (macNeillePrincipal x) = e x := by
  have hcomp_sSup : ∀ (Φ : MacNeilleCut P ≃o L), (∀ x, Φ (macNeillePrincipal x) = e x) →
      ∀ C : MacNeilleCut P, Φ C = sSup (e '' C.lower) := fun Φ hΦ C => by
    conv_lhs => rw [macNeilleCut_eq_sSup_lower C]
    rw [Φ.map_sSup, ← sSup_image, ← Set.image_comp, show Φ ∘ macNeillePrincipal = e from funext hΦ]
  refine ⟨fun he => ⟨macNeilleUniversalOrderIso e he, macNeilleUniversalOrderIso_principal e he,
    fun Ψ hΨ => RelIso.ext fun C =>
      (hcomp_sSup Ψ hΨ C).trans (hcomp_sSup _ (macNeilleUniversalOrderIso_principal e he) C).symm⟩,
    ?_⟩
  rintro ⟨Φ, hΦ, _⟩
  refine ⟨fun x y => by rw [← hΦ x, ← hΦ y, Φ.map_rel_iff, macNeillePrincipal_le_iff],
    fun z => ?_, fun z => ?_⟩
  · have hset : {x : P | e x ≤ z} = (Φ.symm z).lower := Set.ext fun x => by
      change e x ≤ z ↔ x ∈ (Φ.symm z).lower
      conv_lhs => rw [← hΦ x, ← Φ.apply_symm_apply z]
      rw [Φ.map_rel_iff, macNeillePrincipal_le_cut_iff]
    rw [hset, ← hcomp_sSup Φ hΦ (Φ.symm z), Φ.apply_symm_apply]
  · have hset : {x : P | z ≤ e x} = (Φ.symm z).upper := Set.ext fun x => by
      change z ≤ e x ↔ x ∈ (Φ.symm z).upper
      conv_lhs => rw [← hΦ x, ← Φ.apply_symm_apply z]
      rw [Φ.map_rel_iff, cut_le_macNeillePrincipal_iff]
    rw [hset]
    conv_lhs => rw [← Φ.apply_symm_apply z, macNeilleCut_eq_sInf_upper (Φ.symm z)]
    rw [Φ.map_sInf, ← sInf_image, ← Set.image_comp, show Φ ∘ macNeillePrincipal = e from funext hΦ]

end Universal

end Cslib.Order.KnasterTarskiAndGoodstein
