/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Aut

import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Low-Degree Group Cohomology `H^0, H^1` and E. Noether's Theorem 90

Zero-`Real`, zero-`Complex`, zero-`CategoryTheory`, and zero-`noncomputable` development of
`H^0(G, A)`, crossed homomorphisms `Z^1(G, A)`, `1`-coboundaries `B^1(G, A)`, and E. Noether's
(1933) multiplicative and all-characteristic additive Theorem 90.

## Main definitions

* `Cslib.GroupTheory.SylowAndGroupCohomology.gmodInvariants`, `CrossedHom1`, `principalDeriv1`,
  `IsCoboundary1`, `IsCohomologous1`, `H1Vanishes`, `fieldUnitsAction`, `fieldAddAction`

## Main results

* `Cslib.GroupTheory.SylowAndGroupCohomology.CrossedHom1.map_one`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.isCohomologous1_equivalence`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.noether_H1_units_vanishes`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.exists_trace_eq_one_of_injective_ringAut`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.noether_H1_additive_vanishes`

## References

* E. Noether, *Der Hauptgeschlechtssatz für relativ-galoissche Zahlkörper*, Math. Ann. 108 (1933),
  411–419 (locator not verified offline).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SylowAndGroupCohomology

open scoped BigOperators

section CohomologyH1Defs

variable {G A : Type*} [Group G] [AddCommGroup A]

/-- Zero-th group cohomology `H^0(G, A) = A^G` for `ρ : G →* AddMonoid.End A`
as an `AddSubgroup A`. -/
@[expose] def gmodInvariants (ρ : G →* AddMonoid.End A) : AddSubgroup A where
  carrier := {a : A | ∀ g : G, ρ g a = a}
  zero_mem' g := map_zero (ρ g)
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  neg_mem' ha g := by rw [map_neg, ha g]

/-- Crossed homomorphisms (`1`-cocycles / derivations) `Z^1(G, A)`
for `ρ : G →* AddMonoid.End A`. -/
@[ext]
structure CrossedHom1 (ρ : G →* AddMonoid.End A) where
  /-- Underlying map `G → A`. -/
  toFun : G → A
  /-- Crossed homomorphism identity `d(g * h) = d(g) + ρ g (d h)`. -/
  map_mul' : ∀ g h : G, toFun (g * h) = toFun g + ρ g (toFun h)

/-- Computable pointwise `AddCommGroup` structure on `CrossedHom1 ρ`. -/
instance instAddCommGroupCrossedHom1 (ρ : G →* AddMonoid.End A) : AddCommGroup (CrossedHom1 ρ) :=
  letI : Zero (CrossedHom1 ρ) := ⟨⟨fun _ => 0, fun _ _ => by simp⟩⟩
  letI : Add (CrossedHom1 ρ) := ⟨fun d₁ d₂ => ⟨fun g => d₁.toFun g + d₂.toFun g,
    fun g h => by rw [d₁.map_mul', d₂.map_mul', map_add, add_add_add_comm]⟩⟩
  letI : Neg (CrossedHom1 ρ) := ⟨fun d => ⟨fun g => -d.toFun g,
    fun g h => by rw [d.map_mul', map_neg, neg_add]⟩⟩
  letI : Sub (CrossedHom1 ρ) := ⟨fun d₁ d₂ => ⟨fun g => d₁.toFun g - d₂.toFun g,
    fun g h => by rw [d₁.map_mul', d₂.map_mul', map_sub, add_sub_add_comm]⟩⟩
  letI : SMul ℕ (CrossedHom1 ρ) := ⟨fun n d => ⟨fun g => n • d.toFun g,
    fun g h => by rw [d.map_mul', map_nsmul, smul_add]⟩⟩
  letI : SMul ℤ (CrossedHom1 ρ) := ⟨fun z d => ⟨fun g => z • d.toFun g,
    fun g h => by rw [d.map_mul', map_zsmul, smul_add]⟩⟩
  Function.Injective.addCommGroup CrossedHom1.toFun (fun _ _ h => CrossedHom1.ext h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Principal derivation (`1`-coboundary) `g ↦ ρ g a - a`. -/
@[expose] def principalDeriv1 (ρ : G →* AddMonoid.End A) (a : A) : CrossedHom1 ρ where
  toFun g := ρ g a - a
  map_mul' g h := by
    simp only [map_sub, map_mul, AddMonoid.End.coe_mul, Function.comp_apply]
    abel

/-- `1`-coboundary predicate `d ∈ B^1(G, A)`. -/
@[expose] def IsCoboundary1 (ρ : G →* AddMonoid.End A) (d : CrossedHom1 ρ) : Prop :=
  ∃ a : A, d = principalDeriv1 ρ a

/-- `1`-cohomology equivalence relation `d₁ - d₂ ∈ B^1(G, A)`. -/
@[expose] def IsCohomologous1 (ρ : G →* AddMonoid.End A) (d₁ d₂ : CrossedHom1 ρ) : Prop :=
  IsCoboundary1 ρ (d₁ - d₂)

/-- Vanishing predicate `H^1(G, A) = 0` (`Z^1(G, A) = B^1(G, A)`). -/
@[expose] def H1Vanishes (ρ : G →* AddMonoid.End A) : Prop :=
  ∀ d : CrossedHom1 ρ, IsCoboundary1 ρ d

/-- Every crossed homomorphism maps `1` to `0`. -/
theorem CrossedHom1.map_one {ρ : G →* AddMonoid.End A} (d : CrossedHom1 ρ) : d.toFun 1 = 0 := by
  have h := d.map_mul' 1 1
  rw [mul_one, _root_.map_one] at h
  exact left_eq_add.mp h

/-- `IsCohomologous1 ρ` is an equivalence relation on `CrossedHom1 ρ`. -/
theorem isCohomologous1_equivalence (ρ : G →* AddMonoid.End A) :
    Equivalence (IsCohomologous1 ρ) := by
  refine ⟨fun d => ⟨0, ?_⟩, fun {d₁ d₂} ⟨a, ha⟩ => ⟨-a, ?_⟩,
    fun {d₁ d₂ d₃} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, ?_⟩⟩
  · ext g
    change d.toFun g - d.toFun g = ρ g 0 - 0
    simp
  · rw [← neg_sub d₁ d₂, ha]
    ext g
    change -(ρ g a - a) = ρ g (-a) - (-a)
    rw [map_neg]
    abel
  · rw [show d₁ - d₃ = (d₁ - d₂) + (d₂ - d₃) by abel, ha, hb]
    ext g
    change (ρ g a - a) + (ρ g b - b) = ρ g (a + b) - (a + b)
    rw [map_add]
    abel

end CohomologyH1Defs

/-- Multiplicative `G`-action on `Additive Lˣ` induced by `ρ : G →* (L ≃+* L)`. -/
@[expose] def fieldUnitsAction {G L : Type*} [Group G] [Field L]
    (ρ : G →* (L ≃+* L)) : G →* AddMonoid.End (Additive Lˣ) where
  toFun g :=
    { toFun := fun x => Additive.ofMul (Units.map (ρ g).toRingHom.toMonoidHom (Additive.toMul x))
      map_zero' := Additive.toMul.injective (Units.ext (map_one (ρ g)))
      map_add' := fun _ _ => Additive.toMul.injective (Units.ext (map_mul (ρ g) _ _)) }
  map_one' := AddMonoidHom.ext fun _ =>
    Additive.toMul.injective (Units.ext (congrArg (fun e : L ≃+* L => e _) (map_one ρ)))
  map_mul' g h := AddMonoidHom.ext fun _ =>
    Additive.toMul.injective (Units.ext (congrArg (fun e : L ≃+* L => e _) (map_mul ρ g h)))

/-- Additive `G`-action on `L` induced by `ρ : G →* (L ≃+* L)`. -/
@[expose] def fieldAddAction {G L : Type*} [Group G] [Field L]
    (ρ : G →* (L ≃+* L)) : G →* AddMonoid.End L where
  toFun g := (ρ g).toRingHom.toAddMonoidHom
  map_one' := AddMonoidHom.ext fun x => congrArg (fun e : L ≃+* L => e x) (map_one ρ)
  map_mul' g h := AddMonoidHom.ext fun x => congrArg (fun e : L ≃+* L => e x) (map_mul ρ g h)

private lemma exists_sum_mul_ringAut_ne_zero {G L : Type*} [Group G] [Fintype G] [Field L]
    (ρ : G →* (L ≃+* L)) (hinj : Function.Injective ρ) (c : G → L) (hc : c 1 ≠ 0) :
    ∃ y : L, (∑ g : G, c g * ρ g y) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hli : LinearIndependent L (fun g : G => ((ρ g : L →* L) : L → L)) :=
    (linearIndependent_monoidHom L L).comp (fun g => (ρ g : L →* L)) fun _ _ h =>
      hinj (RingEquiv.ext fun x => congrFun (congrArg DFunLike.coe h) x)
  exact hc (Fintype.linearIndependent_iff.mp hli c (funext fun y => by
    simpa [Finset.sum_apply, smul_eq_mul] using hall y) 1)

/-- E. Noether's general non-abelian multiplicative Theorem 90 (`H^1(G, Lˣ) = 0`, 1933) for any
finite group acting faithfully by field automorphisms. -/
theorem noether_H1_units_vanishes {G L : Type*} [Group G] [Finite G] [Field L]
    (ρ : G →* (L ≃+* L)) (hinj : Function.Injective ρ) :
    H1Vanishes (fieldUnitsAction ρ) := by
  have : Fintype G := Fintype.ofFinite G
  intro d
  let u : G → L := fun g => ((Additive.toMul (d.toFun g) : Lˣ) : L)
  have hu_mul : ∀ g h : G, u (g * h) = u g * ρ g (u h) := fun g h =>
    congrArg (fun x : Additive Lˣ => ((Additive.toMul x : Lˣ) : L)) (d.map_mul' g h)
  obtain ⟨y, hz_ne⟩ :=
    exists_sum_mul_ringAut_ne_zero ρ hinj u (Additive.toMul (d.toFun 1)).ne_zero
  set z : L := ∑ h : G, u h * ρ h y
  have hgz : ∀ g : G, u g * ρ g z = z := fun g => by
    dsimp only [z]
    rw [map_sum, Finset.mul_sum, Finset.sum_congr rfl fun h _ => (by
      rw [map_mul, ← mul_assoc, ← hu_mul g h, map_mul]
      rfl : u g * ρ g (u h * ρ h y) = u (g * h) * ρ (g * h) y)]
    exact Equiv.sum_comp (Equiv.mulLeft g) fun h => u h * ρ h y
  let x : Lˣ := (Units.mk0 z hz_ne)⁻¹
  refine ⟨Additive.ofMul x, CrossedHom1.ext (funext fun g => ?_)⟩
  apply Additive.toMul.injective
  apply Units.ext
  change u g = (((Additive.toMul (fieldUnitsAction ρ g (Additive.ofMul x) - Additive.ofMul x) :
    Lˣ)) : L)
  rw [toMul_sub, div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  change u g = ρ g z⁻¹ * (z⁻¹)⁻¹
  rw [inv_inv, map_inv₀]
  have hρz_ne : ρ g z ≠ 0 := fun h0 => hz_ne ((ρ g).injective (h0.trans (map_zero (ρ g)).symm))
  exact mul_right_cancel₀ hρz_ne (by
    rw [hgz g, mul_assoc, mul_comm z (ρ g z), ← mul_assoc, inv_mul_cancel₀ hρz_ne, one_mul])

/-- All-characteristic existence of an element of trace `1` under any faithful finite group of field
automorphisms (valid even when `char L ∣ |G|`). -/
theorem exists_trace_eq_one_of_injective_ringAut {G L : Type*} [Group G] [Fintype G] [Field L]
    (ρ : G →* (L ≃+* L)) (hinj : Function.Injective ρ) :
    ∃ θ : L, (∑ g : G, ρ g θ) = 1 := by
  obtain ⟨y, hs_ne⟩ := exists_sum_mul_ringAut_ne_zero ρ hinj (fun _ => (1 : L)) one_ne_zero
  simp only [one_mul] at hs_ne
  set s : L := ∑ h : G, ρ h y
  have hs_inv : ∀ g : G, ρ g s = s := fun g => by
    dsimp only [s]
    rw [map_sum, Finset.sum_congr rfl fun h _ => (by
      rw [map_mul]
      rfl : ρ g (ρ h y) = ρ (g * h) y)]
    exact Equiv.sum_comp (Equiv.mulLeft g) fun h => ρ h y
  refine ⟨s⁻¹ * y, ?_⟩
  rw [Finset.sum_congr rfl fun g _ => by rw [map_mul, map_inv₀, hs_inv g], ← Finset.mul_sum]
  exact inv_mul_cancel₀ hs_ne

/-- All-characteristic additive Hilbert–Noether Theorem 90 (`H^1(G, L) = 0`, including
`char L ∣ |G|`). -/
theorem noether_H1_additive_vanishes {G L : Type*} [Group G] [Finite G] [Field L]
    (ρ : G →* (L ≃+* L)) (hinj : Function.Injective ρ) :
    H1Vanishes (fieldAddAction ρ) := by
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨θ, hθ⟩ := exists_trace_eq_one_of_injective_ringAut ρ hinj
  intro d
  let a : L := -∑ h : G, d.toFun h * ρ h θ
  refine ⟨a, CrossedHom1.ext (funext fun g => ?_)⟩
  change d.toFun g = ρ g a - a
  dsimp only [a]
  rw [map_neg, map_sum, sub_neg_eq_add]
  have hterm : ∀ h : G, ρ g (d.toFun h * ρ h θ) =
      d.toFun (g * h) * ρ (g * h) θ - d.toFun g * ρ (g * h) θ := fun h => by
    have hsub : ρ g (d.toFun h) = d.toFun (g * h) - d.toFun g :=
      eq_sub_of_add_eq' (d.map_mul' g h).symm
    have hcomp : ρ g (ρ h θ) = ρ (g * h) θ := by
      rw [map_mul ρ g h]
      rfl
    rw [map_mul, hsub, hcomp, sub_mul]
  have hre1 : (∑ h : G, d.toFun (g * h) * ρ (g * h) θ) = ∑ h : G, d.toFun h * ρ h θ :=
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
  have hre2 : (∑ h : G, ρ (g * h) θ) = 1 :=
    (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl).trans hθ
  rw [Finset.sum_congr rfl fun h _ => hterm h, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hre1, hre2, mul_one]
  abel

end Cslib.GroupTheory.SylowAndGroupCohomology
