/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Finite abelian group character extension, separation, and coordinate duality

This module packages finite abelian group character duality results over `AddChar G ℂ` by
reusing Mathlib's `PontryaginDuality` (`AddChar.card_eq`, `AddChar.exists_apply_ne_zero`,
`AddChar.doubleDualEquiv`) and `FiniteAbelian.Duality` (`MonoidHom.domRestrict_surjective`),
together with subgroup-extension counting, quotient separation, and coordinate-character
independence on `ι → A`.

## Main definitions

* `Cslib.Code.compAddMonoidHomHom`: dual `AddMonoidHom` induced by `f : G →+ H` on `AddChar _ ℂ`.
* `Cslib.Code.coordCharSubgroup`: `i`-th coordinate character subgroup `E_i ≤ AddChar (ι → A) ℂ`.

## Main results

* `Cslib.Code.exists_extend_addChar`: every `AddChar M ℂ` on `M : AddSubgroup G` extends to
  `AddChar G ℂ`.
* `Cslib.Code.card_extensions_addChar`: every `AddChar M ℂ` has exactly `M.index` extensions to
  `AddChar G ℂ`.
* `Cslib.Code.exists_addChar_ker_ge_of_not_le`: separation of `E ≰ V` (`E ≤ W`) by a character
  on `W` vanishing on `V ⊓ W`.
* `Cslib.Code.card_iSup_addSubgroup_le_prod_card`, `Cslib.Code.card_iSup_addSubgroup_le_pow`:
  cardinality bounds for `Finset`-indexed subgroup sums.
* `Cslib.Code.card_coordCharSubgroup`, `Cslib.Code.card_iSup_coordCharSubgroup`: exact
  cardinality `|A| ^ |I|` for the direct sum of coordinate character subgroups `⨆ i ∈ I, E_i`.
-/

public section

namespace Cslib.Code

open Finset

/-! ### Dual homomorphisms and subgroup-sum cardinality bounds -/

/-- Pullback of additive characters along an `AddMonoidHom`, bundled as an `AddMonoidHom`. -/
@[expose] def compAddMonoidHomHom {G H M : Type*} [AddCommGroup G] [AddCommGroup H]
    [CommMonoid M] (f : G →+ H) : AddChar H M →+ AddChar G M where
  toFun ψ := ψ.compAddMonoidHom f
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem compAddMonoidHomHom_apply {G H M : Type*} [AddCommGroup G] [AddCommGroup H]
    [CommMonoid M] (f : G →+ H) (ψ : AddChar H M) (g : G) :
    compAddMonoidHomHom f ψ g = ψ (f g) := rfl

private theorem card_sup_addSubgroup_le {G : Type*} [AddCommGroup G] [Finite G]
    (H₁ H₂ : AddSubgroup G) :
    Nat.card (H₁ ⊔ H₂ : AddSubgroup G) ≤ Nat.card H₁ * Nat.card H₂ := by
  classical
  let f : H₁ × H₂ → (H₁ ⊔ H₂ : AddSubgroup G) := fun p =>
    ⟨p.1.val + p.2.val, AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left p.1.property)
      (AddSubgroup.mem_sup_right p.2.property)⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
  exact (Nat.card_le_card_of_surjective f hf).trans_eq (Nat.card_prod H₁ H₂)

/-- Cardinality of a finite supremum of subgroups is at most the product of their cardinalities. -/
theorem card_iSup_addSubgroup_le_prod_card {ι G : Type*} [AddCommGroup G] [Finite G]
    (S : Finset ι) (H : ι → AddSubgroup G) :
    Nat.card (⨆ u ∈ S, H u : AddSubgroup G) ≤ ∏ u ∈ S, Nat.card (H u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert u S hu ih =>
    rw [Finset.iSup_insert, Finset.prod_insert hu]
    exact (card_sup_addSubgroup_le (H u) (⨆ v ∈ S, H v)).trans
      (Nat.mul_le_mul_left _ ih)

/-- If every subgroup in `{H_u}_{u ∈ S}` has cardinality at most `σ`, their supremum has
cardinality at most `σ ^ |S|`. -/
theorem card_iSup_addSubgroup_le_pow {ι G : Type*} [AddCommGroup G] [Finite G]
    (S : Finset ι) (H : ι → AddSubgroup G) {σ : ℕ} (hH : ∀ u ∈ S, Nat.card (H u) ≤ σ) :
    Nat.card (⨆ u ∈ S, H u : AddSubgroup G) ≤ σ ^ S.card := by
  calc Nat.card (⨆ u ∈ S, H u : AddSubgroup G)
      ≤ ∏ u ∈ S, Nat.card (H u) := card_iSup_addSubgroup_le_prod_card S H
    _ ≤ ∏ _u ∈ S, σ := by gcongr with u hu; exact hH u hu
    _ = σ ^ S.card := by simp

/-! ### Character extension, counting, and separation -/

private noncomputable def unitHomOfAddChar {G : Type*} [AddCommGroup G] (M : AddSubgroup G)
    (f : AddChar M ℂ) : M.toSubgroup →* ℂˣ where
  toFun x := (f.val_isUnit ⟨x.val.toAdd, x.property⟩).unit
  map_one' := Units.ext (by
    change f (0 : M) = 1
    exact f.map_zero_eq_one)
  map_mul' x y := Units.ext (by
    change f (⟨x.val.toAdd, x.property⟩ + ⟨y.val.toAdd, y.property⟩) = _
    rw [AddChar.map_add_eq_mul]
    rfl)

/-- Every complex-valued additive character on a subgroup `M ≤ G` of a finite abelian group `G`
extends to a character on `G`. -/
theorem exists_extend_addChar {G : Type*} [AddCommGroup G] [Finite G] (M : AddSubgroup G)
    (f : AddChar M ℂ) :
    ∃ g : AddChar G ℂ, g.compAddMonoidHom M.subtype = f := by
  have hne : NeZero ((Monoid.exponent (Multiplicative G) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, hφ⟩ :=
    MonoidHom.domRestrict_surjective (G := Multiplicative G) (M := ℂ) M.toSubgroup
      (unitHomOfAddChar M f)
  refine ⟨(Units.coeHom ℂ).compAddChar (AddChar.toMonoidHomEquiv.symm φ), ?_⟩
  ext ⟨m, hm⟩
  have h := congrArg (fun h => ((h ⟨Multiplicative.ofAdd m, hm⟩ : ℂˣ) : ℂ)) hφ
  simpa [unitHomOfAddChar] using h

/-- Every complex-valued additive character on `M ≤ G` has exactly `M.index` extensions to
`AddChar G ℂ`. -/
theorem card_extensions_addChar {G : Type*} [AddCommGroup G] [Finite G] (M : AddSubgroup G)
    (f : AddChar M ℂ) :
    Nat.card {g : AddChar G ℂ // g.compAddMonoidHom M.subtype = f} = M.index := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite M
  let res : AddChar G ℂ →+ AddChar M ℂ := compAddMonoidHomHom M.subtype
  have hsurj : Function.Surjective res := exists_extend_addChar M
  obtain ⟨g₀, hg₀⟩ := hsurj f
  let e : {g : AddChar G ℂ // res g = f} ≃ res.ker :=
    { toFun := fun ⟨g, hg⟩ => ⟨g - g₀, by
        rw [AddMonoidHom.mem_ker, map_sub, hg, hg₀, sub_self]⟩
      invFun := fun ⟨k, hk⟩ => ⟨k + g₀, by
        rw [map_add, AddMonoidHom.mem_ker.mp hk, zero_add, hg₀]⟩
      left_inv := fun ⟨g, _⟩ => by ext1; simp
      right_inv := fun ⟨k, _⟩ => by ext1; simp }
  have hker_mul := AddSubgroup.card_ker_mul_card_range res
  rw [res.range_eq_top_of_surjective hsurj, AddSubgroup.card_top] at hker_mul
  simp only [Nat.card_eq_fintype_card, AddChar.card_eq] at hker_mul
  have hlag := M.card_mul_index
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlag
  exact (Nat.card_congr e).trans <| (Nat.card_eq_fintype_card (α := res.ker)).trans <|
    Nat.eq_of_mul_eq_mul_left Fintype.card_pos (by rw [mul_comm, hker_mul, ← hlag])

/-- If `E ≤ W` and `¬ E ≤ V` are subgroups of a finite abelian group `G`, there exists a character
`χ₀ : AddChar W ℂ` vanishing on `V ⊓ W` and nontrivial on `E`. -/
theorem exists_addChar_ker_ge_of_not_le {G : Type*} [AddCommGroup G] [Finite G]
    {V W E : AddSubgroup G} (hEW : E ≤ W) (hnot : ¬E ≤ V) :
    ∃ χ₀ : AddChar W ℂ,
      (∀ x ∈ V, ∀ hx : x ∈ W, χ₀ ⟨x, hx⟩ = 1) ∧
      (∃ x ∈ E, ∃ hx : x ∈ W, χ₀ ⟨x, hx⟩ ≠ 1) := by
  obtain ⟨x, hxE, hxV⟩ := Set.not_subset.mp hnot
  have hxW : x ∈ W := hEW hxE
  let N : AddSubgroup W := V.comap W.subtype
  have hne : (QuotientAddGroup.mk ⟨x, hxW⟩ : W ⧸ N) ≠ 0 :=
    mt (QuotientAddGroup.eq_zero_iff (⟨x, hxW⟩ : W)).mp hxV
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (α := W ⧸ N)).mpr hne
  refine ⟨ψ.compAddMonoidHom (QuotientAddGroup.mk' N), ?_, x, hxE, hxW, hψ⟩
  intro y hyV hyW
  rw [AddChar.compAddMonoidHom_apply, QuotientAddGroup.mk'_apply,
    (QuotientAddGroup.eq_zero_iff (⟨y, hyW⟩ : W)).mpr hyV, AddChar.map_zero_eq_one]

/-! ### Coordinate character subgroups and direct-sum cardinality -/

/-- The `i`-th coordinate character subgroup `E_i ≤ AddChar (ι → A) ℂ`, consisting of characters
factoring through the `i`-th coordinate projection. -/
@[expose] def coordCharSubgroup (ι A : Type*) [AddCommGroup A] (i : ι) :
    AddSubgroup (AddChar (ι → A) ℂ) :=
  AddSubgroup.map (compAddMonoidHomHom (Pi.evalAddMonoidHom (fun _ => A) i)) ⊤

theorem mem_coordCharSubgroup_iff {ι A : Type*} [AddCommGroup A] (i : ι)
    (χ : AddChar (ι → A) ℂ) :
    χ ∈ coordCharSubgroup ι A i ↔
      ∃ ψ : AddChar A ℂ, ψ.compAddMonoidHom (Pi.evalAddMonoidHom (fun _ => A) i) = χ := by
  simp [coordCharSubgroup, compAddMonoidHomHom]

theorem card_coordCharSubgroup {ι A : Type*} [AddCommGroup A] [Fintype A] (i : ι) :
    Nat.card (coordCharSubgroup ι A i) = Fintype.card A := by
  let f : AddChar A ℂ →+ AddChar (ι → A) ℂ :=
    compAddMonoidHomHom (Pi.evalAddMonoidHom (fun _ => A) i)
  have hsurj : Function.Surjective (Pi.evalAddMonoidHom (fun _ => A) i) :=
    Function.surjective_eval i
  have hinj : Function.Injective f := AddChar.compAddMonoidHom_injective_left _ hsurj
  have hbij : Function.Bijective f.rangeRestrict :=
    ⟨fun a b h => hinj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  have hcard_range : Nat.card f.range = Nat.card (AddChar A ℂ) :=
    (Nat.card_congr (Equiv.ofBijective f.rangeRestrict hbij)).symm
  rw [coordCharSubgroup, ← AddMonoidHom.range_eq_map, hcard_range, Nat.card_eq_fintype_card,
    AddChar.card_eq]

/-- The direct sum `⨆ i ∈ I, E_i` of coordinate character subgroups has cardinality `|A| ^ |I|`. -/
theorem card_iSup_coordCharSubgroup {ι A : Type*} [AddCommGroup A] [Fintype A]
    (I : Finset ι) :
    Nat.card (⨆ i ∈ I, coordCharSubgroup ι A i : AddSubgroup (AddChar (ι → A) ℂ)) =
      Fintype.card A ^ I.card := by
  classical
  let Φ : (I → AddChar A ℂ) →+ AddChar (ι → A) ℂ :=
    { toFun := fun ψ => ∑ i : I, compAddMonoidHomHom (Pi.evalAddMonoidHom (fun _ => A) i.val) (ψ i)
      map_zero' := by simp
      map_add' := fun ψ₁ ψ₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro ψ hψ
    ext j a
    have hj : (Φ ψ) (Pi.single j.val a) = 1 := by simp [hψ]
    have hprod : (Φ ψ) (Pi.single j.val a) = ψ j a := by
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddChar.sum_apply,
        compAddMonoidHomHom_apply, Pi.evalAddMonoidHom_apply]
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij
        rw [Pi.single_eq_of_ne (mt Subtype.ext hij), AddChar.map_zero_eq_one]
      · exact fun h => absurd (Finset.mem_univ j) h
    rw [hprod] at hj
    simpa using hj
  have hrange : Φ.range = ⨆ i ∈ I, coordCharSubgroup ι A i := by
    apply le_antisymm
    · rintro χ ⟨ψ, rfl⟩
      refine AddSubgroup.sum_mem _ fun i _ => ?_
      exact le_iSup₂ (f := fun j _ => coordCharSubgroup ι A j) i.val i.property
        ((mem_coordCharSubgroup_iff i.val _).mpr ⟨ψ i, rfl⟩)
    · refine iSup₂_le fun i hi => ?_
      rintro χ hχ
      obtain ⟨ψ, rfl⟩ := (mem_coordCharSubgroup_iff i χ).mp hχ
      refine ⟨Pi.single (M := fun _ : I => AddChar A ℂ) ⟨i, hi⟩ ψ, ?_⟩
      change (∑ j : I, compAddMonoidHomHom (Pi.evalAddMonoidHom (fun _ => A) j.val)
        (Pi.single (M := fun _ : I => AddChar A ℂ) ⟨i, hi⟩ ψ j)) = _
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp only [Pi.single_eq_same]; rfl
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, map_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
  have hbij : Function.Bijective Φ.rangeRestrict :=
    ⟨fun a b h => hinj (congrArg Subtype.val h), Φ.rangeRestrict_surjective⟩
  rw [← hrange, (Nat.card_congr (Equiv.ofBijective Φ.rangeRestrict hbij)).symm,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, AddChar.card_eq]

end Cslib.Code
