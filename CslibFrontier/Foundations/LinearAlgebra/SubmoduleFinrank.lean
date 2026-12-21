/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Relative Complements and Prescribed-Dimension Submodules

General linear-algebra lemmas for submodules over a division ring.

## Main results

* `Cslib.ForMathlib.Submodule.exists_submodule_compl_in`: every submodule `L ≤ W` admits a
  relative complement `U ≤ W` with `U ⊓ L = ⊥` and `U ⊔ L = W`.
* `Cslib.ForMathlib.Submodule.exists_submodule_compl_span_singleton`: every nonzero vector `h` in
  a finite-dimensional submodule `W` admits a relative complement `U ≤ W` to `Submodule.span K {h}`
  of dimension `Module.finrank K W - 1`.
* `Cslib.ForMathlib.Submodule.exists_submodule_le_finrank_eq`: every finite-dimensional submodule
  `U` of dimension at least `r` contains a submodule `U₀ ≤ U` of exact dimension `r`.
-/

public section

namespace Cslib.ForMathlib.Submodule

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Every submodule `L ≤ W` over a division ring has a relative complement `U ≤ W` with
`U ⊓ L = ⊥` and `U ⊔ L = W`. -/
theorem exists_submodule_compl_in {L W : Submodule K V} (hLW : L ≤ W) :
    ∃ U : Submodule K V, U ≤ W ∧ U ⊓ L = ⊥ ∧ U ⊔ L = W := by
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl (L.comap W.subtype)
  refine ⟨U'.map W.subtype, Submodule.map_subtype_le W U', ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro y ⟨hyU, hyL⟩
    obtain ⟨⟨w, hwW⟩, hwU, rfl⟩ := Submodule.mem_map.mp hyU
    have hmem : (⟨w, hwW⟩ : W) ∈ L.comap W.subtype ⊓ U' := ⟨hyL, hwU⟩
    rw [hU'.inf_eq_bot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  · refine le_antisymm (sup_le (Submodule.map_subtype_le W U') hLW) fun w hw => ?_
    have htop : (⟨w, hw⟩ : W) ∈ L.comap W.subtype ⊔ U' := by
      rw [hU'.sup_eq_top]
      trivial
    obtain ⟨l, hl, u, hu, hlu⟩ := Submodule.mem_sup.mp htop
    rw [sup_comm]
    exact Submodule.mem_sup.mpr
      ⟨l.val, hl, u.val, Submodule.mem_map.mpr ⟨u, hu, rfl⟩, congrArg Subtype.val hlu⟩

/-- Every nonzero vector `h` in a finite-dimensional submodule `W` over a division ring has a
relative complement `U ≤ W` to `Submodule.span K {h}` with
`Module.finrank K U + 1 = Module.finrank K W`. -/
theorem exists_submodule_compl_span_singleton {W : Submodule K V} [Module.Finite K W]
    {h : V} (hh : h ∈ W) (hh0 : h ≠ 0) :
    ∃ U : Submodule K V, U ≤ W ∧ U ⊓ Submodule.span K {h} = ⊥ ∧
      U ⊔ Submodule.span K {h} = W ∧ Module.finrank K U + 1 = Module.finrank K W := by
  let L : Submodule K V := Submodule.span K {h}
  have hLW : L ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hh)
  have hLdim : Module.finrank K L = 1 := finrank_span_singleton hh0
  obtain ⟨U, hUW, hUL, hUsup⟩ := exists_submodule_compl_in hLW
  have : Module.Finite K U :=
    Module.Finite.equiv (Submodule.equivMapOfInjective W.subtype Subtype.val_injective
      (U.comap W.subtype) |>.trans (LinearEquiv.ofEq _ _ (Submodule.map_comap_subtype W U ▸
        inf_eq_right.mpr hUW)))
  have : Module.Finite K L := FiniteDimensional.span_of_finite K (Set.finite_singleton h)
  have hUdim : Module.finrank K U + 1 = Module.finrank K W := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq U L
    rw [hUsup, hUL, finrank_bot, add_zero, hLdim] at hmod
    exact hmod.symm
  exact ⟨U, hUW, hUL, hUsup, hUdim⟩

/-- Every finite-dimensional submodule `U` over a division ring with `r ≤ Module.finrank K U`
contains a submodule `U₀ ≤ U` of exact dimension `r`. -/
theorem exists_submodule_le_finrank_eq {U : Submodule K V} [Module.Finite K U] {r : ℕ}
    (hr : r ≤ Module.finrank K U) :
    ∃ U₀ : Submodule K V, U₀ ≤ U ∧ Module.finrank K U₀ = r := by
  let b := Module.finBasis K U
  let emb : Fin r → Fin (Module.finrank K U) := Fin.castLE hr
  let v : Fin r → V := fun j => (b (emb j)).val
  have hv_lin : LinearIndependent K v :=
    (b.linearIndependent.comp emb (Fin.castLE_injective hr)).map' U.subtype U.ker_subtype
  refine ⟨Submodule.span K (Set.range v), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (b (emb j)).property
  · rw [finrank_span_eq_card hv_lin, Fintype.card_fin]

end Cslib.ForMathlib.Submodule
