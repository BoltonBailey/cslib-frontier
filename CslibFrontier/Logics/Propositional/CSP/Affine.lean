/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Polymorphism
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Affine Boolean relations

An affine equation is a list of variables and a Boolean right-hand side. Evaluation sums the
listed bits in the existing Boolean ring, so repeated occurrences cancel in pairs. Empty lists
express both constant equations, including the inconsistent equation `0 = 1`.

For any finite coordinate type, preservation by ternary parity is equivalent to definability by
a finite conjunction of these equations, without auxiliary variables. This is the normal-form
claim of [Chen2006CSP], Theorem 4.3, printed pp. 15–16 (arXiv version 1), including empty and
nullary relations. The proof uses linear separation of the subgroup obtained by translating a
nonempty relation, rather than Chen's induction on coordinates. No algorithmic complexity claim
is made in this module.

## Main definitions

* `Cslib.Logic.PL.AffineEquation`: an affine parity equation with repeated variables allowed.
* `Cslib.Logic.PL.AffineEquation.Holds`: satisfaction of one equation.
* `Cslib.Logic.PL.AffineSystem.Holds`: satisfaction of a conjunction of equations.
* `Cslib.Logic.PL.AffineSystem.countSat`: the number of equations an assignment satisfies.

## Main results

* `Cslib.Logic.PL.isPolymorphism_parity_iff_exists_affineSystem`: the finite Boolean affine
  normal-form characterization.
-/

public section

namespace Cslib.Logic.PL

variable {V : Type*}

/-- An affine parity equation: a list of variables, with repetitions, and its right-hand side. -/
structure AffineEquation (V : Type*) where
  /-- The variables summed, with repetitions; repeated occurrences cancel in pairs. -/
  vars : List V
  /-- The right-hand side of the equation. -/
  rhs : Bool
deriving DecidableEq, Repr

/-- A finite conjunction of affine parity equations. -/
abbrev AffineSystem (V : Type*) := List (AffineEquation V)

/-- The sum of the listed bits equals the right-hand side in the Boolean ring. -/
@[expose] def AffineEquation.Holds (e : AffineEquation V) (a : V → Bool) : Prop :=
  (e.vars.map a).sum = e.rhs

/-- Every equation in the system holds. -/
@[expose] def AffineSystem.Holds (F : AffineSystem V) (a : V → Bool) : Prop :=
  ∀ e ∈ F, e.Holds a

/-- Whether an equation holds is decided by comparing two bits. -/
instance AffineEquation.decidableHolds (e : AffineEquation V) (a : V → Bool) :
    Decidable (e.Holds a) :=
  inferInstanceAs (Decidable ((e.vars.map a).sum = e.rhs))

/-- The number of equations of the system that hold, counted with multiplicity. -/
@[expose] def AffineSystem.countSat (F : AffineSystem V) (a : V → Bool) : ℕ :=
  F.countP fun e => decide (e.Holds a)

/-- Two occurrences of the same variable cancel, with no condition on the remaining list. -/
theorem AffineEquation.holds_cons_cons (v : V) (vs : List V) (b : Bool) (a : V → Bool) :
    AffineEquation.Holds ⟨v :: v :: vs, b⟩ a ↔ AffineEquation.Holds ⟨vs, b⟩ a := by
  simp [Holds, ← add_assoc, BooleanRing.add_self]

/-- Ternary parity on the existing Boolean cube is coordinatewise addition of three tuples. -/
theorem isPolymorphism_parity_iff {R : Set (V → Bool)} :
    IsPolymorphism (Cslib.parity 3) R ↔
      ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x + y + z ∈ R := by
  have hp (a : Fin 3 → V → Bool) : (fun i => Cslib.parity 3 fun j => a j i) = a 0 + a 1 + a 2 :=
    funext fun _ => by simp [Cslib.parity, Cslib.parityOn_eq_sum, Fin.sum_univ_three, add_assoc]
  exact ⟨fun h x hx y hy z hz => hp ![x, y, z] ▸ h ![x, y, z] (fun | 0 => hx | 1 => hy | 2 => hz),
    fun h a ha => (hp a).symm ▸ h (a 0) (ha 0) (a 1) (ha 1) (a 2) (ha 2)⟩

/-- Every affine equation is preserved by ternary parity. -/
theorem AffineEquation.isPolymorphism_parity (e : AffineEquation V) :
    IsPolymorphism (Cslib.parity 3) {a | e.Holds a} := by
  rw [isPolymorphism_parity_iff]
  intro x hx y hy z hz
  simp only [Set.mem_ofPred_eq, Holds, Pi.add_def, List.sum_map_add] at hx hy hz ⊢
  rw [hx, hy, hz, BooleanRing.add_self, zero_add]

/-- Every conjunction of affine equations is preserved by ternary parity. -/
theorem AffineSystem.isPolymorphism_parity (F : AffineSystem V) :
    IsPolymorphism (Cslib.parity 3) {a | F.Holds a} :=
  fun a ha e he => e.isPolymorphism_parity a (fun j => ha j e he)

/-- A tuple outside a finite parity-preserved relation can be separated by an affine equation.
The empty relation is separated by the inconsistent constant equation. -/
theorem exists_separating_affineEquation [Finite V] {R : Set (V → Bool)}
    (hR : IsPolymorphism (Cslib.parity 3) R) {a : V → Bool} (ha : a ∉ R) :
    ∃ e : AffineEquation V, (∀ b ∈ R, e.Holds b) ∧ ¬e.Holds a := by
  classical
  let _ := Fintype.ofFinite V
  rcases R.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨⟨[], true⟩, by simp, by simp [AffineEquation.Holds]⟩
  let H : AddSubgroup (V → Bool) :=
    { carrier := {x | x + c ∈ R}
      zero_mem' := by simpa using hc
      add_mem' := fun {x y} hx hy => by
        simpa [show x + c + (y + c) + c = x + y + c + (c + c) by abel] using
          isPolymorphism_parity_iff.mp hR _ hx _ hy _ hc
      neg_mem' := fun {x} hx => by rwa [show -x = x from funext fun _ => Bool.neg_eq_id _] }
  let : Module (ZMod 2) (V → Bool) :=
    AddCommGroup.zmodModule (fun x => (two_nsmul x).trans (BitString.add_self x))
  let W := AddSubgroup.toZModSubmodule 2 H
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem (K := ZMod 2) (p := W)
    (show a + c ∉ W by simpa [W, H] using ha)
  have hbool : ∀ s t : ZMod 2, decide (s + t ≠ 0) = (decide (s ≠ 0) ^^ decide (t ≠ 0)) := by decide
  obtain ⟨S, hS⟩ := Cslib.BitString.exists_eq_parityOn_iff (f := fun x => decide (f x ≠ 0)) |>.mpr
    fun x y => by simpa only [map_add] using hbool (f x) (f y)
  have hholds (x : V → Bool) :
      AffineEquation.Holds ⟨S.toList, Cslib.parityOn S c⟩ x ↔ f (x + c) = 0 := by
    have h0 : ∀ s t : ZMod 2, (decide (s ≠ 0) = decide (t ≠ 0)) ↔ s + t = 0 := by decide
    simpa only [AffineEquation.Holds, Finset.sum_map_toList, ← Cslib.parityOn_eq_sum, ← hS,
      map_add] using h0 (f x) (f c)
  exact ⟨⟨S.toList, Cslib.parityOn S c⟩,
    fun b hb => (hholds b).mpr (LinearMap.mem_ker.mp
      (hker (show b + c ∈ W by simpa [W, H] using hb))),
    fun he => hf ((hholds a).mp he)⟩

/-- **Parity preservation iff affine definability.** Empty and nullary relations are included;
there are no auxiliary variables. The defining system is finite, with no claimed size bound. -/
theorem isPolymorphism_parity_iff_exists_affineSystem [Finite V] (R : Set (V → Bool)) :
    IsPolymorphism (Cslib.parity 3) R ↔
      ∃ F : AffineSystem V, ∀ a, a ∈ R ↔ F.Holds a := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨fun hR => ?_, fun ⟨F, hF⟩ => (Set.ext hF : R = {a | F.Holds a}) ▸ F.isPolymorphism_parity⟩
  choose e he hbad using fun a : {a : V → Bool // a ∉ R} =>
    exists_separating_affineEquation hR a.property
  refine ⟨(Finset.univ.toList : List {a // a ∉ R}).map e, fun a =>
    ⟨fun ha _ hq => (List.mem_map.mp hq).elim fun b ⟨_, hb⟩ => hb ▸ he b a ha,
     fun hF => by_contra fun ha => hbad ⟨a, ha⟩ (hF _ (List.mem_map.mpr ⟨⟨a, ha⟩, by simp, rfl⟩))⟩⟩

end Cslib.Logic.PL
