/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.ZMod.Basic

/-!
# Bounded fan-out by chains of copy gates

Put the uses of each label in a chain. A copy gate supplies the original input pin at its
position and the next copy gate, if any. Its second input is ignored and can use a private
free label. This allocates two new labels per original input pin.

The extension law applies to simultaneous gate equations, including cyclic wiring. It is the
semantic fan-out normalization step for the wrapped de Bruijn circuit reduction under #8457.

## Main results

* `Cslib.exists_boundedFanOut_gateEquations`: at most five times the original number of
  labels suffice for an injective port assignment preserving the original gate equations.
-/

public section

namespace Cslib

open Cslib.ForMathlib.Equiv (sigmaFinFiberEquiv apply_sigmaFinFiberEquiv)

universe u

/-- A system of two-input Boolean gate equations admits a port assignment with at most two
uses of each label. An input pin of an enabled gate consumes one supplying port. Every old
assignment extends to the new equations exactly when it satisfies the old ones. At most two
new labels are needed per old input pin. -/
theorem exists_boundedFanOut_gateEquations {α : Type u} [Finite α]
    (gate : α → Option (Bool → Bool → Bool))
    (source : ({g // (gate g).isSome} × ZMod 2) → α) :
    ∃ (β : Type u) (_ : Finite β) (old : α ↪ β)
      (gate' : β → Option (Bool → Bool → Bool))
      (supply : ({g // (gate' g).isSome} × ZMod 2) ↪ (β × ZMod 2)),
      Nat.card β ≤ 5 * Nat.card α ∧ ∀ val : α → Bool,
        (∃ val' : β → Bool, (∀ a, val' (old a) = val a) ∧
          ∀ a f (hf : gate' a = some f), val' a =
            f (val' (supply (⟨a, by simp [hf]⟩, 0)).1) (val' (supply (⟨a, by simp [hf]⟩, 1)).1)) ↔
        ∀ a f (hf : gate a = some f), val a =
          f (val (source (⟨a, by simp [hf]⟩, 0))) (val (source (⟨a, by simp [hf]⟩, 1))) := by
  classical
  let Port := {g : α // (gate g).isSome} × ZMod 2
  let count (a : α) := Nat.card {p : Port // source p = a}
  let Rank := Σ a, Fin (count a)
  let rank : Port ≃ Rank := (sigmaFinFiberEquiv source).symm
  let : Finite Rank := Finite.of_injective rank.symm rank.symm.injective
  let Label := α ⊕ (Rank × Bool)
  let : Finite Label := inferInstanceAs (Finite (α ⊕ (Rank × Bool)))
  let old : α ↪ Label := ⟨Sum.inl, Sum.inl_injective⟩
  let copy (r : Rank) : Label := .inr (r, false)
  let spare (r : Rank) : Label := .inr (r, true)
  let gate' : Label → Option (Bool → Bool → Bool) :=
    Sum.elim gate fun p => if p.2 then none else some (fun a _ => a)
  let previous := fiberPredecessor source
  let previousPort (q : α ⊕ Rank) : Label × ZMod 2 :=
    q.elim (fun a => (old a, 0)) (fun s => (copy s, 1))
  let read := previousPort ∘ previous
  let feed : Port ⊕ (Rank × ZMod 2) → Label × ZMod 2 :=
    Sum.elim (fun p => (copy (rank p), 0))
      (fun p => if p.2 = 0 then read p.1 else (spare p.1, 0))
  have hread : Function.Injective read := by
    have hp : Function.Injective previousPort := by
      refine Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩
      · intro a b h
        exact old.injective (congrArg Prod.fst h)
      · intro r s h
        exact congrArg Prod.fst (Sum.inr.inj (congrArg Prod.fst h))
      · intro a r h
        nomatch (congrArg Prod.fst h : (Sum.inl a : Label) = Sum.inr (r, false))
    exact hp.comp (fiberPredecessor_injective source)
  have hread_spare (r s : Rank) : read r ≠ (spare s, 0) := by
    cases he : previous r <;> simp [read, previousPort, he, old, copy, spare]
  have hfeed : Function.Injective feed := by
    refine Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩
    · intro p q h
      exact rank.injective (congrArg Prod.fst (Sum.inr.inj (congrArg Prod.fst h)))
    · rintro ⟨r, i⟩ ⟨s, j⟩ h
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst i j
        exact congrArg (fun r => (r, 0)) (hread h)
      · exact (hread_spare r s (by simpa only [hi, ite_true, ite_eq_right hj] using h)).elim
      · exact (hread_spare s r (by simpa only [hj, ite_true, ite_eq_right hi] using h.symm)).elim
      · have he : (spare r, (0 : ZMod 2)) = (spare s, 0) := by
          simpa only [ite_eq_right hi, ite_eq_right hj] using h
        have hr : r = s := congrArg Prod.fst (Sum.inr.inj (congrArg Prod.fst he))
        exact Prod.ext hr ((ZMod.eq_one_of_ne_zero hi).trans (ZMod.eq_one_of_ne_zero hj).symm)
    · rintro p ⟨s, j⟩ h
      by_cases hj : j = 0
      · cases he : previous s <;> simp [hj, read, previousPort, he, old, copy] at h
      · have he : (copy (rank p), (0 : ZMod 2)) = (spare s, 0) := by
          simpa only [ite_eq_right hj] using h
        exact Bool.false_ne_true (congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst he)))
  let key : ({g : Label // (gate' g).isSome} × ZMod 2) → Port ⊕ (Rank × ZMod 2)
    | (⟨.inl a, ha⟩, b) => .inl (⟨a, ha⟩, b)
    | (⟨.inr (r, false), _⟩, b) => .inr (r, b)
    | (⟨.inr (_, true), h⟩, _) => False.elim (Bool.false_ne_true h)
  let unkey : Port ⊕ (Rank × ZMod 2) → ({g : Label // (gate' g).isSome} × ZMod 2)
    | .inl (a, b) => (⟨old a, a.property⟩, b)
    | .inr (r, b) => (⟨copy r, rfl⟩, b)
  have hkey : Function.LeftInverse unkey key := by
    rintro ⟨⟨a | ⟨r, b⟩, ha⟩, i⟩
    · rfl
    · cases b
      · rfl
      · exact (Bool.false_ne_true ha).elim
  let supply : ({g : Label // (gate' g).isSome} × ZMod 2) ↪ (Label × ZMod 2) :=
    ⟨feed ∘ key, hfeed.comp hkey.injective⟩
  refine ⟨Label, inferInstance, old, gate', supply, ?_, fun val => ?_⟩
  · have hp := Nat.card_le_card_of_injective (Subtype.val (p := fun a => (gate a).isSome))
      Subtype.val_injective
    simp only [Label, Nat.card_sum, Nat.card_prod, ← Nat.card_congr rank, Port,
      Nat.card_zmod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    omega
  · have hcopyGate (r : Rank) : gate' (copy r) = some (fun a _ => a) := rfl
    have hrank (p : Port) : (rank p).1 = source p := by
      simpa only [rank, Equiv.apply_symm_apply] using (apply_sigmaFinFiberEquiv source
        (rank p)).symm
    have hreadCopy (r : Rank) : (supply (⟨copy r, by simp [hcopyGate]⟩, 0)).1 = (read r).1 := by
      simp [supply, key, feed, copy]
    constructor
    · rintro ⟨val', hold, equations⟩
      have hcopyVal (r : Rank) : val' (copy r) = val r.1 := by
        refine eq_fiberValue_of_eq_predecessor source val (val' ∘ copy) (fun s => ?_) r
        change val' (copy s) = (previous s).elim val (val' ∘ copy)
        rw [equations _ _ (hcopyGate s), hreadCopy]
        cases hp : previous s with
        | inl a =>
          simpa only [read, previousPort, Function.comp_apply, hp, Sum.elim_inl] using hold a
        | inr s' => simp only [read, previousPort, Function.comp_apply, hp, Sum.elim_inr]
      intro a f hf
      have h := equations (old a) f (show gate' (old a) = some f from hf)
      rw [hold] at h
      change val a = f (val' (copy (rank (⟨a, by simp [hf]⟩, 0))))
        (val' (copy (rank (⟨a, by simp [hf]⟩, 1)))) at h
      rw [hcopyVal, hcopyVal, hrank, hrank] at h
      exact h
    · intro equations
      let val' : Label → Bool := Sum.elim val fun p => val p.1.1
      refine ⟨val', fun _ => rfl, ?_⟩
      rintro (a | ⟨r, b⟩) f hf
      · have hf' : gate a = some f := hf
        have ha : (gate a).isSome := by simp [hf']
        change val a = f (val (rank (⟨a, ha⟩, 0)).1) (val (rank (⟨a, ha⟩, 1)).1)
        rw [hrank, hrank]
        exact equations a f hf'
      · cases b
        · have he : (fun a _ => a) = f := Option.some.inj hf
          subst f
          change val' (copy r) = val' (supply (⟨copy r, by simp [hcopyGate]⟩, 0)).1
          rw [hreadCopy]
          obtain ⟨a, ⟨i, hi⟩⟩ := r
          cases i <;> rfl
        · cases hf

/-- Two binary AND gates share one input at all four pins. The same bounded-fan-out equations
allow an all-true assignment and disallow setting either AND output to false. -/
private example :
    ∃ (β : Type) (_ : Finite β) (old : Fin 3 ↪ β)
      (gate : β → Option (Bool → Bool → Bool))
      (supply : ({g // (gate g).isSome} × ZMod 2) ↪ (β × ZMod 2)),
      let admits (val : Fin 3 → Bool) := ∃ val' : β → Bool,
        (∀ a, val' (old a) = val a) ∧
        ∀ a f (hf : gate a = some f), val' a =
          f (val' (supply (⟨a, by simp [hf]⟩, 0)).1) (val' (supply (⟨a, by simp [hf]⟩, 1)).1)
      admits (fun _ => true) ∧ ¬ admits (fun a => decide (a = 0)) := by
  let gate (a : Fin 3) : Option (Bool → Bool → Bool) := if a = 0 then none else some (· && ·)
  obtain ⟨β, hfinite, old, gate', supply, _, hext⟩ :=
    exists_boundedFanOut_gateEquations gate (fun _ => 0)
  refine ⟨β, hfinite, old, gate', supply, (hext _).mpr ?_, fun h => ?_⟩
  · intro a f hf
    have ha : a ≠ 0 := fun ha => by simp [gate, ha] at hf
    have he : (· && ·) = f := Option.some.inj (by simpa [gate, ha] using hf)
    subst f
    rfl
  · have hbad := (hext _).mp h 1 (· && ·) (by simp [gate])
    exact Bool.false_ne_true hbad

end Cslib
