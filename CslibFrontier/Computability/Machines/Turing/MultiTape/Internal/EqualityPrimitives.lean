/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeComposition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeClosure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.WordEquality
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import Mathlib.Tactic.Linarith
import CslibFrontier.Tactic.EncLen

/-! # Direct word equality at the original resource bounds

Plain word leaves feed a reachable-prefix fold. Both encoded inputs are charged, with the
original product time bound and linear workspace bound; no higher tidy calculus is imported.
-/

public section
namespace Turing.MultiTapeTM
namespace ComputableInDegree

/-- A step of comparing words. -/
public theorem eqWordsStep : ComputableInDegree (fun q : (List Bool × Bool) × Bool =>
    EqWords.step q.1 q.2) (encProd (encProd encBits encBool) encBool) (encProd encBits encBool)
    1 1 := by
  -- the rest of the second word, and the facts it is compared by
  have hq := fst (encProd encBits encBool) encBool
  have hrest := (fst encBits encBool).comp hq
  have hlast := (Internal.DecoderWords.bool_degree.comp hrest).pair
    (snd (encProd encBits encBool) encBool) (enc := encProd encBool encBool)
  have hempty := Internal.DecoderWords.empty_degree.comp hrest
  have hfacts := ((snd encBits encBool).comp hq).prod (hempty.prod hlast)
  exact ((Internal.DecoderWords.tail_degree.comp hrest).prod
    ((of_finite (encIn := encProd encBool (encProd encBool (encProd encBool encBool)))
      (encMid := encBool) fun t : Bool × Bool × Bool × Bool =>
        t.1 && !t.2.1 && (t.2.2.1 == t.2.2.2)).comp hfacts)).mono

/-- The result of comparing words, from the state after the last step. -/
public theorem eqWordsResult :
    ComputableInDegree (fun s : List Bool × Bool => s.2 && s.1.isEmpty)
      (encProd encBits encBool) encBool 1 0 :=
  ((of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    fun t : Bool × Bool => t.1 && t.2).comp ((snd encBits encBool).prod
      (Internal.DecoderWords.empty_degree.comp (fst encBits encBool)))).mono

end ComputableInDegree

namespace ComputableInOWithOutput

/-- Equality of words, within the length of the first word times the length of both, and linear
space. -/
public theorem eqWords :
    ComputableInOWithOutput (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encProd encBits encBits) encBool
      (fun p => (p.1.length + 1) * (p.1.length + p.2.length + 1))
      fun p => p.1.length + p.2.length + 1 := by
  have hfold := foldl (encA := encBool) (encL := encBits) (encB := encProd encBits encBool)
    (fst encBits encBits) ((snd encBits encBits).prod (const true))
    (ComputableInDegree.inO_one ComputableInDegree.eqWordsStep)
    (R := fun p => 4 * (encProd encBits encBits p).length + 8)
    (Q := fun p => 4 * (encProd encBits encBits p).length + 8)
    (B := fun p => 4 * (encProd encBits encBits p).length + 8)
    (fun p i hi => by
      have := EqWords.foldl_fst (p.1.take i) p.2 true
      simp only [length_encProd, encBits_apply, encBool_apply, List.length_singleton]
      rw [this, List.length_drop]
      omega)
    (fun p i hi => by
      have := EqWords.foldl_fst (p.1.take i) p.2 true
      simp only [length_encProd, encBits_apply, encBool_apply, List.length_singleton]
      rw [this, List.length_drop]
      omega)
    (fun p i hi => by
      have := EqWords.foldl_fst (p.1.take i) p.2 true
      simp only [length_encProd, encBits_apply, encBool_apply, List.length_singleton]
      rw [this, List.length_drop]
      omega)
  refine (((ComputableInDegree.inO_one ComputableInDegree.eqWordsResult).comp_linear
    hfold).mono 64 (fun p => ?_) fun p => ?_).of_enc_eq fun p => ?_
  · simp only [length_encProd, encBits_apply]
    nlinarith
  · enc_len
  · simpa using congrArg encBool (EqWords.foldl_result p.1 p.2 true).symm

/-- Equality, for any encoding. -/
public theorem eq {α : Type*} [DecidableEq α] (enc : α ↪ List Bool) :
    ComputableInOWithOutput (fun p : α × α => decide (p.1 = p.2)) (encProd enc enc) encBool
      (fun p => ((enc p.1).length + 1) * ((enc p.1).length + (enc p.2).length + 1))
      fun p => (encProd enc enc p).length := by
  refine ((eqWords.comp (of_linear (.of_eq (f := fun p : α × α => (enc p.1, enc p.2))
    (encIn := encProd enc enc) (encMid := encProd encBits encBits) fun _ => rfl))).mono 4
    (fun p => ?_) fun p => ?_).of_enc_eq fun p => ?_
  · simp only [length_encProd]
    nlinarith
  · enc_len
  · simp [enc.injective.eq_iff]

end ComputableInOWithOutput
end Turing.MultiTapeTM

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Compare computed values for equality, inferring their common encoding from the arguments. -/
@[fun_prop]
theorem decide_eq' {α : Type*}
    {β : Type*}
    {encA : α ↪ List Bool}
    {encB : β ↪ List Bool}
    [_inst4 : DecidableEq β]
    {left : α → β}
    {right : α → β}
    (hleft : ComputableInPolyTime left encA encB)
    (hright : ComputableInPolyTime right encA encB) :
    ComputableInPolyTime
  (fun (x : α) => Decidable.decide (left x = right x)) encA encBool := by
  have heq := (ComputableInOWithOutput.eq encB).computableInPolyTime
    (.of_forall_le 1 2 fun p => by simp only [length_encProd]; nlinarith) .self
  exact heq.comp (hleft.prod hright)

/-- Lawful Boolean equality compares computed values through their common encoding. -/
@[fun_prop]
theorem beq {α β : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    [BEq β] [LawfulBEq β] {left right : α → β}
    (hleft : ComputableInPolyTime left encA encB)
    (hright : ComputableInPolyTime right encA encB) :
    ComputableInPolyTime (fun x => left x == right x) encA encBool := by
  classical
  simpa only [beq_eq_decide] using hleft.decide_eq' hright

end Turing.MultiTapeTM.ComputableInPolyTime
