/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time association-list lookup

Provides `Turing.MultiTapeTM.ComputableInPolyTime.listLookup`, certifying `List.lookup` on a
computed key and framed association list for any lawful `BEq` key type with a readable encoding.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Looking up a key in an association list of framed key-value pairs is polynomial-time
computable whenever equality of keys is decided via an injective encoding `encK` and a
`LawfulBEq K` instance. -/
theorem listLookup {K V : Type} [BEq K] [LawfulBEq K]
    (encK : K ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : K × List (K × V) => p.2.lookup p.1)
      (encPair encK (encList (encPair encK encV))) (encOption encV) := by
  have heq : (fun p : K × List (K × V) => p.2.lookup p.1) =
      fun p : K × List (K × V) => (p.2.find? fun e => e.1 == p.1).map Prod.snd := by
    funext ⟨k, l⟩
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      by_cases heq' : kv.1 = k
      · subst heq'
        simp [List.lookup, List.find?]
      · have hb1 : (kv.1 == k) = false := beq_false_of_ne heq'
        have hb2 : (k == kv.1) = false := beq_false_of_ne (Ne.symm heq')
        simp [List.lookup, List.find?, hb1, hb2, ih]
  rw [heq]
  have hbeq : ComputableInPolyTime (fun p : (K × List (K × V)) × (K × V) => p.2.1 == p.1.1)
      (encPair (encPair encK (encList (encPair encK encV))) (encPair encK encV)) encBool := by
    have hfun : (fun p : (K × List (K × V)) × (K × V) => p.2.1 == p.1.1) =
        fun p => decide (encK p.2.1 = encK p.1.1) := by
      funext p
      exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, encK.injective.eq_iff])
    rw [hfun]
    exact decide_eq' (encoding_comp ((fst _ _).comp (snd _ _)))
      (encoding_comp ((fst _ _).comp (fst _ _)))
  have hfind := findWithInput (test := fun x e => e.1 == x.1)
    (snd encK (encList (encPair encK encV))) hbeq
  fun_prop

end Turing.MultiTapeTM.ComputableInPolyTime
