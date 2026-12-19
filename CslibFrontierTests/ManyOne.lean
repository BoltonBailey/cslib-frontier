/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Reduction.ManyOne

/-! # Many-one reduction regression tests and restricted-axiom guards -/

set_option linter.privateModule false
-- Restricted-axiom `#print axioms` guards in this test module.
set_option linter.hashCommand false

namespace CslibFrontierTests.ManyOne

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Regression test: the admissibility goal of an anonymous constructor is
`ComputableInPolyTime f encA encB` itself, not a beta-redex, so `fun_prop` proves it with no
`beta_reduce`. -/
example : PolyTimeReducible encBits encBits {w : List Bool | w.tail.headD false = true}
    {w | w.headD false = true} :=
  ⟨List.tail, by guard_target =ₛ ComputableInPolyTime List.tail encBits encBits; fun_prop,
    fun _ => Iff.rfl⟩

/-- Regression test: the admissibility goal of an anonymous constructor is
`ComputableInLogSpace f encA encA` itself, not a beta-redex. -/
example {α : Type} {encA : α ↪ List Bool} {A : Set α} : LogSpaceReducible encA encA A A :=
  ⟨fun a => a, by guard_target =ₛ ComputableInLogSpace (fun a => a) encA encA; exact .id,
    fun _ => Iff.rfl⟩

-- Concrete Bool flip reduction composed with its complement.
private theorem flip : ManyOneReducibleBy (fun _ => True)
    {b : Bool | b = false} {b : Bool | b = true} :=
  ⟨Bool.not, trivial, fun b => by cases b <;> simp⟩

example : ManyOneReducibleBy (fun _ => True) {b : Bool | b = false} {b : Bool | b = false} := by
  have back : ManyOneReducibleBy (fun _ => True)
      {b : Bool | b = true} {b : Bool | b = false} := by
    have hfalse : ({b : Bool | b = false}ᶜ : Set Bool) = {b : Bool | b = true} := by
      ext b; cases b <;> simp
    have htrue : ({b : Bool | b = true}ᶜ : Set Bool) = {b : Bool | b = false} := by
      ext b; cases b <;> simp
    simpa only [hfalse, htrue] using flip.compl
  exact flip.trans (fun _ _ _ _ => trivial) back

private def liftedBits : ULift.{1} (List Bool) ↪ List Bool :=
  ⟨ULift.down, fun _ _ h => ULift.ext h⟩

/-- Concrete `Type 1` completeness witness: non-empty words starting with `true` are `P`-complete
under polynomial-time many-one reductions, exercising universe-polymorphic `CompleteUnder`. -/
example : CompleteUnder (fun enc => PolyTimeReducible enc liftedBits) (@P.{1}) liftedBits
    {w | w.down.headD false = true} := by
  have hhead : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := by
    fun_prop
  refine ⟨⟨fun w => w.down.headD false, hhead.comp (ComputableInPolyTime.of_eq fun _ => rfl),
    fun _ => Iff.rfl⟩, fun _ enc A ⟨f, hf, hA⟩ => ?_⟩
  exact ⟨fun a => ULift.up [f a], hf.of_enc_eq fun _ => rfl, fun a => by simpa using hA a⟩

/-- `PolyTimeHard.trans` transfers hardness of a `Type`-pinned class (`L`) across target universes
(`Type 0 → Type 1`). -/
example {A : Set (List Bool)} (hA : PolyTimeHard @L encBits A) :
    PolyTimeHard @L liftedBits (ULift.down ⁻¹' A) :=
  hA.trans ⟨ULift.up, ComputableInPolyTime.of_eq fun _ => rfl, fun _ => Iff.rfl⟩

/-- `SigmaPHard.trans`, `PiPHard.trans`, and `PHHard.trans` transfer hardness across universes
(`Type 0 → Type 1`). -/
example {k : ℕ} {A : Set (List Bool)} :
    (SigmaPHard k encBits A → SigmaPHard k liftedBits (ULift.down ⁻¹' A)) ∧
    (PiPHard k encBits A → PiPHard k liftedBits (ULift.down ⁻¹' A)) ∧
    (PHHard encBits A → PHHard liftedBits (ULift.down ⁻¹' A)) :=
  let red : PolyTimeReducible encBits liftedBits A (ULift.down ⁻¹' A) :=
    ⟨ULift.up, ComputableInPolyTime.of_eq fun _ => rfl, fun _ => Iff.rfl⟩
  ⟨fun h => h.trans red, fun h => h.trans red, fun h => h.trans red⟩

/-- `NPHard.reduce` applies `NP`-hardness to higher-universe `NP` problems, and `NPComplete`
supports `Type 1` targets directly. -/
example {B : Set (ULift.{1} (List Bool))} {A : Set (ULift.{1} (List Bool))} :
    (NPHard liftedBits B → A ∈ NP liftedBits → PolyTimeReducible liftedBits liftedBits A B) ∧
    (NPComplete liftedBits B → coNPComplete liftedBits Bᶜ) :=
  ⟨fun hB hA => hB.reduce hA, fun hB => hB.compl⟩

/-! ### Restricted-axiom guards -/

/--
info: 'Cslib.Complexity.ManyOneReducibleBy.refl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.ManyOneReducibleBy.refl

/--
info: 'Cslib.Complexity.ManyOneReducibleBy.trans' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.ManyOneReducibleBy.trans

/--
info: 'Cslib.Complexity.ManyOneReducibleBy.mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.ManyOneReducibleBy.mono

/--
info: 'Cslib.Complexity.ManyOneReducibleBy.compl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.ManyOneReducibleBy.compl

/--
info: 'Cslib.Complexity.ManyOneReducibleBy.lift' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.ManyOneReducibleBy.lift

/--
info: 'Cslib.Complexity.HardUnder.mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.HardUnder.mono

/--
info: 'Cslib.Complexity.HardUnder.trans' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.HardUnder.trans

/--
info: 'Cslib.Complexity.CompleteUnder.mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.CompleteUnder.mono

end CslibFrontierTests.ManyOne
