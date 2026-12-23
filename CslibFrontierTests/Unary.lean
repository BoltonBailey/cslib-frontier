/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.UnaryPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer.Copy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderWordMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.UnaryCursorRead

/-! Unary arithmetic/frontend `fun_prop` regressions, bounded unary cursor reads, word/bit-length
transducers, copying-state transducers, and unary-prefix circuit verifiers. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Unary

section ArithmeticFrontends

open Turing.MultiTapeTM

set_option maxHeartbeats 200000 in
-- Configured-search positive and missing-operand controls for `+`, `-`, `*` in unary.
example {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (_hleft : ComputableInPolyTime left input encUnary)
    (_hright : ComputableInPolyTime right input encUnary) :
    ComputableInPolyTime (fun a => left a + right a) input encUnary ∧
    ComputableInPolyTime (fun a => left a - right a) input encUnary ∧
    ComputableInPolyTime (fun a => left a * right a) input encUnary := by
  refine ⟨?_, ?_, ?_⟩
  · fail_if_success (clear _hleft; fun_prop (maxSteps := 256))
    fail_if_success (clear _hright; fun_prop (maxSteps := 256))
    fun_prop (maxSteps := 256)
  · fail_if_success (clear _hleft; fun_prop (maxSteps := 256))
    fail_if_success (clear _hright; fun_prop (maxSteps := 256))
    fun_prop (maxSteps := 256)
  · fail_if_success (clear _hleft; fun_prop (maxSteps := 256))
    fail_if_success (clear _hright; fun_prop (maxSteps := 256))
    fun_prop (maxSteps := 256)

-- Computed unary counts exercise subtraction, comparison, and raw-word access together.
example {α : Type} {enc : α ↪ List Bool} {word : α → List Bool} {n k : α → ℕ}
    (hw : ComputableInPolyTime word enc encBits)
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a =>
      (word a).getD (n a - k a) true && decide (n a ≤ k a)) enc encBool := by
  have hsub := ComputableInPolyTime.unary_sub.comp (hn.prod hk)
  exact ComputableInPolyTime.bool_and.comp
    (((ComputableInPolyTime.bitsGetD true).comp (hw.prod hsub)).prod
      (ComputableInPolyTime.unary_le' hn hk))

example : ([] : List Bool).getD (0 - 3) true = true ∧
    ([false] : List Bool).getD (5 - 1) true = true ∧
    ([true] : List Bool).getD (1 - 3) false = true := ⟨rfl, rfl, rfl⟩

-- Raw-word and binary bit-length reuse the zero-workspace decoder leaf.
example {α : Type} {input : α ↪ List Bool} {word : α → List Bool} {n : α → ℕ}
    (hw : ComputableInPolyTime word input encBits)
    (hn : ComputableInPolyTime n input encNat) :
    ComputableInPolyTime (fun a => (word a).length) input encUnary ∧
    ComputableInPolyTime (fun a => (n a).size) input encUnary := by
  refine ⟨?_, ?_⟩
  · fail_if_success (clear hw; fun_prop)
    fun_prop
  · fail_if_success (clear hn; fun_prop)
    fun_prop

example : Internal.DecoderWords.unaryLengthT.run () [] = [] ∧
    Internal.DecoderWords.unaryLengthT.run () [false, true, false] = [true, true, true] ∧
    Nat.size 0 = 0 := ⟨rfl, rfl, rfl⟩

example (w : List Bool) : Internal.DecoderWords.unaryLengthT.toTM.ComputesInTimeAndSpace
    w (List.replicate w.length true) (2 * w.length + 3) 0 := by
  simpa only [show Internal.DecoderWords.unaryLengthT.q₀ = () from rfl,
    Internal.DecoderWords.unaryLengthT_run] using
      Internal.DecoderWords.unaryLengthT.computesInTimeAndSpace_toTM w

example : (encUnary ((2 ^ 128).size)).length = 129 := by
  simp only [encUnary_apply, List.length_replicate, Nat.size_pow]

-- Non-Boolean copying transducer and necessity of empty final output.
private def copier (suffix : List (Fin 3)) (h : suffix.length ≤ 2) : Transducer (Fin 3) Unit where
  q₀ := ()
  step q a := (q, [a])
  final _ := suffix
  length_step_le _ _ := by simp
  length_final_le _ := h

example (w : List (Fin 3)) : (copier [] (by decide)).run () w = w :=
  Transducer.run_eq_self _ () (fun _ => rfl) rfl w

example : (copier [2] (by decide)).run () [0, 1] = [0, 1, 2] ∧
    (copier [2] (by decide)).run () ([] : List (Fin 3)) ≠ [] := by decide

end ArithmeticFrontends

section CursorRead

open Turing Turing.MultiTapeTM Turing.MultiTapeMachine

private noncomputable def observe (suffix : List Bool) (cap steps : ℕ) :=
  let input := true :: false :: suffix
  let cfg := wordsCfgAt input ⟨2, by simp [input]⟩ (some unaryCursorRead.toTM.q₀)
    (fun _ => List.replicate cap true) [false]
  let final := unaryCursorRead.toTM.runFrom cfg steps
  (final.state, final.inputPos.val, final.workTapePos 0, final.output)

private theorem observe_some (a cap : ℕ) :
    observe (List.replicate (2 * a) true ++ [false]) cap (4 * min a cap + 4) =
      (none, 2, 0, false :: true :: List.replicate (min a cap) true) := by
  let input := true :: false :: (List.replicate (2 * a) true ++ [false])
  let p : Fin (input.length + 2) := ⟨2, by simp [input]⟩
  obtain ⟨q, ws, e, hrun, ⟨rfl, rfl, rfl⟩, _⟩ :=
    transformsTapesAt_unaryCursorRead [true] [] a cap input p (fun _ => List.replicate cap true)
      [false] ⟨rfl, rfl, rfl⟩
  dsimp only [observe]
  rw [hrun]
  rfl

example : observe (List.replicate 100 true ++ [false]) 2 12 =
    (none, 2, 0, [false, true, true, true]) ∧
    observe [true, true, false] 0 4 = (none, 2, 0, [false, true]) ∧
    observe [false] 3 4 = (none, 2, 0, [false, true]) :=
  ⟨observe_some 50 2, observe_some 1 0, observe_some 0 3⟩

example : observe [] 3 2 = (none, 2, 0, [false]) := by
  obtain ⟨q, ws, e, hrun, ⟨rfl, rfl, rfl⟩, _⟩ :=
    transformsTapesAt_unaryCursorRead_end [true] [true, false] ⟨2, by decide⟩
      (fun _ => List.replicate 3 true) [false] ⟨rfl, rfl⟩
  dsimp only [observe]
  rw [hrun]
  rfl

end CursorRead

section PrefixCircuit

open Cslib.Circuits Cslib.Circuits.Boolean.UnaryPrefix

private def ChecksPrefixes (n s : ℕ)
    (c : Circuit (fullSignature 2 Bool) (n + (s * (n + 2) + (s + 1) * (n + 1))) 1) : Prop :=
  ∀ (x : Cslib.BitString n) (f : Fin s → Option (Fin (n + 1))),
    (((∃ mark, c.eval fullInterpretation (pack x f mark) 0 = true) →
      (List.ofFn f).flatMap emit <+: List.ofFn x) ∧
    ((List.ofFn f).flatMap emit <+: List.ofFn x →
      ∃! mark, c.eval fullInterpretation (pack x f mark) 0 = true)) ∧
    ∀ mark, c.eval fullInterpretation (pack x f mark) 0 = true ↔
      ∃ e : Fin (s + 1) → Fin (n + 1),
        (e 0 = 0 ∧ ∀ i,
          (e i.succ).val = (e i.castSucc).val + (emit (f i)).length ∧
          emit (f i) <+: (List.ofFn x).drop (e i.castSucc).val) ∧
        ∀ i j, mark i j = true ↔ j = e i

example : ∃ c : Circuit (fullSignature 2 Bool) 13 1, ChecksPrefixes 1 2 c ∧
    c.eval fullInterpretation
      (pack (n := 1) (s := 2) (fun _ => false)
        (fun i => if i = 0 then none else some 0)
        (fun i j => decide (j = if i = 2 then 1 else 0))) 0 = true := by
  obtain ⟨c, _, hc⟩ := exists_packed_verifier 1 2
  refine ⟨c, hc, ((hc _ _).2 _).mpr ⟨fun i => if i = 2 then 1 else 0, ?_, ?_⟩⟩
  · decide
  · simp

example : ∃ c : Circuit (fullSignature 2 Bool) 8 1, ChecksPrefixes 1 1 c ∧
    (∀ mark, c.eval fullInterpretation
      (pack (n := 1) (s := 1) (fun _ => true) (fun _ => some 0) mark) 0 = false) ∧
    (∀ mark, c.eval fullInterpretation
      (pack (n := 1) (s := 1) (fun _ => true) (fun _ => some 1) mark) 0 = false) := by
  obtain ⟨c, _, hc⟩ := exists_packed_verifier 1 1
  refine ⟨c, hc, fun mark => Bool.eq_false_iff.mpr fun h =>
      (by decide : ¬ [false] <+: [true]) ((hc _ _).1.1 ⟨mark, h⟩),
    fun mark => Bool.eq_false_iff.mpr fun h =>
      (by decide : ¬ [true, false] <+: [true]) ((hc _ _).1.1 ⟨mark, h⟩)⟩

example : ∃ c : Circuit (fullSignature 2 Bool) 2 1,
    ∀ x : Cslib.BitString 2, c.eval fullInterpretation x 0 = true ↔
      ∀ j, x j = true ↔ j = 0 := by
  let W : Wires 1 0 2 := ⟨fun _ => 0, Fin.elim0, fun _ j => j⟩
  obtain ⟨c, _, hc⟩ := exists_verifier W
  refine ⟨c, fun x => (hc x Fin.elim0 (fun i => i.elim0)).trans ?_⟩
  constructor
  · rintro ⟨e, he, hm⟩ j
    exact (hm 0 j).trans (by rw [he.1])
  · intro hx
    exact ⟨fun _ => 0, ⟨rfl, fun i => i.elim0⟩, fun _ j => hx j⟩

example : ∃ c : Circuit (fullSignature 2 Bool) 4 1, ChecksPrefixes 0 1 c ∧
    c.eval fullInterpretation
      (pack (n := 0) (s := 1) Fin.elim0 (fun _ => none) (fun _ _ => true)) 0 = true := by
  obtain ⟨c, _, hc⟩ := exists_packed_verifier 0 1
  refine ⟨c, hc, ((hc _ _).2 _).mpr ⟨fun _ => 0, ?_, ?_⟩⟩ <;> decide

end PrefixCircuit

end CslibFrontierTests.Unary
