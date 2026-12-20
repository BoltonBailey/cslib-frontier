/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.TypeStar

/-!
# Finite-state transducers

A finite-state transducer reads its input once from left to right. In state `q`, on the symbol
`a`, it moves to state `(τ.step q a).1` and emits the word `(τ.step q a).2`; at the end of the
input it emits `τ.final q`. Every emitted word has length at most two.

`τ.toTM` runs a transducer as a Turing machine without work tapes, so every function computed by a
transducer is computable in linear time and zero space.

## Main definitions

* `Turing.MultiTapeTM.Transducer`: finite-state transducers.
* `Turing.MultiTapeTM.Transducer.run`: the word a transducer emits on a word.
* `Turing.MultiTapeTM.Transducer.toTM`: the transducer as a machine without work tapes.
* `Turing.MultiTapeTM.Transducer.dropPrefix`: skip a fixed number of initial symbols.

## Main results

* `Turing.MultiTapeTM.Transducer.computesInTimeAndSpace_toTM`: `τ.toTM` emits `τ.run τ.q₀ w` on
  `w` within `2 * w.length + 3` steps and zero space.
* `Turing.MultiTapeTM.Transducer.computableInTimeAndSpace`: a function computed by a transducer
  with finitely many states is computable in linear time and zero space.
-/

namespace Turing.MultiTapeTM

namespace Transducer

/-- Skip a fixed number of initial symbols, then copy the remaining input. -/
@[expose] public def dropPrefix {Symbol : Type} (n : ℕ) : Transducer Symbol (Fin (n + 1)) where
  q₀ := Fin.last n
  step q b := if q.val = 0 then (q, [b]) else (⟨q.val - 1, (Nat.sub_le _ _).trans_lt q.isLt⟩, [])
  final _ := []
  length_step_le q b := by split <;> simp
  length_final_le _ := by simp

/-- The state records the number of initial symbols that remain to be skipped. -/
public theorem run_dropPrefix {Symbol : Type} {n : ℕ} (q : Fin (n + 1)) (word : List Symbol) :
    (dropPrefix n).run q word = word.drop q.val := by
  induction word generalizing q with
  | nil => simp [dropPrefix]
  | cons b tail ih =>
    rw [Transducer.run]
    by_cases h : q.val = 0
    · have hstep : (dropPrefix n).step q b = (q, [b]) := ite_eq_left h
      rw [hstep]
      simp only [ih, h, List.drop_zero, List.singleton_append]
    · let q' : Fin (n + 1) := ⟨q.val - 1, (Nat.sub_le _ _).trans_lt q.isLt⟩
      have hstep : (dropPrefix n).step q b = (q', []) := ite_eq_right h
      rw [hstep]
      simp only [List.nil_append, ih]
      calc
        tail.drop q'.val = (b :: tail).drop (q'.val + 1) := rfl
        _ = (b :: tail).drop q.val := by
          congr 1
          have : 0 < q.val := Nat.pos_of_ne_zero h
          dsimp only [q']
          omega

/-- A finite-state transducer computes in linear time with zero workspace.
The machine is the existing transducer followed by input rewind. -/
public theorem computableInTimeAndSpace {Q : Type} [Finite Q] (τ : Transducer Bool Q)
    {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (hf : ∀ a, encOut (f a) = τ.run τ.q₀ (encIn a)) :
    ComputableInTimeAndSpace f encIn encOut (fun a => 4 * (encIn a).length + 8)
      (fun _ => 0) :=
  ⟨0, _, inferInstance, τ.toTM.seq (rewindInput Bool), fun a =>
    hf a ▸ τ.computesInTimeAndSpace_rewound (encIn a)⟩

end Transducer

end Turing.MultiTapeTM
