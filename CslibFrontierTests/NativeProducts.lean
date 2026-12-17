/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Mathlib.Algebra.BigOperators.Fin

/-!
# Native tuple and retained-input option clients

Tests include empty dimensions and payload types, repeated gathering indices, stored updates,
arbitrary component bounds, and a concrete option client using both input and payload.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace CslibFrontierTests.NativeProducts

-- Empty dimensions and payload types, repeated gathering indices, stored updates, arbitrary
-- component bounds, and read-after-update composition.
example (empty : Empty ↪ List Bool) {f : ℕ → Fin 2 → ℕ} {T S : Fin 2 → ℕ → ℕ}
    (h : ∀ i, ComputableInOWithOutput (fun n => f n i) encUnary encUnary (T i) (S i)) :
    ComputableInOWithOutput (fun _ : ℕ => fun i : Fin 0 => Fin.elim0 i) encUnary (encPi empty)
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) ∧
    ComputableInOWithOutput (fun v : Fin 1 → Empty => v 0) (encPi empty) empty
      (fun v => (encPi empty v).length) (fun v => (encPi empty v).length) ∧
    ComputableInOWithOutput (fun v : Fin 2 → ℕ => fun _ : Fin 3 => v 1)
      (encPi encUnary) (encPi encUnary)
      (fun v => (encPi encUnary v).length) (fun v => (encPi encUnary v).length) ∧
    ComputableInOWithOutput (fun _v : Fin 2 → ℕ => fun i : Fin 0 => Fin.elim0 i)
      (encPi encUnary) (encPi encUnary)
      (fun v => (encPi encUnary v).length) (fun v => (encPi encUnary v).length) ∧
    ComputableInOWithOutput (fun p : (Fin 2 → ℕ) × ℕ => Function.update p.1 1 p.2)
      (encProd (encPi encUnary) encUnary) (encPi encUnary)
      (fun p => (encProd (encPi encUnary) encUnary p).length)
      (fun p => (encProd (encPi encUnary) encUnary p).length) ∧
    ComputableInOWithOutput f encUnary (encPi encUnary)
      (fun n => (encUnary n).length + ∑ i, T i n)
      (fun n => (encUnary n).length + ∑ i, S i n) ∧
    ComputableInOWithOutput (fun n : ℕ => fun _ : Fin 2 => n) encUnary (encPi encUnary)
      (fun n => 3 * (encUnary n).length) (fun n => 3 * (encUnary n).length) ∧
    ComputableInOWithOutput
      (fun p : (Fin 2 → ℕ) × ℕ => Function.update p.1 1 p.2 1)
      (encProd (encPi encUnary) encUnary) encUnary
      (fun p => (encProd (encPi encUnary) encUnary p).length)
      (fun p => (encProd (encPi encUnary) encUnary p).length) := by
  refine ⟨?_, by fun_prop, ComputableInOWithOutput.pi_gather encUnary (fun _ => 1),
    ComputableInOWithOutput.pi_gather encUnary (fun i => Fin.elim0 i), by fun_prop,
    ComputableInOWithOutput.pi h, ?_,
    (ComputableInOWithOutput.pi_apply encUnary (1 : Fin 2)).comp_linear
      (ComputableInOWithOutput.pi_update encUnary 1)⟩
  · simpa using ComputableInOWithOutput.pi (input := encUnary) (enc := empty)
      (values := fun _ : ℕ => fun i : Fin 0 => (Fin.elim0 i : Empty))
      (T := fun _ _ => 0) (S := fun _ _ => 0) (fun i => Fin.elim0 i)
  · have h2 := ComputableInOWithOutput.pi
      (Index := Fin 2) (fun _ => (ComputableInDegree.id' (enc := encUnary)).inO_one)
    convert h2 using 1 <;> funext n <;> simp only [Fin.sum_univ_two] <;> omega

/-- Option input with an independent number retained by both handlers. -/
def inputEncoding : ℕ × Option ℕ ↪ List Bool := encProd encUnary (encSilentOption encUnary)

/-- The `some` handler combines the retained input and payload; `none` copies the retained input. -/
def retained (q : ℕ × Option ℕ) : ℕ × ℕ := q.2.elim (q.1, q.1) (fun n => (q.1, n))

/-- Conservative selected-handler bound supplied by the native option rule. -/
def retainedCost (q : ℕ × Option ℕ) : ℕ :=
  3 * (inputEncoding q).length + q.2.elim (2 * (inputEncoding q).length)
    (fun n => (encProd inputEncoding encUnary (q, n)).length)

/-- A nonvacuous native certificate, with input retention and payload extraction charged. -/
theorem retained_inO : ComputableInOWithOutput retained inputEncoding (encProd encUnary encUnary)
    retainedCost retainedCost := by
  have hvalue := ComputableInOWithOutput.snd encUnary (encSilentOption encUnary)
  have hfst := ComputableInOWithOutput.fst encUnary (encSilentOption encUnary)
  have hbody : ComputableInDegree
      (fun p : (ℕ × Option ℕ) × ℕ => (p.1.1, p.2))
      (encProd inputEncoding encUnary) (encProd encUnary encUnary) 1 1 := by
    exact ((ComputableInDegree.fst encUnary (encSilentOption encUnary)).comp
      (ComputableInDegree.fst inputEncoding encUnary)).prod
      (ComputableInDegree.snd inputEncoding encUnary)
  have h := ComputableInOWithOutput.optionElimWithInput
    (body := fun q n => (q.1, n)) hvalue (hfst.prod hfst) hbody.inO_one
  convert h using 1 <;> first | rfl |
    (funext q; simp only [retainedCost, inputEncoding, two_mul]; omega)

-- Concrete `retained` values and empty payload elimination on an inhabited input type.
example (empty : Empty ↪ List Bool) :
    retained (3, none) = (3, 3) ∧
    retained (3, some 7) = (3, 7) ∧
    ComputableInOWithOutput
      (fun n : ℕ => (none : Option Empty).elim n (fun e => Empty.elim e)) encUnary encUnary
      (fun n => 4 * (encUnary n).length) (fun n => 4 * (encUnary n).length) := by
  refine ⟨rfl, rfl, ?_⟩
  have hb : ComputableInOWithOutput (fun p : ℕ × Empty => Empty.elim p.2)
      (encProd encUnary empty) encUnary
      (fun p => (encProd encUnary empty p).length)
      (fun p => (encProd encUnary empty p).length) :=
    (ComputableInDegree.of_finite _).inO_one
  have h := ComputableInOWithOutput.optionElimWithInput (body := fun _ e => Empty.elim e)
    (ComputableInOWithOutput.const (encIn := encUnary) (encMid := encSilentOption empty) none)
    (ComputableInDegree.id' (enc := encUnary)).inO_one hb
  convert h using 1 <;> funext n <;> simp only [Option.elim_none] <;> omega

end CslibFrontierTests.NativeProducts
