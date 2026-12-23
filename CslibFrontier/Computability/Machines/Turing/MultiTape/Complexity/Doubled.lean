/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace

import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FrameMachines

/-!
# Doubling bits

`Turing.MultiTapeTM.doubled` is defined with the in-place universal machine, which reads a framed
input through it. This module adds facts about concatenated and replicated words, and the work
space of doubling.

## Main results

* `Turing.MultiTapeTM.doubled_inSpace`: doubling bits uses linear work space.
* `Turing.MultiTapeTM.doubled_flatten`, `Turing.MultiTapeTM.doubled_iter_append`,
  `Turing.MultiTapeTM.doubled_iter_replicate`, `Turing.MultiTapeTM.doubled_doubled_replicate`:
  doubling a concatenation, iterated doubling, or a replicated word.
-/

public section

namespace Turing.MultiTapeTM

/-- Doubling one false bit gives its marker followed by `false`. -/
@[simp] theorem doubled_false : doubled [false] = [true, false] := rfl

/-- Doubling commutes with concatenating a list of words. -/
theorem doubled_flatten (L : List (List Bool)) :
    doubled L.flatten = (L.map doubled).flatten := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [ih]

/-- Iterated doubling commutes with list concatenation. -/
theorem doubled_iter_append (m : ℕ) (u v : List Bool) :
    doubled^[m] (u ++ v) = doubled^[m] u ++ doubled^[m] v := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply, doubled_append, ih]

/-- Iterated doubling distributes over replicating a bit. -/
theorem doubled_iter_replicate (m k : ℕ) (b : Bool) :
    doubled^[m] (List.replicate k b) = (List.replicate k (doubled^[m] [b])).flatten := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil]
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply', ih, doubled_nil]
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ← ih,
      show b :: List.replicate k b = [b] ++ List.replicate k b from rfl,
      doubled_iter_append]

/-- Two layers of doubling turn each true bit into four true bits. -/
theorem doubled_doubled_replicate (n : ℕ) :
    doubled (doubled (List.replicate n true)) =
      (List.replicate n [true, true, true, true]).flatten :=
  doubled_iter_replicate 2 n true

private def doubledTransducer : Transducer Bool Unit :=
  { Encodings.frameT with final := fun _ => [], length_final_le := fun _ => by simp }

private theorem doubledTransducer_run (l : List Bool) :
    doubledTransducer.run () l = doubled l := by
  induction l with
  | nil => rfl
  | cons b l ih => exact congrArg (true :: b :: ·) ih

/-- Doubling the bits with framing markers uses linear work space. -/
theorem doubled_inSpace :
    ComputableInSpaceWithOutput doubled encBits encBits fun l => (encBits l).length :=
  ComputableInSpaceWithOutput.of_inO (.of_linear
    (ComputableInDegree.of_transducer doubledTransducer fun l =>
      (doubledTransducer_run l).symm))

end Turing.MultiTapeTM
