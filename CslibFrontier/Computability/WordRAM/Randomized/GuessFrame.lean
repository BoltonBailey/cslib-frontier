/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.UniformPi

/-!
# Frames of literal, copied and random words

A guess frame is a fixed template of pins that a randomized word-RAM program writes to
consecutive memory cells. Each pin either writes a literal bit, copies the word at a given
address, or writes one fair random bit. `memoryLaw` writes the pins one at a time, drawing a
fresh fair bit at each random pin. The main result says that this is the same as drawing all
`choiceCount` bits at once as a uniformly random word and then writing the template
deterministically with `writePins`.

## Main definitions

* `Cslib.WordRAM.GuessFrame.Pin`: the source of one word in the frame.
* `Cslib.WordRAM.GuessFrame.choiceCount`: the number of random bits a template draws.
* `Cslib.WordRAM.GuessFrame.memoryLaw`: the distribution of the memory after the template is
  written from a start address, with one independent fair bit per random pin.
* `Cslib.WordRAM.GuessFrame.writePins`: the memory after the template is written with given bits.

## Main results

* `Cslib.WordRAM.GuessFrame.memoryLaw_eq_map_uniform`: `memoryLaw` is the image of the uniform
  distribution on words of `choiceCount` bits under `writePins`.
-/

@[expose] public section

namespace Cslib.WordRAM.GuessFrame

open Cslib.Probability

/-- The source of one word in a guess frame. -/
inductive Pin where
  /-- Write a fixed bit. -/
  | literal (b : Bool)
  /-- Write one fair random bit. -/
  | choose
  /-- Copy the word at address `addr`. -/
  | read (addr : ℕ)
  deriving DecidableEq

/-- The number of random bits drawn by a template. -/
def choiceCount (pins : List Pin) : ℕ := (pins.filter (· == .choose)).length

/-- `memoryLaw pins mem base` is the distribution of the memory after the pins are written in
order to consecutive cells of `mem` starting at `base`, with an independent fair bit for each
`choose` pin. A `read` pin copies the current memory, so it sees the cells already written. -/
noncomputable def memoryLaw :
    List Pin → (ℕ → ℕ) → ℕ → PMF (ℕ → ℕ)
  | [], mem, _ => PMF.pure mem
  | .literal b :: pins, mem, base =>
    memoryLaw pins (Function.update mem base b.toNat) (base + 1)
  | .read src :: pins, mem, base =>
    memoryLaw pins (Function.update mem base (mem src)) (base + 1)
  | .choose :: pins, mem, base =>
    (PMF.uniformOfFintype (Fin 2)).bind fun b =>
      memoryLaw pins (Function.update mem base b.val) (base + 1)

/-- `writePins pins bits mem base` writes the pins in order to consecutive cells of `mem` starting
at `base`, taking the value of each `choose` pin from the front of `bits` (`0` once `bits` runs
out). -/
def writePins : List Pin → List (Fin 2) → (ℕ → ℕ) → ℕ → (ℕ → ℕ)
  | [], _, mem, _ => mem
  | .literal b :: pins, bits, mem, base =>
    writePins pins bits (Function.update mem base b.toNat) (base + 1)
  | .read src :: pins, bits, mem, base =>
    writePins pins bits (Function.update mem base (mem src)) (base + 1)
  | .choose :: pins, bits, mem, base =>
    writePins pins bits.tail (Function.update mem base (bits.headD 0).val) (base + 1)

/-- The memory law of a template is the law of writing it with a uniformly random word of
`choiceCount pins` bits. -/
theorem memoryLaw_eq_map_uniform (pins : List Pin) (mem : ℕ → ℕ) (base : ℕ) :
    memoryLaw pins mem base =
      (PMF.uniformOfFintype (Fin (choiceCount pins) → Fin 2)).map
        fun bits => writePins pins (List.ofFn bits) mem base := by
  induction pins generalizing mem base with
  | nil => exact (PMF.map_const _ _).symm
  | cons pin pins ih =>
    cases pin with
    | literal b => exact ih _ _
    | read a => exact ih _ _
    | choose =>
      change _ = (PMF.uniformOfFintype (Fin (choiceCount pins + 1) → Fin 2)).map
        fun bits => writePins (.choose :: pins) (List.ofFn bits) mem base
      rw [PMF.uniformOfFintype_fin_succ, PMF.map_bind]
      simp only [memoryLaw]
      congr 1
      funext b
      rw [ih, PMF.map_comp]
      congr 1
      funext v
      simp [writePins, List.ofFn_succ]

end Cslib.WordRAM.GuessFrame

end
