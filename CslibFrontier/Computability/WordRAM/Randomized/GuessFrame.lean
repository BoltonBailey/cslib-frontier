/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.WordRAM.ScratchInput
import CslibFrontier.Probability.PMF.UniformPi

/-!
# Frames of literal, copied and random words

A guess frame is a fixed template of pins that a randomized word-RAM program writes to
consecutive memory cells. Each pin either writes a literal bit, copies the word at a given
address, or writes one fair random bit. `memoryLaw` writes the pins one at a time, drawing a
fresh fair bit at each random pin. `memoryLaw_eq_map_uniform` says that this is the same as
drawing all `choiceCount` bits at once as a uniformly random word and then writing the template
deterministically with `writePins`.

A program that writes the pin count and then the pins lays out a frame the way
`Cslib.WordRAM.Data.init` lays out an input: the word count followed by the words. When no pin
reads a cell of that frame, every copied word comes from the memory before the write, so the
words after the count are the list `wordsOfPins` computes from the random bits and that memory.

## Main definitions

* `Cslib.WordRAM.GuessFrame.Pin`: the source of one word in the frame.
* `Cslib.WordRAM.GuessFrame.choiceCount`: the number of random bits a template draws.
* `Cslib.WordRAM.GuessFrame.memoryLaw`: the distribution of the memory after the template is
  written from a start address, with one independent fair bit per random pin.
* `Cslib.WordRAM.GuessFrame.writePins`: the memory after the template is written with given bits.
* `Cslib.WordRAM.GuessFrame.wordsOfPins`: the words a template writes with given bits, reading
  copied words from a fixed memory.

## Main results

* `Cslib.WordRAM.GuessFrame.install_injective`: the installed input frame determines every
  choice bit, with no separation requirement on the original read addresses.

* `Cslib.WordRAM.GuessFrame.memoryLaw_eq_map_uniform`: `memoryLaw` is the image of the uniform
  distribution on words of `choiceCount` bits under `writePins`.
* `Cslib.WordRAM.GuessFrame.memoryLaw_eq_map_installPrefix`: if no pin reads a cell of the frame,
  writing the pin count and then the pins installs the frame `Data.init` of `wordsOfPins` over the
  original memory, with a uniformly random word of `choiceCount` bits.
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

/-- `wordsOfPins pins bits mem` lists the words the pins write, copying each `read` pin from `mem`
and taking each `choose` pin from the front of `bits` (`0` once `bits` runs out). -/
def wordsOfPins : List Pin → List (Fin 2) → (ℕ → ℕ) → List ℕ
  | [], _, _ => []
  | .literal b :: pins, bits, mem => b.toNat :: wordsOfPins pins bits mem
  | .read a :: pins, bits, mem => mem a :: wordsOfPins pins bits mem
  | .choose :: pins, bits, mem => (bits.headD 0).val :: wordsOfPins pins bits.tail mem

/-- A template writes one word per pin. -/
@[simp] theorem length_wordsOfPins (pins : List Pin) (bits : List (Fin 2)) (mem : ℕ → ℕ) :
    (wordsOfPins pins bits mem).length = pins.length := by
  induction pins generalizing bits with
  | nil => rfl
  | cons pin pins ih => cases pin <;> simp [wordsOfPins, ih]

/-- Each choice occupies a distinct position in the list of resolved words. -/
theorem wordsOfPins_injective (pins : List Pin) (mem : ℕ → ℕ) :
    Function.Injective fun bits : Fin (choiceCount pins) → Fin 2 =>
      wordsOfPins pins (List.ofFn bits) mem := by
  induction pins with
  | nil => exact fun _ _ _ => funext fun i => Fin.elim0 i
  | cons pin pins ih =>
    intro x y h
    cases pin with
    | literal b | read a => exact ih (List.cons.inj h).2
    | choose =>
      change Fin (choiceCount pins + 1) → Fin 2 at x y
      change wordsOfPins (.choose :: pins) (List.ofFn x) mem =
        wordsOfPins (.choose :: pins) (List.ofFn y) mem at h
      simp only [List.ofFn_succ, wordsOfPins, List.headD_cons, List.tail_cons,
        List.cons.injEq] at h
      funext i
      exact Fin.cases (Fin.ext h.1) (congrFun (ih h.2)) i

/-- Installing the resolved words together with their length preserves the choice bits.
Reads in `wordsOfPins` use the original memory, so the read addresses may overlap the frame. -/
theorem install_injective (r : ℕ) (pins : List Pin) (mem : ℕ → ℕ) (base : ℕ) :
    Function.Injective fun bits : Fin (choiceCount pins) → Fin 2 =>
      ScratchInput.installPrefix mem
        ((Data.init (wordsOfPins pins (List.ofFn bits) mem) : Data r).mem)
        base (pins.length + 1) := by
  intro x y h
  apply wordsOfPins_injective pins mem
  apply List.ext_getElem
  · simp
  · intro i hx hy
    have hi : i + 1 < pins.length + 1 := Nat.succ_lt_succ (by simpa using hx)
    have eq := congrFun h (base + (i + 1))
    simpa only [ScratchInput.installPrefix_read hi, Data.init_mem_succ,
      ← List.getElem_eq_getD (h := hx), ← List.getElem_eq_getD (h := hy)] using eq

/-- If no read address lies in the written cells and `mem` agrees with `orig` at every read
address, writing the pins into `mem` installs over `mem` the words they resolve to in `orig`. -/
private theorem writePins_eq_installPrefix (pins : List Pin) (bits : List (Fin 2))
    (mem orig : ℕ → ℕ) (base : ℕ)
    (h : ∀ a, Pin.read a ∈ pins → (a < base ∨ base + pins.length ≤ a) ∧ mem a = orig a) :
    writePins pins bits mem base =
      ScratchInput.installPrefix mem ((wordsOfPins pins bits orig).getD · 0) base pins.length := by
  induction pins generalizing bits mem base with
  | nil => exact (ScratchInput.installPrefix_zero _ _ _).symm
  | cons pin pins ih =>
    have step (v : ℕ) (bits' : List (Fin 2)) :
        writePins pins bits' (Function.update mem base v) (base + 1) =
          ScratchInput.installPrefix mem ((v :: wordsOfPins pins bits' orig).getD · 0)
            base (pins.length + 1) := by
      rw [ih bits' _ _ fun a ha => ?_, ← length_wordsOfPins pins bits' orig]
      · exact ScratchInput.installPrefix_cons _ _ _ _
      obtain ⟨hout, heq⟩ := h a (List.mem_cons_of_mem _ ha)
      simp only [List.length_cons] at hout
      exact ⟨by omega, (Function.update_of_ne (by omega) _ _).trans heq⟩
    cases pin with
    | literal b => exact step b.toNat bits
    | read a =>
      change writePins pins bits (Function.update mem base (mem a)) (base + 1) = _
      rw [(h a List.mem_cons_self).2]
      exact step (orig a) bits
    | choose => exact step (bits.headD 0).val bits.tail

/-- If no pin reads a cell from `base` to `base + pins.length`, then writing `pins.length` at
`base` and the pins after it has the same law as drawing a uniformly random word of
`choiceCount pins` bits and installing at `base` the input frame (`Data.init`) of the words that
the pins resolve to over the original memory `mem`. The frame is the memory of a `Data r`, which
does not depend on `r`. -/
theorem memoryLaw_eq_map_installPrefix (r : ℕ) (pins : List Pin) (mem : ℕ → ℕ) (base : ℕ)
    (hsep : ∀ a, Pin.read a ∈ pins → a < base ∨ base + pins.length < a) :
    memoryLaw pins (Function.update mem base pins.length) (base + 1) =
      (PMF.uniformOfFintype (Fin (choiceCount pins) → Fin 2)).map fun bits =>
        ScratchInput.installPrefix mem
          ((Data.init (wordsOfPins pins (List.ofFn bits) mem) : Data r).mem) base
          (pins.length + 1) := by
  rw [memoryLaw_eq_map_uniform]
  congr 1
  funext bits
  rw [writePins_eq_installPrefix _ _ _ mem _ fun a ha => by
      have := hsep a ha
      exact ⟨by omega, Function.update_of_ne (by omega) _ _⟩,
    ← length_wordsOfPins pins (List.ofFn bits) mem, ScratchInput.installPrefix_cons]
  congr 1
  funext i
  cases i <;> rfl

-- With one pin at base zero the frame occupies cells 0 and 1. Cell 2 still holds
-- its original word, but a read of cell 0 sees the count just written there.
private example :
    let mem : ℕ → ℕ := fun a => a + 5
    let counted := Function.update mem 0 1
    writePins [.read 2] [] counted 1 1 = 7 ∧ wordsOfPins [.read 2] [] mem = [7] ∧
    writePins [.read 0] [] counted 1 1 = 1 ∧ wordsOfPins [.read 0] [] mem = [5] := by
  decide

end Cslib.WordRAM.GuessFrame

end
