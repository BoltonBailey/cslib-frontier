/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Plumbing/WordsCfg.lean`)

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import Cslib.Foundations.Data.Fin.Tuple
public import Mathlib.Data.Fin.VecNotation

/-!
# Work-tape words in `wordsCfg`

Supplementary word-tape lemmas for `Turing.wordsCfg` and `Turing.tapeOfList`: recovering words
from their encoded tapes, appending the next symbol onto a prefix tape, and expanding `wordsCfg`
in the virtual-input wrapper layout where the trailing work tapes hold an input word `w` and a
blank flag tape `[]`.

## Main results

* `Turing.tapeOfList_injective`: `tapeOfList` is injective on words.
* `Turing.update_tapeOfList_take`: writing `w[i]` at cell `i` extends `tapeOfList (w.take i)` to
  `tapeOfList (w.take (i + 1))`.
* `Turing.wordsCfg_append_words`: expands `Turing.wordsCfg` when the work-tape words end with an
  input word `w` and a blank flag tape `[]`.
-/

public section

namespace Turing

variable {k : ℕ} {State Symbol : Type*}

/-- `tapeOfList` is injective on words. -/
theorem tapeOfList_injective : Function.Injective (@tapeOfList Symbol) := by
  intro u v h
  exact List.ext_getElem? fun n => congrFun h n

/-- Writing the next symbol of `w` after its first `i` symbols lengthens that prefix by one. -/
lemma update_tapeOfList_take (w : List Symbol) {i : ℕ} (hi : i < w.length) :
    Function.update (tapeOfList (w.take i)) (i : ℤ) (some w[i]) = tapeOfList (w.take (i + 1)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    tapeOfList_append_single, List.length_take, min_eq_left hi.le]

/-- A `wordsCfg` configuration whose last two words are `w` and the empty word, written out. -/
lemma wordsCfg_append_words {outer : List Symbol} (q : Option State)
    (ws : Fin k → List Symbol) (w out : List Symbol) :
    wordsCfg outer q (Fin.append ws ![w, []]) out =
      ⟨q, 1, Fin.append (fun j => tapeOfList (ws j)) ![tapeOfList w, fun _ => none],
        fun _ => 0, out⟩ := by
  refine Cfg.ext rfl rfl
    ((Fin.comp_append tapeOfList ws ![w, []]).trans (congrArg _ (funext fun i => ?_))) rfl rfl
  match i with
  | 0 | 1 => simp

end Turing
