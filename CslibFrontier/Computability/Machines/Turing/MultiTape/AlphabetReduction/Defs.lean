/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Logic.Function.Basic

/-!
# The alphabet-reduction machine

`Turing.MultiTapeTM.alphabetReduce tm ι b` simulates a machine `tm` over a finite alphabet `Γ` by
a machine over `Bool` with the same number of work tapes. The input of `tm` is binary, embedded in
`Γ` by `ι : Bool ↪ Γ`; the simulator reads the same input unencoded.

Each cell of a work tape of `tm` becomes a block of `w` cells, written with a blank-preserving
block code `b : Turing.MultiTapeTM.AlphabetReduction.BlockCode Γ w`: the blank becomes `w`
blanks, so a blank tape of `tm` is a blank tape of the simulator and no initialization is
needed. The block of cell `p` occupies cells
`w * p, …, w * p + w - 1`, and the head on cell `p` of `tm` is on cell `w * p` of the simulator.

A step of `tm` is simulated in a round, on all work tapes at once. A round of a continuing step
takes exactly `w + (w - 1) + (w + 1) = 3 * w` steps:

* `read`: `w` steps to the right collect each block. The last of them, the decision step, reads
  the last cell, looks up the action of `tm`, moves the input head, emits the output symbol
  (mapped back by `ι`, and dropped when it is outside the image of `ι`) and writes the last cell
  of each new block, moving each head left.
* `write`: `w - 1` steps to the left write the other cells of each new block.
* `move`: `w + 1` steps move each head from just left of its block to the block `tm` moves to:
  `w - 1` steps left then two in place, one step right then `w` in place, or `w + 1` steps right.

A round of a halting step stops at its decision step, the `w`-th step of the round, which does
everything above but enters no state; the simulator stays halted from then on. At width one the
decision step is the first of the round, a continuing round has no write phase, and its move phase
of two steps leaves each head on cell `base - 1`, `base` or `base + 1`, where `base` is the cell it
read.

## Main definitions

* `Turing.MultiTapeTM.AlphabetReduction.BlockCode`: a blank-preserving injective block code.
* `Turing.MultiTapeTM.AlphabetReduction.State`: the control states of the simulator.
* `Turing.MultiTapeTM.alphabetReduce`: the simulator.
-/

@[expose] public section

namespace Turing

namespace MultiTapeTM

namespace AlphabetReduction

/-- A blank-preserving block code of width `w`: each tape symbol of `Γ`, or the blank `none`,
becomes `w` cells over `Option Bool`, and the blank becomes `w` blanks. -/
structure BlockCode (Γ : Type*) (w : ℕ) where
  /-- The block of a cell. -/
  enc : Option Γ → Fin w → Option Bool
  /-- The block of a blank cell is blank. -/
  enc_none : enc none = fun _ => none
  /-- Distinct cells have distinct blocks. -/
  injective : Function.Injective enc

namespace BlockCode

variable {Γ : Type*} {w : ℕ} (b : BlockCode Γ w)

/-- The cell a block encodes; a block that encodes no cell decodes as a blank. -/
noncomputable def dec (cells : Fin w → Option Bool) : Option Γ :=
  (Function.partialInv b.enc cells).getD none

@[simp]
lemma dec_enc (a : Option Γ) : b.dec (b.enc a) = a := by
  simp [dec, Function.partialInv_left b.injective]

end BlockCode

/-- The control states of the simulator. `read q j buf` is about to read cell `j` of each block,
with `buf` holding the cells read so far. `write q j wr d` is about to write cell `j` of each new
block, `wr` being the writes of the action of `tm` and `d` its head moves. `move q c d` has taken
`c` steps of the move phase. In each case `q` is the state of `tm`, before the step in `read`
and after it otherwise. -/
inductive State (k w : ℕ) (Γ Q : Type*) where
  | read (q : Q) (j : Fin w) (buf : Fin k → Fin w → Option Bool)
  | write (q : Q) (j : Fin w) (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType)
  | move (q : Q) (c : Fin (w + 1)) (d : Fin k → SignType)

variable {k w : ℕ} {Γ Q : Type*}

/-- The states, as a sum of products. -/
private def State.toSum : State k w Γ Q →
    (Q × Fin w × (Fin k → Fin w → Option Bool)) ⊕
      (Q × Fin w × (Fin k → Option (Option Γ)) × (Fin k → SignType)) ⊕
        (Q × Fin (w + 1) × (Fin k → SignType))
  | .read q j buf => .inl (q, j, buf)
  | .write q j wr d => .inr (.inl (q, j, wr, d))
  | .move q c d => .inr (.inr (q, c, d))

private lemma State.toSum_injective : Function.Injective (State.toSum : State k w Γ Q → _) := by
  rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [State.toSum]

instance [Finite Γ] [Finite Q] : Finite (State k w Γ Q) :=
  Finite.of_injective _ State.toSum_injective

/-- The state after writing cell `j` of each new block: write cell `j - 1`, or after cell `0`
start the move phase. -/
def afterWrite (q : Q) (j : Fin w) (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) :
    State k w Γ Q :=
  if h : j.val = 0 then .move q 0 d else .write q ⟨j.val - 1, by omega⟩ wr d

/-- The write instruction for cell `j` of a new block, given the write instruction of `tm`. -/
def writeCell (b : BlockCode Γ w) (wr : Option (Option Γ)) (j : Fin w) : Option (Option Bool) :=
  wr.map fun a => b.enc a j

/-- The head move at step `c` of the move phase, for a head of `tm` moving by `d`. The head starts
just left of its block, so it moves left `w - 1` times, right once, or right `w + 1` times, and
stays in place otherwise. -/
def moveStep (w : ℕ) (c : Fin (w + 1)) : SignType → SignType
  | .neg => if c.val + 1 < w then .neg else .zero
  | .zero => if c.val = 0 then .pos else .zero
  | .pos => .pos

/-- The empty read buffer. -/
def emptyBuf : Fin k → Fin w → Option Bool := fun _ _ => none

variable [NeZero w]

/-- The transition function of the simulator. -/
noncomputable def transition (tm : MultiTapeTM k Γ Q) (ι : Bool ↪ Γ) (b : BlockCode Γ w) :
    State k w Γ Q → Option Bool → (Fin k → Option Bool) → Action k Bool (State k w Γ Q)
  | .read q j buf, inp, work =>
    if h : j.val + 1 < w then
      ⟨0, fun _ => (none, .pos), none,
        some (.read q ⟨j.val + 1, h⟩ fun i => Function.update (buf i) j (work i))⟩
    else
      let a := tm.tr q (inp.map ι) fun i => b.dec (Function.update (buf i) j (work i))
      ⟨a.inputTape, fun i => (writeCell b (a.workTapes i).1 j, .neg),
        a.output.bind (Function.partialInv ι),
        a.state.map fun q' => afterWrite q' j (fun i => (a.workTapes i).1)
          fun i => (a.workTapes i).2⟩
  | .write q j wr d, _, _ =>
    ⟨0, fun i => (writeCell b (wr i) j, .neg), none, some (afterWrite q j wr d)⟩
  | .move q c d, _, _ =>
    ⟨0, fun i => (none, moveStep w c (d i)), none,
      some (if h : c.val = w then .read q 0 emptyBuf else .move q ⟨c.val + 1, by omega⟩ d)⟩

end AlphabetReduction

open AlphabetReduction in
/-- The simulator of `tm` over `Bool`, with blocks written by `b`; see the module docstring. -/
noncomputable def alphabetReduce {k w : ℕ} [NeZero w] {Γ Q : Type*} (tm : MultiTapeTM k Γ Q)
    (ι : Bool ↪ Γ) (b : BlockCode Γ w) : MultiTapeTM k Bool (State k w Γ Q) :=
  ofTr (.read tm.q₀ 0 emptyBuf) (transition tm ι b)

end MultiTapeTM

end Turing
