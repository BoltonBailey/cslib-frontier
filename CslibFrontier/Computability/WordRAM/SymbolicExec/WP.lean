/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Program.WP
public import CslibFrontier.Computability.WordRAM.Structured

/-!
# Weakest preconditions and read-after-write lemmas for Word-RAM symbolic execution

Provides the weakest-precondition predicates `Cslib.WordRAM.WP` (for `ExecWithin`) and
`Cslib.WordRAM.WP.Exact` (for `Exec`), their structural and instruction rules, and the pointwise
register/memory read-after-write lemmas (`Data.set_regs_self`, `Data.write_mem_self`, …) used by
the symbolic execution engine in `CslibFrontier.Computability.WordRAM.SymbolicExec`.

## Main definitions

* `Cslib.WordRAM.WP`: the weakest-precondition form of `ExecWithin`.
* `Cslib.WordRAM.WP.Exact`: the weakest-precondition form of `Exec`, with exact counts.

## Main results

* `Cslib.WordRAM.WP.exists_execWithin`, `Cslib.WordRAM.WP.execWithin`: back to `ExecWithin`.
* `Cslib.WordRAM.WP.seq`, `Cslib.WordRAM.WP.branch_lt`, `Cslib.WordRAM.WP.branch_eq`,
  `Cslib.WordRAM.WP.copy`, `Cslib.WordRAM.WP.load`, `Cslib.WordRAM.WP.store`, …: the rules for
  each construct, with the values read given in closed form.
* `Cslib.WordRAM.WP.cut`: an intermediate assertion, to join the alternatives of a conditional
  before the rest of a program.
* `Cslib.WordRAM.WP.bounded`: the data reached from word-sized data is word-sized.
* `Cslib.WordRAM.WP.name`: a name for the data reached, at a stop.
* `Cslib.WordRAM.WP.loop_iter`, `Cslib.WordRAM.WP.Exact.loop_iter`, `Cslib.WordRAM.WP.loop_exit`,
  `Cslib.WordRAM.WP.Exact.loop_exit`: continuing into the body of a loop whose condition holds, or
  exiting when it fails, at a stop.
* `Cslib.WordRAM.WP.loopUntil_iter`, `Cslib.WordRAM.WP.loopUntil_exit`: continue an until
  loop on a failed test or charge one instruction for a successful exit test.
* `Cslib.WordRAM.WP.Exact.exists_exec`, `Cslib.WordRAM.WP.Exact.exec`: back to `Exec`; the rules
  `Cslib.WordRAM.WP.Exact.seq`, `Cslib.WordRAM.WP.Exact.const`, … are those of `WP`, and
  `Cslib.WordRAM.WP.Exact.toWP` weakens an exact count to a bound.
-/

public section

namespace Cslib.WordRAM

variable {B : Basis} {r : ℕ}

/-! ## Reading registers and memory after writes -/

namespace Data

/-- Reading the register just set. -/
theorem set_regs_self (x : Data r) (i : Fin r) (v : ℕ) : (x.set i v).regs i = v := by
  rw [set_regs, Function.update_self]

/-- Reading another register than the one set. -/
theorem set_regs_of_ne {x : Data r} {i j : Fin r} (h : j ≠ i) (v : ℕ) :
    (x.set i v).regs j = x.regs j := by
  rw [set_regs, Function.update_of_ne h]

/-- Reading the register just set, under a name equal to it. -/
theorem set_regs_of_eq {x : Data r} {i j : Fin r} (h : j = i) (v : ℕ) : (x.set i v).regs j = v :=
  h ▸ set_regs_self x i v

/-- Reading a register after a write to memory. -/
theorem write_regs_apply (x : Data r) (a v : ℕ) (j : Fin r) : (x.write a v).regs j = x.regs j :=
  rfl

/-- Reading memory after setting a register. -/
theorem set_mem_apply (x : Data r) (i : Fin r) (v b : ℕ) : (x.set i v).mem b = x.mem b := rfl

/-- Reading the memory cell just written. -/
theorem write_mem_self (x : Data r) (a v : ℕ) : (x.write a v).mem a = v := by
  rw [write_mem, Function.update_self]

/-- Reading the memory cell just written, at an address equal to it. -/
theorem write_mem_of_eq {x : Data r} {a b : ℕ} (h : b = a) (v : ℕ) : (x.write a v).mem b = v :=
  h ▸ write_mem_self x a v

/-- Reading another memory cell than the one written. -/
theorem write_mem_of_ne {x : Data r} {a b : ℕ} (h : b ≠ a) (v : ℕ) :
    (x.write a v).mem b = x.mem b := by
  rw [write_mem, Function.update_of_ne h]

end Data

/-! ## Weakest preconditions -/

/-- `WP w c x Q`: at word size `w`, the structured program `c` leads from data `x` to some data `y`
within some number `T` of instructions such that `Q y T`. -/
@[expose] def WP (w : ℕ) (c : Code B r) (x : Data r) (Q : Data r → ℕ → Prop) : Prop :=
  ∃ y T, ExecWithin w c x y T ∧ Q y T

namespace WP

variable {w : ℕ} {c c₁ c₂ pos neg : Code B r} {cond : Cond r} {x y : Data r} {T : ℕ}
  {Q Q' : Data r → ℕ → Prop}

/-- Continue from an execution of `c` within `T` instructions. -/
theorem of_execWithin (h : ExecWithin w c x y T) (hQ : Q y T) : WP w c x Q := ⟨y, T, h, hQ⟩

/-- Execute the empty program without consuming any instructions. -/
theorem skip (h : Q x 0) : WP w (.skip : Code B r) x Q :=
  ⟨x, 0, ⟨0, le_rfl, Cslib.Program.Exec.skip⟩, h⟩

/-- Weaken the postcondition. -/
theorem mono (h : WP w c x Q) (hQ : ∀ y T, Q y T → Q' y T) : WP w c x Q' :=
  let ⟨y, T, he, hy⟩ := h
  ⟨y, T, he, hQ y T hy⟩

/-- Name the data reached: continue from a variable `y` with the equation `y = x`, for instance
to state the hypotheses of a specification of a subprogram. -/
theorem name (h : ∀ y, y = x → WP w c y Q) : WP w c x Q := h x rfl

/-- Executions from word-sized data reach word-sized data, so the postcondition may assume it. -/
theorem bounded (hx : x.Bounded w) (h : WP w c x fun y T => y.Bounded w → Q y T) : WP w c x Q :=
  let ⟨y, T, he, hy⟩ := h
  ⟨y, T, he, hy (he.bounded hx)⟩

/-- A run within a bound `T` reaching data with property `P`. -/
theorem exists_execWithin {P : Data r → Prop} (h : WP w c x fun y t => t ≤ T ∧ P y) :
    ∃ y, ExecWithin w c x y T ∧ P y :=
  let ⟨y, _, he, ht, hy⟩ := h
  ⟨y, he.mono ht, hy⟩

/-- A run within a bound `T` reaching the given data `y`. -/
theorem execWithin (h : WP w c x fun y' t => t ≤ T ∧ y' = y) : ExecWithin w c x y T :=
  let ⟨_, _, he, ht, hy⟩ := h
  hy ▸ he.mono ht

/-- Run `c₁`, then `c₂` from the data it reaches, adding the instruction counts. The count of
`c₁` is added last, so that the counts of a sequence accumulate as `(T + 1) + 1`, with the numerals
on the right, rather than `1 + (1 + T)`: deciding whether such a sum is a given variable takes
time exponential in its length. -/
theorem seq (h : WP w c₁ x fun y T₁ => WP w c₂ y fun z T₂ => Q z (T₂ + T₁)) :
    WP w (.seq c₁ c₂) x Q :=
  let ⟨_, T₁, he₁, _, T₂, he₂, hz⟩ := h
  ⟨_, T₁ + T₂, he₁.seq he₂, Nat.add_comm T₁ T₂ ▸ hz⟩

/-- Run `c` to data satisfying an intermediate assertion `R`, and continue from any such data:
the join point of the alternatives of a conditional before the rest of a program. -/
theorem cut (R : Data r → ℕ → Prop) (h : WP w c x R) (hR : ∀ y T, R y T → Q y T) :
    WP w c x Q :=
  h.mono hR

/-- A conditional, by cases on its condition. -/
theorem branch (hpos : cond.Holds x → WP w pos x fun y T => Q y (T + 1))
    (hneg : ¬cond.Holds x → WP w neg x fun y T => Q y (T + 2)) :
    WP w (.branch cond pos neg) x Q :=
  if hc : cond.Holds x then (hpos hc).imp fun _ ⟨T, he, hy⟩ => ⟨T + 1, he.branch_pos hc, hy⟩
  else (hneg hc).imp fun _ ⟨T, he, hy⟩ => ⟨T + 2, he.branch_neg hc, hy⟩

/-- A conditional on `x.regs i < x.regs j`, with the compared values in closed form. -/
theorem branch_lt {i j : Fin r} {a b : ℕ} (hi : x.regs i = a) (hj : x.regs j = b)
    (hpos : a < b → WP w pos x fun y T => Q y (T + 1))
    (hneg : ¬a < b → WP w neg x fun y T => Q y (T + 2)) :
    WP w (.branch (.lt i j) pos neg) x Q :=
  branch (fun hc => hpos (hi ▸ hj ▸ hc)) (fun hc => hneg (hi ▸ hj ▸ hc))

/-- A conditional on `x.regs i = x.regs j`, with the compared values in closed form. -/
theorem branch_eq {i j : Fin r} {a b : ℕ} (hi : x.regs i = a) (hj : x.regs j = b)
    (hpos : a = b → WP w pos x fun y T => Q y (T + 1))
    (hneg : ¬a = b → WP w neg x fun y T => Q y (T + 2)) :
    WP w (.branch (.eq i j) pos neg) x Q :=
  branch (fun hc => hpos (hi ▸ hj ▸ hc)) (fun hc => hneg (hi ▸ hj ▸ hc))

/-- An iteration of a loop whose condition holds: run the body, then the loop again from the data
it reaches. The test and the jump back count two instructions, as in `ExecWithin.loop_iter`; the
count of the body is added last, as in `WP.seq`. -/
theorem loop_iter {body : Code B r} (hc : cond.Holds x)
    (h : WP w body x fun y T₁ => WP w (.loop cond body) y fun z T₂ => Q z (T₂ + T₁ + 2)) :
    WP w (.loop cond body) x Q :=
  let ⟨_, T₁, he₁, _, T₂, he₂, hz⟩ := h
  ⟨_, T₁ + T₂ + 2, ExecWithin.loop_iter hc he₁ he₂, Nat.add_comm T₁ T₂ ▸ hz⟩

/-- Exit a loop whose condition fails in two instructions. -/
theorem loop_exit {body : Code B r} (hc : ¬cond.Holds x) (h : Q x 2) :
    WP w (.loop cond body) x Q :=
  of_execWithin (ExecWithin.loop_exit hc) h

/-- Continue an until loop through its body when the test fails. The test and backward jump
cost two instructions in addition to the body and the rest of the loop. -/
theorem loopUntil_iter {body : Code B r} (hc : ¬cond.Holds x)
    (h : WP w body x fun y T₁ => WP w (.loopUntil cond body) y fun z T₂ => Q z (T₂ + T₁ + 2)) :
    WP w (.loopUntil cond body) x Q :=
  let ⟨_, T₁, he₁, _, T₂, he₂, hz⟩ := h
  ⟨_, T₁ + T₂ + 2, Cslib.Program.ExecWithin.loopUntil_iter (I := instructionSet w B r) hc he₁ he₂,
    Nat.add_comm T₁ T₂ ▸ hz⟩

/-- Exit an until loop on its successful test, with a one-instruction budget. -/
theorem loopUntil_exit {body : Code B r} (hc : cond.Holds x) (h : Q x 1) :
    WP w (.loopUntil cond body) x Q :=
  of_execWithin (Cslib.Program.ExecWithin.loopUntil_exit (I := instructionSet w B r) hc) h

/-! ### Data instructions -/

section Ops

variable {d s a i j : Fin r} {u v b' : ℕ}

/-- Setting register `d` to a fitting constant `v`. -/
theorem const (hfit : Fits w v) (h : Q (x.set d v) 1) : WP (B := B) w (.op (.const d v)) x Q :=
  of_execWithin (ExecWithin.const hfit) h

/-- Copying register `s`, which holds `v`, into register `d`. -/
theorem copy (hs : x.regs s = v) (h : Q (x.set d v) 1) : WP (B := B) w (.op (.copy d s)) x Q :=
  of_execWithin ExecWithin.copy (hs ▸ h)

/-- Loading the memory cell at address `u`, held by register `a`, into register `d`. -/
theorem load (ha : x.regs a = u) (hv : x.mem u = v) (h : Q (x.set d v) 1) :
    WP (B := B) w (.op (.load d a)) x Q :=
  of_execWithin ExecWithin.load (ha ▸ hv ▸ h)

/-- Storing register `s`, which holds `v`, at address `u`, held by register `a`. -/
theorem store (ha : x.regs a = u) (hs : x.regs s = v) (h : Q (x.write u v) 1) :
    WP (B := B) w (.op (.store a s)) x Q :=
  of_execWithin ExecWithin.store (ha ▸ hs ▸ h)

/-- A standard binary operation on registers holding `u` and `b'`, with fitting value `v`. -/
theorem bin {f : BinOp} (hi : x.regs i = u) (hj : x.regs j = b') (hv : f.eval u b' = v)
    (hfit : Fits w v) (h : Q (x.set d v) 1) : WP w (.op (.bin f d i j)) x Q :=
  of_execWithin (ExecWithin.bin (hi ▸ hj ▸ hv ▸ hfit)) (hi ▸ hj ▸ hv ▸ h)

/-- Reading the word size into register `d`. -/
theorem width (h : Q (x.set d w) 1) : WP w (.op (.width d)) x Q :=
  of_execWithin ExecWithin.width h

/-- An exact binary operation on registers holding `u` and `b'`, defined with fitting value `v`. -/
theorem exactBin {f : BinOp} (hi : x.regs i = u) (hj : x.regs j = b')
    (hv : f.evalExact u b' = some v) (hfit : Fits w v) (h : Q (x.set d v) 1) :
    WP w (.op (.exactBin f d i j)) x Q :=
  of_execWithin (ExecWithin.op (by
    rw [Op.eval_exactBin, hi, hj, hv, Option.bind_some]
    exact Data.put_of_fits hfit)) h

/-- An exact subtraction `u - b'`, defined since `b' ≤ u`. -/
theorem exactSub (hi : x.regs i = u) (hj : x.regs j = b') (hle : b' ≤ u) (hv : u - b' = v)
    (hfit : Fits w v) (h : Q (x.set d v) 1) : WP w (.op (.exactBin .sub d i j)) x Q :=
  exactBin hi hj (by simp only [BinOp.evalExact, hle, ↓reduceIte, hv]) hfit h

/-- An exact division `u / b'`, defined since `b' ≠ 0`. -/
theorem exactDiv (hi : x.regs i = u) (hj : x.regs j = b') (hb : b' ≠ 0) (hv : u / b' = v)
    (hfit : Fits w v) (h : Q (x.set d v) 1) : WP w (.op (.exactBin .div d i j)) x Q :=
  exactBin hi hj (by simp only [BinOp.evalExact, hb, ↓reduceIte, hv]) hfit h

/-- An exact remainder `u % b'`, defined since `b' ≠ 0`. -/
theorem exactMod (hi : x.regs i = u) (hj : x.regs j = b') (hb : b' ≠ 0) (hv : u % b' = v)
    (hfit : Fits w v) (h : Q (x.set d v) 1) : WP w (.op (.exactBin .mod d i j)) x Q :=
  exactBin hi hj (by simp only [BinOp.evalExact, hb, ↓reduceIte, hv]) hfit h

/-- Reading the word size into register `d`, over the exact basis. -/
theorem exactWidth (h : Q (x.set d w) 1) : WP w (.op (.exactWidth d)) x Q :=
  of_execWithin (ExecWithin.op (Op.eval_exactWidth w d x)) h

/-- An operation `f` of any basis on the registers `args`, with fitting value `v`, as over
`Basis.additive`; `hv` evaluates `f` on the values of the registers. -/
theorem alu {f : B.Op} {args : Fin (B.Arity f) → Fin r}
    (hv : B.interp w f (fun a => x.regs (args a)) = some v) (hfit : Fits w v)
    (h : Q (x.set d v) 1) : WP w (.op (.alu f d args)) x Q :=
  of_execWithin (ExecWithin.alu hv hfit) h

end Ops

end WP

/-! ## Exact instruction counts -/

/-- The generic `Cslib.Program.WP` for the Word-RAM instruction set.

`WP.Exact w c x Q`: at word size `w`, the structured program `c` leads from data `x` to some
data `y` in exactly some number `T` of instructions such that `Q y T`. It is the
weakest-precondition form of `Cslib.WordRAM.Exec`, with the same rules as `Cslib.WordRAM.WP`; a
goal `∃ y, Exec w c x y T ∧ P y` is the special case `WP.Exact w c x fun y t => t = T ∧ P y`. -/
@[expose] def WP.Exact (w : ℕ) (c : Code B r) (x : Data r) (Q : Data r → ℕ → Prop) : Prop :=
  Cslib.Program.WP (instructionSet w B r) c x Q

namespace WP.Exact

variable {w : ℕ} {c c₁ c₂ pos neg : Code B r} {cond : Cond r} {x y : Data r} {T : ℕ}
  {Q Q' : Data r → ℕ → Prop}

/-- Continue from an execution of `c` in exactly `T` instructions. -/
theorem of_exec (h : Exec w c x y T) (hQ : Q y T) : WP.Exact w c x Q := ⟨y, T, h, hQ⟩

/-- Execute the empty program without consuming any instructions. -/
theorem skip (h : Q x 0) : WP.Exact w (.skip : Code B r) x Q := Cslib.Program.WP.skip h

/-- Weaken the postcondition. -/
theorem mono (h : WP.Exact w c x Q) (hQ : ∀ y T, Q y T → Q' y T) : WP.Exact w c x Q' :=
  Cslib.Program.WP.mono h hQ

/-- An exact count is in particular a bound. -/
theorem toWP (h : WP.Exact w c x Q) : WP w c x Q :=
  let ⟨y, T, he, hy⟩ := h
  ⟨y, T, ⟨T, le_rfl, he⟩, hy⟩

/-- Name the data reached: continue from a variable `y` with the equation `y = x`. -/
theorem name (h : ∀ y, y = x → WP.Exact w c y Q) : WP.Exact w c x Q := h x rfl

/-- Executions from word-sized data reach word-sized data, so the postcondition may assume it. -/
theorem bounded (hx : x.Bounded w) (h : WP.Exact w c x fun y T => y.Bounded w → Q y T) :
    WP.Exact w c x Q :=
  let ⟨y, T, he, hy⟩ := h
  ⟨y, T, he, hy (Exec.bounded he hx)⟩

/-- A run in exactly `T` instructions reaching data with property `P`. -/
theorem exists_exec {P : Data r → Prop} (h : WP.Exact w c x fun y t => t = T ∧ P y) :
    ∃ y, Exec w c x y T ∧ P y :=
  let ⟨y, _, he, ht, hy⟩ := h
  ⟨y, ht ▸ he, hy⟩

/-- A run in exactly `T` instructions reaching the given data `y`. -/
theorem exec (h : WP.Exact w c x fun y' t => t = T ∧ y' = y) : Exec w c x y T :=
  let ⟨_, _, he, ht, hy⟩ := h
  hy ▸ ht ▸ he

/-- Run `c₁`, then `c₂` from the data it reaches, adding the instruction counts, the count of `c₁`
last, as in `WP.seq`. -/
theorem seq (h : WP.Exact w c₁ x fun y T₁ => WP.Exact w c₂ y fun z T₂ => Q z (T₂ + T₁)) :
    WP.Exact w (.seq c₁ c₂) x Q :=
  Cslib.Program.WP.seq h

/-- Run `c` to data satisfying an intermediate assertion `R`, and continue from any such data. -/
theorem cut (R : Data r → ℕ → Prop) (h : WP.Exact w c x R) (hR : ∀ y T, R y T → Q y T) :
    WP.Exact w c x Q :=
  h.mono hR

/-- A conditional, by cases on its condition. -/
theorem branch (hpos : cond.Holds x → WP.Exact w pos x fun y T => Q y (T + 1))
    (hneg : ¬cond.Holds x → WP.Exact w neg x fun y T => Q y (T + 2)) :
    WP.Exact w (.branch cond pos neg) x Q :=
  Cslib.Program.WP.branch hpos hneg

/-- A conditional on `x.regs i < x.regs j`, with the compared values in closed form. -/
theorem branch_lt {i j : Fin r} {a b : ℕ} (hi : x.regs i = a) (hj : x.regs j = b)
    (hpos : a < b → WP.Exact w pos x fun y T => Q y (T + 1))
    (hneg : ¬a < b → WP.Exact w neg x fun y T => Q y (T + 2)) :
    WP.Exact w (.branch (.lt i j) pos neg) x Q :=
  branch (fun hc => hpos (hi ▸ hj ▸ hc)) (fun hc => hneg (hi ▸ hj ▸ hc))

/-- A conditional on `x.regs i = x.regs j`, with the compared values in closed form. -/
theorem branch_eq {i j : Fin r} {a b : ℕ} (hi : x.regs i = a) (hj : x.regs j = b)
    (hpos : a = b → WP.Exact w pos x fun y T => Q y (T + 1))
    (hneg : ¬a = b → WP.Exact w neg x fun y T => Q y (T + 2)) :
    WP.Exact w (.branch (.eq i j) pos neg) x Q :=
  branch (fun hc => hpos (hi ▸ hj ▸ hc)) (fun hc => hneg (hi ▸ hj ▸ hc))

/-- An iteration of a loop whose condition holds: run the body, then the loop again from the data
it reaches, adding the two counts and the two instructions of the test and the jump back. -/
theorem loop_iter {body : Code B r} (hc : cond.Holds x)
    (h : WP.Exact w body x fun y T₁ =>
      WP.Exact w (.loop cond body) y fun z T₂ => Q z (T₂ + T₁ + 2)) :
    WP.Exact w (.loop cond body) x Q :=
  Cslib.Program.WP.loop_iter hc h

/-- Exit a loop whose condition fails in exactly two instructions. -/
theorem loop_exit {body : Code B r} (hc : ¬cond.Holds x) (h : Q x 2) :
    WP.Exact w (.loop cond body) x Q :=
  Cslib.Program.WP.loop_exit hc h

section Ops

variable {d s a i j : Fin r} {u v b' : ℕ}

/-- Setting register `d` to a fitting constant `v`. -/
theorem const (hfit : Fits w v) (h : Q (x.set d v) 1) :
    WP.Exact (B := B) w (.op (.const d v)) x Q :=
  of_exec (Exec.const hfit) h

/-- Copying register `s`, which holds `v`, into register `d`. -/
theorem copy (hs : x.regs s = v) (h : Q (x.set d v) 1) :
    WP.Exact (B := B) w (.op (.copy d s)) x Q :=
  of_exec Exec.copy (hs ▸ h)

/-- Loading the memory cell at address `u`, held by register `a`, into register `d`. -/
theorem load (ha : x.regs a = u) (hv : x.mem u = v) (h : Q (x.set d v) 1) :
    WP.Exact (B := B) w (.op (.load d a)) x Q :=
  of_exec Exec.load (ha ▸ hv ▸ h)

/-- Storing register `s`, which holds `v`, at address `u`, held by register `a`. -/
theorem store (ha : x.regs a = u) (hs : x.regs s = v) (h : Q (x.write u v) 1) :
    WP.Exact (B := B) w (.op (.store a s)) x Q :=
  of_exec Exec.store (ha ▸ hs ▸ h)

/-- A standard binary operation on registers holding `u` and `b'`, with fitting value `v`. -/
theorem bin {f : BinOp} (hi : x.regs i = u) (hj : x.regs j = b') (hv : f.eval u b' = v)
    (hfit : Fits w v) (h : Q (x.set d v) 1) : WP.Exact w (.op (.bin f d i j)) x Q :=
  of_exec (Exec.bin (hi ▸ hj ▸ hv ▸ hfit)) (hi ▸ hj ▸ hv ▸ h)

/-- Reading the word size into register `d`. -/
theorem width (h : Q (x.set d w) 1) : WP.Exact w (.op (.width d)) x Q :=
  of_exec Exec.width h

/-- An exact binary operation on registers holding `u` and `b'`, defined with fitting value `v`. -/
theorem exactBin {f : BinOp} (hi : x.regs i = u) (hj : x.regs j = b')
    (hv : f.evalExact u b' = some v) (hfit : Fits w v) (h : Q (x.set d v) 1) :
    WP.Exact w (.op (.exactBin f d i j)) x Q :=
  of_exec (Exec.op (by
    rw [Op.eval_exactBin, hi, hj, hv, Option.bind_some]
    exact Data.put_of_fits hfit)) h

/-- An exact subtraction `u - b'`, defined since `b' ≤ u`. -/
theorem exactSub (hi : x.regs i = u) (hj : x.regs j = b') (hle : b' ≤ u) (hv : u - b' = v)
    (hfit : Fits w v) (h : Q (x.set d v) 1) : WP.Exact w (.op (.exactBin .sub d i j)) x Q :=
  exactBin hi hj (by simp only [BinOp.evalExact, hle, ↓reduceIte, hv]) hfit h

/-- An exact division `u / b'`, defined since `b' ≠ 0`. -/
theorem exactDiv (hi : x.regs i = u) (hj : x.regs j = b') (hb : b' ≠ 0) (hv : u / b' = v)
    (hfit : Fits w v) (h : Q (x.set d v) 1) : WP.Exact w (.op (.exactBin .div d i j)) x Q :=
  exactBin hi hj (by simp only [BinOp.evalExact, hb, ↓reduceIte, hv]) hfit h

/-- An exact remainder `u % b'`, defined since `b' ≠ 0`. -/
theorem exactMod (hi : x.regs i = u) (hj : x.regs j = b') (hb : b' ≠ 0) (hv : u % b' = v)
    (hfit : Fits w v) (h : Q (x.set d v) 1) : WP.Exact w (.op (.exactBin .mod d i j)) x Q :=
  exactBin hi hj (by simp only [BinOp.evalExact, hb, ↓reduceIte, hv]) hfit h

/-- Reading the word size into register `d`, over the exact basis. -/
theorem exactWidth (h : Q (x.set d w) 1) : WP.Exact w (.op (.exactWidth d)) x Q :=
  of_exec (Exec.op (Op.eval_exactWidth w d x)) h

/-- An operation `f` of any basis on the registers `args`, with fitting value `v`, as over
`Basis.additive`; `hv` evaluates `f` on the values of the registers. -/
theorem alu {f : B.Op} {args : Fin (B.Arity f) → Fin r}
    (hv : B.interp w f (fun a => x.regs (args a)) = some v) (hfit : Fits w v)
    (h : Q (x.set d v) 1) : WP.Exact w (.op (.alu f d args)) x Q :=
  of_exec (Exec.alu hv hfit) h

end Ops

end WP.Exact

end Cslib.WordRAM

end
