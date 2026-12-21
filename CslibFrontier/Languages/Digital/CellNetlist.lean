/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.BoolExpr
import Mathlib.Data.List.GetD

/-!
# Cell netlists and the equivalence of cones

A **cell netlist** (`Cslib.Digital.CellNetlist`) is a synchronous netlist whose combinational
elements are library cells: each cell is a Boolean function of its input pins, given as an
expression (`Cslib.Digital.BoolExpr`, variable `k` being pin `k`), with the numbers of the
signals on its pins. Signals are numbered as in `Cslib.Digital.Netlist`: the inputs, the
flip-flop outputs, then one signal per cell (its output). A cell with several outputs is several
cells on the same pins.

The cells are a circuit code of CSLib's circuit library over the signature of cells
(`Cslib.Digital.CellNetlist.signature`: a function of `n` pins is an operation of arity `n`), so
one clock cycle is the library's evaluation of circuit codes (`Cslib.Circuits.evalCode`), as for
gate netlists. A cell netlist is well formed (`Cslib.Digital.CellNetlist.WellFormed`) when the
code passes the library's check (`Cslib.Circuits.codeCheck`: every cell reads only stable signals
and earlier cells), every variable of a cell's function is one of its pins
(`Cslib.Digital.BoolExpr.varsLt`), and every flip-flop input is an existing signal. So no pin of a
well-formed cell netlist reads a default value.

Cell netlists are compared with gate netlists cone by cone over the register boundary. The truth
table of a cell signal over a few stable signals (`Cslib.Digital.CellNetlist.truthTable`) is the
generic table of `Cslib.Digital.Netlist.truthTableBy`, the one the gate tables use, with cells as
the elements, and bit `a` of it is the signal's value for every `a < 2 ^ |S|`
(`Cslib.Digital.CellNetlist.testBit_truthTable`). Two kinds of conclusions:

* equal tables of a cell signal and a gate signal over variable lists of the same length give
  equal values for every assignment of the variables, the other stable signals following the
  valuations `c` and `c'` (`Cslib.Digital.CellNetlist.getD_signals_eq_of_truthTable_eq`);
* a checked certificate (`Cslib.Digital.CellNetlist.ConeCert`,
  `Cslib.Digital.CellNetlist.coneCheck`) gives equal values for **all** values `v` of the stable
  signals in a cycle, both netlists reading stable signal `k` as `v k`
  (`Cslib.Digital.CellNetlist.getD_signals_eq_of_coneCheck`), and so equal next states of two
  flip-flops whose inputs it relates (`Cslib.Digital.CellNetlist.step_eq_of_coneCheck`). The
  certificate's cones read only the listed stable signals, and a wide cone is split over a few
  variables fixed case by case (`Cslib.Digital.CellNetlist.coneCheckAt`), so that each table
  stays small.

## Main definitions

* `Cslib.Digital.CellNetlist`, `Cslib.Digital.CellNetlist.signature`,
  `Cslib.Digital.CellNetlist.interpretation`, `Cslib.Digital.CellNetlist.signals`,
  `Cslib.Digital.CellNetlist.step`, `Cslib.Digital.CellNetlist.WellFormed`.
* `Cslib.Digital.CellNetlist.coneClosed`, `Cslib.Digital.CellNetlist.truthTable`,
  `Cslib.Digital.CellNetlist.readsIn`.
* `Cslib.Digital.CellNetlist.ConeCert`, `Cslib.Digital.CellNetlist.coneCheckAt`,
  `Cslib.Digital.CellNetlist.coneCheck`.

## Main results

* `Cslib.Digital.CellNetlist.getD_signals_cell`: a cell's output is its function of its pins.
* `Cslib.Digital.CellNetlist.testBit_truthTable`: the bits of the truth table of a cell signal
  are its values.
* `Cslib.Digital.CellNetlist.truthTable_congr`: it depends on the valuation only where the cone
  reads.
* `Cslib.Digital.CellNetlist.getD_signals_eq_of_truthTable_eq`,
  `Cslib.Digital.CellNetlist.getD_signals_eq_of_coneCheckAt`,
  `Cslib.Digital.CellNetlist.getD_signals_eq_of_coneCheck`,
  `Cslib.Digital.CellNetlist.step_eq_of_coneCheck`.
-/

@[expose] public section

namespace Cslib.Digital

/-- A synchronous netlist of cells: `inputs` inputs, one D flip-flop per entry of `next` (the
signal on its input `D`), and the cells, each a Boolean function of its pins (variable `k` is pin
`k`) with the signals on its pins. -/
structure CellNetlist where
  /-- The number of inputs. -/
  inputs : ℕ
  /-- The signal on the input `D` of each flip-flop. -/
  next : List ℕ
  /-- The cells: the function and the signals on the pins. -/
  cells : List (BoolExpr × List ℕ)
  deriving DecidableEq, Repr

namespace CellNetlist

/-- The signature of cells: the operation `(n, e)` is the function `e` of `n` pins. -/
abbrev signature : Circuits.Signature where
  Op := ℕ × BoolExpr
  Arity o := o.1

/-- The Boolean meaning of a cell: its function, variable `k` reading pin `k` (and `false` when
there is no pin `k`, which a well-formed cell netlist rules out). -/
def interpretation : Circuits.Interpretation signature Bool :=
  fun o y => o.2.eval fun k => if h : k < o.1 then y ⟨k, h⟩ else false

variable (C : CellNetlist)

/-- The number of flip-flops. -/
abbrev regs : ℕ := C.next.length

/-- The number of stable signals (inputs and flip-flop outputs). -/
abbrev stable : ℕ := C.inputs + C.regs

/-- The cells as a circuit code on the stable signals: each cell is the operation of its function
on as many pins as it has signals. -/
def code : List (signature.Op × List ℕ) := C.cells.map fun c => ((c.2.length, c.1), c.2)

/-- The values of all signals in one clock cycle, from the inputs `u` and the state `x`: the cells
are evaluated in order (`Cslib.Circuits.evalCode`). -/
def signals (u : BitString C.inputs) (x : BitString C.regs) : List Bool :=
  Circuits.evalCode interpretation false (List.ofFn u ++ List.ofFn x) C.code

/-- **The step map**: flip-flop `i` takes the value of its input `D`. -/
def step (u : BitString C.inputs) (x : BitString C.regs) : BitString C.regs :=
  fun i => (C.signals u x).getD (C.next.getD i 0) false

/-- **Well-formedness**: every cell reads only signals numbered below its own (the cells are in
topological order, so there is no combinational loop), every variable of a cell's function is one
of its pins, and every flip-flop input is an existing signal. -/
def WellFormed : Bool :=
  Circuits.codeCheck signature C.stable C.code && C.cells.all (fun c => c.1.varsLt c.2.length) &&
    C.next.all (· < C.stable + C.cells.length)

/-! ### The value of a cell -/

/-- **A cell's output is its function of its pins**, in a well-formed cell netlist. -/
theorem getD_signals_cell {C : CellNetlist} (hC : C.WellFormed = true) (u : BitString C.inputs)
    (x : BitString C.regs) {i : ℕ} (hi : i < C.cells.length) :
    (C.signals u x).getD (C.stable + i) false =
      C.cells[i].1.eval fun k => C.cells[i].2[k]?.elim false ((C.signals u x).getD · false) := by
  have hcode : Circuits.Program.IsCodeFrom signature (List.ofFn u ++ List.ofFn x).length 0
      C.code := by
    simp only [WellFormed, Bool.and_eq_true] at hC
    simpa using Circuits.codeCheck_eq_true_iff.1 hC.1.1
  have hg : C.code[i]? = some ((C.cells[i].2.length, C.cells[i].1), C.cells[i].2) := by
    simp [code, hi]
  have h := Circuits.getD_evalCode interpretation false _ hcode hg
  simp only [List.length_append, List.length_ofFn] at h
  rw [signals, h, interpretation]
  congr 1
  funext k
  split_ifs with hk
  · rfl
  · simp [List.getElem?_eq_none (not_lt.1 hk)]

/-- A stable signal's value is the input or the state bit. -/
theorem getD_signals_stable {C : CellNetlist} (u : BitString C.inputs) (x : BitString C.regs)
    {k : ℕ} (hk : k < C.stable) :
    (C.signals u x).getD k false = (List.ofFn u ++ List.ofFn x).getD k false :=
  Circuits.getD_evalCode_of_lt _ _ _ _ (by simpa using hk)

/-! ### Truth tables on cones -/

/-- The operands of signal `j`, for a cell `j ≥ stable`: the signals on its pins (for `j` below
`stable`, those of cell `0`, which `coneClosed` and `truthTable` never read). -/
def cellArgs (j : ℕ) : List ℕ := (C.cells.getD (j - C.stable) (.const false, [])).2

/-- The word of cell `j ≥ stable` in `L` lanes, from the words `y` of its pins. It is not reduced
modulo `2 ^ L`: from words below `2 ^ L` it is below `2 ^ L`, as in `truthTable`. -/
def cellWord (L j : ℕ) (y : ℕ → ℕ) : ℕ :=
  (C.cells.getD (j - C.stable) (.const false, [])).1.evalWord L y

/-- **Closure of a cone**: every element is a cell, and every pin of it is a stable signal or a
cell earlier in the list. -/
def coneClosed : List ℕ → List ℕ → Bool :=
  Netlist.coneClosedBy C.stable C.cellArgs (C.stable + C.cells.length)

/-- The signal `j` and the cells of `cone` read only stable signals of `L` (and cells). -/
def readsIn (L cone : List ℕ) (j : ℕ) : Bool := Netlist.readsInBy C.stable C.cellArgs L cone j

/-- **The truth table of signal `j`** over the variables `S`, with the valuation `c` of the other
stable signals, from the cone `cone` (`Cslib.Digital.Netlist.truthTableBy` with cells as the
elements). -/
def truthTable (S : List ℕ) (c : ℕ → Bool) (cone : List ℕ) (j : ℕ) : ℕ :=
  Netlist.truthTableBy C.stable C.cellArgs C.cellWord S c cone j

variable {C}

/-- **The truth table of a cell signal**: for a well-formed cell netlist and a closed cone, bit
`a < 2 ^ |S|` of the table of a stable signal or of a cell of the cone is the signal's value in the
cycle whose stable signals are `stableAssign S c a`. -/
theorem testBit_truthTable (hC : C.WellFormed = true) (S : List ℕ) (c : ℕ → Bool)
    {cone : List ℕ} (hc : C.coneClosed [] cone = true) {j : ℕ}
    (hj : j < C.stable ∨ j ∈ cone) {a : ℕ} (ha : a < 2 ^ S.length) :
    (C.truthTable S c cone j).testBit a =
      (C.signals (fun i : Fin C.inputs => Netlist.stableAssign S c a i)
        (fun r : Fin C.regs => Netlist.stableAssign S c a (C.inputs + r))).getD j false := by
  set u : BitString C.inputs := fun i => Netlist.stableAssign S c a i
  set x : BitString C.regs := fun r => Netlist.stableAssign S c a (C.inputs + r)
  rw [truthTable]
  refine Netlist.testBit_truthTableBy (st := C.stable) (args := C.cellArgs) (ops := C.cellWord)
    (n := C.stable + C.cells.length) (S := S) (c := c) (a := a)
    (val := fun j => (C.signals u x).getD j false) (fun k hk => ?_) (fun g hg hgn y hy => ?_) hc hj
  · rw [getD_signals_stable u x hk]
    exact Netlist.testBit_stableWord_ofFn S c ha hk
  · have hi : g - C.stable < C.cells.length := by omega
    have hval := getD_signals_cell hC u x hi
    rw [Nat.add_sub_cancel' hg] at hval
    have hgg : C.cells.getD (g - C.stable) (.const false, []) = C.cells[g - C.stable] :=
      List.getD_eq_getElem _ _ hi
    simp only [cellWord, hgg, BoolExpr.testBit_evalWord ha, hval]
    congr 1
    funext k
    rw [hy k]
    simp only [cellArgs, hgg]

/-- **The table depends on the valuation only on what the cone reads**: if the cone reads only
stable signals of `L`, and `c` and `c'` agree on the signals of `L` outside the variables `S`, the
tables are equal. -/
theorem truthTable_congr {S L : List ℕ} {c c' : ℕ → Bool} {cone : List ℕ} {j : ℕ}
    (hr : C.readsIn L cone j = true) (hc : ∀ k ∈ L, k ∉ S → c k = c' k) :
    C.truthTable S c cone j = C.truthTable S c' cone j :=
  Netlist.truthTableBy_congr (st := C.stable) (args := C.cellArgs) hr hc

/-- **Equal truth tables give equal signals**: if a signal `j` of a cell netlist and a signal `k`
of a gate netlist have the same table over variables `S` and `S'` of the same length (with the
valuations `c` and `c'` of the other stable signals), then for every assignment `a` of the
variables (bit `p` of `a` to `S[p]` and to `S'[p]`, the other stable signals following `c` and
`c'`; a variable listed twice takes the bit of its first position) the two signals have the same
value. -/
theorem getD_signals_eq_of_truthTable_eq (hC : C.WellFormed = true) {N : Netlist}
    (hN : N.WellFormed = true) {S S' : List ℕ} (hS : S.length = S'.length) {c c' : ℕ → Bool}
    {cone cone' : List ℕ} (hc : C.coneClosed [] cone = true) (hc' : N.coneClosed [] cone' = true)
    {j k : ℕ} (hj : j < C.stable ∨ j ∈ cone) (hk : k < N.inputs + N.regs ∨ k ∈ cone')
    (h : C.truthTable S c cone j = N.truthTable S' c' cone' k) (a : ℕ) :
    (C.signals (fun i : Fin C.inputs => Netlist.stableAssign S c a i)
        (fun r : Fin C.regs => Netlist.stableAssign S c a (C.inputs + r))).getD j false =
      (N.signals (fun i : Fin N.inputs => Netlist.stableAssign S' c' a i)
        (fun r : Fin N.regs => Netlist.stableAssign S' c' a (N.inputs + r))).getD k false := by
  have ha : a % 2 ^ S.length < 2 ^ S.length := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [← Netlist.stableAssign_mod_two_pow S c a, ← Netlist.stableAssign_mod_two_pow S' c' a, ← hS,
    ← testBit_truthTable hC S c hc hj ha, h, Netlist.testBit_truthTable hN S' c' hc' hk (hS ▸ ha)]

/-! ### Certificates of equivalence, split over a few variables -/

/-- A certificate that the cell signal `cell` (on the cone `cellCone`) and the gate signal `gate`
(on `gateCone`) are equal: their tables over the variables `vars` are equal for every assignment
of the variables `split`, and both cones read only stable signals of `vars ++ split`. Splitting
keeps each table at `2 ^ vars.length` bits. -/
structure ConeCert where
  /-- The variables of the tables. -/
  vars : List ℕ
  /-- The variables fixed case by case. -/
  split : List ℕ
  /-- The cone of the cell signal. -/
  cellCone : List ℕ
  /-- The cone of the gate signal. -/
  gateCone : List ℕ
  /-- The cell signal. -/
  cell : ℕ
  /-- The gate signal. -/
  gate : ℕ
  deriving DecidableEq, Repr

variable (C) in
/-- **The check of one case of a certificate**: closed cones containing the two signals, reads
within `vars ++ split`, and equal tables when the variables `split` take the bits of `hi`. -/
def coneCheckAt (N : Netlist) (z : ConeCert) (hi : ℕ) : Bool :=
  C.coneClosed [] z.cellCone && N.coneClosed [] z.gateCone &&
    (decide (z.cell < C.stable) || z.cellCone.contains z.cell) &&
    (decide (z.gate < N.inputs + N.regs) || z.gateCone.contains z.gate) &&
    C.readsIn (z.vars ++ z.split) z.cellCone z.cell &&
    N.readsIn (z.vars ++ z.split) z.gateCone z.gate &&
    C.truthTable z.vars (Netlist.stableAssign z.split (fun _ => false) hi) z.cellCone z.cell ==
      N.truthTable z.vars (Netlist.stableAssign z.split (fun _ => false) hi) z.gateCone z.gate

variable (C) in
/-- **The check of a certificate**: every one of its `2 ^ split.length` cases. -/
def coneCheck (N : Netlist) (z : ConeCert) : Bool :=
  (List.range (2 ^ z.split.length)).all (C.coneCheckAt N z)

/-- A certificate checks exactly when each of its cases does. -/
theorem coneCheck_iff {N : Netlist} {z : ConeCert} :
    C.coneCheck N z = true ↔ ∀ hi < 2 ^ z.split.length, C.coneCheckAt N z hi = true := by
  simp [coneCheck, List.all_eq_true, List.mem_range]

/-- **One checked case gives equal signals on its cycles**: for values `v` of the stable signals
(input `i` is `v i`, flip-flop `r` is `v (inputs + r)` in each netlist), if the case of the
certificate given by the values of `v` on the variables `split` checks, the cell signal and the
gate signal are equal. -/
theorem getD_signals_eq_of_coneCheckAt (hC : C.WellFormed = true) {N : Netlist}
    (hN : N.WellFormed = true) {z : ConeCert} (v : ℕ → Bool)
    (h : C.coneCheckAt N z (Netlist.encodeBits v z.split) = true) :
    (C.signals (fun i : Fin C.inputs => v i) (fun r : Fin C.regs => v (C.inputs + r))).getD
        z.cell false =
      (N.signals (fun i : Fin N.inputs => v i) (fun r : Fin N.regs => v (N.inputs + r))).getD
        z.gate false := by
  simp only [coneCheckAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hcC, hcN⟩, hjC⟩, hjN⟩, hrC⟩, hrN⟩, htab⟩ := h
  set lo := Netlist.encodeBits v z.vars
  have key : Netlist.stableAssign z.vars v lo = v := by
    funext k
    rw [Netlist.stableAssign_encodeBits]
    split_ifs <;> rfl
  have hlo : lo < 2 ^ z.vars.length := Netlist.encodeBits_lt v _
  -- on the split variables, `v` is the valuation of the case
  have hcc : ∀ k ∈ z.vars ++ z.split, k ∉ z.vars →
      v k = Netlist.stableAssign z.split (fun _ => false) (Netlist.encodeBits v z.split) k := by
    intro k hk hkv
    have hks : k ∈ z.split := by simpa [hkv] using hk
    rw [Netlist.stableAssign_encodeBits]
    simp [hks]
  have eC := testBit_truthTable hC z.vars v hcC hjC hlo
  have eN := Netlist.testBit_truthTable hN z.vars v hcN hjN hlo
  rw [key] at eC eN
  rw [← eC, ← eN, truthTable_congr hrC hcc, Netlist.truthTable_congr hrN hcc, htab]

/-- **A checked certificate gives equal signals in every cycle**: for all values `v` of the
stable signals, the cell signal and the gate signal are equal. -/
theorem getD_signals_eq_of_coneCheck (hC : C.WellFormed = true) {N : Netlist}
    (hN : N.WellFormed = true) {z : ConeCert} (h : C.coneCheck N z = true) (v : ℕ → Bool) :
    (C.signals (fun i : Fin C.inputs => v i) (fun r : Fin C.regs => v (C.inputs + r))).getD
        z.cell false =
      (N.signals (fun i : Fin N.inputs => v i) (fun r : Fin N.regs => v (N.inputs + r))).getD
        z.gate false :=
  getD_signals_eq_of_coneCheckAt hC hN v (coneCheck_iff.1 h _ (Netlist.encodeBits_lt v _))

/-- **Across the register boundary**: if a checked certificate relates the input `D` of
flip-flop `r` of the cell netlist to the input `D` of flip-flop `r'` of the gate netlist, the two
flip-flops take the same next value from all values `v` of the stable signals. -/
theorem step_eq_of_coneCheck (hC : C.WellFormed = true) {N : Netlist}
    (hN : N.WellFormed = true) {z : ConeCert} (h : C.coneCheck N z = true) {r : Fin C.regs}
    {r' : Fin N.regs} (hr : C.next.getD r 0 = z.cell) (hr' : N.next.getD r' 0 = z.gate)
    (v : ℕ → Bool) :
    C.step (fun i => v i) (fun s => v (C.inputs + s)) r =
      N.step (fun i => v i) (fun s => v (N.inputs + s)) r' := by
  rw [step, Netlist.step, hr, hr']
  exact getD_signals_eq_of_coneCheck hC hN h v

/-! ### Examples -/

/-- `mux2`: output `A0` if `S = 0`, else `A1`; pins `A0 A1 S` are variables `0 1 2`. -/
private def mux2 : BoolExpr := .xor (.var 0) (.and (.var 2) (.xor (.var 0) (.var 1)))

/-- One multiplexer cell on the inputs `0 1 2` (signal `3`). -/
private def muxCells : CellNetlist := ⟨3, [], [(mux2, [0, 1, 2])]⟩

/-- The same multiplexer from gates: `(A0 ∧ ¬S) ∨ (A1 ∧ S)` (signal `6`). -/
private def muxGates : Netlist :=
  ⟨3, [], [(.not, [2]), (.and, [0, 3]), (.and, [1, 2]), (.or, [4, 5])]⟩

private example : muxCells.WellFormed = true ∧ muxGates.WellFormed = true ∧
    muxCells.coneClosed [] [3] = true ∧ muxGates.coneClosed [] [3, 4, 5, 6] = true ∧
    muxCells.truthTable [0, 1, 2] (fun _ => false) [3] 3 =
      muxGates.truthTable [0, 1, 2] (fun _ => false) [3, 4, 5, 6] 6 := by
  decide +kernel

/-- With the data pins swapped (`A1` if `S = 0`), the tables differ. -/
private example :
    (CellNetlist.mk 3 [] [(mux2, [1, 0, 2])]).truthTable [0, 1, 2] (fun _ => false) [3] 3 ≠
      muxGates.truthTable [0, 1, 2] (fun _ => false) [3, 4, 5, 6] 6 := by
  decide +kernel

/-- End to end: the multiplexer cell equals the gates for all input values, by a certificate
split over the select input. -/
private example (v : ℕ → Bool) :
    (muxCells.signals (fun i : Fin muxCells.inputs => v i)
        (fun r : Fin muxCells.regs => v (muxCells.inputs + r))).getD 3 false =
      (muxGates.signals (fun i : Fin muxGates.inputs => v i)
        (fun r : Fin muxGates.regs => v (muxGates.inputs + r))).getD 6 false :=
  getD_signals_eq_of_coneCheck (by decide +kernel) (by decide +kernel)
    (z := ⟨[0, 1], [2], [3], [3, 4, 5, 6], 3, 6⟩) (by decide +kernel) v

/-- A cell netlist with a flip-flop (signal `2`, its input the cell `4`) and a two-cell cone:
`q' = a ∧ (b ⊕ q)` for the inputs `a b` (signals `0 1`). -/
private def ffCells : CellNetlist :=
  ⟨2, [4], [(.xor (.var 0) (.var 1), [1, 2]), (.and (.var 0) (.var 1), [0, 3])]⟩

/-- The same from gates, with the inputs in the other order (`b a` as signals `0 1`). -/
private def ffGates : Netlist := ⟨2, [4], [(.xor, [0, 2]), (.and, [1, 3])]⟩

/-- With the variables aligned as `S = [a, b, q] = [0, 1, 2]` and `S' = [1, 0, 2]`, the tables of
the two flip-flop inputs are equal, so they agree for every assignment `x` of `a b q`. -/
private example (x : ℕ) :
    (ffCells.signals (fun i : Fin ffCells.inputs => Netlist.stableAssign [0, 1, 2] (fun _ => false)
        x i) (fun r : Fin ffCells.regs => Netlist.stableAssign [0, 1, 2] (fun _ => false) x
          (ffCells.inputs + r))).getD 4 false =
      (ffGates.signals (fun i : Fin ffGates.inputs => Netlist.stableAssign [1, 0, 2]
        (fun _ => false) x i) (fun r : Fin ffGates.regs => Netlist.stableAssign [1, 0, 2]
          (fun _ => false) x (ffGates.inputs + r))).getD 4 false :=
  getD_signals_eq_of_truthTable_eq (C := ffCells) (N := ffGates) (S := [0, 1, 2])
    (S' := [1, 0, 2]) (c := fun _ => false) (c' := fun _ => false) (cone := [3, 4])
    (cone' := [3, 4]) (j := 4) (k := 4) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (.inr (by simp)) (.inr (by simp)) (by decide +kernel) x

/-- A certificate whose variables leave out the flip-flop the cone reads is rejected; one step
of the cell netlist from `a = b = 1`, `q = 0` loads `1`. -/
private example :
    ffCells.coneCheck ffGates ⟨[0, 1], [], [3, 4], [3, 4], 4, 4⟩ = false ∧
      ffCells.step (fun _ => true) (fun _ => false) ⟨0, by decide⟩ = true := by
  decide +kernel

/-- The flip-flop from gates with the inputs in the same order as the cells takes the same next
value in every cycle, by a certificate over the three stable signals. -/
private example (v : ℕ → Bool) :
    ffCells.step (fun i => v i) (fun s => v (ffCells.inputs + s)) ⟨0, by decide⟩ =
      (Netlist.mk 2 [4] [(.xor, [1, 2]), (.and, [0, 3])]).step (fun i => v i)
        (fun s => v (2 + s)) ⟨0, by decide⟩ :=
  step_eq_of_coneCheck (by decide +kernel) (by decide +kernel)
    (z := ⟨[0, 1, 2], [], [3, 4], [3, 4], 4, 4⟩) (by decide +kernel) rfl rfl v

/-- **Missing pins are rejected**: `mux2` on two pins (its select `var 2` has no signal), a cell
reading a variable of a cell without pins, a cell reading its own output, and a flip-flop input
beyond the last signal. -/
private example : (CellNetlist.mk 2 [] [(mux2, [0, 1])]).WellFormed = false ∧
    (CellNetlist.mk 0 [] [(.not (.var 0), [])]).WellFormed = false ∧
    (CellNetlist.mk 1 [] [(.var 0, [1])]).WellFormed = false ∧
    (CellNetlist.mk 1 [3] [(.var 0, [0])]).WellFormed = false := by
  decide +kernel

end CellNetlist

end Cslib.Digital
