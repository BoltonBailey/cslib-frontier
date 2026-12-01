/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCase3Code
-- `import all`: runs the private `pairFilterCode` (the filter of the pair records) on its own
import all CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedOpsCode
public meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCase3Code

/-!
# Tests for the Word-RAM code of the packed state of the `4n - 9d` refuter

`substPass` is run with `Code.eval` on windows of rows at several bases, with junk in every other
register and in the memory around the window. Each run checks that every row `r` of the window
became `substWord v u r`, that the instruction count is within the proved `14 m + 9`, that every
register from `14` on and every cell outside the window is unchanged; the empty window is included.
The word primitives are run on junk register files with their arguments set, and their results
compared with `clearBit`, `setBit`, `argWord`, `litWordOf` and `substOut` over small ranges of
arguments, with the instruction counts and the register frame. `gatePass` is run on windows of gate
rows whose arguments are constants, the rerouted name and other names, for both negation bits and
the empty window, and compared row by row with `substRow`. `substStateCode` is run on the memory
image of a small packed state (with junk around it) for every name, argument code and negation bit,
and the result is read back as the image of `PackedState.subst`, with the instruction count, the
register frame, the literal row left in `Reg.passWord` and the memory outside the touched cells;
the same state without equation words is the case of an empty equation table. The state operations
`dropTrivialEqnCode`, `dropEqnCode`, `deleteGateCode`, `deleteEqnCode`, `addPairCode`, `swapCode`,
`moveAffineCode` and `restrictCode` are run on the same image over all their small arguments
(`addPairCode` and `restrictCode` also on the state without pairs, `restrictCode` also on a state
with four pair records)
and checked the same way, with every cell below `70` outside the cells the operation may write
unchanged; the filter of the pair records in `restrictCode` is also run on its own on the four
records, for every name below `6`. `freshEqnCode` is run on images whose equation words are alive or
dead in several patterns, and compared with `pFreshEqn`; the term searches `bothBitsCode` and
`otherBitCode` on all words below `2 ^ 5` against `List.find?`; `readerCode` on the image for every
gate name and several gate masks against `pFindReader`. The searches of `PackedSearchCode` are run
the same way: `rowLitCode` on every row with a truth table below `16` and argument codes below `6`
against `rowLit`, and `pairSearchCode` for every name and parameter mask on a state with four pair
records (and without records) against `pFindPair`. Module client `example`s derive `pFindPair` from
the pair search and apply `exec_freshEqnCode` and `exec_readerCode` on an image. `childrenCode` is
run for every name and gate mask (and for a state where no name has a child) against the first two
children of `pGetChildren`, `evalAuxCode` for every parameter mask, auxiliary name and unit
assignment against `pEvaluateAux` (also with no equation words), with the memory outside its scratch
window, and `findAffineRepCode` for every parameter mask and auxiliary name (with and without
equation words, and on a state with a nonzero mask) against `pFindAffineRep`; `pairSearchCode` is
also run with a set parameter bit but no record. Module client `example`s decode the first child,
compute the constant of `pFindAffineRep` from `exec_evalAuxCode` through `pEvaluateAux_eq_N`, read
the representation of `findAffineRep` off `findAffineRepCode` and apply `exec_rowLitCode` on the
image. The step programs (`pDeleteEqnCode`, `deleteConstraintCode`, `deleteDeadGateCode`,
`moveAffineStepCode`, `pUnitDeleteCode`, `pairCreationCode`, `degeneratePairCode`,
`pairInSystemCode`, `partnersShareChildCode`) are run on the image for every equation name, child
code, gate name and
parameter and compared with `pDeleteEqn`, `pDeleteConstraint` and `pApplyStep`; module clients
perform `.deleteConstantGate J`, `.deleteShortEqn e`, `.moveAffine J` and `.deleteUnitParam x e`
from `Rep` (two steps also chained through `CodeOK`) and `.pairCreation G` from `CodeOK`. Module
client `example`s apply `exec_substPass`, the execution theorems of the word primitives,
`exec_gatePass`, the word lemmas of `Stored`, the execution theorems of the state operations at any
layout (`exec_dropTrivialEqnCode`, `exec_dropEqnCode`, `exec_deleteGateCode`, `exec_deleteEqnCode`,
`exec_addPairCode`, `exec_swapCode`, `exec_moveAffineCode`), and `exec_substStateCode` and
`exec_restrictCode` on the image `Stored` of a represented state.
-/

set_option linter.hashCommand false

public section

namespace CslibFrontierTests.Refuter4nPackedCode

open Cslib.WordRAM Cslib.Algorithms.WordRAM.Refuter4n

/-- Arguments of the pass in their registers, junk in the others. -/
def regs₀ (a m v u : ℕ) (i : Fin 32) : ℕ :=
  if i = Reg.passBase then a else if i = Reg.passLen then m else if i = Reg.passVar then v
  else if i = Reg.passWord then u else 1000 + 17 * i.val

/-- The rows `W` at `a`, junk elsewhere. -/
def mem₀ (a : ℕ) (W : List ℕ) (c : ℕ) : ℕ :=
  if a ≤ c ∧ c < a + W.length then W.getD (c - a) 0 else 7 * c + 3

/-- Run `substPass` at width `w` and check rows, instruction count, registers and frame. -/
def okPass (w a v u : ℕ) (W : List ℕ) : Bool :=
  let x : Data 32 := ⟨regs₀ a W.length v u, mem₀ a W⟩
  match substPass.eval w (W.length + 1) x with
  | some (y, t) =>
    t ≤ 14 * W.length + 9 &&
      (List.range W.length).all (fun j => y.mem (a + j) == substWord v u (W.getD j 0)) &&
      (List.finRange 32).all (fun i => i.val < 14 || y.regs i == x.regs i) &&
      (List.range (a + W.length + 8)).all fun c =>
        (a ≤ c && c < a + W.length) || y.mem c == x.mem c
  | none => false

-- names `v ≤ 5`, rows below `2 ^ 6`, width `16`
#guard okPass 16 40 2 0b100101 [0b000100, 0b010011, 0b111111, 0, 0b100000]
#guard okPass 16 3 0 0b000011 [1, 2, 3, 4, 5, 6, 7]
#guard okPass 16 100 5 0b010101 [0b100000, 0b011111, 0b111110]
#guard okPass 16 9 4 0 [0b010000, 0b010001]
#guard okPass 16 12 3 0b001000 []

-- the pass on a window of five rows, read back
#guard (substPass.eval 16 6 ⟨regs₀ 40 5 2 0b100101, mem₀ 40 [0b000100, 0b010011, 0b111111, 0,
  0b100000]⟩).map (fun yt => (List.range 5).map fun j => yt.1.mem (40 + j)) =
  some [0b100101, 0b010011, 0b011110, 0, 0b100000]

/-- Junk registers with the arguments of a word primitive. -/
def wregs (a b c d N : ℕ) (i : Fin 32) : ℕ :=
  if i = Reg.argA then a else if i = Reg.argB then b else if i = Reg.argC then c
  else if i = Reg.argD then d else if i = Reg.argN then N else 500 + 3 * i.val

/-- Run a word primitive at width `16`: result within `T` instructions, frame from `14` on. -/
def okWord (code : Code .standard 32) (T a b c d N v : ℕ) : Bool :=
  let x : Data 32 := ⟨wregs a b c d N, fun c => 2 * c + 1⟩
  match code.eval 16 1 x with
  | some (y, t) => t ≤ T && y.regs Reg.result == v &&
      (List.finRange 32).all (fun i => i.val < 14 || y.regs i == x.regs i) &&
      (List.range 40).all fun c => y.mem c == x.mem c
  | none => false

#guard (List.range 64).all fun a => (List.range 6).all fun i =>
  okWord clearBitCode 4 a i 0 0 0 (clearBit a i) && okWord setBitCode 3 a i 0 0 0 (setBit a i)
#guard (List.range 6).all fun N => (List.range (N + 2)).all fun a =>
  okWord argWordCode 6 a 0 0 0 N (argWord N a) &&
    (List.range 2).all fun ln => okWord litWordCode 8 a 0 ln 0 N (litWordOf N a ln)
#guard (List.range 5).all fun v => (List.range 8).all fun la => (List.range 2).all fun ln =>
  (List.range 20).all fun o => okWord substOutCode 9 v la ln o 0 (substOut v la ln o)

/-- Arguments of the gate pass in their registers, junk in the others. -/
def gregs (G m v la ln : ℕ) (i : Fin 32) : ℕ :=
  if i = Reg.passBase then G else if i = Reg.passLen then m else if i = Reg.passVar then v
  else if i = Reg.argB then la else if i = Reg.argC then ln else 700 + 11 * i.val

/-- The gate rows `R` at `G`, junk elsewhere. -/
def gmem (G : ℕ) (R : List GateRow) (c : ℕ) : ℕ :=
  if G ≤ c ∧ c < G + 3 * R.length then
    let r := R.getD ((c - G) / 3) ⟨0, 0, 0⟩
    match (c - G) % 3 with
    | 0 => r.tt
    | 1 => r.left
    | _ => r.right
  else 5 * c + 2

/-- Run `gatePass` at width `16` and check rows, instruction count, registers and frame. -/
def okGate (G v la ln : ℕ) (R : List GateRow) : Bool :=
  let x : Data 32 := ⟨gregs G R.length v la ln, gmem G R⟩
  match gatePass.eval 16 (R.length + 1) x with
  | some (y, t) =>
    t ≤ 37 * R.length + 7 &&
      (List.range R.length).all (fun J =>
        let r := substRow v la ln (R.getD J ⟨0, 0, 0⟩)
        y.mem (G + 3 * J) == r.tt && y.mem (G + 3 * J + 1) == r.left &&
          y.mem (G + 3 * J + 2) == r.right) &&
      (List.finRange 32).all (fun i => i.val < 14 || y.regs i == x.regs i) &&
      (List.range (G + 3 * R.length + 8)).all fun c =>
        (G ≤ c && c < G + 3 * R.length) || y.mem c == x.mem c
  | none => false

/-- Gate rows reading the constants, the name `3` (code `5`) and other names. -/
def rows₀ : List GateRow :=
  [⟨0b1000, 5, 4⟩, ⟨0b0110, 2, 5⟩, ⟨0b1110, 5, 5⟩, ⟨0b0001, 0, 1⟩, ⟨0b1011, 6, 5⟩,
    ⟨0b0111, 4, 2⟩]

#guard (List.range 2).all fun ln => (List.range 7).all fun la =>
  okGate 20 3 la ln rows₀ && okGate 3 3 la ln rows₀.reverse
#guard (List.range 16).all fun t => (List.range 2).all fun ln =>
  okGate 9 0 3 ln [⟨t, 2, 2⟩, ⟨t, 2, 3⟩, ⟨t, 3, 2⟩, ⟨t, 4, 5⟩]
#guard okGate 7 1 0 1 []

/-- Module client: the public execution theorem of the substitution pass. -/
example {w n a v u : ℕ} (W : List ℕ) (x : Data 32) (ha : x.regs Reg.passBase = a)
    (hm : x.regs Reg.passLen = W.length) (hv : x.regs Reg.passVar = v)
    (hu : x.regs Reg.passWord = u) (hvn : v ≤ n)
    (hun : u < 2 ^ (n + 1)) (hn : Fits w (2 ^ (n + 1) - 1)) (hmfit : Fits w (a + W.length))
    (hmem : ∀ j < W.length, x.mem (a + j) = W.getD j 0) (hWlt : ∀ r ∈ W, r < 2 ^ (n + 1)) :
    ∃ y, ExecWithin w substPass x y (14 * W.length + 9) ∧
      ∀ j < W.length, y.mem (a + j) = substWord v u (W.getD j 0) := by
  obtain ⟨y, hy, -, hrow, -⟩ :=
    exec_substPass W x ha hm hv hu hvn hun hn hmfit hmem hWlt
  exact ⟨y, hy, hrow⟩

/-- Module client: the word primitives, chained on one state. -/
example {w N la ln : ℕ} (x : Data 32) (ha : x.regs Reg.argA = la) (hl : x.regs Reg.argC = ln)
    (hN : x.regs Reg.argN = N) (haN : la < N + 2) (hln : ln ≤ 1) (h4 : 4 ≤ w)
    (hn : Fits w (2 ^ (N + 1) - 1)) :
    ∃ y, ExecWithin w litWordCode x y 8 ∧ y.regs Reg.result = litWordOf N la ln ∧
      y.regs Reg.argN = N := by
  obtain ⟨y, hy, -, hr, hres⟩ := exec_litWordCode x ha hl hN haN hln h4 hn
  exact ⟨y, hy, hres, (hr _ (by decide)).trans hN⟩

/-- Module client: `clearBitCode`, `setBitCode`, `argWordCode` and `substOutCode`. -/
example {w a i N v la ln o : ℕ} (x : Data 32) (ha : x.regs Reg.argA = a)
    (hi : x.regs Reg.argB = i) (hfa : Fits w a) (hfi : Fits w (2 ^ i)) (hN : x.regs Reg.argN = N)
    (haN : a < N + 2) (h4 : 4 ≤ w) (hn : Fits w (2 ^ (N + 1) - 1)) (hv : x.regs Reg.argA = v)
    (hla : x.regs Reg.argB = la) (hl : x.regs Reg.argC = ln) (ho : x.regs Reg.argD = o)
    (hln : ln ≤ 1) (hfo : Fits w o) (hfv : Fits w (v + 2)) (hfl : Fits w (2 * la + 1)) :
    (∃ y, ExecWithin w clearBitCode x y 4 ∧ y.regs Reg.result = clearBit a i) ∧
      (∃ y, ExecWithin w setBitCode x y 3 ∧ y.regs Reg.result = setBit a i) ∧
      (∃ y, ExecWithin w argWordCode x y 6 ∧ y.regs Reg.result = argWord N a) ∧
      ∃ y, ExecWithin w substOutCode x y 9 ∧ y.regs Reg.result = substOut v la ln o := by
  obtain ⟨y₁, h₁, -, -, r₁⟩ := exec_clearBitCode x ha hi hfa hfi
  obtain ⟨y₂, h₂, -, -, r₂⟩ := exec_setBitCode x ha hi hfa hfi
  obtain ⟨y₃, h₃, -, -, r₃⟩ := exec_argWordCode x ha hN haN h4 hn
  obtain ⟨y₄, h₄, -, -, r₄⟩ := exec_substOutCode x hv hla hl ho hln hfo hfv hfl
  exact ⟨⟨y₁, h₁, r₁⟩, ⟨y₂, h₂, r₂⟩, ⟨y₃, h₃, r₃⟩, y₄, h₄, r₄⟩

/-- Module client: the public execution theorem of the gate-row pass. -/
example {w G v la ln : ℕ} (R : List GateRow) (x : Data 32) (hG : x.regs Reg.passBase = G)
    (hm : x.regs Reg.passLen = R.length) (hv : x.regs Reg.passVar = v)
    (hla : x.regs Reg.argB = la) (hln : x.regs Reg.argC = ln) (hln1 : ln ≤ 1) (h4 : 4 ≤ w)
    (hfit : Fits w (G + 3 * R.length)) (hfv : Fits w (v + 2)) (hR : ∀ r ∈ R, Fits w r.tt)
    (hrows : ∀ J < R.length, x.mem (G + 3 * J) = (R.getD J ⟨0, 0, 0⟩).tt ∧
      x.mem (G + 3 * J + 1) = (R.getD J ⟨0, 0, 0⟩).left ∧
      x.mem (G + 3 * J + 2) = (R.getD J ⟨0, 0, 0⟩).right) :
    ∃ y, ExecWithin w gatePass x y (37 * R.length + 7) ∧
      ∀ J < R.length, y.mem (G + 3 * J + 1) = (substRow v la ln (R.getD J ⟨0, 0, 0⟩)).left := by
  obtain ⟨y, hy, -, hrow, -⟩ :=
    exec_gatePass R x hG hm hv hla hln hln1 h4 hfit hfv hR hrows
  exact ⟨y, hy, fun J hJ => by obtain ⟨-, h, -⟩ := hrow J hJ; exact h⟩

/-- The memory image of `P` at `b`, junk elsewhere. -/
def imageMem (b N E n : ℕ) (P : PackedState) (c : ℕ) : ℕ :=
  let Q := b + 5 + 3 * N
  if c < b then 9 * c + 1
  else if c = b then P.params else if c = b + 1 then P.aux else if c = b + 2 then P.gates
  else if c = b + 3 then P.out else if c = b + 4 then P.pairs.length
  else if c < Q then
    let r := P.gateRows.getD ((c - (b + 5)) / 3) ⟨0, 0, 0⟩
    match (c - (b + 5)) % 3 with
    | 0 => r.tt
    | 1 => r.left
    | _ => r.right
  else if c < Q + E then P.eqnRows.getD (c - Q) 0
  else if c < Q + E + n then P.phiRows.getD (c - (Q + E)) 0
  else if c < Q + E + n + 2 * P.pairs.length then
    let pr := P.pairs.getD ((c - (Q + E + n)) / 2) (0, 0)
    if (c - (Q + E + n)) % 2 = 0 then pr.1 else pr.2
  else 9 * c + 1

/-- `mem` holds the image of `P` at `b` (the words of `Stored` at the layout `⟨b, N, E, n⟩`, read
up to `N`, `E`, `n` and the number of pair records, checked). -/
def isImage (b N E n : ℕ) (P : PackedState) (mem : ℕ → ℕ) : Bool :=
  let Q := b + 5 + 3 * N
  mem b == P.params && mem (b + 1) == P.aux && mem (b + 2) == P.gates && mem (b + 3) == P.out &&
    mem (b + 4) == P.pairs.length &&
    (List.range N).all (fun J =>
      let r := P.gateRows.getD J ⟨0, 0, 0⟩
      mem (b + 5 + 3 * J) == r.tt && mem (b + 5 + 3 * J + 1) == r.left &&
        mem (b + 5 + 3 * J + 2) == r.right) &&
    (List.range E).all (fun e => mem (Q + e) == P.eqnRows.getD e 0) &&
    (List.range n).all (fun i => mem (Q + E + i) == P.phiRows.getD i 0) &&
    (List.range P.pairs.length).all fun j =>
      mem (Q + E + n + 2 * j) == (P.pairs.getD j (0, 0)).1 &&
        mem (Q + E + n + 2 * j + 1) == (P.pairs.getD j (0, 0)).2

/-- A small packed state: `4` names, `3` equation words, `2` parameter rows, one pair. -/
def P₀ : PackedState where
  params := 0b0011
  aux := 0b0100
  gates := 0b1000
  gateRows := [⟨8, 5, 4⟩, ⟨6, 2, 3⟩, ⟨14, 0, 5⟩, ⟨1, 3, 3⟩]
  eqnRows := [0b100011, 0b101100, 0]
  out := 7
  pairs := [(4, 7)]
  phiRows := [0b00011, 0b10100]

/-- `P₀` without equation words: the equation table is empty. -/
def P₁ : PackedState := { P₀ with eqnRows := [] }

/-- Run `substStateCode` on the image of `P` (four names, `E` equation words, two parameter rows)
at `b = 10` and check the image of `P.subst 4 v la ln`, the instruction count, the literal row in
`Reg.passWord`, the register frame and every cell outside the output code and the two tables
(junk included). -/
def okSubst (P : PackedState) (E v la ln : ℕ) : Bool :=
  let regs (i : Fin 32) : ℕ :=
    if i = Reg.base then 10 else if i = Reg.argN then 4 else if i = Reg.numE then E
    else if i = Reg.passVar then v else if i = Reg.argB then la else if i = Reg.argC then ln
    else 300 + i.val
  let x : Data 32 := ⟨regs, imageMem 10 4 E 2 P⟩
  match substStateCode.eval 16 5 x with
  | some (y, t) =>
    t ≤ 37 * 4 + 14 * E + 49 && isImage 10 4 E 2 (P.subst 4 v la ln) y.mem &&
      y.regs Reg.passWord == litWordOf 4 la ln &&
      (List.finRange 32).all (fun i => i.val < 14 ||
        [Reg.passBase, Reg.passLen, Reg.passWord, Reg.argA, Reg.argD].contains i ||
        y.regs i == x.regs i) &&
      (List.range 70).all fun c => c == 13 || (15 ≤ c && c < 27 + E) || y.mem c == x.mem c
  | none => false

#guard isImage 10 4 3 2 P₀ (imageMem 10 4 3 2 P₀)
#guard (List.range 4).all fun v => (List.range 6).all fun la => (List.range 2).all fun ln =>
  okSubst P₀ 3 v la ln
-- the empty equation table
#guard isImage 10 4 0 2 P₁ (imageMem 10 4 0 2 P₁)
#guard (List.range 4).all fun v => (List.range 6).all fun la => (List.range 2).all fun ln =>
  okSubst P₁ 0 v la ln
#guard !isImage 10 4 3 2 (P₀.subst 4 1 0 1) (imageMem 10 4 3 2 P₀)

/-- Module client: the words of a stored state, read row by row. -/
example {L : Layout} {P : PackedState} {mem : ℕ → ℕ} (h : Stored L P mem) {J e i k : ℕ}
    (hJ : J < P.gateRows.length) (he : e < P.eqnRows.length) (hi : i < P.phiRows.length)
    (hk : k < P.pairs.length) :
    mem (L.rowAddr 0 0 + 3 * J + 1) = (P.gateRows.getD J ⟨0, 0, 0⟩).left ∧
      mem (L.eqnAddr e) = P.eqnRows.getD e 0 ∧ mem (L.phiAddr i) = P.phiRows.getD i 0 ∧
      mem (L.pairAddr k 1) = (P.pairs.getD k (0, 0)).2 := by
  obtain ⟨-, hleft, -⟩ := h.gateRow hJ
  exact ⟨hleft, h.eqnRow he, h.phiRow hi, (h.pair hk).2⟩

/-- Module client: the packed substitution step on the image `Stored` of a represented state, at
the layout of that image; the table lengths come from `Rep`. -/
example {w n v la ln : ℕ} {L : Layout} {P : PackedState}
    {S : Cslib.Circuits.Boolean.AffineDisperser4n.State n} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hv : x.regs Reg.passVar = v) (hla : x.regs Reg.argB = la) (hln : x.regs Reg.argC = ln)
    (hvN : v < L.N) (haN : la < L.N + 2) (hln1 : ln ≤ 1) (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem) (hR : Rep L.N L.E P S)
    (htt : ∀ r ∈ P.gateRows, Fits w r.tt) (heq : ∀ e ∈ P.eqnRows, e < 2 ^ (L.N + 2))
    (hout : Fits w P.out) :
    ∃ y, ExecWithin w substStateCode x y (37 * L.N + 14 * L.E + 49) ∧
      Stored L (P.subst L.N v la ln) y.mem := by
  obtain ⟨y, hy, hI', -, -, -⟩ := exec_substStateCode x hb hN hE hv hla hln hvN haN hln1 h4 hw
    haddr hI hR.gateRows_length hR.eqnRows_length htt heq hout
  exact ⟨y, hy, hI'⟩

/-- Registers for the state operations on the image of `P₀` at `b = 10`: `N = 4`, `E = 3`, `n = 2`,
the rerouted name `v`, the literal `(la, ln)`, the equation name `e`, the pair record `(p, q)`. -/
def opRegs (v la ln e p q : ℕ) (i : Fin 32) : ℕ :=
  if i = Reg.base then 10 else if i = Reg.argN then 4 else if i = Reg.numE then 3
  else if i = Reg.numIn then 2 else if i = Reg.passVar then v else if i = Reg.argB then la
  else if i = Reg.argC then ln else if i = Reg.eqnIdx then e else if i = Reg.pairFst then p
  else if i = Reg.pairSnd then q else if i = Reg.passWord then 0b10110 else if i = Reg.argQ then p
  else 400 + i.val

/-- The four registers of the layout `b = 10`, `N = 4`, `E = 3`, `n = 2`, which the step programs
keep; their other registers from `14` on are scratch. -/
def layoutRegs : List (Fin 32) := [Reg.base, Reg.argN, Reg.numE, Reg.numIn]

/-- Run `code` with fuel `f` from the registers `regs` on the image of `P` at `b = 10` (with
`N = 4`, `E = 3`, `n = 2`) and check the image of `P'`, at most `T` instructions, every register
from `14` on that `changed` does not allow, and every cell below `70` that `touched` does not
allow. The state operations and step programs below are all checked through it. -/
def okRun (code : Code .standard 32) (f : ℕ) (regs : Fin 32 → ℕ) (P : PackedState) (T : ℕ)
    (P' : PackedState) (changed : Fin 32 → Bool) (touched : ℕ → Bool) : Bool :=
  let x : Data 32 := ⟨regs, imageMem 10 4 3 2 P⟩
  match code.eval 16 f x with
  | some (y, t) =>
    t ≤ T && isImage 10 4 3 2 P' y.mem &&
      (List.finRange 32).all (fun i => i.val < 14 || changed i || y.regs i == x.regs i) &&
      (List.range 70).all fun c => touched c || y.mem c == x.mem c
  | none => false

/-- Run a state operation on the image of `P` and check the image of `P'`, the instruction count,
the registers from `14` on outside `changed`, and every cell that `touched` does not allow. -/
def okOp (P : PackedState) (code : Code .standard 32) (T : ℕ) (P' : PackedState)
    (changed : List (Fin 32)) (touched : ℕ → Bool) (v la ln e p q : ℕ) : Bool :=
  okRun code 5 (opRegs v la ln e p q) P T P' changed.contains touched

-- the masks are at `[10, 15)`, the gate table at `[15, 27)`, the equation table at `[27, 30)`,
-- the parameter rows at `[30, 32)` and the one pair record at `[32, 34)`
#guard (List.range 3).all fun e => okOp P₀ dropTrivialEqnCode 8 (P₀.dropTrivialEqn e)
  [Reg.passWord] (· == 27 + e) 0 0 0 e 0 0
#guard (List.range 3).all fun e => (List.range 4).all fun v =>
  okOp P₀ dropEqnCode 18 (P₀.dropEqn e v) [Reg.argA, Reg.passWord] (fun c => c == 11 || c == 27 + e)
    0 v 0 e 0 0
#guard (List.range 4).all fun J => (List.range 6).all fun la => (List.range 2).all fun ln =>
  okOp P₀ deleteGateCode (37 * 4 + 14 * 3 + 60) (P₀.deleteGate 4 J la ln)
    [Reg.passBase, Reg.passLen, Reg.passWord, Reg.argA, Reg.argB, Reg.argD]
    (fun c => 10 ≤ c && c < 30) J la ln 0 0 0
#guard (List.range 3).all fun e => (List.range 4).all fun v => (List.range 6).all fun la =>
  (List.range 2).all fun ln =>
    okOp P₀ deleteEqnCode (37 * 4 + 14 * 3 + 68) (P₀.deleteEqn 4 e v la ln)
      [Reg.passBase, Reg.passLen, Reg.passWord, Reg.argA, Reg.argB, Reg.argD]
      (fun c => 10 ≤ c && c < 30) v la ln e 0 0
-- a second record (`k = 1`) and a first record (`k = 0`)
#guard okOp P₀ addPairCode 18 (P₀.addPair (5, 9)) [] (fun c => c == 14 || c == 34 || c == 35)
    0 0 0 0 5 9 &&
  okOp { P₀ with pairs := [] } addPairCode 18 ({ P₀ with pairs := [] }.addPair (5, 9)) []
    (fun c => c == 14 || c == 32 || c == 33) 0 0 0 0 5 9 &&
  !isImage 10 4 3 2 (P₀.addPair (5, 9)) (imageMem 10 4 3 2 P₀)

/-- Module client: the state operations on the memory image, at any layout. -/
example {w e v : ℕ} {L : Layout} {P : PackedState} {c : ℕ × ℕ} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hn : x.regs Reg.numIn = L.n) (he : x.regs Reg.eqnIdx = e) (hv : x.regs Reg.argB = v)
    (h₁ : x.regs Reg.pairFst = c.1) (h₂ : x.regs Reg.pairSnd = c.2) (heE : e < L.E)
    (hgl : P.gateRows.length = L.N) (hel : P.eqnRows.length = L.E)
    (hpl : P.phiRows.length = L.n) (haddr : Fits w (L.phiAddr 0)) (hfv : Fits w (2 ^ v))
    (haux : Fits w P.aux) (hpa : Fits w (L.pairAddr P.pairs.length 1)) (hI : Stored L P x.mem) :
    (∃ y, ExecWithin w dropTrivialEqnCode x y 8 ∧ Stored L (P.dropTrivialEqn e) y.mem) ∧
      (∃ y, ExecWithin w dropEqnCode x y 18 ∧ Stored L (P.dropEqn e v) y.mem) ∧
      ∃ y, ExecWithin w addPairCode x y 18 ∧ Stored L (P.addPair c) y.mem := by
  obtain ⟨y₁, e₁, i₁, -, -⟩ := exec_dropTrivialEqnCode x hb hN he heE hgl.le haddr hI
  obtain ⟨y₂, e₂, i₂, -, -⟩ := exec_dropEqnCode x hb hN he hv heE hgl.le haddr hfv haux hI
  obtain ⟨y₃, e₃, i₃, -, -⟩ := exec_addPairCode x hb hN hE hn h₁ h₂ hpa hI hgl hel hpl
  exact ⟨⟨y₁, e₁, i₁⟩, ⟨y₂, e₂, i₂⟩, y₃, e₃, i₃⟩

-- swap of the parameter `x` and the auxiliary variable `Q` (in `Reg.argQ`, given here as `p`),
-- with the row `0b10110` in `Reg.passWord`
#guard (List.range 4).all fun x => (List.range 4).all fun Q =>
  okOp P₀ swapCode (14 * 2 + 57) (P₀.swap x Q 0b10110)
    [Reg.passBase, Reg.passLen, Reg.argA, Reg.argB]
    (fun c => c == 10 || c == 11 || c == 30 || c == 31) x 0 0 0 Q 0

-- moving the gate `J` (in `Reg.argB`, given here as `la`) into the equation `e`; the truth
-- tables of `P₀` (`8`, `6`, `14`, `1`) give both constants and both argument terms
#guard (List.range 4).all fun J => (List.range 3).all fun e =>
  okOp P₀ moveAffineCode 73 (P₀.moveAffine 4 J e)
    [Reg.argA, Reg.argD, Reg.passWord, Reg.tmp₁, Reg.tmp₂]
    (fun c => c == 11 || c == 12 || c == 27 + e)
    0 J 0 e 0 0

/-- Module client: two state operations chained through their frames (drop an equation, then add
a pair record). -/
example {w e : ℕ} {L : Layout} {P : PackedState} {c : ℕ × ℕ} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hn : x.regs Reg.numIn = L.n) (he : x.regs Reg.eqnIdx = e) (h₁ : x.regs Reg.pairFst = c.1)
    (h₂ : x.regs Reg.pairSnd = c.2) (heE : e < L.E) (hgl : P.gateRows.length = L.N)
    (hel : P.eqnRows.length = L.E) (hpl : P.phiRows.length = L.n)
    (haddr : Fits w (L.phiAddr 0)) (hpa : Fits w (L.pairAddr P.pairs.length 1))
    (hI : Stored L P x.mem) :
    ∃ y z, ExecWithin w dropTrivialEqnCode x y 8 ∧ ExecWithin w addPairCode y z 18 ∧
      Stored L ((P.dropTrivialEqn e).addPair c) z.mem := by
  obtain ⟨y, hy, hIy, hry, -⟩ := exec_dropTrivialEqnCode x hb hN he heE hgl.le haddr hI
  obtain ⟨z, hz, hIz, -, -⟩ := exec_addPairCode (P := P.dropTrivialEqn e) y
    ((hry _ (by decide) (by decide)).trans hb) ((hry _ (by decide) (by decide)).trans hN)
    ((hry _ (by decide) (by decide)).trans hE) ((hry _ (by decide) (by decide)).trans hn)
    ((hry _ (by decide) (by decide)).trans h₁) ((hry _ (by decide) (by decide)).trans h₂) hpa hIy
    hgl (by simp [PackedState.dropTrivialEqn, hel]) hpl
  exact ⟨y, z, hy, hz, hIz⟩

/-- Module client: deleting a gate on the memory image (`exec_deleteGateCode`). -/
example {w J la ln : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hv : x.regs Reg.passVar = J) (hla : x.regs Reg.argB = la) (hln : x.regs Reg.argC = ln)
    (hJN : J < L.N) (haN : la < L.N + 2) (hln1 : ln ≤ 1) (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem)
    (hgl : P.gateRows.length = L.N) (hel : P.eqnRows.length = L.E)
    (htt : ∀ r ∈ P.gateRows, Fits w r.tt) (heq : ∀ e ∈ P.eqnRows, e < 2 ^ (L.N + 2))
    (hout : Fits w P.out) (hgates : Fits w P.gates) :
    ∃ y, ExecWithin w deleteGateCode x y (37 * L.N + 14 * L.E + 60) ∧
      Stored L (P.deleteGate L.N J la ln) y.mem := by
  obtain ⟨y, h1, h2, -, -⟩ := exec_deleteGateCode x hb hN hE hv hla hln hJN haN hln1 h4 hw haddr
    hI hgl hel htt heq hout hgates
  exact ⟨y, h1, h2⟩

/-- Module client: deleting an equation on the memory image (`exec_deleteEqnCode`). -/
example {w e v la ln : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hv : x.regs Reg.passVar = v) (hla : x.regs Reg.argB = la) (hln : x.regs Reg.argC = ln)
    (he : x.regs Reg.eqnIdx = e) (hvN : v < L.N) (heE : e < L.E) (haN : la < L.N + 2)
    (hln1 : ln ≤ 1) (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem)
    (hgl : P.gateRows.length = L.N) (hel : P.eqnRows.length = L.E)
    (htt : ∀ r ∈ P.gateRows, Fits w r.tt) (heq : ∀ e ∈ P.eqnRows, e < 2 ^ (L.N + 2))
    (hout : Fits w P.out) (haux : Fits w P.aux) :
    ∃ y, ExecWithin w deleteEqnCode x y (37 * L.N + 14 * L.E + 68) ∧
      Stored L (P.deleteEqn L.N e v la ln) y.mem := by
  obtain ⟨y, h1, h2, -, -⟩ := exec_deleteEqnCode x hb hN hE hv hla hln he hvN heE haN hln1 h4 hw
    haddr hI hgl hel htt heq hout haux
  exact ⟨y, h1, h2⟩

/-- Module client: the affine reparameterisation on the memory image (`exec_swapCode`). -/
example {w x Q u : ℕ} {L : Layout} {P : PackedState} (y₀ : Data 32)
    (hb : y₀.regs Reg.base = L.base) (hN : y₀.regs Reg.argN = L.N) (hE : y₀.regs Reg.numE = L.E)
    (hn : y₀.regs Reg.numIn = L.n) (hx : y₀.regs Reg.passVar = x) (hQ : y₀.regs Reg.argQ = Q)
    (hu : y₀.regs Reg.passWord = u) (hxN : x < L.N) (hQN : Q < L.N) (huN : u < 2 ^ (L.N + 1))
    (hw : L.N + 2 ≤ w) (haddr : Fits w (L.phiAddr L.n)) (hI : Stored L P y₀.mem)
    (hgl : P.gateRows.length = L.N) (hel : P.eqnRows.length = L.E)
    (hpl : P.phiRows.length = L.n) (hpar : Fits w P.params) (haux : Fits w P.aux)
    (hphi : ∀ r ∈ P.phiRows, r < 2 ^ (L.N + 1)) :
    ∃ y, ExecWithin w swapCode y₀ y (14 * L.n + 57) ∧ Stored L (P.swap x Q u) y.mem := by
  obtain ⟨y, h1, h2, -, -⟩ := exec_swapCode y₀ hb hN hE hn hx hQ hu hxN hQN huN hw haddr hI hgl
    hel hpl hpar haux hphi
  exact ⟨y, h1, h2⟩

/-- Module client: moving an affine gate into the system on the memory image
(`exec_moveAffineCode`). -/
example {w J e : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hJ : x.regs Reg.argB = J)
    (he : x.regs Reg.eqnIdx = e) (hJN : J < L.N) (heE : e < L.E) (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem)
    (hgl : P.gateRows.length = L.N) (hrow : RowLt L.N (P.gateRows.getD J ⟨0, 0, 0⟩))
    (hgates : Fits w P.gates) (haux : Fits w P.aux) :
    ∃ y, ExecWithin w moveAffineCode x y 73 ∧ Stored L (P.moveAffine L.N J e) y.mem := by
  obtain ⟨y, h1, h2, -, -⟩ := exec_moveAffineCode x hb hN hJ he hJN heE h4 hw haddr hI hgl
    hrow hgates haux
  exact ⟨y, h1, h2⟩

/-- `P₀` with four pair records, reading the names `2`, `3`, `0`, `4`, `3`, `1`, `0`, `0`. -/
def P₂ : PackedState := { P₀ with pairs := [(4, 7), (1, 9), (6, 2), (0, 0)] }

-- the filter of the pair records alone (records at `[32, 40)`, count at `14`), for every name
-- below `6`: the name `4` removes the record `(1, 9)` by its second word only
#guard (List.range 6).all fun x =>
  okOp P₂ pairFilterCode (20 * 4 + 17) { P₂ with pairs := P₂.pairs.filter (pairAvoids x) } []
    (fun c => c == 14 || (32 ≤ c && c < 40)) x 0 0 0 0 0

-- the restriction without pair records
#guard (List.range 4).all fun x =>
  okOp { P₀ with pairs := [] } restrictCode (37 * 4 + 14 * 3 + 14 * 2 + 93)
    ({ P₀ with pairs := [] }.restrictAvoid 4 x 1 0)
    [Reg.passBase, Reg.passLen, Reg.passWord, Reg.argA, Reg.argB, Reg.argD]
    (fun c => 10 ≤ c && c < 32) x 1 0 0 0 0
-- restriction of the parameter `x` to the literal `(la, ln)`, on `P₀` (one pair, records at
-- `[32, 34)`) and `P₂` (four pairs, records at `[32, 40)`); the count is at `14`
#guard (List.range 4).all fun x => (List.range 6).all fun la => (List.range 2).all fun ln =>
  okOp P₀ restrictCode (37 * 4 + 14 * 3 + 14 * 2 + 20 * 1 + 93) (P₀.restrictAvoid 4 x la ln)
    [Reg.passBase, Reg.passLen, Reg.passWord, Reg.argA, Reg.argB, Reg.argD]
    (fun c => 10 ≤ c && c < 34) x la ln 0 0 0 &&
  okOp P₂ restrictCode (37 * 4 + 14 * 3 + 14 * 2 + 20 * 4 + 93) (P₂.restrictAvoid 4 x la ln)
    [Reg.passBase, Reg.passLen, Reg.passWord, Reg.argA, Reg.argB, Reg.argD]
    (fun c => 10 ≤ c && c < 40) x la ln 0 0 0

/-- Run `freshEqnCode` on the image of `P` and compare with `pFreshEqn`, the instruction count,
the memory and the registers from `14` on (except `Reg.passBase`, `Reg.passLen`). -/
def okFresh (P : PackedState) : Bool :=
  let x : Data 32 := ⟨opRegs 0 0 0 0 0 0, imageMem 10 4 3 2 P⟩
  match freshEqnCode.eval 16 5 x with
  | some (y, t) =>
    t ≤ 13 * 3 + 12 && y.regs Reg.wQ == pFreshEqn 4 3 P &&
      (List.finRange 32).all (fun i => i.val < 14 || [Reg.passBase, Reg.passLen].contains i ||
        y.regs i == x.regs i) &&
      (List.range 70).all fun c => y.mem c == x.mem c
  | none => false

-- alive flag at bit `5`: every pattern of three equation words
#guard (List.range 8).all fun k =>
  okFresh { P₀ with eqnRows := (List.range 3).map fun e =>
    if (k >>> e) % 2 = 1 then 0b100001 + e else e }
#guard pFreshEqn 4 3 P₀ = 2

/-- Module client: a scan with a caller-given test routine finds the first hit (`exec_scanCode`). -/
example {w N T : ℕ} (test : Code .standard 32) (p : ℕ → Bool) (x : Data 32)
    (hN : x.regs Reg.passLen = N) (hfit : Fits w (N + 1))
    (htest : ∀ z : Data 32, z.mem = x.mem → (∀ i : Fin 32, 14 ≤ i.val → z.regs i = x.regs i) →
      z.regs Reg.scanIdx < N → z.regs Reg.wS = 1 →
      ∃ z', ExecWithin w test z z' T ∧ z'.mem = z.mem ∧
        z'.regs Reg.result = (p (z.regs Reg.scanIdx)).toNat ∧
        ∀ i : Fin 32, (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨
          i = Reg.wT ∨ 14 ≤ i.val) → z'.regs i = z.regs i) :
    ∃ y, ExecWithin w (scanCode test) x y (N * (T + 8) + 6) ∧ y.regs Reg.wT =
      ((List.range N).find? p).getD N := by
  obtain ⟨y, h1, -, -, h4, -⟩ := exec_scanCode test p x hN hfit htest
  exact ⟨y, h1, h4⟩

/-- Run a term search with `Reg.argA = W`, `Reg.argD = A`, `Reg.argB = v`, `Reg.passLen = 5`
and compare `Reg.wT` with `r`, the instruction count with `T`, the registers from `14` on with the
start and the memory below `40` with the start. -/
def okTerm (code : Code .standard 32) (T W A v r : ℕ) : Bool :=
  let regs (i : Fin 32) : ℕ :=
    if i = Reg.argA then W else if i = Reg.argD then A else if i = Reg.argB then v
    else if i = Reg.passLen then 5 else 600 + i.val
  match code.eval 16 6 ⟨regs, fun c => c⟩ with
  | some (y, t) => t ≤ T && y.regs Reg.wT == r &&
      ((List.finRange 32).all fun i => i.val < 14 || y.regs i == regs i) &&
      (List.range 40).all fun c => y.mem c == c
  | none => false

#guard (List.range 32).all fun W => (List.range 32).all fun A =>
  okTerm bothBitsCode (13 * 5 + 6) W A 0
    (((List.range 5).find? fun i => W.testBit i && A.testBit i).getD 5)
#guard (List.range 32).all fun W => (List.range 6).all fun v =>
  okTerm otherBitCode (15 * 5 + 6) W 0 v
    (((List.range 5).find? fun i => W.testBit i && i != v).getD 5)

/-- Module client: the first common bit of two words (`exec_bothBitsCode`). -/
example {w N W A : ℕ} (x : Data 32) (hW : x.regs Reg.argA = W)
    (hA : x.regs Reg.argD = A) (hN : x.regs Reg.passLen = N) (hfW : Fits w W) (hfA : Fits w A)
    (hfit : Fits w (N + 1)) :
    ∃ y, ExecWithin w bothBitsCode x y (13 * N + 6) ∧ y.regs Reg.wT = ((List.range
      N).find? fun i => W.testBit i && A.testBit i).getD N := by
  obtain ⟨y, h1, -, -, h4⟩ := exec_bothBitsCode x hW hA hN hfW hfA hfit
  exact ⟨y, h1, h4⟩

/-- Module client: the first bit of a word other than a given one (`exec_otherBitCode`). -/
example {w N W v : ℕ} (x : Data 32) (hW : x.regs Reg.argA = W)
    (hv : x.regs Reg.argB = v) (hN : x.regs Reg.passLen = N) (hfW : Fits w W)
    (hfit : Fits w (N + 1)) :
    ∃ y, ExecWithin w otherBitCode x y (15 * N + 6) ∧ y.regs Reg.wT = ((List.range
      N).find? fun i => W.testBit i && i != v).getD N := by
  obtain ⟨y, h1, -, -, h4⟩ := exec_otherBitCode x hW hv hN hfW hfit
  exact ⟨y, h1, h4⟩

/-- Run `readerCode` on the image of `P` for the gate `G` and compare with `pFindReader`. -/
def okReader (P : PackedState) (G : ℕ) : Bool :=
  let x : Data 32 := ⟨opRegs 0 G 0 0 0 0, imageMem 10 4 3 2 P⟩
  match readerCode.eval 16 5 x with
  | some (y, t) =>
    t ≤ 28 * 4 + 12 && y.regs Reg.wT == (pFindReader 4 G P).getD 4 &&
      (List.finRange 32).all (fun i => i.val < 14 ||
        [Reg.argA, Reg.passBase, Reg.passLen].contains i || y.regs i == x.regs i) &&
      (List.range 70).all fun c => y.mem c == x.mem c
  | none => false

-- every gate name and every gate mask; the rows of `P₀` read the names `3`, `2`; `0`, `1`; `3`; `1`
#guard (List.range 16).all fun m => (List.range 4).all fun G => okReader { P₀ with gates := m } G
#guard (pFindReader 4 3 { P₀ with gates := 15 }).isSome

/-- Module client: the fresh equation name and the reader of a gate, on the memory image. -/
example {w b N E n G : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hG : x.regs Reg.argB = G) (hGN : G < N) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + 1)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hgl : P.gateRows.length = N) (hel : P.eqnRows.length = E)
    (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) (hgates : Fits w P.gates) :
    (∃ y, ExecWithin w freshEqnCode x y (13 * E + 12) ∧ y.regs Reg.wQ = pFreshEqn N E P) ∧
      ∃ y, ExecWithin w readerCode x y (28 * N + 12) ∧
        y.regs Reg.wT = (pFindReader N G P).getD N := by
  obtain ⟨y, hy, -, hr, -⟩ := exec_freshEqnCode x hb hN hE hw haddr hI hel heq
  obtain ⟨z, hz, -, hs, -⟩ :=
    exec_readerCode x hb hN hG hGN hw (haddr.of_le (by omega)) hI hgl hgates
  exact ⟨⟨y, hy, hr⟩, z, hz, hs⟩

/-! ### The searches of the packed step -/

/-- Run `rowLitCode` for the gate `J` on the image of `P₀` with gate row `J` replaced by `r`, and
compare with `rowLit r`, the instruction count, the register frame and the memory. -/
def okRowLit (r : GateRow) (J : ℕ) : Bool :=
  let P := { P₀ with gateRows := P₀.gateRows.set J r }
  let x : Data 32 := ⟨opRegs J 0 0 0 0 0, imageMem 10 4 3 2 P⟩
  match rowLitCode.eval 16 5 x with
  | some (y, t) =>
    t ≤ 25 && y.regs Reg.argB == (rowLit r).1 && y.regs Reg.argC == (rowLit r).2 &&
      (List.finRange 32).all (fun i => i.val < 14 || [Reg.argB, Reg.argC].contains i ||
        y.regs i == x.regs i) &&
      (List.range 70).all fun c => y.mem c == x.mem c
  | none => false

-- every truth table, every argument code below `6`, every gate name
#guard (List.range 16).all fun t => (List.range 6).all fun l => (List.range 6).all fun r =>
  (List.range 4).all fun J => okRowLit ⟨t, l, r⟩ J

/-- Run `pairSearchCode` for the name `p` on the image of `P` and compare with `pFindPair`: the
first candidate and its record, the instruction count, the register frame and the memory. -/
def okPair (P : PackedState) (p : ℕ) : Bool :=
  let x : Data 32 := ⟨opRegs 0 p 0 0 0 0, imageMem 10 4 3 2 P⟩
  match pairSearchCode.eval 16 200 x with
  | some (y, t) =>
    let Q := y.regs Reg.wT
    t ≤ 8 * 4 * (12 * P.pairs.length + 32) + 39 &&
      Q == ((List.range 32).find? fun q => P.params.testBit (q / 8) &&
        decide (pairCode (pairCand p q) ∈ P.pairs)).getD 32 &&
      (match pFindPair 4 p P with
        | some pr => Q < 32 && pairCode (pairCand p Q) == pairCode pr &&
            y.regs Reg.pairFst == (pairCode pr).1 && y.regs Reg.pairSnd == (pairCode pr).2
        | none => Q == 32) &&
      (List.finRange 32).all (fun i => i.val < 14 ||
        [Reg.argA, Reg.argD, Reg.passBase, Reg.passLen, Reg.pairFst, Reg.pairSnd].contains i ||
        y.regs i == x.regs i) &&
      (List.range 70).all fun c => y.mem c == x.mem c
  | none => false

-- the records of `P₂` read the pairs `(2, 3)`, `(0, 4)`, `(3, 1)`, `(0, 0)` with several biases;
-- every parameter mask and every name, with these records and without records
#guard (List.range 16).all fun m => (List.range 4).all fun p => okPair { P₂ with params := m } p
#guard (List.range 16).all fun m => (List.range 4).all fun p =>
  okPair { P₀ with params := m, pairs := [] } p
#guard (pFindPair 4 3 { P₂ with params := 15 }).isSome &&
  (pFindPair 4 0 { P₂ with params := 15 }).isSome

/-- Run `childrenCode` for the name `p` on the image of `P` and compare with the first two
children of `pGetChildren`, the instruction count, the register frame and the memory. -/
def okChildren (P : PackedState) (p : ℕ) : Bool :=
  let x : Data 32 := ⟨opRegs 0 p 0 0 0 0, imageMem 10 4 3 2 P⟩
  match childrenCode.eval 16 20 x with
  | some (y, t) =>
    let L := (pGetChildren 4 3 p P).map (childCode 4)
    t ≤ 61 * 7 + 21 && y.regs Reg.argC == L.head?.getD 7 &&
      y.regs Reg.wT == L.tail.head?.getD 7 &&
      (List.finRange 32).all (fun i => i.val < 14 ||
        [Reg.argA, Reg.argC, Reg.argD, Reg.passBase, Reg.passLen].contains i ||
        y.regs i == x.regs i) &&
      (List.range 70).all fun c => y.mem c == x.mem c
  | none => false

-- every gate mask and every name; the equations of `P₀` have the terms `0, 1` and `2, 3`, the
-- third is dead; the state with every equation dead
#guard (List.range 16).all fun m => (List.range 4).all fun p => okChildren { P₀ with gates := m } p
#guard (List.range 4).all fun p => okChildren { P₀ with gates := 15, eqnRows := [0, 3, 0b11] } p
#guard (pGetChildren 4 3 1 { P₀ with gates := 15 }).length ≥ 2
-- no gates and no alive equations: no name has a child
#guard (List.range 4).all fun p => okChildren { P₀ with gates := 0, eqnRows := [0, 3, 0b11] } p
#guard (pGetChildren 4 3 0 { P₀ with gates := 0, eqnRows := [0, 3, 0b11] }).isEmpty
-- a parameter bit set but no record of the name: no pair
#guard (pFindPair 4 1 { P₂ with params := 0b0001, pairs := [(4, 7)] }).isNone &&
  okPair { P₂ with params := 0b0001, pairs := [(4, 7)] } 1

/-- Run `evalAuxCode` for the auxiliary name `a` and the unit assignment of `y` with `E` equation
words (`N = 4`, `n = 2`, base `10`) on the image of `P` and compare with `pEvaluateAux`, the
instruction count, the register frame and the memory outside the scratch window
`[37 + E, 42 + 2 E)`. -/
def okEvalAt (E : ℕ) (P : PackedState) (a y : ℕ) : Bool :=
  let x : Data 32 := ⟨fun i => if i = Reg.numE then E else opRegs 0 0 y 0 a 0 i,
    imageMem 10 4 E 2 P⟩
  match evalAuxCode.eval 16 50 x with
  | some (z, t) =>
    t ≤ evalAuxTime 4 E && z.regs Reg.result == (pEvaluateAux 4 E a P (fun j => j == y)).toNat &&
      (List.finRange 32).all (fun i => i.val < 14 || z.regs i == x.regs i) &&
      (List.range 70).all fun c => (37 + E ≤ c && c < 42 + 2 * E) || z.mem c == x.mem c
  | none => false

-- every parameter mask, auxiliary name and unit assignment (`y = 4`: none), on `P₀` and on `P₀`
-- with an unsatisfiable pair of equations
#guard (List.range 16).all fun m => (List.range 4).all fun a => (List.range 5).all fun y =>
  okEvalAt 3 { P₀ with params := m } a y
#guard (List.range 4).all fun a => (List.range 5).all fun y =>
  okEvalAt 3 { P₀ with eqnRows := [0b100011, 0b110011, 0] } a y
#guard pEvaluateAux 4 3 0 { P₀ with eqnRows := [0b100011, 0b110011, 0] } (fun _ => false) &&
  !pEvaluateAux 4 3 2 { P₀ with params := 0 } (fun _ => false)

-- no equation words (`E = 0`): only the parameter rows and the row of `a`
#guard (List.range 16).all fun m => (List.range 4).all fun a => (List.range 5).all fun y =>
  okEvalAt 0 { P₀ with params := m, eqnRows := [] } a y

/-- `P₀` with the alive equation `x₀ + x₂ = 0`, so the auxiliary name `2` follows parameter `0`. -/
def P₃ : PackedState := { P₀ with eqnRows := [0b100101, 0b101100, 0] }

#guard pFindAffineRep 4 3 2 P₃ == (false, 1)

/-- Run `findAffineRepCode` for the auxiliary name `a` with `E` equation words on the image of `P`
and compare with `pFindAffineRep`, the instruction count, `Reg.argC = N`, the other registers
from `14` on and the memory outside the scratch window. -/
def okFar (E : ℕ) (P : PackedState) (a : ℕ) : Bool :=
  let x : Data 32 := ⟨fun i => if i = Reg.numE then E else opRegs 0 0 0 0 a 0 i,
    imageMem 10 4 E 2 P⟩
  match findAffineRepCode.eval 16 50 x with
  | some (z, t) =>
    t ≤ findAffineRepTime 4 E && z.regs Reg.tmp₁ == (pFindAffineRep 4 E a P).1.toNat &&
      z.regs Reg.tmp₂ == (pFindAffineRep 4 E a P).2 && z.regs Reg.argC == 4 &&
      (List.finRange 32).all (fun i => i.val < 14 || [Reg.argC, Reg.tmp₁, Reg.tmp₂].contains i ||
        z.regs i == x.regs i) &&
      (List.range 70).all fun c => (37 + E ≤ c && c < 42 + 2 * E) || z.mem c == x.mem c
  | none => false

-- every parameter mask and auxiliary name, on `P₀`, on `P₃` (a nonzero mask) and with `E = 0`
#guard (List.range 16).all fun m => (List.range 4).all fun a =>
  okFar 3 { P₀ with params := m } a && okFar 3 { P₃ with params := m } a &&
    okFar 0 { P₀ with params := m, eqnRows := [] } a
#guard (List.range 16).any fun m => (pFindAffineRep 4 3 2 { P₃ with params := m }).2 != 0

/-! ### The step programs -/

/-- Run a step program on the image of `P` (the registers of `opRegs` with the name `v` and the
equation name `e`, and the child code `K` in `Reg.tmp₁`) and check the image of `P'`, the
instruction count, the registers from `14` on outside `changed`, and every cell below `b = 10` or
from the end `30` of the equation table on. -/
def okStep (P : PackedState) (code : Code .standard 32) (T : ℕ) (P' : PackedState)
    (changed : List (Fin 32)) (v e K : ℕ) : Bool :=
  okRun code 50 (fun i => if i = Reg.tmp₁ then K else opRegs v 0 0 e 0 0 i) P T P'
    changed.contains fun c => 10 ≤ c && c < 30

/-- The registers that `pDeleteEqnCode` may change. -/
def chEqn : List (Fin 32) := [Reg.passBase, Reg.passLen, Reg.passVar, Reg.passWord, Reg.argA,
  Reg.argB, Reg.argC, Reg.argD, Reg.tmp₂]

/-- `P₀` with a one-term equation `x₂ = 0` and two equations with right-hand side `1`. -/
def P₄ : PackedState := { P₀ with eqnRows := [0b100100, 0b110011, 0b110101] }

-- `pDeleteEqn` for every equation name and auxiliary mask, on `P₀` and `P₃`
#guard (List.range 16).all fun m => (List.range 3).all fun e =>
  okStep { P₀ with aux := m } pDeleteEqnCode (pDeleteEqnTime 4 3)
      (pDeleteEqn 4 e { P₀ with aux := m }) chEqn 0 e 0 &&
    okStep { P₃ with aux := m } pDeleteEqnCode (pDeleteEqnTime 4 3)
      (pDeleteEqn 4 e { P₃ with aux := m }) chEqn 0 e 0 &&
    okStep { P₄ with aux := m } pDeleteEqnCode (pDeleteEqnTime 4 3)
      (pDeleteEqn 4 e { P₄ with aux := m }) chEqn 0 e 0
-- the one-term branch (no other term) and a right-hand side `1` occur
#guard pDeleteEqn 4 0 { P₄ with aux := 0b0100 } =
    { P₄ with aux := 0b0100 }.deleteEqn 4 0 2 0 0 &&
  pDeleteEqn 4 1 { P₄ with aux := 0b0001 } = { P₄ with aux := 0b0001 }.deleteEqn 4 1 0 3 1
-- both branches occur: a deletion through an auxiliary term, and a plain drop
#guard pDeleteEqn 4 0 { P₀ with aux := 0b0001 } ≠ ({ P₀ with aux := 0b0001 }.dropTrivialEqn 0) &&
  pDeleteEqn 4 0 { P₀ with aux := 0b0100 } = ({ P₀ with aux := 0b0100 }.dropTrivialEqn 0)
-- `pDeleteConstraint` for every child code `K < N + E`
#guard (List.range 7).all fun K =>
  okStep P₀ deleteConstraintCode (deleteConstraintTime 4 3)
      (pDeleteConstraint 4 P₀ (childOfCode 4 K)) (Reg.eqnIdx :: chEqn) 0 0 K &&
    okStep P₃ deleteConstraintCode (deleteConstraintTime 4 3)
      (pDeleteConstraint 4 P₃ (childOfCode 4 K)) (Reg.eqnIdx :: chEqn) 0 0 K &&
    okStep P₄ deleteConstraintCode (deleteConstraintTime 4 3)
      (pDeleteConstraint 4 P₄ (childOfCode 4 K)) (Reg.eqnIdx :: chEqn) 0 0 K
-- the steps `.deleteDeadGate J` and `.moveAffine J` for every gate name
#guard pFreshEqn 4 3 P₀ = 2
#guard (List.range 4).all fun J =>
  okStep P₀ deleteDeadGateCode (37 * 4 + 14 * 3 + 62) (pApplyStep 4 3 P₀ (.deleteDeadGate J))
      [Reg.passBase, Reg.passLen, Reg.passWord, Reg.argA, Reg.argB, Reg.argC, Reg.argD] J 0 0 &&
    okStep P₀ moveAffineStepCode (13 * 3 + 87) (pApplyStep 4 3 P₀ (.moveAffine J))
      [Reg.passBase, Reg.passLen, Reg.passWord, Reg.eqnIdx, Reg.argA, Reg.argB, Reg.argD,
        Reg.tmp₁, Reg.tmp₂] J 0 0

/-- Run `pUnitDeleteCode` for the parameter `x` and the equation `e` on the image of `P` and check
the image of `pApplyStep 4 3 P (.deleteUnitParam x e)`, the instruction count, the registers from
`14` on outside the changed ones, and every cell below `b = 10` or from the end `48` of the
scratch window of the oracle on. -/
def okUnit (P : PackedState) (x e : ℕ) : Bool :=
  okRun pUnitDeleteCode 50 (opRegs x 0 0 e 0 0) P (pUnitDeleteTime 4 3 2)
    (pApplyStep 4 3 P (.deleteUnitParam x e))
    [Reg.passBase, Reg.passLen, Reg.passWord, Reg.argQ, Reg.argA, Reg.argB, Reg.argC, Reg.argD,
      Reg.tmp₁, Reg.tmp₂].contains fun c => 10 ≤ c && c < 48

-- `(D4)` for every parameter and equation name, on `P₀` and on `P₃` with every auxiliary mask
#guard (List.range 4).all fun x => (List.range 3).all fun e =>
  okUnit P₀ x e && (List.range 16).all fun m => okUnit { P₃ with aux := m } x e
-- a hit (the auxiliary name `2` of `P₃` follows parameter `0`) and a miss both occur
#guard pApplyStep 4 3 P₃ (.deleteUnitParam 0 0) ≠ P₃ &&
  pApplyStep 4 3 P₃ (.deleteUnitParam 1 0) = P₃

/-- Run `pairCreationCode` for the gate `G` on the image of `P` and check the image of
`pApplyStep 4 3 P (.pairCreation G)`, the instruction count, the registers from `14` on outside the
changed ones, and every cell below `b = 10` or from the end `34 + 2 k` of the new pair record on,
`k` the number of pair records of `P`. -/
def okPC (P : PackedState) (G : ℕ) : Bool :=
  okRun pairCreationCode 50 (opRegs G 0 0 0 0 0) P (pairCreationTime 4 3)
    (pApplyStep 4 3 P (.pairCreation G))
    [Reg.passBase, Reg.passLen, Reg.passVar, Reg.passWord, Reg.pairFst, Reg.pairSnd, Reg.argA,
      Reg.argB, Reg.argC, Reg.argD, Reg.tmp₁, Reg.tmp₂].contains
    fun c => 10 ≤ c && c < 34 + 2 * P.pairs.length

-- pair creation for every gate name and gate mask, with one and with four pair records
#guard (List.range 16).all fun m => (List.range 4).all fun G =>
  okPC { P₀ with gates := m } G && okPC { P₂ with gates := m } G
-- a constant right argument (gate `0` with right code `1`) leaves the state unchanged
#guard okPC { P₀ with gates := 15, gateRows := [⟨8, 5, 1⟩, ⟨6, 2, 3⟩, ⟨14, 0, 5⟩, ⟨1, 3, 3⟩] } 0 &&
  pApplyStep 4 3 { P₀ with gates := 15, gateRows := [⟨8, 5, 1⟩, ⟨6, 2, 3⟩, ⟨14, 0, 5⟩, ⟨1, 3, 3⟩] }
    (.pairCreation 0) = { P₀ with gates := 15, gateRows := [⟨8, 5, 1⟩, ⟨6, 2, 3⟩, ⟨14, 0, 5⟩,
      ⟨1, 3, 3⟩] }
-- a creation (gate `1` of arguments `0`, `1`, read by gate `3`), a constant argument (gate `2`)
-- and no reader (gate `1` with gate `3` dead) all occur
#guard pApplyStep 4 3 { P₀ with gates := 15 } (.pairCreation 1) ≠ { P₀ with gates := 15 } &&
  pApplyStep 4 3 { P₀ with gates := 15 } (.pairCreation 2) = { P₀ with gates := 15 } &&
  pApplyStep 4 3 { P₀ with gates := 7 } (.pairCreation 1) = { P₀ with gates := 7 }

/-- Run `degeneratePairCode` for the parameter `p` on the image of `P` and check the image of
`pApplyStep 4 3 P (.degeneratePair p)`, the instruction count, the registers from `14` on outside
the changed ones, and every cell below `b = 10` or from the end `32 + 2 k` of the pair records
on. -/
def okDP (P : PackedState) (p : ℕ) : Bool :=
  okRun degeneratePairCode 50 (opRegs p 0 0 0 0 0) P (degeneratePairTime 4 3 2 P.pairs.length)
    (pApplyStep 4 3 P (.degeneratePair p))
    [Reg.passBase, Reg.passLen, Reg.passVar, Reg.passWord, Reg.eqnIdx, Reg.pairFst, Reg.pairSnd,
      Reg.argA, Reg.argB, Reg.argC, Reg.argD, Reg.tmp₁, Reg.tmp₂].contains
    fun c => 10 ≤ c && c < 32 + 2 * P.pairs.length

/-- `P₀` with every name a parameter, so its pair record `(4, 7)` pairs `2` (bias `0`) with `3`
(bias `1`). -/
def P₆ : PackedState := { P₀ with params := 0b1111 }

-- Case 2 for every parameter and gate mask: with the one pair, with no alive equation, and with
-- four pair records
#guard (List.range 16).all fun m => (List.range 4).all fun p =>
  okDP { P₆ with gates := m } p && okDP { P₆ with gates := m, eqnRows := [0, 0, 0] } p &&
    okDP { P₂ with params := 0b1111, gates := m } p && okDP { P₀ with gates := m } p
-- no pair, no child (the partner is fixed), one child (no change) and two children all occur,
-- with `p` first (`2`) and second (`3`) in its pair
#guard pApplyStep 4 3 P₀ (.degeneratePair 2) = P₀ &&
  pApplyStep 4 3 { P₆ with gates := 0, eqnRows := [0, 0, 0] } (.degeneratePair 2) ≠
    { P₆ with gates := 0, eqnRows := [0, 0, 0] } &&
  pApplyStep 4 3 { P₆ with gates := 0 } (.degeneratePair 2) = { P₆ with gates := 0 } &&
  pApplyStep 4 3 { P₆ with gates := 1 } (.degeneratePair 2) ≠ { P₆ with gates := 1 } &&
  pApplyStep 4 3 { P₆ with gates := 5 } (.degeneratePair 3) ≠ { P₆ with gates := 5 }

/-- Run `pairInSystemCode` for the parameter `p` on the image of `P` and check the image of
`pApplyStep 4 3 P (.pairInSystem p)`, the instruction count, the registers `Reg.base`,
`Reg.argN`, `Reg.numE`, `Reg.numIn`, and every cell below `b = 10` or from the end `48` of the
scratch window of the oracle on. -/
def okPIS (P : PackedState) (p : ℕ) : Bool :=
  okRun pairInSystemCode 50 (opRegs p 0 0 0 0 0) P (pairInSystemTime 4 3 2 P.pairs.length)
    (pApplyStep 4 3 P (.pairInSystem p)) (!layoutRegs.contains ·) fun c => 10 ≤ c && c < 48

-- Case 4 for every parameter and gate mask, with one pair, with four pair records, and with no
-- pair
#guard (List.range 16).all fun m => (List.range 4).all fun p =>
  okPIS { P₆ with gates := m } p && okPIS { P₂ with params := 0b1111, gates := m } p &&
    okPIS { P₀ with gates := m } p
-- the unit deletion is reached (gate `2` is the first child of the partner `3`, the equation `1`
-- the first child of `2`), and the gate-first case leaves the state unchanged
#guard pApplyStep 4 3 { P₆ with gates := 4 } (.pairInSystem 2) ≠ { P₆ with gates := 4 } &&
  pApplyStep 4 3 { P₆ with gates := 5 } (.pairInSystem 2) = { P₆ with gates := 5 }

/-- Run `partnersShareChildCode` for the parameter `p` on the image of `P` and check the image of
`pApplyStep 4 3 P (.partnersShareChild p)`, the instruction count, the registers `Reg.base`,
`Reg.argN`, `Reg.numE`, `Reg.numIn`, and every cell below `b = 10` or from the end `32 + 2 k` of
the pair records on. -/
def okPSC (P : PackedState) (p : ℕ) : Bool :=
  okRun partnersShareChildCode 50 (opRegs p 0 0 0 0 0) P
    (partnersShareChildTime 4 3 2 P.pairs.length) (pApplyStep 4 3 P (.partnersShareChild p))
    (!layoutRegs.contains ·) fun c => 10 ≤ c && c < 32 + 2 * P.pairs.length

-- Case 3 for every parameter and gate mask, with one pair, with four pair records, and with no
-- pair; and for every truth table of gate `0` (which reads both members `3` and `2` of the pair)
#guard (List.range 16).all fun m => (List.range 4).all fun p =>
  okPSC { P₆ with gates := m } p && okPSC { P₂ with params := 0b1111, gates := m } p &&
    okPSC { P₀ with gates := m } p
#guard (List.range 16).all fun t => [2, 3].all fun p =>
  okPSC { P₆ with gates := 1, gateRows := [⟨t, 5, 4⟩, ⟨6, 2, 3⟩, ⟨14, 0, 5⟩, ⟨1, 3, 3⟩] } p
-- both the equation child (gate `0` dead) and the gate child (every truth table) change the state
#guard pApplyStep 4 3 { P₆ with gates := 0 } (.partnersShareChild 2) ≠ { P₆ with gates := 0 } &&
  (List.range 16).all fun t => pApplyStep 4 3
    { P₆ with gates := 1, gateRows := [⟨t, 5, 4⟩, ⟨6, 2, 3⟩, ⟨14, 0, 5⟩, ⟨1, 3, 3⟩] }
    (.partnersShareChild 2) ≠
    { P₆ with gates := 1, gateRows := [⟨t, 5, 4⟩, ⟨6, 2, 3⟩, ⟨14, 0, 5⟩, ⟨1, 3, 3⟩] }
-- the three outcomes of `pPartnersShareChildStep` (first member fixed, second member fixed,
-- first member rerouted) each occur for some truth table of gate `0`
#guard match pFindPair 4 2 P₆ with
  | some pr => [(List.range 16).any (fun t => rowPhi ⟨t, 5, 4⟩ pr.fst pr.fstBias false ==
        rowPhi ⟨t, 5, 4⟩ pr.fst pr.fstBias true),
      (List.range 16).any (fun t => rowPhi ⟨t, 5, 4⟩ pr.fst pr.fstBias false !=
        rowPhi ⟨t, 5, 4⟩ pr.fst pr.fstBias true &&
        rowPhi ⟨t, 5, 4⟩ pr.fst false pr.sndBias == rowPhi ⟨t, 5, 4⟩ pr.fst true pr.sndBias),
      (List.range 16).any (fun t => rowPhi ⟨t, 5, 4⟩ pr.fst pr.fstBias false !=
        rowPhi ⟨t, 5, 4⟩ pr.fst pr.fstBias true &&
        rowPhi ⟨t, 5, 4⟩ pr.fst false pr.sndBias != rowPhi ⟨t, 5, 4⟩ pr.fst true pr.sndBias)].all id
  | none => false

/-- Module client: the first child of `p` from the children search, decoded back with
`childOfCode`, is the head of `pGetChildren` when `p` has a child. -/
example {w b N E n p : ℕ} {P : PackedState} (x : Data 32) (hb : x.regs Reg.base = b)
    (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E) (hp : x.regs Reg.argB = p)
    (hpN : p < N) (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N + E + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hgl : P.gateRows.length = N)
    (hel : P.eqnRows.length = E) (hgates : Fits w P.gates)
    (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) {c : ℕ ⊕ ℕ} {L : List (ℕ ⊕ ℕ)}
    (hL : pGetChildren N E p P = c :: L) :
    ∃ y, ExecWithin w childrenCode x y ((N + E) * 61 + 21) ∧
      childOfCode N (y.regs Reg.argC) = c := by
  obtain ⟨y, hy, -, hC, -, -⟩ := exec_childrenCode x hb hN hE hp hpN hw haddr hI hgl hel hgates
    heq
  refine ⟨y, hy, ?_⟩
  rw [hC, hL, List.map_cons, List.head?_cons, Option.getD_some,
    childOfCode_childCode (hL ▸ List.mem_cons_self)]

/-- Module client: the pair search gives `pFindPair` through `pFindPair_eq_getD`. -/
example {w b N E n p k : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hp : x.regs Reg.argB = p) (hpN : p < N) (hk : P.pairs.length = k)
    (h4 : 4 ≤ w) (h8 : Fits w (8 * N + 1)) (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * k + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hpar : Fits w P.params) :
    ∃ y, ExecWithin w pairSearchCode x y (8 * N * (12 * k + 32) + 39) ∧
      pFindPair N p P = if y.regs Reg.wT < 8 * N then
        some (pairCand p (y.regs Reg.wT)) else none := by
  obtain ⟨y, hy, -, hQ, -, -⟩ := exec_pairSearchCode x hb hN hE hn hp hpN hk h4 h8 haddr hI hpar
  exact ⟨y, hy, by rw [hQ]; exact pFindPair_eq_getD N p P⟩

/-- Module client: the oracle code for the unit assignment of `N` computes the constant of
`pFindAffineRep`, through `pEvaluateAux_eq_N`. -/
example {w b N E n a : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hy : x.regs Reg.argC = N) (ha : x.regs Reg.argQ = a)
    (haN : a < N) (hw : N + 2 ≤ w)
    (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hel : P.eqnRows.length = E) (hpar : Fits w P.params)
    (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) :
    ∃ z, ExecWithin w evalAuxCode x z (evalAuxTime N E) ∧
      z.regs Reg.result = (pFindAffineRep N E a P).1.toNat := by
  obtain ⟨z, hz, hr, -, -⟩ := exec_evalAuxCode x hb hN hE hn hy ha haN hw haddr hI hel hpar heq
  exact ⟨z, hz, by rw [hr, pEvaluateAux_eq_N]; rfl⟩

/-- Module client: the literal of a gate row of the image. -/
example {w b N E n J : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hJ : x.regs Reg.passVar = J) (hJN : J < N) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hgl : P.gateRows.length = N) (hrow : RowLt N (P.gateRows.getD J ⟨0, 0, 0⟩)) :
    ∃ y, ExecWithin w rowLitCode x y 25 ∧
      (y.regs Reg.argB, y.regs Reg.argC) = rowLit (P.gateRows.getD J ⟨0, 0, 0⟩) := by
  obtain ⟨y, hy, -, h₁, h₂, -⟩ := exec_rowLitCode x hb hJ hJN h4 hw haddr hI hgl hrow
  exact ⟨y, hy, by rw [h₁, h₂]⟩

section RepClient

/-- Module client: restriction on the memory image of a represented valid state at the layout
`⟨b, N, E, n⟩`, with every width and range hypothesis taken from `Rep`, `Rep.fits` and
`Rep.length_pairs_le`. -/
example {n w b N E x la ln : ℕ} {f : _} {S : Cslib.Circuits.Boolean.AffineDisperser4n.State n}
    {P : PackedState} (y₀ : Data 32) (hR : Rep N E P S) (hS : S.Valid f) (hb : y₀.regs Reg.base = b)
    (hN : y₀.regs Reg.argN = N) (hE : y₀.regs Reg.numE = E) (hn : y₀.regs Reg.numIn = n)
    (hx : y₀.regs Reg.passVar = x) (hla : y₀.regs Reg.argB = la) (hln : y₀.regs Reg.argC = ln)
    (hxN : x < N) (haN : la < N + 2) (hln1 : ln ≤ 1) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * N))
    (hI : Stored ⟨b, N, E, n⟩ P y₀.mem) :
    ∃ y, ExecWithin w restrictCode y₀ y (37 * N + 14 * E + 14 * n + 20 * N + 93) ∧
      Stored ⟨b, N, E, n⟩ (P.restrictAvoid N x la ln) y.mem := by
  obtain ⟨hpar, -, -, hout, hrows, -, hpairs, -⟩ := hR.fits hS hw h4
  have hm := hR.length_pairs_le hS
  obtain ⟨y, hy, hI', -, -⟩ := exec_restrictCode (L := ⟨b, N, E, n⟩) y₀ hb hN hE hn hx hla hln hxN
    haN hln1 h4 hw (haddr.of_le (by omega) : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    hI hR.gateRows_length hR.eqnRows_length hR.phi.length
    (fun r hr => (hrows r hr).1) hR.eqnRow_lt hout hpar hR.phi.lt hpairs
  have hy' : ExecWithin w restrictCode y₀ y
      (37 * N + 14 * E + 14 * n + 20 * P.pairs.length + 93) := hy
  exact ⟨y, hy'.mono (by omega), hI'⟩

/-- Module client: on a represented bounded well-formed state, the mask left by
`findAffineRepCode` is `maskOf` of the representation of `findAffineRep`. -/
example {n w b N E a : ℕ} {S : Cslib.Circuits.Boolean.AffineDisperser4n.State n}
    {P : PackedState} (x : Data 32) (hR : Rep N E P S) (hB : Bounded N S) (hwf : S.WellFormed)
    (ha : a ∈ S.aux) (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N)
    (hE : x.regs Reg.numE = E) (hn : x.regs Reg.numIn = n) (hQ : x.regs Reg.argQ = a)
    (haN : a < N) (hw : N + 2 ≤ w)
    (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hk : P.pairs.length ≤ N) (hpar : Fits w P.params)
    (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) :
    ∃ z, ExecWithin w findAffineRepCode x z (findAffineRepTime N E) ∧
      z.regs Reg.tmp₂ = Cslib.Algorithms.WordRAM.Refuter4n.maskOf
        (Cslib.Circuits.Boolean.AffineDisperser4n.findAffineRep S a).2 := by
  obtain ⟨z, hz, -, h₂, -⟩ :=
    exec_findAffineRepCode x hb hN hE hn hQ haN hw haddr hI hR.gateRows_length.le
      hR.eqnRows_length hR.phi.length.le hk hpar heq
  refine ⟨z, hz, ?_⟩
  rw [h₂, hR.pFindAffineRep_eq hB hwf ha]

/-- Module client: the step `.deleteConstantGate J` of a valid represented state on the memory
image, every bound of the packed state from `Rep.codeOK`. -/
example {n w b N E J : ℕ} {f : _} {S : Cslib.Circuits.Boolean.AffineDisperser4n.State n}
    {P : PackedState} (x : Data 32) (hR : Rep N E P S) (hS : S.Valid f)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hK : x.regs Reg.tmp₁ = J) (hJ : J < N) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E)) (hI : Stored ⟨b, N, E, n⟩ P x.mem) :
    ∃ y, ExecWithin w deleteConstraintCode x y (deleteConstraintTime N E) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.deleteConstantGate J)) y.mem := by
  obtain ⟨y, hy, hI', -, -⟩ :=
    exec_deleteConstraintCode (L := ⟨b, N, E, n⟩) x hb hN hE hK (by dsimp only; omega) h4 hw haddr
      hI (hR.codeOK hS)
  exact ⟨y, hy, by rw [pApplyStep_deleteConstantGate P hJ]; exact hI'⟩

/-- Module client: the step `.deleteShortEqn e` of a valid represented state on the memory image,
through the equation branch of `deleteConstraintCode` (the child code `N + e`). -/
example {n w b N E e : ℕ} {f : _} {S : Cslib.Circuits.Boolean.AffineDisperser4n.State n}
    {P : PackedState} (x : Data 32) (hR : Rep N E P S) (hS : S.Valid f)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hK : x.regs Reg.tmp₁ = N + e) (he : e < E) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E)) (hI : Stored ⟨b, N, E, n⟩ P x.mem) :
    ∃ y, ExecWithin w deleteConstraintCode x y (deleteConstraintTime N E) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.deleteShortEqn e)) y.mem := by
  obtain ⟨y, hy, hI', -, -⟩ :=
    exec_deleteConstraintCode (L := ⟨b, N, E, n⟩) x hb hN hE hK (by dsimp only; omega) h4 hw haddr
      hI (hR.codeOK hS)
  exact ⟨y, hy, by rw [pApplyStep_deleteShortEqn P]; exact hI'⟩

/-- Module client: the step `.moveAffine J` of a valid represented state on the memory image, with
a fresh equation name below `E`. -/
example {n w b N E J : ℕ} {f : _} {S : Cslib.Circuits.Boolean.AffineDisperser4n.State n}
    {P : PackedState} (x : Data 32) (hR : Rep N E P S) (hS : S.Valid f)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hv : x.regs Reg.passVar = J) (hJ : J < N) (hfresh : pFreshEqn N E P < E) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N + E + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) :
    ∃ y, ExecWithin w moveAffineStepCode x y (13 * E + 87) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.moveAffine J)) y.mem := by
  obtain ⟨y, hy, hI', -, -⟩ := exec_moveAffineStepCode (L := ⟨b, N, E, n⟩) x hb hN hE hv hJ
    hfresh h4 hw haddr hI (hR.codeOK hS)
  exact ⟨y, hy, hI'⟩

/-- Module client: two steps chained through `CodeOK`, `.deleteDeadGate J` and then
`.deleteConstantGate K`, the second on the image left by the first, with the bounds of the
intermediate state from `CodeOK.deleteGate`. -/
example {n w b N E J K : ℕ} {P : PackedState} (x : Data 32) (hP : CodeOK N E n P)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hv : x.regs Reg.passVar = J) (hK : x.regs Reg.tmp₁ = K) (hJ : J < N) (hKN : K < N)
    (h4 : 4 ≤ w) (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N + E))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) :
    ∃ y z, ExecWithin w deleteDeadGateCode x y (37 * N + 14 * E + 62) ∧
      ExecWithin w deleteConstraintCode y z (deleteConstraintTime N E) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E (pApplyStep N E P (.deleteDeadGate J))
        (.deleteConstantGate K)) z.mem := by
  obtain ⟨y, hy, hIy, ry, -⟩ :=
    exec_deleteDeadGateCode (L := ⟨b, N, E, n⟩) x hb hN hE hv hJ h4 hw haddr hI hP
  have hPy : CodeOK N E n (pApplyStep N E P (.deleteDeadGate J)) :=
    hP.deleteGate hJ (by omega) (by omega)
  obtain ⟨z, hz, hIz, -, -⟩ := exec_deleteConstraintCode (L := ⟨b, N, E, n⟩) y
    ((ry _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hb)
    ((ry _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hN)
    ((ry _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE)
    ((ry _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hK) (by dsimp only; omega) h4 hw haddr hIy hPy
  exact ⟨y, z, hy, hz, by rw [pApplyStep_deleteConstantGate _ hKN]; exact hIz⟩

/-- Module client: the step `.deleteUnitParam x e` of a valid represented state on the memory
image, the bounds from `Rep.codeOK` and `Rep.length_pairs_le`. -/
example {n w b N E x e : ℕ} {f : _} {S : Cslib.Circuits.Boolean.AffineDisperser4n.State n}
    {P : PackedState} (y₀ : Data 32) (hR : Rep N E P S) (hS : S.Valid f)
    (hb : y₀.regs Reg.base = b) (hN : y₀.regs Reg.argN = N) (hE : y₀.regs Reg.numE = E)
    (hn : y₀.regs Reg.numIn = n) (hx : y₀.regs Reg.passVar = x) (he : y₀.regs Reg.eqnIdx = e)
    (hxN : x < N) (heE : e < E) (hw : N + 2 ≤ w)
    (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1))
    (hI : Stored ⟨b, N, E, n⟩ P y₀.mem) :
    ∃ y, ExecWithin w pUnitDeleteCode y₀ y (pUnitDeleteTime N E n) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.deleteUnitParam x e)) y.mem := by
  obtain ⟨y, hy, hI', -, -⟩ :=
    exec_pUnitDeleteCode (L := ⟨b, N, E, n⟩) y₀ hb hN hE hn hx he hxN heE hw haddr hI
    (hR.codeOK hS) (hR.length_pairs_le hS)
  exact ⟨y, hy, hI'⟩

/-- Run `pairLookupCode` with the marker `Reg.argC ← 77` as the found branch, for the parameter `p`
on the image of `P`: the marker is set exactly when `pFindPair 4 p P` is a pair, `Reg.argB` holds
`p`, on a hit `Reg.tmp₂` is the candidate `Q` with `pFindPair 4 p P = some (pairCand p Q)` and
`Reg.pairFst`, `Reg.pairSnd` hold its record, and the memory is unchanged. -/
def okLookup (P : PackedState) (p : ℕ) : Bool :=
  let x₀ : Data 32 := ⟨opRegs p 0 0 0 0 0, imageMem 10 4 3 2 P⟩
  match (pairLookupCode (.op (.const Reg.argC 77))).eval 16 50 x₀ with
  | some (y, t) => t ≤ 8 * 4 * (12 * P.pairs.length + 32) + 46 && y.regs Reg.argB == p &&
      (y.regs Reg.argC == 77) == (pFindPair 4 p P).isSome &&
      (match pFindPair 4 p P with
        | some c => c == pairCand p (y.regs Reg.tmp₂) &&
            y.regs Reg.pairFst == (pairCode c).1 && y.regs Reg.pairSnd == (pairCode c).2
        | none => true) &&
      (List.range 70).all fun c => y.mem c == x₀.mem c
  | none => false

-- the lookup with a marker branch, on a hit and on a miss
#guard (List.range 16).all fun m => (List.range 4).all fun p =>
  okLookup { P₀ with params := m } p && okLookup { P₂ with params := m } p
#guard (pFindPair 4 2 P₆).isSome && (pFindPair 4 2 P₀).isNone

/-- Module client: the step `.degeneratePair p` on the image, the bounds of the packed state from
`CodeOK`. -/
example {w b N E n p : ℕ} {P : PackedState} (x : Data 32) (hP : CodeOK N E n P)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hv : x.regs Reg.passVar = p) (hp : p < N) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w) (h8 : Fits w (8 * N + 1))
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) :
    ∃ y, ExecWithin w degeneratePairCode x y (degeneratePairTime N E n P.pairs.length) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.degeneratePair p)) y.mem := by
  obtain ⟨y, hy, hI', -, -⟩ :=
    exec_degeneratePairCode (L := ⟨b, N, E, n⟩) x hb hN hE hn hv hp h4 hw h8 haddr hI hP
  exact ⟨y, hy, hI'⟩

/-- Module client: the step `.pairInSystem p` on the image, the bounds of the packed state from
`CodeOK` and at most `N` pair records. -/
example {w b N E n p : ℕ} {P : PackedState} (x : Data 32) (hP : CodeOK N E n P)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hv : x.regs Reg.passVar = p) (hp : p < N) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w) (h8 : Fits w (8 * N + 1))
    (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hk : P.pairs.length ≤ N) :
    ∃ y, ExecWithin w pairInSystemCode x y (pairInSystemTime N E n P.pairs.length) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.pairInSystem p)) y.mem := by
  obtain ⟨y, hy, hI', -⟩ :=
    exec_pairInSystemCode (L := ⟨b, N, E, n⟩) x hb hN hE hn hv hp h4 hw h8 haddr hI hP hk
  exact ⟨y, hy, hI'⟩

/-- Module client: the step `.pairCreation G` on the image, the bounds of the packed state from
`CodeOK`. -/
example {w b N E n G : ℕ} {P : PackedState} (x : Data 32) (hP : CodeOK N E n P)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hv : x.regs Reg.passVar = G) (hG : G < N) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) :
    ∃ y, ExecWithin w pairCreationCode x y (pairCreationTime N E) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.pairCreation G)) y.mem := by
  obtain ⟨y, hy, hI', -, -⟩ :=
    exec_pairCreationCode (L := ⟨b, N, E, n⟩) x hb hN hE hn hv hG h4 hw haddr hI hP
  exact ⟨y, hy, hI'⟩

/-- Module client: Cases 2, 3 and 4 of a valid represented state on the memory image, the bounds
of the packed state from `Rep.codeOK` and `Rep.length_pairs_le`. -/
example {n w b N E p : ℕ} {f : _} {S : Cslib.Circuits.Boolean.AffineDisperser4n.State n}
    {P : PackedState} (x : Data 32) (hR : Rep N E P S) (hS : S.Valid f)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hv : x.regs Reg.passVar = p) (hp : p < N) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w) (h8 : Fits w (8 * N + 1))
    (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) :
    (∃ y, ExecWithin w degeneratePairCode x y (degeneratePairTime N E n P.pairs.length) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.degeneratePair p)) y.mem) ∧
    (∃ y, ExecWithin w pairInSystemCode x y (pairInSystemTime N E n P.pairs.length) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.pairInSystem p)) y.mem) ∧
    (∃ y, ExecWithin w partnersShareChildCode x y
      (partnersShareChildTime N E n P.pairs.length) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.partnersShareChild p)) y.mem) := by
  have hk := hR.length_pairs_le hS
  have hP := hR.codeOK hS
  obtain ⟨y₁, h₁, I₁, -⟩ :=
    exec_degeneratePairCode (L := ⟨b, N, E, n⟩) x hb hN hE hn hv hp h4 hw h8
      (haddr.of_le (by dsimp only [Layout.pairAddr, Layout.top]; omega)) hI hP
  obtain ⟨y₂, h₂, I₂, -⟩ :=
    exec_pairInSystemCode (L := ⟨b, N, E, n⟩) x hb hN hE hn hv hp h4 hw h8 haddr hI hP hk
  obtain ⟨y₃, h₃, I₃, -⟩ :=
    exec_partnersShareChildCode (L := ⟨b, N, E, n⟩) x hb hN hE hn hv hp h4 hw h8
      (haddr.of_le (by dsimp only [Layout.pairAddr, Layout.top]; omega)) hI hP
  exact ⟨⟨y₁, h₁, I₁⟩, ⟨y₂, h₂, I₂⟩, ⟨y₃, h₃, I₃⟩⟩

/-- Module client: the literal of a row given by its three words. -/
example {w b N J : ℕ} {r : GateRow} (x : Data 32) (hb : x.regs Reg.base = b)
    (hJ : x.regs Reg.passVar = J) (hJN : J < N) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N)) (hrowAt : GateRowAt (b + 5) J r x.mem) (hrow : RowLt N r) :
    ∃ y, ExecWithin w rowLitCode x y 25 ∧ (y.regs Reg.argB, y.regs Reg.argC) = rowLit r := by
  obtain ⟨y, hy, -, h₁, h₂, -⟩ := exec_rowLitCode_row x hb hJ hJN h4 hw haddr hrowAt hrow
  exact ⟨y, hy, by rw [h₁, h₂]⟩

end RepClient

end CslibFrontierTests.Refuter4nPackedCode
