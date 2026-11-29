/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCode
public meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCode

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
the same state without equation words is the case of an empty equation table. Module client
`example`s apply `exec_substPass`, the execution theorems of the word primitives, `exec_gatePass`,
the word lemmas of `Stored` and `exec_substStateCode`, the last one on the image `Stored` of a
represented state.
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

end CslibFrontierTests.Refuter4nPackedCode
