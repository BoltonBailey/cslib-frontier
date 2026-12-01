/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.WordRAM.XORSATDense
import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Notation
meta import CslibFrontier.Algorithms.WordRAM.XORSATDense
meta import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense

/-!
# Tests for Word-RAM dense Gaussian elimination over `𝔽₂`

Run the assembled `Cslib.Algorithms.WordRAM.XORSATDense.program` with `Cslib.WordRAM.run` (which
counts the final `halt`) on `encode q` for concrete well-formed instances `q`, and check that the
answer is `(XORSAT.Dense.decide q).toNat` and that the instruction count is at most the proved
bound `30 (m + 1) (n + 1)`. Two `example`s also apply the public theorems `computesInTime_decide`
and `decidesInTime_decide` to a concrete instance through the exposed `FitsWidth` and `encode`,
as an ordinary `module` client:

* a satisfiable `2 × 2` system and an unsatisfiable `2 × 1` system (`x₀ = 1`, `x₀ = 0`);
* the three-equation cycle `x₀ + x₁ = 1`, `x₁ + x₂ = 1`, `x₀ + x₂ = 1` (unsatisfiable) and the
  same cycle with last right-hand side `0` (satisfiable);
* the empty system, and a zero row with right-hand side `1`;
* 400 pseudo-random systems with `n < 7` and `m < 6`, at width `n + m + 4` (admitted by
  `FitsWidth`).

The callable routine `elimCode` is checked in the low bank of a 16-register caller. An `example`
applies `exec_elimCode` through `ExecWithin.rename_post` at an arbitrary base and arbitrary other
memory, keeping caller registers `14` and `15` and every cell outside the window; a second
`example` does the same with `exec_elimCode_words` on arbitrary words below `2 ^ (n + 1)`. Runs of a
caller program that fills the routine's other registers with junk and reads `n`, `m` and a base
`b ≥ 4` from its input, with junk words around the rows, check the answer and the instruction
count, registers `0`, `1`, `2` and a sentinel in register `14` after the call, and every input
cell outside the window (four fixed systems and 120 pseudo-random ones at bases `4, …, 11`).
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.XORSATDenseWordRAM

open Cslib.WordRAM Cslib.Algorithms.WordRAM.XORSATDense Cslib.Complexity.XORSAT.Dense

/-- A well-formed instance from a row-width check. -/
def mkInst (q : Input) (h : (q.rows.all fun e => e.coeffs.length == q.width) = true) : Instance :=
  ⟨q, fun e he => by simpa using List.all_eq_true.mp h e he⟩

/-- Run the assembled program on `encode q` at width `w`: answer and instruction count. -/
def runInst (w : ℕ) (q : Instance) : Option (ℕ × ℕ) :=
  run w program 100000 (State.init (encode q))

/-- The answer agrees with `decide` and the run is within the proved bound. -/
def ok (w : ℕ) (q : Instance) : Bool :=
  match runInst w q with
  | some (v, steps) =>
    v == (decide q.val).toNat && steps ≤ 30 * (q.val.rows.length + 1) * (q.val.width + 1)
  | none => false

/-- `ok` on an `Input`, or `false` if a row has the wrong width. -/
def okInput (w : ℕ) (q : Input) : Bool :=
  if h : (q.rows.all fun e => e.coeffs.length == q.width) = true then ok w (mkInst q h)
  else false

/-- A concrete satisfiable `2 × 2` instance. -/
def q₀ : Instance := mkInst ⟨2, [⟨[true, true], true⟩, ⟨[false, true], true⟩]⟩ rfl

/-- `q₀` is admitted at width `8`, through the exposed `FitsWidth`. -/
theorem fitsWidth_q₀ : FitsWidth q₀ 8 := ⟨by decide, by decide⟩

/-- The encoding of `q₀` fits at width `8`. -/
theorem inputFits_q₀ : InputFits 8 (encode q₀) := by decide

/-- Client check across the `module` boundary, without `import all`: the public running-time
theorem applies to `q₀` at width `8`. -/
example : ∃ n, Executes 8 program (.init (encode q₀)) (decide q₀.val).toNat n ∧
    n ≤ 30 * (2 + 1) * (2 + 1) :=
  computesInTime_decide q₀ 8 fitsWidth_q₀ inputFits_q₀

/-- Client check: the public decision theorem applies to `q₀` at width `8`. -/
example : (WordSizeDependentProgram.const program 8).Answers 8 (encode q₀)
    (q₀ ∈ {q : Instance | Satisfiable q.val.width q.val.rows}) (30 * (2 + 1) * (2 + 1)) :=
  decidesInTime_decide q₀ 8 fitsWidth_q₀ inputFits_q₀

#guard okInput 8 ⟨2, [⟨[true, true], true⟩, ⟨[false, true], true⟩]⟩
#guard decide ⟨2, [⟨[true, true], true⟩, ⟨[false, true], true⟩]⟩
#guard okInput 8 ⟨1, [⟨[true], true⟩, ⟨[true], false⟩]⟩
#guard !decide ⟨1, [⟨[true], true⟩, ⟨[true], false⟩]⟩
#guard okInput 8 ⟨3, [⟨[true, true, false], true⟩, ⟨[false, true, true], true⟩,
  ⟨[true, false, true], true⟩]⟩
#guard okInput 8 ⟨3, [⟨[true, true, false], true⟩, ⟨[false, true, true], true⟩,
  ⟨[true, false, true], false⟩]⟩
#guard okInput 8 ⟨0, []⟩
#guard okInput 8 ⟨2, [⟨[false, false], true⟩]⟩

/-- Linear congruential generator for reproducible pseudo-random systems. -/
def lcg (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

/-- `m` pseudo-random rows of width `n` (coefficient density about one third). -/
def randRows (n m s : ℕ) : List Row × ℕ := Id.run do
  let mut s := s
  let mut rows : List Row := []
  for _ in [0:m] do
    let mut cs : List Bool := []
    for _ in [0:n] do
      s := lcg s
      cs := cs ++ [s % 3 == 0]
    s := lcg s
    rows := rows ++ [⟨cs, s % 2 == 0⟩]
  return (rows, s)

/-- Number of trials (out of `trials`) where `okInput` holds, and number of satisfiable systems. -/
def fuzz (trials : ℕ) : ℕ × ℕ := Id.run do
  let mut s := 7
  let mut good := 0
  let mut sat := 0
  for t in [0:trials] do
    let n := t % 7
    let m := (t / 7) % 6
    let (rows, s') := randRows n m s
    s := s'
    let q : Input := ⟨n, rows⟩
    if okInput (n + m + 4) q then good := good + 1
    if decide q then sat := sat + 1
  return (good, sat)

#guard fuzz 400 = (400, 265)

/-! ## The callable routine in a caller's memory window -/

/-- The low bank `0, …, 13` of a 16-register caller. -/
abbrev bank : Fin 14 → Fin 16 := Fin.castLE (by decide)

/-- Client check across the `module` boundary: `elimCode` run in the low bank of a 16-register
caller, on rows at an arbitrary base `b` with arbitrary other memory, returns the answer in
register `12`, keeps the caller's registers `14` and `15`, and keeps every cell outside the
window. -/
example {w b : ℕ} (q : Instance) (x : Data 16)
    (hn : x.regs 0 = q.val.width) (hm : x.regs 1 = q.val.rows.length) (hb : x.regs 2 = b)
    (hrows : ∀ (j : ℕ) (hj : j < q.val.rows.length), x.mem (b + j) = rowWord q.val.rows[j])
    (hw : q.val.width + 1 ≤ w) (hfit : Fits w (b + q.val.rows.length)) :
    ∃ y, ExecWithin w (elimCode.rename bank) x y
        (30 * (q.val.rows.length + 1) * (q.val.width + 1)) ∧
      y.regs 12 = (decide q.val).toNat ∧ y.regs 14 = x.regs 14 ∧ y.regs 15 = x.regs 15 ∧
      ∀ a, (a < b ∨ b + q.val.rows.length ≤ a) → y.mem a = x.mem a := by
  obtain ⟨y, he, ⟨hok, -, hfr⟩, hframe⟩ := ExecWithin.rename_post (Fin.castLE_injective _)
    (exec_elimCode q (x.comap bank) hn hm hb hrows hw hfit)
  have hout (i : Fin 16) (hi : 14 ≤ i.val) : ∀ j : Fin 14, bank j ≠ i := fun j h => by
    have := congrArg Fin.val h
    simp only [bank, Fin.val_castLE] at this
    omega
  exact ⟨y, he, hok, hframe 14 (hout 14 (by decide)), hframe 15 (hout 15 (by decide)), hfr⟩

/-- Client check across the `module` boundary: `exec_elimCode_words` on packed words that are not
built from an `Instance` (any words below `2 ^ (n + 1)`), in the low bank of a 16-register caller.
The answer is the check of `cols W n` at column `n`; the caller's registers `14` and `15` and every
cell outside the window are kept. -/
example {w b n : ℕ} (W : List ℕ) (x : Data 16)
    (hn : x.regs 0 = n) (hm : x.regs 1 = W.length) (hb : x.regs 2 = b)
    (hrows : ∀ j < W.length, x.mem (b + j) = W.getD j 0) (hWlt : ∀ v ∈ W, v < 2 ^ (n + 1))
    (hw : n + 1 ≤ w) (hfit : Fits w (b + W.length)) :
    ∃ y, ExecWithin w (elimCode.rename bank) x y (30 * (W.length + 1) * (n + 1)) ∧
      y.regs 12 = ((cols W n).all fun v => !v.testBit n).toNat ∧
      y.regs 14 = x.regs 14 ∧ y.regs 15 = x.regs 15 ∧
      ∀ a, (a < b ∨ b + W.length ≤ a) → y.mem a = x.mem a := by
  obtain ⟨y, he, ⟨hok, -, hfr⟩, hframe⟩ := ExecWithin.rename_post (Fin.castLE_injective _)
    (exec_elimCode_words W (x.comap bank) hn hm hb hrows hWlt hw hfit)
  have hout (i : Fin 16) (hi : 14 ≤ i.val) : ∀ j : Fin 14, bank j ≠ i := fun j h => by
    have := congrArg Fin.val h
    simp only [bank, Fin.val_castLE] at this
    omega
  exact ⟨y, he, hok, hframe 14 (hout 14 (by decide)), hframe 15 (hout 15 (by decide)), hfr⟩

/-- Client check across the `module` boundary: one elimination pass in a caller-given window. -/
example {w n b : ℕ} (W : List ℕ) (y : Data 14) (hm : y.regs 1 = W.length) (hbase : y.regs 2 = b)
    (hone : y.regs 3 = 1) (hmfit : Fits w (b + W.length)) (hn : Fits w (2 ^ (n + 1) - 1))
    (hmem : ∀ j < W.length, y.mem (b + j) = W.getD j 0) (hWlt : ∀ x ∈ W, x < 2 ^ (n + 1))
    (hpv : y.regs 10 < 2 ^ (n + 1)) :
    ∃ z, ExecWithin w elimPass y z (14 * W.length + 3) ∧
      ∀ j < W.length, z.mem (b + j) = elimWord (y.regs 5) (y.regs 10) (W.getD j 0) := by
  obtain ⟨z, hz, -, hrow, -⟩ := exec_elimPass W y hm hbase hone hmfit hn hmem hWlt hpv
  exact ⟨z, hz, hrow⟩

-- one pass at column `0` with pivot word `3` over the cells `5, 6, 7` (holding `5, 6, 7`)
#guard (elimPass.eval 8 4 ⟨fun i => if i = 1 then 3 else if i = 2 then 5 else if i = 3 then 1
  else if i = 5 then 0 else if i = 10 then 3 else 99, fun c => c⟩).map
  (fun yt => (List.range 9).map yt.1.mem) = some [0, 1, 2, 3, 4, 6, 6, 4, 8]

/-- Caller register names. -/
abbrev s0 : Fin 16 := 0
/-- Caller register `1`. -/
abbrev s1 : Fin 16 := 1
/-- Caller register `2`. -/
abbrev s2 : Fin 16 := 2
/-- A caller register outside the routine's bank, set to a sentinel. -/
abbrev s14 : Fin 16 := 14
/-- A caller scratch register outside the routine's bank. -/
abbrev s15 : Fin 16 := 15
/-- Routine register `3`, filled with junk before the call. -/
abbrev j3 : Fin 16 := 3
/-- Routine register `4`, filled with junk before the call. -/
abbrev j4 : Fin 16 := 4
/-- Routine register `5`, filled with junk before the call. -/
abbrev j5 : Fin 16 := 5
/-- Routine register `6`, filled with junk before the call. -/
abbrev j6 : Fin 16 := 6
/-- Routine register `7`, filled with junk before the call. -/
abbrev j7 : Fin 16 := 7
/-- Routine register `8`, filled with junk before the call. -/
abbrev j8 : Fin 16 := 8
/-- Routine register `9`, filled with junk before the call. -/
abbrev j9 : Fin 16 := 9
/-- Routine register `10`, filled with junk before the call. -/
abbrev j10 : Fin 16 := 10
/-- Routine register `11`, filled with junk before the call. -/
abbrev j11 : Fin 16 := 11
/-- Routine register `12`, filled with junk before the call. -/
abbrev j12 : Fin 16 := 12
/-- Routine register `13`, filled with junk before the call. -/
abbrev j13 : Fin 16 := 13

/-- Fill the routine's registers `3, …, 13` with junk, read `n`, `m` and the base `b` from input
cells `1`, `2`, `3`, and set the sentinel `77`. -/
def prep : Code .standard 16 := ram[
  j3 ← #9; j4 ← #9; j5 ← #9; j6 ← #9; j7 ← #9; j8 ← #9; j9 ← #9; j10 ← #9; j11 ← #9;
  j12 ← #9; j13 ← #9;
  s14 ← #77; s15 ← #1; s0 ← *s15; s15 ← #2; s1 ← *s15; s15 ← #3; s2 ← *s15 ]

/-- After the call, load cell `a` into register `15`. -/
def probe (a : ℕ) : Code .standard 16 := ram[ s15 ← #a; s15 ← *s15 ]

/-- Prepare the arguments, run `elimCode` in the low bank, then probe cell `a`. -/
def caller (a : ℕ) : Code .standard 16 := .seq prep (.seq (elimCode.rename bank) (probe a))

/-- Input `[n, m, b]`, junk words up to address `b - 1`, the packed rows at `b, …, b + m - 1`,
then two junk words. Requires `b ≥ 4`. -/
def callerInput (q : Instance) (b junk : ℕ) : List ℕ :=
  [q.val.width, q.val.rows.length, b] ++ List.replicate (b - 4) junk ++ q.val.rows.map rowWord ++
    [junk + 1, junk + 2]

/-- Run `caller a` at width `w`, halting on register `out`: the returned word. -/
def runCaller (w b junk : ℕ) (q : Instance) (a : ℕ) (out : Fin 16) : Option (ℕ × ℕ) :=
  run w ((caller a).program out) 100000 (State.init (callerInput q b junk))

/-- The answer agrees with `decide` within the proved bound plus the caller's `18 + 2 + 1`
instructions; registers `0`, `1`, `2` and `14` survive the call; every input cell outside the
window `[b, b + m)` survives the call. -/
def okCall (w b junk : ℕ) (q : Instance) : Bool :=
  let m := q.val.rows.length
  let inp := callerInput q b junk
  (match runCaller w b junk q 0 12 with
    | some (v, steps) =>
      v == (decide q.val).toNat && steps ≤ 30 * (m + 1) * (q.val.width + 1) + 21
    | none => false) &&
  (runCaller w b junk q 0 0).map Prod.fst == some q.val.width &&
  (runCaller w b junk q 0 1).map Prod.fst == some m &&
  (runCaller w b junk q 0 2).map Prod.fst == some b &&
  (runCaller w b junk q 0 14).map Prod.fst == some 77 &&
  ((List.range (inp.length + 2)).filter fun a => a < b || b + m ≤ a).all fun a =>
    (runCaller w b junk q a 15).map Prod.fst == some ((Data.init inp : Data 16).mem a)

/-- `okCall` on an `Input`, or `false` if a row has the wrong width. -/
def okCallInput (w b junk : ℕ) (q : Input) : Bool :=
  if h : (q.rows.all fun e => e.coeffs.length == q.width) = true then okCall w b junk (mkInst q h)
  else false

#guard okCallInput 16 4 0 ⟨2, [⟨[true, true], true⟩, ⟨[false, true], true⟩]⟩
#guard okCallInput 16 9 5 ⟨1, [⟨[true], true⟩, ⟨[true], false⟩]⟩
#guard okCallInput 16 7 3 ⟨3, [⟨[true, true, false], true⟩, ⟨[false, true, true], true⟩,
  ⟨[true, false, true], true⟩]⟩
#guard okCallInput 16 6 1 ⟨0, []⟩

/-- Number of trials where `okCallInput` holds, at bases `4, …, 11` and width `n + m + b + 6`. -/
def fuzzCall (trials : ℕ) : ℕ := Id.run do
  let mut s := 11
  let mut good := 0
  for t in [0:trials] do
    let n := t % 6
    let m := (t / 6) % 5
    let b := 4 + (t / 15) % 8
    let (rows, s') := randRows n m s
    s := s'
    if okCallInput (n + m + b + 6) b (s % 50) ⟨n, rows⟩ then good := good + 1
  return good

#guard fuzzCall 120 = 120

end CslibFrontierTests.XORSATDenseWordRAM
