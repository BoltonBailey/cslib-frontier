/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Word-level BMR16 mixed-modulus garbling, correctness, and evaluator efficiency

This module defines word-level representations, garbling and evaluation algorithms, a word-level
correctness proof, and a polynomial-time evaluation certificate for the mixed-modulus BMR16
garbling scheme of Ball, Malkin, and Rosulek [BallMalkinRosulek2016], complementing the finite typed
scheme `Cslib.Crypto.Garbling.BMR16`. The mixed-modulus CCR game, simulator, asymptotic reduction,
and privacy proof build separately on this layer (tracked in #6068 and #5293).

## Parameter schedules, labels, and word circuits

At security parameter `k : ℕ`, a sort schedule consists of lists `ms ks : List ℕ`. Sort `i` has
modulus `sortModAt ms i = max 2 (ms.getD i 2) ≥ 2` and dimension `sortKeyLenAt ks i = ks.getD i 0`.
A label of sort `i` is a list of `sortKeyLenAt ks i + 1` natural residues modulo `sortModAt ms i`,
with the colour in the last position, and the label of value `v` on a wire with zero label `Z` is
`encodeLabelWord ms ks δs i v Z = Z + v • Δ_i` for the offset `Δ_i = (δ_i, 1)`.

`WordBMRGate`, `WordBMRCircuit`, `WordBMRShapeGate`, `WordBMRShape`, `BMRChallenge`, `BMRView`, and
`EvalShapeState` carry `enc_structure` word encodings in which every number is unary (`encUnary`)
and every list is framed (`encList`). Admissible circuits (`admissibleBMR`) are well-typed for `add`
(`kind = 0`), `mul` (`kind = 1`), and `proj` (`kind = 2`) gates and have fewer than `2 ^ k` gates.
Plaintext evaluation (`evalOutputsWord`) and garbled evaluation (`evalGarbledWord`) follow `add` and
`mul` freely and read projection ciphertexts by colour.

Differences from [BallMalkinRosulek2016] (§4.1–§4.3, Figure 1, pp. 5–8) are listed in
`manual/sources.md#bmr16`. At this layer: every constant `c` is allowed in `Mult_c`, output wires
are decoded from the colours of their zero labels rather than by output-label hashes, and
authenticity and obliviousness are not claimed.

## Main definitions

* `Cslib.Crypto.Garbling.BMR16.sortModAt`, `Cslib.Crypto.Garbling.BMR16.sortKeyLenAt`:
  sort moduli and key dimensions from parameter lists.
* `Cslib.Crypto.Garbling.BMR16.WordBMRGate`, `.WordBMRShapeGate`, `.WordBMRCircuit`,
  `.WordBMRShape`, `.BMRChallenge`, `.BMRView`: word-level circuit, challenge, and view interfaces.
* `Cslib.Crypto.Garbling.BMR16.admissibleBMR`, `.evalOutputsWord`: admissibility and plaintext
  evaluation on word challenges.
* `Cslib.Crypto.Garbling.BMR16.garbleViewFromCoins`, `.garbleWord`: deterministic-coin and
  dyadic `ProbComp` word-level BMR16 garbling algorithms.
* `Cslib.Crypto.Garbling.BMR16.evalGarbledWord`: word-level BMR16 garbled circuit evaluation.

## Main results

* `Cslib.Crypto.Garbling.BMR16.computableInPolyTime_evalGarbledWord`: `evalGarbledWord` is
  computable in polynomial time.
* `Cslib.Crypto.Garbling.BMR16.evalGarbledWord_garbleViewFromCoins`: word-level correctness on
  every admissible challenge, for all offset and zero-label coins.
* `Cslib.Crypto.Garbling.BMR16.evalGarbledWord_of_mem_support_garbleWord`: randomized
  correctness for every view in the support of `garbleWord` on an admissible challenge.

## References

* [M. Ball, T. Malkin, M. Rosulek, *Garbling Gadgets for Boolean and Arithmetic
  Circuits*][BallMalkinRosulek2016]
-/

public section

namespace Cslib.Crypto.Garbling.BMR16

open Probability Turing.MultiTapeTM

/-! ### Sort schedules and residue vectors -/

section Words

/-- The modulus of sort `i` in `ms`, clamped below at `2`. -/
@[expose] def sortModAt (ms : List ℕ) (i : ℕ) : ℕ :=
  max 2 (ms.getD i 2)

/-- Every clamped sort modulus `sortModAt ms i` is positive. -/
theorem sortModAt_pos (ms : List ℕ) (i : ℕ) : 0 < sortModAt ms i :=
  lt_of_lt_of_le (by decide) (le_max_left _ _)

/-- Every clamped sort modulus `sortModAt ms i` is nonzero. -/
instance instNeZeroSortModAt (ms : List ℕ) (i : ℕ) : NeZero (sortModAt ms i) :=
  ⟨(sortModAt_pos ms i).ne'⟩

/-- The key dimension of sort `i` in `ks`. -/
@[expose] def sortKeyLenAt (ks : List ℕ) (i : ℕ) : ℕ :=
  ks.getD i 0

/-- Zero label word of key dimension `len`. -/
@[expose] def zeroModVec (len : ℕ) : List ℕ :=
  List.replicate (len + 1) 0

/-- Componentwise addition modulo `m` truncated to `len + 1` coordinates. -/
@[expose] def addModVec (m len : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range (len + 1)).map fun r => (a.getD r 0 + b.getD r 0) % m

/-- Componentwise negation modulo `m` truncated to `len + 1` coordinates. -/
@[expose] def negModVec (m len : ℕ) (a : List ℕ) : List ℕ :=
  (List.range (len + 1)).map fun r => (m - a.getD r 0 % m) % m

/-- Componentwise subtraction modulo `m` truncated to `len + 1` coordinates. -/
@[expose] def subModVec (m len : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range (len + 1)).map fun r => (a.getD r 0 + (m - b.getD r 0 % m)) % m

/-- Componentwise scalar multiplication modulo `m` truncated to `len + 1` coordinates. -/
@[expose] def smulModVec (m len c : ℕ) (a : List ℕ) : List ℕ :=
  (List.range (len + 1)).map fun r => (c * a.getD r 0) % m

end Words

/-! ### Word hash -/

section Hash

/-- Encoding of the left argument `(t, i, x)` passed to a word hash family: the `k`-bit tweak `t`
as raw bits (`encBits`), then the source sort `i` in unary (`encUnary`), then the label residues `x`
as a framed list of unary numbers (`encList encUnary`), joined in this order by `encProd`. -/
abbrev encHashLeft : (List Bool × ℕ × List ℕ) ↪ List Bool :=
  encProd encBits (encProd encUnary (encList encUnary))

/-- Encoding of the right context `(k, j, μ j, ℓ j)` passed to a word hash family: the parameter
`k`, target sort `j`, its modulus, and its key dimension, each in unary (`encUnary`), joined in this
order by `encProd`. -/
abbrev encHashRight : (ℕ × ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary encUnary))

/-- Read `len + 1` residues modulo `m` from a hash digest bit string. -/
@[expose] def digestToWord (k m len : ℕ) (digest : List Bool) : List ℕ :=
  (List.range (len + 1)).map fun r =>
    BitString.binaryValue (BitString.listRow (k + m) r digest) % m

/-- Word-level hash evaluation at parameter `k`, sort schedule `(ms, ks)`, tweak word `t`, source
sort `i`, input label word `x`, and target sort `j`. -/
@[expose] def hashWordAt (hash : List Bool → List Bool → List Bool) (k : ℕ) (ms ks : List ℕ)
    (t : List Bool) (i : ℕ) (x : List ℕ) (j : ℕ) : List ℕ :=
  let m := sortModAt ms j
  let len := sortKeyLenAt ks j
  digestToWord k m len
    (hash (encHashLeft (t, i, x)) (encHashRight (k, j, m, len)))

end Hash

/-! ### Word circuit AST, admissibility, and evaluation -/

section Circuits

/-- Word representation of one mixed-modulus circuit gate (`kind = 0`: add, `1`: mul, `2`: proj).
Wire references use 0-based de Bruijn indexing (`0` is the newest wire). -/
structure WordBMRGate where
  /-- Gate kind (`0` = add, `1` = mul, `2` = proj). -/
  kind : ℕ
  /-- Target sort index (`add` sort or `proj` output sort). -/
  targetSort : ℕ
  /-- Argument wire references for `add`. -/
  args : List ℕ
  /-- Scalar multiplier for `mul`. -/
  coeff : ℕ
  /-- Argument wire reference for `mul` or `proj`. -/
  arg : ℕ
  /-- Explicit truth table `[φ(0).val, ..., φ(m-1).val]` for `proj`. -/
  projTable : List ℕ
  deriving DecidableEq

/-- Framed encoding of a mixed-modulus word gate: numeric fields in unary (`encUnary`) and lists
as framed lists of unary numbers (`encList encUnary`), in field order. -/
enc_structure encWordBMRGate : WordBMRGate where
  kind : encUnary, targetSort : encUnary, args : (encList encUnary),
  coeff : encUnary, arg : encUnary, projTable : (encList encUnary)

/-- Simulator side information for one gate (projection truth table erased). -/
structure WordBMRShapeGate where
  /-- Gate kind (`0` = add, `1` = mul, `2` = proj). -/
  kind : ℕ
  /-- Target sort index. -/
  targetSort : ℕ
  /-- Argument wire references for `add`. -/
  args : List ℕ
  /-- Scalar multiplier for `mul`. -/
  coeff : ℕ
  /-- Argument wire reference for `mul` or `proj`. -/
  arg : ℕ
  deriving DecidableEq

/-- Framed encoding of a mixed-modulus gate shape: numeric fields in unary (`encUnary`) and the
argument list as a framed list of unary numbers (`encList encUnary`), in field order. -/
enc_structure encWordBMRShapeGate : WordBMRShapeGate where
  kind : encUnary, targetSort : encUnary, args : (encList encUnary),
  coeff : encUnary, arg : encUnary

/-- Erase projection tables from a gate. -/
@[expose] def WordBMRGate.toShape (g : WordBMRGate) : WordBMRShapeGate :=
  ⟨g.kind, g.targetSort, g.args, g.coeff, g.arg⟩

/-- Word representation of a mixed-modulus circuit, newest wire first. -/
structure WordBMRCircuit where
  /-- Input wire sort indices, newest wire first. -/
  inputSorts : List ℕ
  /-- Gates in evaluation order. -/
  gates : List WordBMRGate
  /-- Output wire references in the final context, newest first. -/
  outputs : List ℕ
  deriving DecidableEq

/-- Framed encoding of a mixed-modulus word circuit: unary (`encUnary`) sort indices and wire
references in framed lists, and the gates as a framed list of `encWordBMRGate` words. -/
enc_structure encWordBMRCircuit : WordBMRCircuit where
  inputSorts : (encList encUnary), gates : (encList encWordBMRGate),
  outputs : (encList encUnary)

/-- Side information revealed to the BMR16 simulator (topology without projection tables). -/
structure WordBMRShape where
  /-- Input wire sort indices, newest wire first. -/
  inputSorts : List ℕ
  /-- Gate shapes in evaluation order. -/
  gates : List WordBMRShapeGate
  /-- Output wire references in the final context, newest first. -/
  outputs : List ℕ
  deriving DecidableEq

/-- Framed encoding of a mixed-modulus circuit shape: unary (`encUnary`) sort indices and wire
references in framed lists, and the gate shapes as a framed list of `encWordBMRShapeGate` words. -/
enc_structure encWordBMRShape : WordBMRShape where
  inputSorts : (encList encUnary), gates : (encList encWordBMRShapeGate),
  outputs : (encList encUnary)

/-- Side information of a word circuit: erase every projection truth table. -/
@[expose] def WordBMRCircuit.shape (C : WordBMRCircuit) : WordBMRShape :=
  ⟨C.inputSorts, C.gates.map WordBMRGate.toShape, C.outputs⟩

/-- Challenge `(circuit, input)` chosen for BMR16 word garbling. -/
structure BMRChallenge where
  /-- The mixed-modulus word circuit. -/
  circuit : WordBMRCircuit
  /-- Input residues modulo each input wire's sort modulus. -/
  input : List ℕ
  deriving DecidableEq

/-- Framed encoding of a BMR16 garbling challenge: the circuit by `encWordBMRCircuit`, then the
input residues as a framed list of unary numbers (`encList encUnary`). -/
enc_structure encBMRChallenge : BMRChallenge where
  circuit : encWordBMRCircuit, input : (encList encUnary)

/-- Framed encoding of a list of residue/label words as framed lists (`encList`) of unary
numbers (`encUnary`). -/
abbrev encLabelWordList : List (List ℕ) ↪ List Bool :=
  encList (encList encUnary)

/-- Garbled view `(tables, inputLabels, decoding)` produced by word garbling. -/
structure BMRView where
  /-- For each projection gate, `μ i - 1` label words for non-zero colours `1, ..., μ i - 1`. -/
  tables : List (List (List ℕ))
  /-- Active label words for the input wires. -/
  inputLabels : List (List ℕ)
  /-- Decoding residue for each output wire. -/
  decoding : List ℕ
  deriving DecidableEq

/-- Framed encoding of a BMR16 garbled view: tables (`encList encLabelWordList`), input labels
(`encLabelWordList`), and decoding residues (`encList encUnary`), in field order. -/
enc_structure encBMRView : BMRView where
  tables : (encList encLabelWordList),
  inputLabels : encLabelWordList,
  decoding : (encList encUnary)

/-- Output sort index produced by gate `g` in context `sorts`. -/
@[expose] def gateOutSort (sorts : List ℕ) (g : WordBMRGate) : ℕ :=
  if g.kind = 1 then sorts.getD g.arg 0 else g.targetSort

/-- Prepend gate `g`'s output sort to context `sorts`. -/
@[expose] def stepGateSorts (sorts : List ℕ) (g : WordBMRGate) : List ℕ :=
  gateOutSort sorts g :: sorts

/-- Check well-typedness of gate `g` in wire sort context `sorts` under moduli `ms`. -/
@[expose] def admissibleGate (ms sorts : List ℕ) (g : WordBMRGate) : Bool :=
  if g.kind = 0 then
    decide (g.targetSort < ms.length) &&
      g.args.all (fun r => decide (r < sorts.length) && decide (sorts.getD r 0 = g.targetSort))
  else if g.kind = 1 then
    decide (g.arg < sorts.length) && decide (g.coeff < sortModAt ms (sorts.getD g.arg 0))
  else if g.kind = 2 then
    decide (g.arg < sorts.length) && decide (g.targetSort < ms.length) &&
      decide (g.projTable.length = sortModAt ms (sorts.getD g.arg 0)) &&
      g.projTable.all (fun v => decide (v < sortModAt ms g.targetSort))
  else false

/-- Admissibility fold step over `(ok, sorts)`. -/
@[expose] def admissibleGateStep (ms : List ℕ) (st : Bool × List ℕ) (g : WordBMRGate) :
    Bool × List ℕ :=
  if st.1 && admissibleGate ms st.2 g then (true, stepGateSorts st.2 g) else (false, st.2)

/-- Fold admissibility and final wire sort context across `gates`. -/
@[expose] def admissibleGates (ms inputSorts : List ℕ) (gates : List WordBMRGate) :
    Bool × List ℕ :=
  gates.foldl (admissibleGateStep ms)
    (inputSorts.all (fun s => decide (s < ms.length)), inputSorts)

/-- Admissibility of circuit `C` at parameter `k` and moduli `ms`: well-typed gates, valid output
references, and `C.gates.length < 2 ^ k`, so that the projection tweaks `BitString.lowBits k idx`
are distinct. -/
@[expose] def admissibleCircuit (k : ℕ) (ms : List ℕ) (C : WordBMRCircuit) : Bool :=
  let res := admissibleGates ms C.inputSorts C.gates
  res.1 && decide (C.gates.length < 2 ^ k) &&
    C.outputs.all (fun r => decide (r < res.2.length))

/-- Admissibility of challenge input residues against `inputSorts` and moduli `ms`. -/
@[expose] def admissibleInput (ms inputSorts inp : List ℕ) : Bool :=
  decide (inp.length = inputSorts.length) &&
    (List.range inp.length).all fun idx =>
      decide (inp.getD idx 0 < sortModAt ms (inputSorts.getD idx 0))

/-- Challenge admissibility: an admissible circuit and input residues below their sort moduli.
Correctness does not use the gate-count bound `C.gates.length < 2 ^ k`; it is part of this
predicate because the privacy layer (#6068) shares it as its challenge predicate. -/
@[expose] def admissibleBMR (k : ℕ) (ms : List ℕ) (ch : BMRChallenge) : Bool :=
  admissibleCircuit k ms ch.circuit && admissibleInput ms ch.circuit.inputSorts ch.input

/-- Plaintext output residue of gate `g` in context `(sorts, vals)` under moduli `ms`. -/
@[expose] def evalGateVal (ms sorts vals : List ℕ) (g : WordBMRGate) : ℕ :=
  if g.kind = 0 then
    (g.args.foldl (fun acc r => acc + vals.getD r 0) 0) % sortModAt ms g.targetSort
  else if g.kind = 1 then
    (g.coeff * vals.getD g.arg 0) % sortModAt ms (sorts.getD g.arg 0)
  else
    g.projTable.getD (vals.getD g.arg 0) 0 % sortModAt ms g.targetSort

/-- Evaluate all wires `(sorts, vals)` along `gates` starting from `(inputSorts, inp)`. -/
@[expose] def evalCircuitState (ms inputSorts inp : List ℕ) (gates : List WordBMRGate) :
    List ℕ × List ℕ :=
  gates.foldl (fun st g => (stepGateSorts st.1 g, evalGateVal ms st.1 st.2 g :: st.2))
    (inputSorts, inp)

/-- Output residue list obtained by evaluating challenge `ch` under moduli `ms`. -/
@[expose] def evalOutputsWord (ms : List ℕ) (ch : BMRChallenge) : List ℕ :=
  let st := evalCircuitState ms ch.circuit.inputSorts ch.input ch.circuit.gates
  ch.circuit.outputs.map fun r => st.2.getD r 0

end Circuits

/-! ### Word-level garbling and evaluation -/

section WordGarbling

/-- Sum a list of label words componentwise modulo `m`, truncated to `len + 1` coordinates. -/
@[expose] def sumModVec (m len : ℕ) (xs : List (List ℕ)) : List ℕ :=
  xs.foldl (addModVec m len) (zeroModVec len)

/-- Read the table row for colour `c` modulo `m` (zero label word for colour `0`, otherwise index
`c % m - 1` in `table`). -/
@[expose] def rowWord (m len : ℕ) (table : List (List ℕ)) (c : ℕ) : List ℕ :=
  if c % m = 0 then zeroModVec len else table.getD (c % m - 1) (zeroModVec len)

/-- Word representation of the offset vector `Δ_i = (δ_i, 1)` of sort `i`. -/
@[expose] def offsetWord (ms ks : List ℕ) (i : ℕ) (δs : List (List ℕ)) : List ℕ :=
  (List.range (sortKeyLenAt ks i)).map
    (fun r => (δs.getD i []).getD r 0 % sortModAt ms i) ++ [1 % sortModAt ms i]

/-- Label word `Z + v • Δ_s` of value `v` on a wire of sort `s` with zero label word `Z`. -/
@[expose] def encodeLabelWord (ms ks : List ℕ) (δs : List (List ℕ)) (s v : ℕ) (Z : List ℕ) :
    List ℕ :=
  addModVec (sortModAt ms s) (sortKeyLenAt ks s) Z
    (smulModVec (sortModAt ms s) (sortKeyLenAt ks s) v (offsetWord ms ks s δs))

/-- Decode output residues `(Y_r.colour - d_r) mod μ(s_r)`. -/
@[expose] def decodeWord (ms ks outSorts : List ℕ) (outLabels : List (List ℕ))
    (d : List ℕ) : List ℕ :=
  (List.range outSorts.length).map fun idx =>
    let s := outSorts.getD idx 0
    let m := sortModAt ms s
    let col := (outLabels.getD idx []).getD (sortKeyLenAt ks s) 0
    (col % m + (m - d.getD idx 0 % m)) % m

/-- Extract the active colour modulo `sortModAt ms s` of each label in `labels`. -/
@[expose] def coloursWord (ms ks sorts : List ℕ) (labels : List (List ℕ)) : List ℕ :=
  (List.range sorts.length).map fun idx =>
    let s := sorts.getD idx 0
    (labels.getD idx []).getD (sortKeyLenAt ks s) 0 % sortModAt ms s

/-- Encode input residues `inp` against zero labels `zeroLabels` and offsets `δs`. -/
@[expose] def encodeWord (ms ks inputSorts : List ℕ) (zeroLabels δs : List (List ℕ))
    (inp : List ℕ) : List (List ℕ) :=
  (List.range inputSorts.length).map fun idx =>
    encodeLabelWord ms ks δs (inputSorts.getD idx 0) (inp.getD idx 0) (zeroLabels.getD idx [])

/-- Output sort index produced by shape gate `g` in sort context `sorts`. -/
@[expose] def shapeGateOutSort (sorts : List ℕ) (g : WordBMRShapeGate) : ℕ :=
  if g.kind = 1 then sorts.getD g.arg 0 else g.targetSort

/-- Prepend shape gate `g`'s output sort to `sorts`. -/
@[expose] def stepShapeSorts (sorts : List ℕ) (g : WordBMRShapeGate) : List ℕ :=
  shapeGateOutSort sorts g :: sorts

/-- State of garbled evaluation after a prefix of the gates of a `WordBMRShape`. -/
structure EvalShapeState where
  /-- Index of the next gate, whose low `k` bits are the tweak of a projection gate. -/
  gateIdx : ℕ
  /-- Wire sort indices, newest wire first. -/
  sorts : List ℕ
  /-- Projection tables not yet read, in gate order. -/
  tables : List (List (List ℕ))
  /-- Active label words, newest wire first. -/
  labels : List (List ℕ)

/-- Framed encoding of an evaluation state: the gate index in unary (`encUnary`), then the sorts
(`encList encUnary`), tables (`encList encLabelWordList`), and labels (`encLabelWordList`), in
field order. -/
enc_structure encEvalShapeState : EvalShapeState where
  gateIdx : encUnary, sorts : (encList encUnary),
  tables : (encList encLabelWordList), labels : encLabelWordList

/-- Active output label of shape gate `g` in evaluation state `st`: the sum of the argument labels
(`add`), the scaled argument label (`mul`), or, for a projection, the table row selected by the
argument label's colour minus the hash of the argument label. -/
@[expose] def evalShapeLabel (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (st : EvalShapeState) (g : WordBMRShapeGate) : List ℕ :=
  if g.kind = 0 then
    sumModVec (sortModAt ms g.targetSort) (sortKeyLenAt ks g.targetSort)
      (g.args.map fun r => st.labels.getD r [])
  else
    let i := st.sorts.getD g.arg 0
    let W := st.labels.getD g.arg []
    if g.kind = 1 then smulModVec (sortModAt ms i) (sortKeyLenAt ks i) g.coeff W
    else
      let j := g.targetSort
      let rW := rowWord (sortModAt ms i) (sortKeyLenAt ks j) (st.tables.headD [])
        (W.getD (sortKeyLenAt ks i) 0)
      subModVec (sortModAt ms j) (sortKeyLenAt ks j) rW
        (hashWordAt hash k ms ks (BitString.lowBits k st.gateIdx) i W j)

/-- One evaluation step on shape gate `g`: append the gate's output sort and active label, and
consume one table if `g` is a projection. -/
@[expose] def evalShapeStep (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (st : EvalShapeState) (g : WordBMRShapeGate) : EvalShapeState :=
  ⟨st.gateIdx + 1, stepShapeSorts st.sorts g, if 2 ≤ g.kind then st.tables.tail else st.tables,
    evalShapeLabel hash k ms ks st g :: st.labels⟩

/-- Evaluate all output wire sorts and active labels from a `WordBMRShape`, projection `tables`,
and `inputLabels`. -/
@[expose] def evalShapeState (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (shape : WordBMRShape) (tables : List (List (List ℕ)))
    (inputLabels : List (List ℕ)) : List ℕ × List (List ℕ) :=
  let V := shape.gates.foldl (evalShapeStep hash k ms ks) ⟨0, shape.inputSorts, tables, inputLabels⟩
  (shape.outputs.map fun r => V.sorts.getD r 0, shape.outputs.map fun r => V.labels.getD r [])

/-- Evaluate a `BMRView` on a `WordBMRShape` and decode the output residues. -/
@[expose] def evalGarbledWord (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (shape : WordBMRShape) (v : BMRView) : List ℕ :=
  let out := evalShapeState hash k ms ks shape v.tables v.inputLabels
  decodeWord ms ks out.1 out.2 v.decoding

/-- One row entry `H(t, W_0 + x Δ_i) + φ(x) Δ_j` during word garbling of a projection gate. -/
@[expose] def garbleProjRow (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (idx i j : ℕ) (W₀ : List ℕ) (δs : List (List ℕ))
    (projTable : List ℕ) (x : ℕ) : List ℕ :=
  let hLbl :=
    hashWordAt hash k ms ks (BitString.lowBits k idx) i (encodeLabelWord ms ks δs i x W₀) j
  let y := projTable.getD (x % sortModAt ms i) 0
  addModVec (sortModAt ms j) (sortKeyLenAt ks j) hLbl
    (smulModVec (sortModAt ms j) (sortKeyLenAt ks j) y (offsetWord ms ks j δs))

/-- Zero label of the output wire of gate `g` (number `idx`, in sort context `sorts` with zero
labels `zeros`) and its table, which is empty unless `g` is a projection. A projection from sort
`i` to sort `j` with argument zero label `W₀` of colour `τ` stores, for each colour `c ≠ 0`, the row
`H(t, W₀ + x Δ_i) + φ(x) Δ_j - u` with `x = c - τ`, where `u` is the row for `x = -τ`; its output
zero label is `-u`. -/
@[expose] def garbleGate (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (δs : List (List ℕ)) (idx : ℕ) (sorts : List ℕ) (zeros : List (List ℕ))
    (g : WordBMRGate) : List ℕ × List (List ℕ) :=
  if g.kind = 0 then
    (sumModVec (sortModAt ms g.targetSort) (sortKeyLenAt ks g.targetSort)
      (g.args.map fun r => zeros.getD r []), [])
  else
    let i := sorts.getD g.arg 0
    let W₀ := zeros.getD g.arg []
    if g.kind = 1 then (smulModVec (sortModAt ms i) (sortKeyLenAt ks i) g.coeff W₀, [])
    else
      let j := g.targetSort
      let mᵢ := sortModAt ms i
      let negTau := (mᵢ - W₀.getD (sortKeyLenAt ks i) 0 % mᵢ) % mᵢ
      let row := garbleProjRow hash k ms ks idx i j W₀ δs g.projTable
      (negModVec (sortModAt ms j) (sortKeyLenAt ks j) (row negTau),
        (List.range (mᵢ - 1)).map fun r =>
          subModVec (sortModAt ms j) (sortKeyLenAt ks j) (row ((r + 1 + negTau) % mᵢ))
            (row negTau))

/-- State of word garbling after a prefix of the gates. -/
structure GarbleState where
  /-- Index of the next gate, whose low `k` bits are the tweak of a projection gate. -/
  gateIdx : ℕ
  /-- Wire sort indices, newest wire first. -/
  sorts : List ℕ
  /-- Zero label words, newest wire first. -/
  zeroLabels : List (List ℕ)
  /-- Projection tables so far, newest first. -/
  tablesRev : List (List (List ℕ))

/-- One word garbling step on gate `g`: append the gate's output sort and zero label, and its table
if `g` is a projection. -/
@[expose] def garbleStep (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (δs : List (List ℕ)) (st : GarbleState) (g : WordBMRGate) : GarbleState :=
  let out := garbleGate hash k ms ks δs st.gateIdx st.sorts st.zeroLabels g
  ⟨st.gateIdx + 1, stepGateSorts st.sorts g, out.1 :: st.zeroLabels,
    if 2 ≤ g.kind then out.2 :: st.tablesRev else st.tablesRev⟩

/-- Deterministic word garbled view from sampled offsets `δs` and input zero labels `E`. -/
@[expose] def garbleViewFromCoins (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (ch : BMRChallenge) (δs E : List (List ℕ)) : BMRView :=
  let G := ch.circuit.gates.foldl (garbleStep hash k ms ks δs) ⟨0, ch.circuit.inputSorts, E, []⟩
  ⟨G.tablesRev.reverse, encodeWord ms ks ch.circuit.inputSorts E δs ch.input,
    coloursWord ms ks (ch.circuit.outputs.map fun r => G.sorts.getD r 0)
      (ch.circuit.outputs.map fun r => G.zeroLabels.getD r [])⟩

/-- Sample one label word of modulus `m` and key dimension `len`: `len + 1` approximately uniform
residues `ProbComp.sampleModNat (k + m) m`, colour last. -/
@[expose] noncomputable def sampleLabelWord (k m len : ℕ) : ProbComp (List ℕ) := do
  let key ← OracleComp.replicate len (ProbComp.sampleModNat (k + m) m)
  let col ← ProbComp.sampleModNat (k + m) m
  return key ++ [col]

/-- Sample independent zero label words for all wire sorts in `sorts`. -/
@[expose] noncomputable def sampleInputLabels (k : ℕ) (ms ks sorts : List ℕ) :
    ProbComp (List (List ℕ)) :=
  sorts.mapM fun s => sampleLabelWord k (sortModAt ms s) (sortKeyLenAt ks s)

/-- Sample offset vectors `δs` for all sorts in `ms`. -/
@[expose] noncomputable def sampleOffsets (k : ℕ) (ms ks : List ℕ) : ProbComp (List (List ℕ)) :=
  (List.range ms.length).mapM fun i =>
    OracleComp.replicate (sortKeyLenAt ks i)
      (ProbComp.sampleModNat (k + sortModAt ms i) (sortModAt ms i))

/-- Word-level `ProbComp` garbling view sampler for challenge `ch`. -/
@[expose] noncomputable def garbleWord (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (ch : BMRChallenge) : ProbComp BMRView := do
  let δs ← sampleOffsets k ms ks
  let E ← sampleInputLabels k ms ks ch.circuit.inputSorts
  return garbleViewFromCoins hash k ms ks ch δs E

end WordGarbling

/-! ### Normalized residue words -/

section ResidueWords

/-- `w` is a normalized label word: `len + 1` residues below `m`. -/
@[expose] def IsNormWord (m len : ℕ) (w : List ℕ) : Prop :=
  w.length = len + 1 ∧ ∀ x ∈ w, x < m

/-- Mapping `f r % m` over `List.range (len + 1)` yields a normalized label word. -/
theorem isNormWord_map_range {m len : ℕ} (hm : 0 < m) (f : ℕ → ℕ) :
    IsNormWord m len ((List.range (len + 1)).map fun r => f r % m) :=
  ⟨by simp, fun x hx => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ hm⟩

/-- The zero label word `zeroModVec len` is normalized for every positive modulus `m`. -/
theorem isNormWord_zeroModVec {m : ℕ} (hm : 0 < m) (len : ℕ) :
    IsNormWord m len (zeroModVec len) :=
  ⟨by simp [zeroModVec], fun x hx => by
    rw [zeroModVec, List.mem_replicate] at hx
    omega⟩

/-- Componentwise modular addition produces a normalized label word. -/
theorem isNormWord_addModVec {m : ℕ} (hm : 0 < m) (len : ℕ) (a b : List ℕ) :
    IsNormWord m len (addModVec m len a b) :=
  isNormWord_map_range hm _

/-- Componentwise modular subtraction produces a normalized label word. -/
theorem isNormWord_subModVec {m : ℕ} (hm : 0 < m) (len : ℕ) (a b : List ℕ) :
    IsNormWord m len (subModVec m len a b) :=
  isNormWord_map_range hm _

/-- Componentwise modular scalar multiplication produces a normalized label word. -/
theorem isNormWord_smulModVec {m : ℕ} (hm : 0 < m) (len c : ℕ) (a : List ℕ) :
    IsNormWord m len (smulModVec m len c a) :=
  isNormWord_map_range hm _

private theorem isNormWord_foldl_addModVec {m : ℕ} (hm : 0 < m) (len : ℕ) :
    ∀ (xs : List (List ℕ)) (acc : List ℕ), IsNormWord m len acc →
      IsNormWord m len (xs.foldl (addModVec m len) acc)
  | [], _, h => h
  | x :: xs, acc, _ => isNormWord_foldl_addModVec hm len xs _ (isNormWord_addModVec hm len acc x)

/-- Folding `addModVec` from `zeroModVec` produces a normalized label word. -/
theorem isNormWord_sumModVec {m : ℕ} (hm : 0 < m) (len : ℕ) (xs : List (List ℕ)) :
    IsNormWord m len (sumModVec m len xs) :=
  isNormWord_foldl_addModVec hm len xs _ (isNormWord_zeroModVec hm len)

private theorem eq_of_natCast_eq {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a : ZMod m) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b m).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- Two normalized words are equal if all their coordinates agree modulo `m`. -/
private theorem eq_of_coord {m len : ℕ} {a b : List ℕ} (ha : IsNormWord m len a)
    (hb : IsNormWord m len b) (h : ∀ r ≤ len, (a.getD r 0 : ZMod m) = b.getD r 0) : a = b := by
  refine List.ext_getElem (ha.1.trans hb.1.symm) fun r hra hrb => ?_
  have := h r (by have := ha.1; omega)
  rw [List.getD_eq_getElem _ _ hra, List.getD_eq_getElem _ _ hrb] at this
  exact eq_of_natCast_eq (ha.2 _ (List.getElem_mem hra)) (hb.2 _ (List.getElem_mem hrb)) this

end ResidueWords

/-! ### Polynomial-time certificate for word evaluation -/

section EvaluatorPolyTime

@[local fun_prop]
private theorem sortModAt_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms : γ → List ℕ} {i : γ → ℕ}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => sortModAt (ms x) (i x)) encIn encUnary := by
  polytime [sortModAt]

@[local fun_prop]
private theorem sortKeyLenAt_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ks : γ → List ℕ} {i : γ → ℕ}
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => sortKeyLenAt (ks x) (i x)) encIn encUnary := by
  polytime [sortKeyLenAt]

@[local fun_prop]
private theorem zeroModVec_polyTime {γ : Type} {encIn : γ ↪ List Bool} {len : γ → ℕ}
    (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun x => zeroModVec (len x)) encIn (encList encUnary) := by
  polytime [zeroModVec]

@[local fun_prop]
private theorem addModVec_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m len : γ → ℕ} {a b : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary))
    (hb : ComputableInPolyTime b encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => addModVec (m x) (len x) (a x) (b x)) encIn
      (encList encUnary) := by
  polytime [addModVec]

@[local fun_prop]
private theorem subModVec_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m len : γ → ℕ} {a b : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary))
    (hb : ComputableInPolyTime b encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => subModVec (m x) (len x) (a x) (b x)) encIn
      (encList encUnary) := by
  polytime [subModVec]

@[local fun_prop]
private theorem smulModVec_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m len c : γ → ℕ} {a : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => smulModVec (m x) (len x) (c x) (a x)) encIn
      (encList encUnary) := by
  polytime [smulModVec]

/-- Every clamped sort modulus `sortModAt ms i` is bounded by `2 + (encList encUnary ms).length`.
-/
theorem sortModAt_le_length_encList (ms : List ℕ) (i : ℕ) :
    sortModAt ms i ≤ 2 + (encList encUnary ms).length := by
  dsimp only [sortModAt]
  by_cases hlt : i < ms.length
  · have hle := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      ms (ms.getD i 2) (List.getD_mem 2 hlt)
    enc_len at hle
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
      Option.getD_none]
    omega

/-- Every sort key dimension `sortKeyLenAt ks idx` is bounded by `(encList encUnary ks).length`. -/
theorem sortKeyLenAt_le_length_encList (ks : List ℕ) (idx : ℕ) :
    sortKeyLenAt ks idx ≤ (encList encUnary ks).length := by
  refine List.getD_le_of_forall_le (fun a ha => ?_) idx
  simpa only [encUnary_apply, List.length_replicate] using
    SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) ks a ha

/-- Componentwise modular sum `sumModVec` is computable in polynomial time. -/
@[local fun_prop]
theorem sumModVec_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m len : γ → ℕ} {xs : γ → List (List ℕ)}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (hxs : ComputableInPolyTime xs encIn encLabelWordList)
    (hm_pos : ∀ x, 0 < m x) :
    ComputableInPolyTime (fun x => sumModVec (m x) (len x) (xs x)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ => addModVec p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) (encList encUnary)) (encList encUnary))
      (encList encUnary) := by polytime
  refine ComputableInPolyTime.foldlWith_inv (step := fun p acc v => addModVec p.1 p.2 acc v)
    (hm.prod hlen) hxs (zeroModVec_polyTime hlen) hstep (fun x acc => IsNormWord (m x) (len x) acc)
    (fun x => isNormWord_zeroModVec (hm_pos x) _)
    (fun x acc v _ _ => isNormWord_addModVec (hm_pos x) _ acc v)
    (size := fun x => (len x + 1) * (2 * m x + 1)) (by growth_poly) fun x acc ⟨hl, hv⟩ => ?_
  exact length_encList_unary_le hl.le fun v h => (hv v h).le

@[local fun_prop]
private theorem rowWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m len c : γ → ℕ} {tbl : γ → List (List ℕ)}
    (hm : ComputableInPolyTime m encIn encUnary) (hlen : ComputableInPolyTime len encIn encUnary)
    (htbl : ComputableInPolyTime tbl encIn (encList (encList encUnary)))
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => rowWord (m x) (len x) (tbl x) (c x)) encIn
      (encList encUnary) := by
  polytime [rowWord]

@[local fun_prop]
private theorem decodeWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ms ks outSorts d : γ → List ℕ} {outLbls : γ → List (List ℕ)}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hout : ComputableInPolyTime outSorts encIn (encList encUnary))
    (hlbls : ComputableInPolyTime outLbls encIn (encList (encList encUnary)))
    (hd : ComputableInPolyTime d encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => decodeWord (ms x) (ks x) (outSorts x) (outLbls x) (d x))
      encIn (encList encUnary) := by
  polytime [decodeWord]

private theorem digestToWord_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k m len : γ → ℕ} {digest : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hd : ComputableInPolyTime digest encIn encBits) (hm_pos : ∀ x, 0 < m x) :
    ComputableInPolyTime (fun x => digestToWord (k x) (m x) (len x) (digest x)) encIn
      (encList encUnary) := by
  dsimp only [digestToWord]
  have hval : ComputableInPolyTime (fun p : γ × ℕ =>
      BitString.binaryValue (BitString.listRow (k p.1 + m p.1) p.2 (digest p.1)) % m p.1)
      (encProd encIn encUnary) encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded
      (ComputableInPolyTime.binary_mod' (by fun_prop)
        (ComputableInPolyTime.unary_to_binary.comp (hm.comp (ComputableInPolyTime.fst _ _))))
      (hm.comp (ComputableInPolyTime.fst _ _))
      fun p => (Nat.mod_lt _ (hm_pos p.1)).le
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hlen (by polytime))) hval

/-- Word-level mixed-modulus hash `hashWordAt` is computable in polynomial time. -/
@[local fun_prop]
theorem hashWordAt_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {k i j : γ → ℕ} {ms ks w : γ → List ℕ} {t : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (ht : ComputableInPolyTime t encIn encBits) (hi : ComputableInPolyTime i encIn encUnary)
    (hw : ComputableInPolyTime w encIn (encList encUnary))
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime
      (fun x => hashWordAt hash (k x) (ms x) (ks x) (t x) (i x) (w x) (j x)) encIn
      (encList encUnary) := by
  dsimp only [hashWordAt]
  have hL : ComputableInPolyTime (fun x => encHashLeft (t x, i x, w x)) encIn encBits :=
    ComputableInPolyTime.encoding_comp (ht.prod (hi.prod hw))
  have hR : ComputableInPolyTime (fun x =>
      encHashRight (k x, j x, sortModAt (ms x) (j x), sortKeyLenAt (ks x) (j x)))
      encIn encBits :=
    ComputableInPolyTime.encoding_comp (by polytime)
  exact digestToWord_polyTime hk (sortModAt_polyTime hms hj) (sortKeyLenAt_polyTime hks hj)
    (hhash.comp (hL.prod hR)) fun x => sortModAt_pos (ms x) (j x)

private theorem shapeGateOutSort_le {sorts : List ℕ} {g : WordBMRShapeGate} {B : ℕ}
    (hs : ∀ s ∈ sorts, s ≤ B) (hg : (encWordBMRShapeGate g).length ≤ B) :
    shapeGateOutSort sorts g ≤ B := by
  dsimp only [shapeGateOutSort]
  split_ifs
  · exact List.getD_le_of_forall_le hs g.arg
  · have hle : g.targetSort ≤ (encWordBMRShapeGate g).length := by
      enc_len [encWordBMRShapeGate_apply, encWordBMRShapeGateFields]
    exact hle.trans hg

/-- The active label of a shape gate is a normalized word of the gate's output sort. -/
private theorem isNormWord_evalShapeLabel (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (st : EvalShapeState) (g : WordBMRShapeGate) :
    IsNormWord (sortModAt ms (shapeGateOutSort st.sorts g))
      (sortKeyLenAt ks (shapeGateOutSort st.sorts g)) (evalShapeLabel hash k ms ks st g) := by
  by_cases h1 : g.kind = 1
  · simp only [evalShapeLabel, shapeGateOutSort, h1, one_ne_zero, ↓reduceIte]
    exact isNormWord_smulModVec (sortModAt_pos ms _) _ _ _
  · by_cases h0 : g.kind = 0
    · simp only [evalShapeLabel, shapeGateOutSort, h0, zero_ne_one, ↓reduceIte]
      exact isNormWord_sumModVec (sortModAt_pos ms _) _ _
    · simp only [evalShapeLabel, shapeGateOutSort, h0, h1, ↓reduceIte]
      exact isNormWord_subModVec (sortModAt_pos ms _) _ _ _

@[local fun_prop]
private theorem evalShapeLabel_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {k : γ → ℕ} {ms ks : γ → List ℕ} {st : γ → EvalShapeState} {g : γ → WordBMRShapeGate}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hst : ComputableInPolyTime st encIn encEvalShapeState)
    (hg : ComputableInPolyTime g encIn encWordBMRShapeGate) :
    ComputableInPolyTime (fun x => evalShapeLabel hash (k x) (ms x) (ks x) (st x) (g x)) encIn
      (encList encUnary) := by
  have hsum : ComputableInPolyTime (fun x => sumModVec (sortModAt (ms x) (g x).targetSort)
      (sortKeyLenAt (ks x) (g x).targetSort)
      ((g x).args.map fun r => (st x).labels.getD r [])) encIn (encList encUnary) :=
    sumModVec_polyTime (by polytime) (by polytime)
      (ComputableInPolyTime.mapWithInput (by polytime) (by polytime))
      fun x => sortModAt_pos (ms x) _
  have hhw : ComputableInPolyTime (fun x =>
      hashWordAt hash (k x) (ms x) (ks x) (BitString.lowBits (k x) (st x).gateIdx)
        ((st x).sorts.getD (g x).arg 0) ((st x).labels.getD (g x).arg []) (g x).targetSort)
      encIn (encList encUnary) :=
    hashWordAt_polyTime hhash hk hms hks
      (ComputableInPolyTime.bitsLow hk (ComputableInPolyTime.unary_to_binary.comp (by polytime)))
      (by polytime) (by polytime) (by polytime)
  have hhead : ComputableInPolyTime (fun x => (st x).tables.headD ([] : List (List ℕ)))
      encIn (encList (encList encUnary)) :=
    ComputableInPolyTime.listHeadDWithInput (by polytime) (ComputableInPolyTime.const [])
  have hb1 : ComputableInPolyTime (fun x =>
      smulModVec (sortModAt (ms x) ((st x).sorts.getD (g x).arg 0))
        (sortKeyLenAt (ks x) ((st x).sorts.getD (g x).arg 0)) (g x).coeff
        ((st x).labels.getD (g x).arg [])) encIn (encList encUnary) := by
    polytime
  have hb2 : ComputableInPolyTime (fun x =>
      subModVec (sortModAt (ms x) (g x).targetSort) (sortKeyLenAt (ks x) (g x).targetSort)
        (rowWord (sortModAt (ms x) ((st x).sorts.getD (g x).arg 0))
          (sortKeyLenAt (ks x) (g x).targetSort) ((st x).tables.headD [])
          (((st x).labels.getD (g x).arg []).getD
            (sortKeyLenAt (ks x) ((st x).sorts.getD (g x).arg 0)) 0))
        (hashWordAt hash (k x) (ms x) (ks x) (BitString.lowBits (k x) (st x).gateIdx)
          ((st x).sorts.getD (g x).arg 0) ((st x).labels.getD (g x).arg []) (g x).targetSort))
      encIn (encList encUnary) := by
    polytime
  have hc0 : ComputableInPolyTime (fun x => decide ((g x).kind = 0)) encIn encBool := by polytime
  have hc1 : ComputableInPolyTime (fun x => decide ((g x).kind = 1)) encIn encBool := by polytime
  convert hc0.ite' hsum (hc1.ite' hb1 hb2) using 1
  funext x
  simp only [evalShapeLabel, decide_eq_true_eq]

@[local fun_prop]
private theorem evalShapeStep_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {k : γ → ℕ} {ms ks : γ → List ℕ} {st : γ → EvalShapeState} {g : γ → WordBMRShapeGate}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hst : ComputableInPolyTime st encIn encEvalShapeState)
    (hg : ComputableInPolyTime g encIn encWordBMRShapeGate) :
    ComputableInPolyTime (fun x => evalShapeStep hash (k x) (ms x) (ks x) (st x) (g x)) encIn
      encEvalShapeState := by
  have hl := evalShapeLabel_polyTime hhash hk hms hks hst hg
  have htbl : ComputableInPolyTime (fun x =>
      if 2 ≤ (g x).kind then (st x).tables.tail else (st x).tables) encIn
      (encList (encList (encList encUnary))) := by
    convert (by polytime : ComputableInPolyTime (fun x => decide (2 ≤ (g x).kind)) encIn
      encBool).ite' (by polytime : ComputableInPolyTime (fun x => (st x).tables.tail) encIn
        (encList (encList (encList encUnary))))
      (by polytime : ComputableInPolyTime (fun x => (st x).tables) encIn
        (encList (encList (encList encUnary)))) using 1
    funext x
    simp only [decide_eq_true_eq]
  polytime [evalShapeStep, stepShapeSorts, shapeGateOutSort]

/-- One evaluation step preserves the invariant bounding the encoded state size. -/
private theorem evalShapeState_preserve (hash : List Bool → List Bool → List Bool)
    (k : ℕ) (ms ks inputSorts : List ℕ) (inputLabels : List (List ℕ))
    (tables0 : List (List (List ℕ))) (consumed : List WordBMRShapeGate)
    (st : EvalShapeState) (g : WordBMRShapeGate) (S G : ℕ)
    (hG : 2 * (((encList encUnary ks).length + 1) * (2 * (2 + (encList encUnary ms).length) + 1))
      + 1 ≤ G)
    (hS_g : (encWordBMRShapeGate g).length ≤ S)
    (h1 : st.gateIdx ≤ consumed.length)
    (h2 : st.sorts.length ≤ inputSorts.length + consumed.length)
    (h3 : ∀ s ∈ st.sorts, s ≤ S) (h4 : st.tables <:+ tables0)
    (h5 : (encList (encList encUnary) st.labels).length ≤
      (encList (encList encUnary) inputLabels).length + consumed.length * G) :
    let st' := evalShapeStep hash k ms ks st g
    st'.gateIdx ≤ (consumed ++ [g]).length ∧
      st'.sorts.length ≤ inputSorts.length + (consumed ++ [g]).length ∧
      (∀ s ∈ st'.sorts, s ≤ S) ∧ st'.tables <:+ tables0 ∧
      (encList (encList encUnary) st'.labels).length ≤
        (encList (encList encUnary) inputLabels).length + (consumed ++ [g]).length * G := by
  obtain ⟨hlen, hlt⟩ := isNormWord_evalShapeLabel hash k ms ks st g
  have hhead := length_encList_unary_le
    (hlen.trans_le (Nat.add_le_add_right (sortKeyLenAt_le_length_encList ks _) 1))
    fun v hv => (hlt v hv).le.trans (sortModAt_le_length_encList ms _)
  refine ⟨by simp [evalShapeStep]; omega, by simp [evalShapeStep, stepShapeSorts]; omega,
    fun s hs => ?_, ?_, ?_⟩
  · simp only [evalShapeStep, stepShapeSorts, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact shapeGateOutSort_le h3 hS_g
    · exact h3 s hs
  · dsimp only [evalShapeStep]
    split_ifs
    · exact (List.tail_suffix _).trans h4
    · exact h4
  · simp only [evalShapeStep, List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
    enc_len

private theorem evalShapeState_size_le {γ : Type}
    (ks : γ → List ℕ) (ms : γ → List ℕ) (shape : γ → WordBMRShape)
    (tables : γ → List (List (List ℕ))) (inputLabels : γ → List (List ℕ))
    (x : γ) (consumed : List WordBMRShapeGate) (st : EvalShapeState)
    (hpre : consumed <+: (shape x).gates)
    (h1 : st.gateIdx ≤ consumed.length)
    (h2 : st.sorts.length ≤ (shape x).inputSorts.length + consumed.length)
    (h3 : ∀ s ∈ st.sorts, s ≤ (encList encUnary (shape x).inputSorts).length +
      (encList encWordBMRShapeGate (shape x).gates).length)
    (h4 : st.tables <:+ tables x)
    (h5 : (encList (encList encUnary) st.labels).length ≤
      (encList (encList encUnary) (inputLabels x)).length + consumed.length *
        (2 * (((encList encUnary (ks x)).length + 1) *
          (2 * (2 + (encList encUnary (ms x)).length) + 1)) + 1)) :
    (encEvalShapeState st).length ≤
      8 * ((shape x).gates.length +
        ((encList encUnary (shape x).inputSorts).length +
          (encList encWordBMRShapeGate (shape x).gates).length) *
          (2 * ((encList encUnary (shape x).inputSorts).length +
            (encList encWordBMRShapeGate (shape x).gates).length) + 1) +
        (encList (encList (encList encUnary)) (tables x)).length +
        ((encList (encList encUnary) (inputLabels x)).length + (shape x).gates.length *
          (2 * (((encList encUnary (ks x)).length + 1) *
            (2 * (2 + (encList encUnary (ms x)).length) + 1)) + 1))) + 16 := by
  let S := (encList encUnary (shape x).inputSorts).length +
    (encList encWordBMRShapeGate (shape x).gates).length
  let G := 2 * (((encList encUnary (ks x)).length + 1) *
    (2 * (2 + (encList encUnary (ms x)).length) + 1)) + 1
  have hlen1 := length_le_length_encList encUnary (shape x).inputSorts
  have hlen2 : consumed.length ≤ (shape x).gates.length := hpre.length_le
  have hlen3 := length_le_length_encList encWordBMRShapeGate (shape x).gates
  have hls := length_encList_unary_le (n := S) (b := S) (by dsimp only [S]; omega) h3
  have hlt := length_encList_sublist (encList (encList encUnary)) h4.sublist
  have hc := Nat.mul_le_mul_right G hpre.length_le
  change (encProd encUnary (encProd (encList encUnary) (encProd
    (encList (encList (encList encUnary))) (encList (encList encUnary))))
    (st.gateIdx, st.sorts, st.tables, st.labels)).length ≤ _
  simp only [length_encProd, encUnary_apply, List.length_replicate]
  dsimp only [S, G] at hls h5 hc ⊢
  omega

private theorem evalShapeState_polyBound {γ : Type} {encIn : γ ↪ List Bool}
    {ms ks : γ → List ℕ} {shape : γ → WordBMRShape}
    {tables : γ → List (List (List ℕ))} {inputLabels : γ → List (List ℕ)}
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hshape : ComputableInPolyTime shape encIn encWordBMRShape)
    (htbls : ComputableInPolyTime tables encIn (encList (encList (encList encUnary))))
    (hA : ComputableInPolyTime inputLabels encIn (encList (encList encUnary))) :
    let S (x : γ) := (encList encUnary (shape x).inputSorts).length +
      (encList encWordBMRShapeGate (shape x).gates).length
    let K (x : γ) := (encList encUnary (ks x)).length + 1
    let M (x : γ) := 2 + (encList encUnary (ms x)).length
    let G (x : γ) := 2 * (K x * (2 * M x + 1)) + 1
    PolyBounded (fun x => (encIn x).length) (fun x =>
      8 * ((shape x).gates.length + S x * (2 * S x + 1) +
        (encList (encList (encList encUnary)) (tables x)).length +
        ((encList (encList encUnary) (inputLabels x)).length +
          (shape x).gates.length * G x)) + 16) := by
  intro S K M G
  have hinS : ComputableInPolyTime (fun x => (shape x).inputSorts) encIn (encList encUnary) :=
    by polytime
  have hgt : ComputableInPolyTime (fun x => (shape x).gates) encIn (encList encWordBMRShapeGate) :=
    by polytime
  growth_poly [length_le_length_encList]

private theorem evalShapeState_foldl_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {k : γ → ℕ} {ms ks : γ → List ℕ} {shape : γ → WordBMRShape}
    {tables : γ → List (List (List ℕ))} {inputLabels : γ → List (List ℕ)}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hshape : ComputableInPolyTime shape encIn encWordBMRShape)
    (htbls : ComputableInPolyTime tables encIn (encList (encList (encList encUnary))))
    (hA : ComputableInPolyTime inputLabels encIn (encList (encList encUnary))) :
    ComputableInPolyTime
      (fun x => (shape x).gates.foldl (evalShapeStep hash (k x) (ms x) (ks x))
        ⟨0, (shape x).inputSorts, tables x, inputLabels x⟩)
      encIn encEvalShapeState := by
  let S (x : γ) := (encList encUnary (shape x).inputSorts).length +
    (encList encWordBMRShapeGate (shape x).gates).length
  let G (x : γ) := 2 * (((encList encUnary (ks x)).length + 1) *
    (2 * (2 + (encList encUnary (ms x)).length) + 1)) + 1
  let inv (x : γ) (consumed : List WordBMRShapeGate) (st : EvalShapeState) : Prop :=
    st.gateIdx ≤ consumed.length ∧
      st.sorts.length ≤ (shape x).inputSorts.length + consumed.length ∧
      (∀ s ∈ st.sorts, s ≤ S x) ∧ st.tables <:+ tables x ∧
      (encList (encList encUnary) st.labels).length ≤
        (encList (encList encUnary) (inputLabels x)).length + consumed.length * G x
  have hinS : ComputableInPolyTime (fun x => (shape x).inputSorts) encIn (encList encUnary) :=
    by polytime
  have hgt : ComputableInPolyTime (fun x => (shape x).gates) encIn (encList encWordBMRShapeGate) :=
    by polytime
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ × List ℕ) × EvalShapeState) × WordBMRShapeGate =>
        evalShapeStep hash p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encProd (encList encUnary) (encList encUnary)))
        encEvalShapeState) encWordBMRShapeGate) encEvalShapeState :=
    evalShapeStep_polyTime hhash (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime)
  refine (ComputableInPolyTime.foldlWith_spec
    (step := fun (par : ℕ × List ℕ × List ℕ) st g =>
      evalShapeStep hash par.1 par.2.1 par.2.2 st g)
    (hk.prod (hms.prod hks)) hgt (by polytime) hstep inv ?_ ?_
    (evalShapeState_polyBound hms hks hshape htbls hA) ?_).1
  · intro x
    refine ⟨Nat.zero_le _, Nat.le_add_right _ _, fun s hs => ?_, List.suffix_refl _, by simp⟩
    have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      (shape x).inputSorts s hs
    simp only [encUnary_apply, List.length_replicate] at this; dsimp only [S]; omega
  · intro x consumed st g hpre ⟨h1, h2, h3, h4, h5⟩
    have hg := SizedListEncoding.length_elem_le (encA := encWordBMRShapeGate)
      (encL := encList encWordBMRShapeGate) (shape x).gates g (hpre.subset (by simp))
    exact evalShapeState_preserve hash (k x) (ms x) (ks x) (shape x).inputSorts (inputLabels x)
      (tables x) consumed st g (S x) (G x) le_rfl (by dsimp only [S]; omega) h1 h2 h3 h4 h5
  · exact fun x consumed st hpre ⟨h1, h2, h3, h4, h5⟩ =>
      evalShapeState_size_le ks ms shape tables inputLabels x consumed st hpre h1 h2 h3 h4 h5

@[local fun_prop]
private theorem evalShapeState_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {k : γ → ℕ} {ms ks : γ → List ℕ} {shape : γ → WordBMRShape}
    {tables : γ → List (List (List ℕ))} {inputLabels : γ → List (List ℕ)}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hshape : ComputableInPolyTime shape encIn encWordBMRShape)
    (htbls : ComputableInPolyTime tables encIn (encList (encList (encList encUnary))))
    (hA : ComputableInPolyTime inputLabels encIn (encList (encList encUnary))) :
    ComputableInPolyTime
      (fun x => evalShapeState hash (k x) (ms x) (ks x) (shape x) (tables x) (inputLabels x))
      encIn (encProd (encList encUnary) (encList (encList encUnary))) := by
  have hout {st : γ → EvalShapeState} (hst : ComputableInPolyTime st encIn encEvalShapeState) :
      ComputableInPolyTime (fun x => ((shape x).outputs.map fun r => (st x).sorts.getD r 0,
        (shape x).outputs.map fun r => (st x).labels.getD r [])) encIn
        (encProd (encList encUnary) (encList (encList encUnary))) := by
    polytime
  exact hout (evalShapeState_foldl_polyTime hhash hk hms hks hshape htbls hA)

/-- Word garbled-circuit evaluation `evalGarbledWord` is computable in polynomial time. -/
theorem computableInPolyTime_evalGarbledWord {γ : Type} {encIn : γ ↪ List Bool}
    {hash : List Bool → List Bool → List Bool}
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits)
    {k : γ → ℕ} {ms ks : γ → List ℕ} {shape : γ → WordBMRShape} {v : γ → BMRView}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hms : ComputableInPolyTime ms encIn (encList encUnary))
    (hks : ComputableInPolyTime ks encIn (encList encUnary))
    (hshape : ComputableInPolyTime shape encIn encWordBMRShape)
    (hv : ComputableInPolyTime v encIn encBMRView) :
    ComputableInPolyTime (fun x => evalGarbledWord hash (k x) (ms x) (ks x) (shape x) (v x))
      encIn (encList encUnary) := by
  polytime [evalGarbledWord]

end EvaluatorPolyTime

/-! ### Word-level correctness -/

section Correctness

private theorem isNormWord_encodeLabelWord {ms ks : List ℕ} {δs : List (List ℕ)} (s v : ℕ)
    (Z : List ℕ) :
    IsNormWord (sortModAt ms s) (sortKeyLenAt ks s) (encodeLabelWord ms ks δs s v Z) :=
  isNormWord_addModVec (sortModAt_pos ms s) _ _ _

private theorem coord_addModVec {m len r : ℕ} (hr : r ≤ len) (a b : List ℕ) :
    ((addModVec m len a b).getD r 0 : ZMod m) = a.getD r 0 + b.getD r 0 := by
  rw [addModVec, List.getD_map_range _ _ (Nat.lt_succ_of_le hr), ZMod.natCast_mod, Nat.cast_add]

private theorem coord_smulModVec {m len r : ℕ} (hr : r ≤ len) (c : ℕ) (a : List ℕ) :
    ((smulModVec m len c a).getD r 0 : ZMod m) = c * a.getD r 0 := by
  rw [smulModVec, List.getD_map_range _ _ (Nat.lt_succ_of_le hr), ZMod.natCast_mod, Nat.cast_mul]

private theorem coord_subModVec {m len r : ℕ} [NeZero m] (hr : r ≤ len) (a b : List ℕ) :
    ((subModVec m len a b).getD r 0 : ZMod m) = a.getD r 0 - b.getD r 0 := by
  rw [subModVec, List.getD_map_range _ _ (Nat.lt_succ_of_le hr), ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_sub_mod_eq_neg, sub_eq_add_neg]

private theorem coord_negModVec {m len r : ℕ} [NeZero m] (hr : r ≤ len) (a : List ℕ) :
    ((negModVec m len a).getD r 0 : ZMod m) = -(a.getD r 0 : ZMod m) := by
  rw [negModVec, List.getD_map_range _ _ (Nat.lt_succ_of_le hr), ZMod.natCast_mod,
    ZMod.natCast_sub_mod_eq_neg]

private theorem coord_zeroModVec {m len r : ℕ} : ((zeroModVec len).getD r 0 : ZMod m) = 0 := by
  rw [zeroModVec, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> simp

private theorem coord_foldl_addModVec {m len r : ℕ} (hr : r ≤ len) :
    ∀ (xs : List (List ℕ)) (acc : List ℕ), ((xs.foldl (addModVec m len) acc).getD r 0 : ZMod m) =
      acc.getD r 0 + (xs.map fun x => (x.getD r 0 : ZMod m)).sum
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons, coord_foldl_addModVec hr xs, coord_addModVec hr, List.map_cons,
      List.sum_cons, add_assoc]

private theorem coord_sumModVec {m len r : ℕ} (hr : r ≤ len) (xs : List (List ℕ)) :
    ((sumModVec m len xs).getD r 0 : ZMod m) = (xs.map fun x => (x.getD r 0 : ZMod m)).sum := by
  rw [sumModVec, coord_foldl_addModVec hr, coord_zeroModVec, zero_add]

private theorem coord_encodeLabelWord {ms ks : List ℕ} {δs : List (List ℕ)} {s r : ℕ}
    (hr : r ≤ sortKeyLenAt ks s) (v : ℕ) (Z : List ℕ) :
    ((encodeLabelWord ms ks δs s v Z).getD r 0 : ZMod (sortModAt ms s)) =
      Z.getD r 0 + v * (offsetWord ms ks s δs).getD r 0 := by
  rw [encodeLabelWord, coord_addModVec hr, coord_smulModVec hr]

/-- The colour coordinate of the offset `Δ_s` is `1`. -/
private theorem coord_offsetWord_colour (ms ks : List ℕ) (δs : List (List ℕ)) (s : ℕ) :
    ((offsetWord ms ks s δs).getD (sortKeyLenAt ks s) 0 : ZMod (sortModAt ms s)) = 1 := by
  rw [offsetWord, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

private theorem cast_foldl_add {m : ℕ} (f : ℕ → ℕ) :
    ∀ (l : List ℕ) (a : ℕ),
      ((l.foldl (fun acc r => acc + f r) a : ℕ) : ZMod m) = a + (l.map fun r => (f r : ZMod m)).sum
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, cast_foldl_add f l, Nat.cast_add, List.map_cons, List.sum_cons, add_assoc]

/-- Wire invariant during garbling and evaluation: each wire `r` of sort `s_r` carries a value
`v_r < μ(s_r)`, and its active label is `Z_r + v_r • Δ_{s_r}` for its zero label `Z_r`. -/
private def WiresOk (ms ks : List ℕ) (δs : List (List ℕ)) (sorts vals : List ℕ)
    (zeros labels : List (List ℕ)) : Prop :=
  ∀ r < sorts.length, vals.getD r 0 < sortModAt ms (sorts.getD r 0) ∧
    labels.getD r [] = encodeLabelWord ms ks δs (sorts.getD r 0) (vals.getD r 0) (zeros.getD r [])

private theorem WiresOk.cons {ms ks : List ℕ} {δs : List (List ℕ)} {sorts vals : List ℕ}
    {zeros labels : List (List ℕ)} (h : WiresOk ms ks δs sorts vals zeros labels) {s v : ℕ}
    {Z L : List ℕ} (hv : v < sortModAt ms s) (hL : L = encodeLabelWord ms ks δs s v Z) :
    WiresOk ms ks δs (s :: sorts) (v :: vals) (Z :: zeros) (L :: labels)
  | 0, _ => ⟨hv, hL⟩
  | r + 1, hr => by simpa using h r (by simpa using hr)

private theorem admissibleGate_add {ms sorts : List ℕ} {g : WordBMRGate} (h0 : g.kind = 0)
    (h : admissibleGate ms sorts g = true) :
    ∀ r ∈ g.args, r < sorts.length ∧ sorts.getD r 0 = g.targetSort := by
  simp only [admissibleGate, h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  exact h.2

private theorem admissibleGate_arg {ms sorts : List ℕ} {g : WordBMRGate} (h0 : g.kind ≠ 0)
    (h : admissibleGate ms sorts g = true) : g.arg < sorts.length := by
  simp only [admissibleGate, h0, ↓reduceIte] at h
  split_ifs at h <;> simp_all

private theorem evalGateVal_lt (ms sorts vals : List ℕ) (g : WordBMRGate) :
    evalGateVal ms sorts vals g < sortModAt ms (gateOutSort sorts g) := by
  unfold evalGateVal gateOutSort
  split_ifs <;> first | exact Nat.mod_lt _ (sortModAt_pos ms _) | omega

/-- A projection gate: the evaluator's label is the garbler's output zero label plus
`φ(v) • Δ_j`. -/
private theorem proj_label_eq {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {δs : List (List ℕ)} {idx i j v : ℕ} {W₀ pt : List ℕ}
    (hv : v < sortModAt ms i) :
    subModVec (sortModAt ms j) (sortKeyLenAt ks j)
        (rowWord (sortModAt ms i) (sortKeyLenAt ks j)
          ((List.range (sortModAt ms i - 1)).map fun r =>
            subModVec (sortModAt ms j) (sortKeyLenAt ks j)
              (garbleProjRow hash k ms ks idx i j W₀ δs pt ((r + 1 +
                (sortModAt ms i - W₀.getD (sortKeyLenAt ks i) 0 % sortModAt ms i) %
                  sortModAt ms i) % sortModAt ms i))
              (garbleProjRow hash k ms ks idx i j W₀ δs pt
                ((sortModAt ms i - W₀.getD (sortKeyLenAt ks i) 0 % sortModAt ms i) %
                  sortModAt ms i)))
          ((encodeLabelWord ms ks δs i v W₀).getD (sortKeyLenAt ks i) 0))
        (hashWordAt hash k ms ks (BitString.lowBits k idx) i (encodeLabelWord ms ks δs i v W₀)
          j) =
      encodeLabelWord ms ks δs j (pt.getD v 0 % sortModAt ms j)
        (negModVec (sortModAt ms j) (sortKeyLenAt ks j)
          (garbleProjRow hash k ms ks idx i j W₀ δs pt
            ((sortModAt ms i - W₀.getD (sortKeyLenAt ks i) 0 % sortModAt ms i) %
              sortModAt ms i))) := by
  have hmi := sortModAt_pos ms i
  set n := (sortModAt ms i - W₀.getD (sortKeyLenAt ks i) 0 % sortModAt ms i) % sortModAt ms i
  have hn_lt : n < sortModAt ms i := Nat.mod_lt _ hmi
  have hn : (n : ZMod (sortModAt ms i)) = -(W₀.getD (sortKeyLenAt ks i) 0 : ℕ) := by
    rw [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg]
  have hW := isNormWord_encodeLabelWord (ms := ms) (ks := ks) (δs := δs) i v W₀
  set c := (encodeLabelWord ms ks δs i v W₀).getD (sortKeyLenAt ks i) 0
  have hc_lt : c < sortModAt ms i := hW.2 _ (List.getD_mem 0 (by rw [hW.1]; omega))
  have hc : (c : ZMod (sortModAt ms i)) = W₀.getD (sortKeyLenAt ks i) 0 + v := by
    rw [coord_encodeLabelWord le_rfl, coord_offsetWord_colour, mul_one]
  set row := garbleProjRow hash k ms ks idx i j W₀ δs pt
  refine eq_of_coord (isNormWord_subModVec (sortModAt_pos ms j) _ _ _)
    (isNormWord_encodeLabelWord _ _ _) fun r hr => ?_
  have htbl : ((rowWord (sortModAt ms i) (sortKeyLenAt ks j)
      ((List.range (sortModAt ms i - 1)).map fun r' =>
        subModVec (sortModAt ms j) (sortKeyLenAt ks j)
          (row ((r' + 1 + n) % sortModAt ms i)) (row n)) c).getD r 0 :
      ZMod (sortModAt ms j)) = (row v).getD r 0 - (row n).getD r 0 := by
    rcases Nat.eq_zero_or_pos c with hcz | hcpos
    · have hvn : v = n := eq_of_natCast_eq hv hn_lt (by
        rw [hcz, Nat.cast_zero] at hc
        rw [hn]
        linear_combination -hc)
      rw [hvn]
      simp only [rowWord, hcz, Nat.zero_mod, ↓reduceIte, coord_zeroModVec, sub_self]
    · have hx : (c + n) % sortModAt ms i = v := eq_of_natCast_eq (Nat.mod_lt _ hmi) hv (by
        rw [ZMod.natCast_mod, Nat.cast_add, hc, hn]
        ring)
      simp only [rowWord, Nat.mod_eq_of_lt hc_lt, hcpos.ne', ↓reduceIte]
      rw [List.getD_map_range _ _ (by omega), Nat.sub_add_cancel hcpos, hx]
      exact coord_subModVec hr _ _
  rw [coord_subModVec hr, htbl, coord_encodeLabelWord hr, coord_negModVec hr]
  dsimp only [row, garbleProjRow]
  rw [coord_addModVec hr, coord_smulModVec hr, Nat.mod_eq_of_lt hv, ZMod.natCast_mod]
  ring

/-- One gate: the evaluator's active label is the garbler's zero label plus the gate value times
the output offset. -/
private theorem evalShapeLabel_eq {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {δs : List (List ℕ)} {idx : ℕ} {sorts vals : List ℕ}
    {zeros labels : List (List ℕ)} {T : List (List (List ℕ))} {g : WordBMRGate}
    (hok : WiresOk ms ks δs sorts vals zeros labels) (hadm : admissibleGate ms sorts g = true)
    (hT : 2 ≤ g.kind → T.headD [] = (garbleGate hash k ms ks δs idx sorts zeros g).2) :
    evalShapeLabel hash k ms ks ⟨idx, sorts, T, labels⟩ g.toShape =
      encodeLabelWord ms ks δs (gateOutSort sorts g) (evalGateVal ms sorts vals g)
        (garbleGate hash k ms ks δs idx sorts zeros g).1 := by
  by_cases h0 : g.kind = 0
  · have hargs := admissibleGate_add h0 hadm
    simp only [evalShapeLabel, garbleGate, WordBMRGate.toShape, gateOutSort, evalGateVal, h0,
      zero_ne_one, ↓reduceIte]
    refine eq_of_coord (isNormWord_sumModVec (sortModAt_pos ms _) _ _)
      (isNormWord_encodeLabelWord _ _ _) fun r hr => ?_
    have hcoord (a : ℕ) (ha : a ∈ g.args) : ((labels.getD a []).getD r 0 :
        ZMod (sortModAt ms g.targetSort)) = (zeros.getD a []).getD r 0 +
          vals.getD a 0 * (offsetWord ms ks g.targetSort δs).getD r 0 := by
      obtain ⟨hlt, hs⟩ := hargs a ha
      rw [(hok a hlt).2, hs, coord_encodeLabelWord hr]
    rw [coord_encodeLabelWord hr, coord_sumModVec hr, coord_sumModVec hr, List.map_map,
      List.map_map, ZMod.natCast_mod, cast_foldl_add, Nat.cast_zero, zero_add]
    simp only [Function.comp_def]
    rw [List.map_congr_left hcoord, List.sum_map_add, List.sum_map_mul_right]
  by_cases h1 : g.kind = 1
  · have hlt := admissibleGate_arg h0 hadm
    simp only [evalShapeLabel, garbleGate, WordBMRGate.toShape, gateOutSort, evalGateVal, h1,
      one_ne_zero, ↓reduceIte]
    rw [(hok _ hlt).2]
    refine eq_of_coord (isNormWord_smulModVec (sortModAt_pos ms _) _ _ _)
      (isNormWord_encodeLabelWord _ _ _) fun r hr => ?_
    rw [coord_smulModVec hr, coord_encodeLabelWord hr, coord_encodeLabelWord hr,
      coord_smulModVec hr, ZMod.natCast_mod, Nat.cast_mul]
    ring
  · have hlt := admissibleGate_arg h0 hadm
    have hTh := hT (by omega)
    obtain ⟨hv, hW⟩ := hok _ hlt
    simp only [evalShapeLabel, garbleGate, WordBMRGate.toShape, gateOutSort, evalGateVal, h0, h1,
      ↓reduceIte] at hTh ⊢
    rw [hTh, hW]
    exact proj_label_eq hv

/-- Garbling from tables `TR` appends the tables garbled from no tables onto `TR`. -/
theorem foldl_garbleStep_tablesRev {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {δs : List (List ℕ)} :
    ∀ (gs : List WordBMRGate) (st : GarbleState),
      gs.foldl (garbleStep hash k ms ks δs) st =
        { gs.foldl (garbleStep hash k ms ks δs) { st with tablesRev := [] } with
          tablesRev := (gs.foldl (garbleStep hash k ms ks δs) { st with tablesRev := [] }).tablesRev
            ++ st.tablesRev }
  | [], ⟨_, _, _, _⟩ => rfl
  | g :: gs, st => by
    have hT : (garbleStep hash k ms ks δs st g).tablesRev =
        (garbleStep hash k ms ks δs { st with tablesRev := [] } g).tablesRev ++ st.tablesRev := by
      simp only [garbleStep]
      split_ifs <;> rfl
    rw [List.foldl_cons, List.foldl_cons, foldl_garbleStep_tablesRev gs,
      foldl_garbleStep_tablesRev gs (garbleStep hash k ms ks δs { st with tablesRev := [] } g)]
    simp only [hT, List.append_assoc]
    rfl

/-- Folding `admissibleGateStep` starting from `false` stays `false`. -/
theorem foldl_admissibleGateStep_false (ms sorts : List ℕ) :
    ∀ gs : List WordBMRGate, (gs.foldl (admissibleGateStep ms) (false, sorts)).1 = false
  | [] => rfl
  | g :: gs => by
    rw [List.foldl_cons, show admissibleGateStep ms (false, sorts) g = (false, sorts) by
      simp [admissibleGateStep]]
    exact foldl_admissibleGateStep_false ms sorts gs

/-- Induction over the gates: evaluation tracks garbling, and the wire invariant is kept. -/
private theorem foldl_correct {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {δs : List (List ℕ)} :
    ∀ (gs : List WordBMRGate) (idx : ℕ) (sorts vals : List ℕ) (zeros labels : List (List ℕ))
      (rest : List (List (List ℕ))),
      (gs.foldl (admissibleGateStep ms) (true, sorts)).1 = true →
      WiresOk ms ks δs sorts vals zeros labels →
      let G := gs.foldl (garbleStep hash k ms ks δs) ⟨idx, sorts, zeros, []⟩
      let V := (gs.map WordBMRGate.toShape).foldl (evalShapeStep hash k ms ks)
        ⟨idx, sorts, G.tablesRev.reverse ++ rest, labels⟩
      let P := gs.foldl (fun st g => (stepGateSorts st.1 g, evalGateVal ms st.1 st.2 g :: st.2))
        (sorts, vals)
      V.sorts = G.sorts ∧ P.1 = G.sorts ∧
        (gs.foldl (admissibleGateStep ms) (true, sorts)).2 = G.sorts ∧
        WiresOk ms ks δs G.sorts P.2 G.zeroLabels V.labels
  | [], _, _, _, _, _, _, _, hok => ⟨rfl, rfl, rfl, hok⟩
  | g :: gs, idx, sorts, vals, zeros, labels, rest, hadm, hok => by
    have hg : admissibleGate ms sorts g = true := by
      by_contra hg
      simp [admissibleGateStep, hg, foldl_admissibleGateStep_false] at hadm
    have hstep : admissibleGateStep ms (true, sorts) g = (true, stepGateSorts sorts g) := by
      simp [admissibleGateStep, hg]
    rw [List.foldl_cons, hstep] at hadm
    let out := garbleGate hash k ms ks δs idx sorts zeros g
    let X : List (List (List ℕ)) := if 2 ≤ g.kind then [out.2] else []
    let G' := gs.foldl (garbleStep hash k ms ks δs)
      ⟨idx + 1, stepGateSorts sorts g, out.1 :: zeros, []⟩
    have hG : (g :: gs).foldl (garbleStep hash k ms ks δs) ⟨idx, sorts, zeros, []⟩ =
        { G' with tablesRev := G'.tablesRev ++ X } :=
      foldl_garbleStep_tablesRev gs ⟨idx + 1, stepGateSorts sorts g, out.1 :: zeros, X⟩
    have hX : X.reverse = X := by dsimp only [X]; split_ifs <;> rfl
    have hE : evalShapeStep hash k ms ks ⟨idx, sorts, X ++ (G'.tablesRev.reverse ++ rest), labels⟩
        g.toShape = ⟨idx + 1, stepGateSorts sorts g, G'.tablesRev.reverse ++ rest,
          evalShapeLabel hash k ms ks ⟨idx, sorts, X ++ (G'.tablesRev.reverse ++ rest), labels⟩
            g.toShape :: labels⟩ := by
      simp only [evalShapeStep, WordBMRGate.toShape, X]
      split_ifs <;> rfl
    have hL := evalShapeLabel_eq (hash := hash) (k := k) (idx := idx)
      (T := X ++ (G'.tablesRev.reverse ++ rest)) hok hg fun h2 => by simp [X, out, h2]
    obtain ⟨hVs, hPs, hAs, hW⟩ := foldl_correct gs (idx + 1) (stepGateSorts sorts g)
      (evalGateVal ms sorts vals g :: vals) (out.1 :: zeros) _ rest hadm
      (hok.cons (evalGateVal_lt ms sorts vals g) hL)
    simp only [hG, List.reverse_append, hX, List.foldl_cons, List.map_cons, hstep,
      List.append_assoc, hE]
    exact ⟨hVs, hPs, hAs, hW⟩

private theorem wiresOk_encodeWord {ms ks inputSorts inp : List ℕ}
    (hin : admissibleInput ms inputSorts inp = true) (δs E : List (List ℕ)) :
    WiresOk ms ks δs inputSorts inp E (encodeWord ms ks inputSorts E δs inp) := by
  simp only [admissibleInput, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hin
  exact fun r hr => ⟨hin.2 r (hin.1 ▸ hr), List.getD_map_range _ _ hr⟩

/-- Decoding the colour of an active label against the colour of its zero label recovers the
value. -/
private theorem decode_encodeLabelWord {ms ks : List ℕ} {δs : List (List ℕ)} {s v : ℕ}
    {Z : List ℕ} (hv : v < sortModAt ms s) :
    ((encodeLabelWord ms ks δs s v Z).getD (sortKeyLenAt ks s) 0 % sortModAt ms s +
        (sortModAt ms s - Z.getD (sortKeyLenAt ks s) 0 % sortModAt ms s % sortModAt ms s)) %
      sortModAt ms s = v :=
  eq_of_natCast_eq (Nat.mod_lt _ (sortModAt_pos ms s)) hv (by
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg,
      ZMod.natCast_mod, coord_encodeLabelWord le_rfl, coord_offsetWord_colour]
    ring)

/-- **Word-level correctness (deterministic coins)**: evaluating `garbleViewFromCoins` with
`evalGarbledWord` recovers `evalOutputsWord` on every admissible challenge, for all offset coins
`δs` and input zero-label coins `E`. -/
theorem evalGarbledWord_garbleViewFromCoins {hash : List Bool → List Bool → List Bool} {k : ℕ}
    {ms ks : List ℕ} {ch : BMRChallenge} (hadm : admissibleBMR k ms ch = true)
    (δs E : List (List ℕ)) :
    evalGarbledWord hash k ms ks ch.circuit.shape (garbleViewFromCoins hash k ms ks ch δs E) =
      evalOutputsWord ms ch := by
  simp only [admissibleBMR, admissibleCircuit, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hadm
  obtain ⟨⟨⟨hgates, -⟩, houts⟩, hinp⟩ := hadm
  have hfold : admissibleGates ms ch.circuit.inputSorts ch.circuit.gates =
      ch.circuit.gates.foldl (admissibleGateStep ms) (true, ch.circuit.inputSorts) := by
    unfold admissibleGates at hgates ⊢
    cases hs : ch.circuit.inputSorts.all fun x => decide (x < ms.length)
    · rw [hs, foldl_admissibleGateStep_false] at hgates
      exact absurd hgates Bool.false_ne_true
    · rfl
  rw [hfold] at hgates houts
  obtain ⟨hVs, hPs, hAs, hW⟩ := foldl_correct (hash := hash) (k := k) (ks := ks) (δs := δs)
    ch.circuit.gates 0 ch.circuit.inputSorts ch.input E
    (encodeWord ms ks ch.circuit.inputSorts E δs ch.input) [] hgates (wiresOk_encodeWord hinp δs E)
  simp only [List.append_nil] at hVs hPs hAs hW
  rw [hAs] at houts
  simp only [evalGarbledWord, evalShapeState, garbleViewFromCoins, WordBMRCircuit.shape,
    evalOutputsWord, evalCircuitState, hVs]
  refine List.ext_getElem (by simp [decodeWord]) fun n h1 h2 => ?_
  have hn : n < ch.circuit.outputs.length := by simpa using h2
  obtain ⟨hv, hL⟩ := hW _ (houts _ (List.getElem_mem hn))
  simp only [decodeWord, coloursWord, List.getElem_map, List.getElem_range,
    List.getD_map_of_lt _ _ 0 _ hn, List.getD_eq_getElem _ _ hn,
    List.getD_map_range _ _ (show n < (ch.circuit.outputs.map _).length by simpa), hL]
  exact decode_encodeLabelWord hv

end Correctness

/-! ### Support-based correctness for randomized word garbling -/

section SupportCorrectness

/-- **Word-level correctness (randomized garbling)**: every garbled view in the support of
`garbleWord` on an admissible challenge evaluates to `evalOutputsWord`. -/
theorem evalGarbledWord_of_mem_support_garbleWord
    {hash : List Bool → List Bool → List Bool} {k : ℕ} {ms ks : List ℕ} {ch : BMRChallenge}
    (hadm : admissibleBMR k ms ch = true) {v : BMRView}
    (hv : v ∈ (ProbComp.eval (garbleWord hash k ms ks ch)).support) :
    evalGarbledWord hash k ms ks ch.circuit.shape v = evalOutputsWord ms ch := by
  dsimp only [garbleWord] at hv
  supp_cases hv
  rename_i δs _ E _
  exact evalGarbledWord_garbleViewFromCoins hadm δs E

end SupportCorrectness

end Cslib.Crypto.Garbling.BMR16
