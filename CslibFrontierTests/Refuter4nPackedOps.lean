/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedApply
public meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedApply
public import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.RefuterAffineRep

/-!
# Tests for the packed operations and steps of the `4n - 9d` refuter

`deleteGate` and `moveAffine` are run on two small circuits at the first step the refuter takes
there, and `restrictAvoid` on fixing a parameter of `xor3Circuit`; the touched masks, gate rows,
equation words and output are compared with the encodings of the state operations, and the rows of
the parameter map by evaluation. Dropping and the reparameterisation are checked on the moved state,
pair creation on the initial packed state, and restriction on a state with a pair. The packed steps
(`pDeleteConstraint`, `pFreshEqn`) are checked on masks, the output and the alive flags; the
searches `pFindPair`, `pGetChildren` and `pFindReader` are compared with `findPair`, `getChildren`
and the reader search. The packed oracle `pEvaluateAux`, `pFindAffineRep` is compared with
`evaluateAux` and `findAffineRep` on the moved state. `rowPhi` of Case 3 is compared with the truth
table, and the packed step `pApplyStep` is run on the first step of both fixtures and, against
`applyStep`, on one step of each of these kinds: unit deletion, Cases 2, 3, 4 and 5a, the swap of
an auxiliary argument and pair creation.
-/

set_option linter.hashCommand false

public section

namespace CslibFrontierTests.Refuter4nPackedOps

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.AffineDisperser4n Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Algorithms.WordRAM.Refuter4n Cslib.Algorithms.WordRAM.XORSATDense

/-- One XOR gate on `3` bits (gate name `3`). -/
def xor3Circuit : Circuit (fullSignature 2 Bool) 3 1 :=
  ⟨Program.gate Program.empty
    ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
      fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

/-- Two gates on `2` bits: `g₀ = x₀ ∧ x₁` (name `2`) and the degenerate `g₁ = g₀ ∨ g₀`
(name `3`). -/
def degCircuit : Circuit (fullSignature 2 Bool) 2 1 :=
  let p1 := (Program.empty : Program (fullSignature 2 Bool) 2 0).gate ⟨FullOp.fn fun xs =>
    xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 || xs 1, fun _ => Wire.gate ⟨0, by decide⟩⟩
  ⟨p2, fun _ => Wire.gate ⟨1, by decide⟩⟩

/-! Masks and truth tables: clearing bit `2` of `0b101`, setting bit `1`, and absorbing a negated
left input into `∧` (`(¬a) ∧ b` has table `0010₂ = 2`). `absorbNeg` reads the negations from the
low bits of its operand words, so literal codes work as operands (`4` is not negated, `7` is). On
every four-bit table and every pair of negation bits it is the permutation that reads bit
`k ^^^ m` of the table for bit `k`, where `m = 2 n₀ + n₁`. -/

#guard clearBit 5 2 == 1
#guard clearBit 5 1 == 5
#guard setBit 5 1 == 7
#guard swapLo (ttOf (· && ·)) == 4
#guard swapHi (ttOf (· && ·)) == 2
#guard absorbNeg (ttOf (· && ·)) 1 0 == 2
#guard absorbNeg (ttOf (· && ·)) 1 0 == ttOf fun a b => (a ^^ true) && b
#guard absorbNeg (ttOf (· && ·)) 4 7 == ttOf fun a b => a && !b
#guard (List.range 16).all fun t => (List.range 4).all fun m =>
  absorbNeg t (m / 2) (m % 2) ==
    (List.range 4).foldl (fun acc k => acc + ((t.testBit (k ^^^ m)).toNat <<< k)) 0

/-! `(D1)` on `degCircuit`: the refuter deletes the degenerate gate `3 = g₀ ∨ g₀`, rerouting it to
its literal `g₀`. The packed `deleteGate` leaves the gate mask, the row of the remaining gate `2`
and the output equal to the encodings of `applyStep`. -/

/-- The packed initial state of `degCircuit`. -/
def degP : PackedState := initialPacked degCircuit

/-- The literal of the degenerate gate `3`. -/
def degLit : Lit := ((initialState degCircuit).gate 3).lit

/-- The state after the first refuter step on `degCircuit`. -/
def degS₁ : State 2 := applyStep (initialState degCircuit) (.deleteConstantGate 3)

/-- The packed state after the first step. -/
def degP₁ : PackedState := degP.deleteGate 4 3 (argCode degLit.arg) degLit.neg.toNat

#guard match chooseStep? (initialState degCircuit) with
  | some (.deleteConstantGate 3) => true
  | _ => false
#guard degP₁.gates == maskOf degS₁.gates
#guard degP₁.gates == 4
#guard degP₁.out == litCode degS₁.out
#guard degP₁.gateRows.getD 2 ⟨0, 0, 0⟩ == rowOf (degS₁.gate 2)

/-! Moving the XOR gate of `xor3Circuit`: the refuter moves gate `3` into the affine system with
the fresh equation name `0`. The packed `moveAffine` writes the alive equation word
`x₀ + x₁ + x₃ = 0` (`0b10_1011 = 43` at `N = 4`) and moves `3` from the gate mask to the auxiliary
mask. -/

/-- The packed initial state of `xor3Circuit`. -/
def xorP : PackedState := initialPacked xor3Circuit

/-- The state after the first refuter step on `xor3Circuit`. -/
def xorS₁ : State 3 := applyStep (initialState xor3Circuit) (.moveAffine 3)

/-- The packed state after the first step. -/
def xorP₁ : PackedState := xorP.moveAffine 4 3 0

#guard match chooseStep? (initialState xor3Circuit) with
  | some (.moveAffine 3) => true
  | _ => false
#guard (initialState xor3Circuit).freshEqn == 0
#guard xorP₁.gates == maskOf xorS₁.gates
#guard xorP₁.aux == maskOf xorS₁.aux
#guard xorP₁.aux == 8
#guard xorP₁.eqnRows.getD 0 0 == eqnWord 4 (xorS₁.eqn 0) true
#guard xorP₁.eqnRows.getD 0 0 == 43
#guard (List.range 22).all fun e => (xorP₁.eqnRows.getD e 0).testBit 5 == decide (e ∈ xorS₁.eqns)

/-! Fixing the parameter `x₀ := true` in `xor3Circuit`: the gate row becomes the row of
`true ⊕ x₁` (left code `1`, table unchanged), the parameter mask loses bit `0`, and the rows of
the parameter map evaluate as `phi`. -/

/-- `x₀ := true` in the initial state of `xor3Circuit`. -/
def xorF : State 3 := (initialState xor3Circuit).fixConst 0 true

/-- The packed restriction. -/
def xorPF : PackedState := xorP.restrictAvoid 4 0 1 0

#guard xorPF.params == maskOf xorF.params
#guard xorPF.gateRows.getD 3 ⟨0, 0, 0⟩ == rowOf (xorF.gate 3)
#guard xorPF.out == litCode xorF.out
#guard (List.range 16).all fun v =>
  let val : ℕ → Bool := fun j => v.testBit j
  (List.finRange 3).all fun i => rowEval 4 (xorPF.phiRows.getD i 0) val == xorF.phi val i

/-! Rerouting in equation words: substituting `x₁ := ¬x₂` in `x₀ + x₁ = 1` gives
`x₀ + x₂ = 0`. -/

#guard substWord 1 (litWordOf 4 (argCode (.node 2)) 1) (eqnWord 4 ⟨{0, 1}, true⟩ true) ==
  eqnWord 4 (Equation.subst ⟨{0, 1}, true⟩ 1 ⟨.node 2, true⟩) true

/-! Packed steps: the `(D1)` step through `pDeleteConstraint` reads the literal of gate `3` from
its row and agrees with the `deleteGate` above; the fresh equation name is `0` before moving the
XOR gate and `1` after; deleting the moved equation `0` through its least auxiliary term `3`
agrees with `State.deleteConstraint`. -/

#guard rowLit (degP.gateRows.getD 3 ⟨0, 0, 0⟩) == (argCode degLit.arg, degLit.neg.toNat)
#guard (pDeleteConstraint 4 degP (.inl 3)).gates == maskOf degS₁.gates
#guard (pDeleteConstraint 4 degP (.inl 3)).out == litCode degS₁.out
#guard pFreshEqn 4 22 xorP == (initialState xor3Circuit).freshEqn
#guard pFreshEqn 4 22 xorP₁ == 1
#guard pFreshEqn 4 22 xorP₁ == xorS₁.freshEqn

/-- `State.deleteConstraint` of the moved equation `0`. -/
def xorS₂ : State 3 := xorS₁.deleteConstraint (.inr 0)

/-- The packed deletion of the moved equation `0`. -/
def xorP₂ : PackedState := pDeleteConstraint 4 xorP₁ (.inr 0)

#guard xorP₂.aux == maskOf xorS₂.aux
#guard xorP₂.out == litCode xorS₂.out
#guard (List.range 22).all fun e => (xorP₂.eqnRows.getD e 0).testBit 5 == decide (e ∈ xorS₂.eqns)

/-! Dropping equations and the affine reparameterisation, after moving the XOR gate of
`xor3Circuit` (equation `0`: `x₀ + x₁ + x₃ = 0`, auxiliary variable `3`), and pair creation on the
initial packed state:

* `dropTrivialEqn 0` and `dropEqn 0 3` clear the word of equation `0` (and bit `3` of the
  auxiliary mask);
* `swap 0 3 false {0, 1}` exchanges `x₀` and `x₃ = x₀ + x₁`: the masks are exchanged and the
  rows of the parameter map evaluate as `phi`;
* `addPair` (on the initial packed state `xorP`) appends the record
  `(2 · 0 + 0, 2 · 1 + 1) = (0, 3)`. -/

#guard (xorP₁.dropTrivialEqn 0).eqnRows.getD 0 0 == 0
#guard (List.range 22).all fun e =>
  ((xorP₁.dropTrivialEqn 0).eqnRows.getD e 0).testBit 5 ==
    decide (e ∈ (xorS₁.dropTrivialEqn 0).eqns)
#guard (xorP₁.dropEqn 0 3).aux == maskOf (xorS₁.dropEqn 0 3).aux
#guard (xorP₁.dropEqn 0 3).aux == 0
#guard (xorP₁.dropEqn 0 3).eqnRows.getD 0 0 == 0

/-- The swap of `x₀` and `x₃ = x₀ + x₁` after moving the XOR gate. -/
def xorS₃ : State 3 := xorS₁.swap 0 3 false {0, 1}

/-- The packed swap. -/
def xorP₃ : PackedState :=
  xorP₁.swap 0 3 (Cslib.Algorithms.WordRAM.XORSATDense.rowWord
    (toDenseRow 4 (symmDiff (({0, 1} : Finset ℕ).erase 0) {3}) false))

#guard xorP₃.params == maskOf xorS₃.params
#guard xorP₃.aux == maskOf xorS₃.aux
#guard (List.range 16).all fun v =>
  let val : ℕ → Bool := fun j => v.testBit j
  (List.finRange 3).all fun i => rowEval 4 (xorP₃.phiRows.getD i 0) val == xorS₃.phi val i

#guard pairCode ⟨0, false, 1, true⟩ == (0, 3)
#guard (xorP.addPair (pairCode ⟨0, false, 1, true⟩)).pairs == [(0, 3)]

/-! Searches: `pFindPair`, `pGetChildren` and `pFindReader` agree with `findPair`, `getChildren`
and the reader search `findReader` of `applyStep` on the fixtures (the children of `x₀` in
`xor3Circuit` are the gate `3`; the gate `3` of `degCircuit` reads the gate `2`). -/

#guard pFindPair 4 0 xorP == findPair (initialState xor3Circuit) 0
#guard (pFindPair 4 0 xorP).isNone
#guard pGetChildren 4 22 0 xorP == getChildren (initialState xor3Circuit) 0
#guard pGetChildren 4 22 0 xorP == [.inl 3]
#guard pGetChildren 4 22 0 xorP₁ == getChildren xorS₁ 0
#guard pFindReader 4 2 degP == findReader (initialState degCircuit) 2
#guard findReader (initialState degCircuit) 2 ==
  ((initialState degCircuit).gates.sort (· ≤ ·)).find?
    (fun K => decide (K ≠ 2 ∧ ((initialState degCircuit).gate K).Reads 2))
#guard pFindReader 4 2 degP == some 3
#guard rowReads (degP.gateRows.getD 3 ⟨0, 0, 0⟩) 2 && !rowReads (degP.gateRows.getD 3 ⟨0, 0, 0⟩) 3
#guard pairCandidates 0 1 ==
  [⟨0, false, 1, false⟩, ⟨0, false, 1, true⟩, ⟨0, true, 1, false⟩, ⟨0, true, 1, true⟩,
    ⟨1, false, 0, false⟩, ⟨1, false, 0, true⟩, ⟨1, true, 0, false⟩, ⟨1, true, 0, true⟩]

/-! Restriction with a pair: after adding the pair `(x₀, x₁)` (record `(0, 3)`), fixing `x₀`
drops the record and fixing `x₂` keeps it, as `State.pairsAvoid` does. -/

/-- The initial state of `xor3Circuit` with the pair `⟨0, false, 1, true⟩`. -/
def xorSp : State 3 := (initialState xor3Circuit).addPair ⟨0, false, 1, true⟩

/-- The packed state with that pair. -/
def xorPp : PackedState := xorP.addPair (pairCode ⟨0, false, 1, true⟩)

#guard pFindPair 4 0 xorPp == findPair xorSp 0
#guard pFindPair 4 1 xorPp == some ⟨0, false, 1, true⟩
#guard (xorPp.restrictAvoid 4 0 1 0).pairs == []
#guard (xorSp.fixConst 0 true).pairs.card == 0
#guard (xorPp.restrictAvoid 4 2 1 0).pairs == [(0, 3)]
#guard (xorSp.fixConst 2 true).pairs.card == 1
#guard decide ((⟨0, false, 1, true⟩ : ZeroPair) ∈ (xorSp.fixConst 2 true).pairs)

/-- Packed gate deletion represents gate deletion (module client of `Rep.deleteGate`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {f : BooleanFunction n}
    (hS : S.Valid f) {J : ℕ} (hJ : J < N) {ℓ : Lit} (hℓ : ∀ y, ℓ.Reads y → y < N) :
    Rep N E (P.deleteGate N J (argCode ℓ.arg) ℓ.neg.toNat) (S.deleteGate J ℓ) :=
  h.deleteGate (h.bounded hS) hJ hℓ

/-- Packed moving of an affine gate represents `State.moveAffine` (module client of
`Rep.moveAffine`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {J : ℕ}
    (hJ : J ∈ S.gates) (he : S.freshEqn < E) :
    Rep N E (P.moveAffine N J S.freshEqn) (S.moveAffine J S.freshEqn) :=
  h.moveAffine hJ he

/-- Packed restriction represents fixing a parameter (module client of `Rep.fixConst`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {f : BooleanFunction n}
    (hS : S.Valid f) {w : ℕ} (hw : w < N) (b : Bool) :
    Rep N E (P.restrictAvoid N w b.toNat 0) (S.fixConst w b) :=
  h.fixConst (h.bounded hS) hw b

/-- The packed `(D3)` step represents `applyStep` (module client of
`Rep.applyStep_deleteShortEqn`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {f : BooleanFunction n}
    (hS : S.Valid f) {e : ℕ} (he : e ∈ S.eqns) :
    Rep N E (pDeleteConstraint N P (.inr e)) (applyStep S (.deleteShortEqn e)) :=
  h.applyStep_deleteShortEqn (h.bounded hS) he

/-- The packed moving step represents `applyStep` (module client of
`Rep.applyStep_moveAffine`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {J : ℕ}
    (hJ : J ∈ S.gates) (he : S.freshEqn < E) :
    Rep N E (P.moveAffine N J (pFreshEqn N E P)) (applyStep S (.moveAffine J)) :=
  h.applyStep_moveAffine hJ he

/-- Packed dropping of an equation (module client of `Rep.dropEqn`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) (e v : ℕ) :
    Rep N E (P.dropEqn e v) (S.dropEqn e v) :=
  h.dropEqn e v

/-- Packed dropping of a trivial equation (module client of `Rep.dropTrivialEqn`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) (e : ℕ) :
    Rep N E (P.dropTrivialEqn e) (S.dropTrivialEqn e) :=
  h.dropTrivialEqn e

/-- The packed affine reparameterisation (module client of `Rep.swap`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {x Q : ℕ} (hx : x < N)
    (hQ : Q < N) {T : Finset ℕ} (hT : ∀ j ∈ T, j < N) (c : Bool) :
    Rep N E (P.swap x Q (Cslib.Algorithms.WordRAM.XORSATDense.rowWord
      (toDenseRow N (symmDiff (T.erase x) {Q}) c))) (S.swap x Q c T) :=
  h.swap hx hQ hT c

/-- Packed pair creation of a new pair (module client of `Rep.addPair`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {pr : ZeroPair}
    (hpr : pr ∉ S.pairs) : Rep N E (P.addPair (pairCode pr)) (S.addPair pr) :=
  h.addPair hpr

/-- The packed Case 2 (module client of `Rep.applyStep_degeneratePair`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {f : BooleanFunction n}
    (hS : S.Valid f) {p : ℕ} (hp : p < N) :
    Rep N E (pDegeneratePair N E p P) (applyStep S (.degeneratePair p)) :=
  h.applyStep_degeneratePair hS hp

/-- The packed pair search is `findPair` (module client of `Rep.pFindPair_eq`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) (p : ℕ) :
    pFindPair N p P = findPair S p :=
  h.pFindPair_eq p

/-- Packed restriction (module client of `Rep.restrictAvoid`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) (hB : Bounded N S)
    {x : ℕ} (hx : x < N) {ℓ : Lit} (hℓ : ∀ y, ℓ.Reads y → y < N) :
    Rep N E (P.restrictAvoid N x (argCode ℓ.arg) ℓ.neg.toNat)
      (S.restrict x ℓ (S.pairsAvoid x)) :=
  h.restrictAvoid hB hx hℓ

/-- Packed equation deletion (module client of `Rep.deleteEqn`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) (hB : Bounded N S)
    (e : ℕ) {v : ℕ} (hv : v < N) {ℓ : Lit} (hℓ : ∀ y, ℓ.Reads y → y < N) :
    Rep N E (P.deleteEqn N e v (argCode ℓ.arg) ℓ.neg.toNat) (S.deleteEqn e v ℓ) :=
  h.deleteEqn hB e hv hℓ

/-- Packed constraint deletion (module client of `Rep.pDeleteConstraint`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) (hB : Bounded N S)
    {J : ℕ} (hJ : J ∈ S.gates) :
    Rep N E (pDeleteConstraint N P (.inl J)) (S.deleteConstraint (.inl J)) :=
  h.pDeleteConstraint hB hJ

/-- The packed `(D1)` and `(D2)` steps (module clients of `Rep.applyStep_deleteConstantGate`
and `Rep.applyStep_deleteDeadGate`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) (hB : Bounded N S)
    {J : ℕ} (hJ : J ∈ S.gates) :
    Rep N E (pDeleteConstraint N P (.inl J)) (applyStep S (.deleteConstantGate J)) ∧
      Rep N E (P.deleteGate N J 0 0) (applyStep S (.deleteDeadGate J)) :=
  ⟨h.applyStep_deleteConstantGate hB hJ, h.applyStep_deleteDeadGate hB hJ⟩

/-- Packed searches (module clients of `Rep.pFindReader_eq`, `Rep.pGetChildren_eq`,
`Rep.length_pGetChildren`, `Rep.mem_pairs_iff` and `Rep.pFreshEqn_eq`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) (G : ℕ) {p : ℕ}
    (hp : p < N) (pr : ZeroPair) :
    pFindReader N G P = findReader S G ∧
      pGetChildren N E p P = getChildren S p ∧ (pGetChildren N E p P).length = S.deg p ∧
      (pairCode pr ∈ P.pairs ↔ pr ∈ S.pairs) ∧ pFreshEqn N E P = S.freshEqn :=
  ⟨h.pFindReader_eq G, h.pGetChildren_eq hp, h.length_pGetChildren hp, h.mem_pairs_iff pr,
    h.pFreshEqn_eq⟩

/-- Packed pair creation (module client of `Rep.applyStep_pairCreation`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) (hB : Bounded N S)
    {G : ℕ} (hG : G ∈ S.gates)
    (hfresh : ∀ t, (S.gate G).left = .node t → ∀ pr ∈ S.pairs, pr.fst ≠ t) :
    Rep N E (pPairCreation N G P) (applyStep S (.pairCreation G)) :=
  h.applyStep_pairCreation hB hG hfresh

/-- Deleting a constraint keeps the others and boundedness (module clients of
`elim_mem_deleteConstraint` and `Bounded.deleteConstraint`). -/
example {n N : ℕ} {S : State n} (hB : Bounded N S) {c c' : ℕ ⊕ ℕ} (hne : c' ≠ c)
    (hc : c.elim (· ∈ S.gates) (· ∈ S.eqns)) (hc' : c'.elim (· ∈ S.gates) (· ∈ S.eqns)) :
    Bounded N (S.deleteConstraint c) ∧
      c'.elim (· ∈ (S.deleteConstraint c).gates) (· ∈ (S.deleteConstraint c).eqns) :=
  ⟨hB.deleteConstraint hc, elim_mem_deleteConstraint hne hc'⟩

/-- The literal of a gate row, the reads test and the least name (module clients of
`rowLit_rowOf`, `rowReads_rowOf` and `find?_range_eq_min'`). -/
example (g : Gate) (G : ℕ) {s : Finset ℕ} {N : ℕ} (hs : ∀ i ∈ s, i < N) (hne : s.Nonempty) :
    rowLit (rowOf g) = (argCode g.lit.arg, g.lit.neg.toNat) ∧
      rowReads (rowOf g) G = decide (g.Reads G) ∧
      (List.range N).find? (fun i => decide (i ∈ s)) = some (s.min' hne) :=
  ⟨rowLit_rowOf g, rowReads_rowOf g G, find?_range_eq_min' hs hne⟩

/-! The packed oracle on the moved state of `xor3Circuit`: the auxiliary variable `x₃` is
`x₀ + x₁` (mask `3`), as `findAffineRep` computes; unit rows are packed dense rows. -/

#guard unitWord 4 2 true == 20
#guard unitWord 4 2 true == rowWord (toDenseRow 4 {2} true)
#guard pEvaluateAux 4 22 3 xorP₁ (fun j => j == 0) == evaluateAux xorS₁ 3 (fun j => j == 0)
#guard pEvaluateAux 4 22 3 xorP₁ (fun j => j == 0) == true
#guard pEvaluateAux 4 22 3 xorP₁ (fun j => j == 2) == false
#guard pFindAffineRep 4 22 3 xorP₁ ==
  ((findAffineRep xorS₁ 3).1, maskOf (findAffineRep xorS₁ 3).2)
#guard pFindAffineRep 4 22 3 xorP₁ == (false, 3)
#guard swapWord 4 0 3 (false, 3) ==
  rowWord (toDenseRow 4 (symmDiff (({0, 1} : Finset ℕ).erase 0) {3}) false)
#guard pAuxArgs xorP₁ (rowOf (.mk (· && ·) (.node 3) (.node 1))) == some (3, 1)
#guard pPaired xorPp 1 && !pPaired xorPp 2

/-- The packed oracle (module clients of `Rep.pEvaluateAux_eq` and `Rep.pFindAffineRep_eq`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {f : BooleanFunction n}
    (hS : S.Valid f) {a : ℕ} (ha : a ∈ S.aux) (val : ℕ → Bool) :
    pEvaluateAux N E a P val = evaluateAux S a val ∧
      pFindAffineRep N E a P = ((findAffineRep S a).1, maskOf (findAffineRep S a).2) :=
  ⟨h.pEvaluateAux_eq (h.bounded hS) hS.wf ha val, h.pFindAffineRep_eq (h.bounded hS) hS.wf ha⟩

/-- Names of a represented state are below `N`, its sorted gate names are the ascending filter of
`List.range N`, and the dot product of a dense row is the sum over its terms (module clients of
`Rep.lt_of_mem_nameSet`, `Rep.lt_of_mem_params`, `Rep.lt_of_mem_aux`, `Rep.lt_of_mem_gates`,
`sort_eq_filter_range` and `dot_toDenseRow`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {i p a G : ℕ} {T : Finset ℕ}
    (hi : i ∈ nameSet S) (hp : p ∈ S.params) (ha : a ∈ S.aux) (hG : G ∈ S.gates)
    (hT : ∀ j ∈ T, j < N) (c : Bool) (w : ℕ → Bool) :
    i < N ∧ p < N ∧ a < N ∧ G < N ∧
      S.gates.sort (· ≤ ·) = (List.range N).filter (fun j => decide (j ∈ S.gates)) ∧
      Cslib.Complexity.XORSAT.Dense.dot (toDenseRow N T c).coeffs ((List.range N).map w) =
        ∑ j ∈ T, w j :=
  ⟨h.lt_of_mem_nameSet hi, h.lt_of_mem_params hp, h.lt_of_mem_aux ha, h.lt_of_mem_gates hG,
    sort_eq_filter_range fun _ hj => h.lt_of_mem_gates hj, dot_toDenseRow hT c w⟩

/-- Mask bits and alive flags of a represented state (module clients of `Rep.testBit_gates`,
`Rep.testBit_aux`, `Rep.testBit_params` and `Rep.testBit_alive`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {G a p e : ℕ}
    (hG : G ∈ S.gates) (ha : a ∉ S.aux) (hp : p ∈ S.params) (he : e ∉ S.eqns) :
    P.gates.testBit G = true ∧ P.aux.testBit a = false ∧ P.params.testBit p = true ∧
      (P.eqnRows.getD e 0).testBit (N + 1) = false :=
  ⟨(h.testBit_gates G).trans (decide_eq_true hG), (h.testBit_aux a).trans (decide_eq_false ha),
    (h.testBit_params p).trans (decide_eq_true hp), (h.testBit_alive e).trans (decide_eq_false he)⟩

/-- The packed `(D4)` (module clients of `Rep.unitDelete` and `Rep.applyStep_deleteUnitParam`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {f : BooleanFunction n}
    (hS : S.Valid f) {x : ℕ} (hx : x < N) (e : ℕ) :
    Rep N E (pUnitDelete N E x e P) (unitDelete S x e) ∧
      Rep N E (pUnitDelete N E x e P) (applyStep S (.deleteUnitParam x e)) :=
  ⟨h.unitDelete (h.bounded hS) hS.wf hx e, h.applyStep_deleteUnitParam hS hx e⟩

/-- Packed auxiliary arguments, pairing and the swap step (module clients of `unitWord_eq`,
`swapWord_eq`, `Rep.pAuxArgs_eq`, `Rep.pPaired_eq` and `Rep.applyStep_swapAuxIn`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {f : BooleanFunction n}
    (hS : S.Valid f) {G : ℕ} (hG : G ∈ S.gates) (g : Gate) (y : ℕ) {p x Q : ℕ} (hp : p < N)
    {T : Finset ℕ} (hT : ∀ j ∈ T, j < N) (hQ : Q < N) (b c : Bool) :
    unitWord N p b = rowWord (toDenseRow N {p} b) ∧
      swapWord N x Q (c, maskOf T) = rowWord (toDenseRow N (symmDiff (T.erase x) {Q}) c) ∧
      pAuxArgs P (rowOf g) = auxArgs S g ∧ pPaired P y = decide (S.Paired y) ∧
      Rep N E (pSwapAuxIn N E G P) (applyStep S (.swapAuxIn G)) :=
  ⟨unitWord_eq hp b, swapWord_eq hT hQ c, h.pAuxArgs_eq g, h.pPaired_eq y,
    h.applyStep_swapAuxIn hS hG⟩

/-! Case 3 on a gate reading both members of a pair: `rowPhi` reads the truth table. -/

#guard rowPhi (rowOf ⟨(· && ·), .node 0, .node 1⟩) 0 true false == false
#guard rowPhi (rowOf ⟨(· && ·), .node 0, .node 1⟩) 0 true true == true
#guard rowPhi (rowOf ⟨fun a b => a && !b, .node 1, .node 0⟩) 0 true false == false

/-- The packed Case 3 (module clients of `rowPhi_rowOf` and
`Rep.applyStep_partnersShareChild`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {f : BooleanFunction n}
    (hS : S.Valid f) {p : ℕ} (hp : p < N) (g : Gate) (t : ℕ) (a b : Bool) :
    rowPhi (rowOf g) t a b =
        g.op (if g.left = .node t then a else b) (if g.right = .node t then a else b) ∧
      Rep N E (pPartnersShareChild N E p P) (applyStep S (.partnersShareChild p)) :=
  ⟨rowPhi_rowOf g t a b, h.applyStep_partnersShareChild hS hp⟩

/-- The packed Case 4 (module client of `Rep.applyStep_pairInSystem`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {f : BooleanFunction n}
    (hS : S.Valid f) (hndeg : ¬ S.DegeneratePair) (hnsh : ¬ S.PartnersShareChild) {p : ℕ}
    (hp : p < N) (hout : ¬ S.out.Reads p) :
    Rep N E (pPairInSystem N E p P) (applyStep S (.pairInSystem p)) :=
  h.applyStep_pairInSystem hS hndeg hnsh hp hout

/-- The packed Case 5a (module clients of `rowOtherArg_rowOf`, `rowFixArg_rowOf` and
`Rep.andOnPairStep`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {f : BooleanFunction n}
    (hS : S.Valid f) {G : ℕ} (hG : G ∈ S.gates) {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p w : ℕ}
    (hw : w < N) (b c : Bool) {Hr : ℕ ⊕ ℕ} (hHr : Hr.elim (· ∈ S.gates) (· ∈ S.eqns))
    (hHrG : Hr ≠ .inl G) (K : ℕ) (Hw' : ℕ ⊕ ℕ) (g : Gate) :
    rowOtherArg (rowOf g) p = otherArg g p ∧ rowFixArg (rowOf g) w = fixArg g w ∧
      Rep N E (pAndOnPairStep N G pr p w none b c Hr K Hw' P)
        (S.andOnPairStep G pr p w none b c Hr K Hw') :=
  ⟨rowOtherArg_rowOf g p, rowFixArg_rowOf g w,
    h.andOnPairStep hS hG hpr hw (fun _ hq => by cases hq) b c hHr hHrG (fun _ hq => by cases hq)⟩

/-- The arguments of the packed Case 5a: with no pair at `p`, the packed Case 5a is the identity,
as `applyStep` is (module client of `Rep.pAndOnPair_eq`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {f : BooleanFunction n}
    (hS : S.Valid f) {G : ℕ} (hG : G ∈ S.gates) {p : ℕ} (hf : findPair S p = none) :
    pAndOnPair N E G p P = P := by
  rw [h.pAndOnPair_eq hS hG p, hf]

#guard rowOtherArg (rowOf ⟨(· && ·), .node 0, .node 1⟩) 0 == 1
#guard rowOtherArg (rowOf ⟨(· && ·), .node 0, .node 1⟩) 1 == 0
#guard rowFixArg (rowOf ⟨(· && ·), .node 0, .node 1⟩) 1 == fixArg ⟨(· && ·), .node 0, .node 1⟩ 1
#guard rowFixArg (rowOf ⟨(· && ·), .node 0, .node 1⟩) 1 == (false, false)

/-- The packed step (module clients of `Rep.pApplyStep` and `Rep.stepArgsOK`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {f : BooleanFunction n}
    (hS : S.Valid f) {c : StepChoice} (hc : chooseStep? S = some c) (hE : S.freshEqn < E) :
    Rep N E (pApplyStep N E P c) (applyStep S c) ∧ StepArgsOK N E P c :=
  ⟨h.pApplyStep hS hc hE, h.stepArgsOK hS hc hE⟩

/-- The facts of a chosen Case 5a step, read off `StepFacts` (module client of
`chooseStep?_stepFacts`). -/
example {n : ℕ} {S : State n} {f : BooleanFunction n} (hS : S.Valid f) {G p : ℕ}
    (hc : chooseStep? S = some (.andOnPair G p)) :
    G ∈ S.gates ∧ S.Paired p ∧ (S.gate G).Reads p :=
  have h : StepFacts S (.andOnPair G p) := chooseStep?_stepFacts hS hc
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- The reader search by name: `findReader` is the first gate, in increasing order, other than
`G` that reads `G`; a gate it finds is such a gate; and a chosen Case 5a step has one (module
clients of `findReader`, `findReader_spec` and the last fact of `StepFacts`). -/
example {n : ℕ} {S : State n} {f : BooleanFunction n} (hS : S.Valid f) {G p : ℕ}
    (hc : chooseStep? S = some (.andOnPair G p)) :
    findReader S G =
        (S.gates.sort (· ≤ ·)).find? (fun K => decide (K ≠ G ∧ (S.gate K).Reads G)) ∧
      (∀ K, findReader S G = some K → K ∈ S.gates ∧ K ≠ G ∧ (S.gate K).Reads G) ∧
      ∃ K, findReader S G = some K :=
  have h : StepFacts S (.andOnPair G p) := chooseStep?_stepFacts hS hc
  have ⟨K, _, _, hK⟩ := h.2.2.2.2.2.2.2.2
  ⟨rfl, fun _ => findReader_spec, K, hK⟩

/-- Side conditions of Case 5a (`Hr ≠ .inl G`, `Hw' ≠ .inl G`, and `Hw' ≠ .inl K` when `K` is a
child of `pr.partner p`), and a first listed child of a paired name (module clients of
`State.Valid.child_partner_ne_of_reads`, `State.Valid.andOnPair_child_ne` and
`exists_getChildren_cons_of_paired`). -/
example {n : ℕ} {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hndeg : ¬ S.DegeneratePair) (hnsh : ¬ S.PartnersShareChild) {G K p w : ℕ}
    {pr q : ZeroPair} (hG : G ∈ S.gates) (hpr : pr ∈ S.pairs) (hq : q ∈ S.pairs)
    (hprp : pr.Contains p) (hqw : q.Contains w) (hpw : p ≠ w) (hGp : (S.gate G).Reads p)
    (hGw : (S.gate G).Reads w) (hKr : (S.gate K).Reads G) {Hr Hw' : ℕ ⊕ ℕ}
    (hHr : Hr ∈ S.children (pr.partner p)) (hHw' : Hw' ∈ S.children (q.partner w)) :
    Hr ≠ .inl G ∧ (Hw' ≠ .inl G ∧ (.inl K ∈ S.children (pr.partner p) → Hw' ≠ .inl K)) ∧
      ∃ H l, getChildren S w = H :: l ∧ H ∈ S.children w :=
  ⟨State.Valid.child_partner_ne_of_reads hS hnsh hpr hprp hG hGp hHr,
    State.Valid.andOnPair_child_ne hS hnsh hG hpr hq hprp hqw hpw hGp hGw hKr hHw',
    exists_getChildren_cons_of_paired hndeg ⟨q, hq, hqw⟩⟩

/-! The packed step on the first refuter step of both fixtures. -/

#guard (pApplyStep 4 22 degP (.deleteConstantGate 3)).gates == maskOf degS₁.gates
#guard (pApplyStep 4 22 degP (.deleteConstantGate 3)).out == litCode degS₁.out
#guard (pApplyStep 4 22 xorP (.moveAffine 3)).eqnRows.getD 0 0 == eqnWord 4 (xorS₁.eqn 0) true
#guard (pApplyStep 4 22 xorP (.moveAffine 3)).aux == maskOf xorS₁.aux

/-! The packed step against `applyStep` on one step of seven further kinds. The masks, the output
and the number of pairs are compared; each step changes the state. In Case 4 the parameter has no
child left after the deletion, and in Case 5a the other argument is unpaired. -/

/-- Whether the masks, the output and the number of pairs of `P` are those of `S`. -/
def agrees {n : ℕ} (P : PackedState) (S : State n) : Bool :=
  P.params == maskOf S.params && P.aux == maskOf S.aux && P.gates == maskOf S.gates &&
    P.out == litCode S.out && P.pairs.length == S.pairs.card

/-- `g₀ = x₀ ⊕ x₁` (name `3`) and `g₁ = g₀ ∧ x₂` (name `4`). -/
def xorAndCircuit : Circuit (fullSignature 2 Bool) 3 1 :=
  let p1 := (Program.empty : Program (fullSignature 2 Bool) 3 0).gate ⟨FullOp.fn fun xs =>
    xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  ⟨p2, fun _ => Wire.gate ⟨1, by decide⟩⟩

/-- `g₀ = x₀ ∧ x₂` (name `3`) and `g₁ = x₁ ∨ g₀` (name `4`). -/
def andOrCircuit : Circuit (fullSignature 2 Bool) 3 1 :=
  let p1 := (Program.empty : Program (fullSignature 2 Bool) 3 0).gate ⟨FullOp.fn fun xs =>
    xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 || xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨1, by decide⟩ else Wire.gate ⟨0, by decide⟩⟩
  ⟨p2, fun _ => Wire.gate ⟨1, by decide⟩⟩

-- `(D4)`: unit deletion of `x₀` through the equation `0` of the moved state.
#guard agrees (pApplyStep 4 22 xorP₁ (.deleteUnitParam 0 0))
  (applyStep xorS₁ (.deleteUnitParam 0 0))
#guard (pApplyStep 4 22 xorP₁ (.deleteUnitParam 0 0)).params != xorP₁.params

-- Case 2: `x₂` is paired with `x₀` and has no child, so its partner is fixed.
#guard agrees (pApplyStep 4 22 (xorP.addPair (pairCode ⟨2, false, 0, false⟩)) (.degeneratePair 2))
  (applyStep ((initialState xor3Circuit).addPair ⟨2, false, 0, false⟩) (.degeneratePair 2))
#guard (pApplyStep 4 22 (xorP.addPair (pairCode ⟨2, false, 0, false⟩)) (.degeneratePair 2)).params
  != xorP.params

-- Case 3: the members `x₀`, `x₁` of the pair share the gate `3`.
#guard agrees (pApplyStep 4 22 xorPp (.partnersShareChild 0))
  (applyStep xorSp (.partnersShareChild 0))
#guard (pApplyStep 4 22 xorPp (.partnersShareChild 0)).gates == 0

-- Case 4: on the moved state with the pair `(x₀, x₁)`, both members occur in the equation `0`.
#guard agrees (pApplyStep 4 22 (xorP₁.addPair (pairCode ⟨0, false, 1, true⟩)) (.pairInSystem 0))
  (applyStep (xorS₁.addPair ⟨0, false, 1, true⟩) (.pairInSystem 0))
#guard (pApplyStep 4 22 (xorP₁.addPair (pairCode ⟨0, false, 1, true⟩)) (.pairInSystem 0)).params
  != xorP₁.params

-- Case 5a: in `andOrCircuit` with the pair `(x₀, x₁)`, the gate `3` reads `x₀` and `x₂`, and the
-- partner `x₁` has the child `4`.
#guard agrees
  (pApplyStep (nameBound andOrCircuit) (eqnBound andOrCircuit)
    ((initialPacked andOrCircuit).addPair (pairCode ⟨0, false, 1, false⟩)) (.andOnPair 3 0))
  (applyStep ((initialState andOrCircuit).addPair ⟨0, false, 1, false⟩) (.andOnPair 3 0))
#guard (pApplyStep (nameBound andOrCircuit) (eqnBound andOrCircuit)
  ((initialPacked andOrCircuit).addPair (pairCode ⟨0, false, 1, false⟩))
  (.andOnPair 3 0)).gates == 0

-- The swap of an auxiliary argument: in `xorAndCircuit` after moving the gate `3`, the gate `4`
-- reads the auxiliary variable `x₃`, which is swapped with a parameter.
#guard agrees
  (pApplyStep (nameBound xorAndCircuit) (eqnBound xorAndCircuit)
    (pApplyStep (nameBound xorAndCircuit) (eqnBound xorAndCircuit) (initialPacked xorAndCircuit)
      (.moveAffine 3)) (.swapAuxIn 4))
  (applyStep (applyStep (initialState xorAndCircuit) (.moveAffine 3)) (.swapAuxIn 4))
#guard (pApplyStep (nameBound xorAndCircuit) (eqnBound xorAndCircuit)
  (pApplyStep (nameBound xorAndCircuit) (eqnBound xorAndCircuit) (initialPacked xorAndCircuit)
    (.moveAffine 3)) (.swapAuxIn 4)).aux != 8

-- Pair creation on the gate `2` of `degCircuit`, read by the gate `3`.
#guard agrees (pApplyStep 4 22 degP (.pairCreation 2))
  (applyStep (initialState degCircuit) (.pairCreation 2))
#guard (pApplyStep 4 22 degP (.pairCreation 2)).pairs == [pairCode ⟨0, false, 1, false⟩]

/-- The names read by a constant and by a node literal, fixing a parameter and deleting a gate as
a constant (module clients of `forall_reads_const`, `forall_reads_node`, `Bounded.fixConst`,
`Rep.deleteGate_const` and `mem_children_of_getChildren_eq_cons`). -/
example {n N E t G p w : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) (hB : Bounded N S)
    (ht : t < N) (hG : G < N) (c : Bool) {H : ℕ ⊕ ℕ} {l : List (ℕ ⊕ ℕ)}
    (hl : getChildren S p = H :: l) :
    (∀ y, (Lit.const c).Reads y → y < N) ∧ (∀ y, (⟨.node t, c⟩ : Lit).Reads y → y < N) ∧
      Bounded N (S.fixConst w c) ∧
      Rep N E (P.deleteGate N G c.toNat 0) (S.deleteGate G (Lit.const c)) ∧ H ∈ S.children p :=
  ⟨forall_reads_const c, forall_reads_node (p := (· < N)) ht c, hB.fixConst w c,
    h.deleteGate_const hB hG c, mem_children_of_getChildren_eq_cons hl⟩

/-- Encodings of the primitive operations (module clients of `maskOf_erase`, `maskOf_insert`,
`absorbNeg_ttOf`, `absorbNeg_zero`, `absorbNeg_lt`, `swapLo_lt`, `swapHi_lt`, `argCode_eq_node`,
`substRow_rowOf`, `rowLt_substRow`, `substOut_litCode`, `litWordOf_eq`, `affWord_rowOf`,
`testBit_eqnWord` and `substWord_eqnWord`). -/
example (s : Finset ℕ) (i N v J : ℕ) (op : Bool → Bool → Bool) (g : Gate)
    (ℓ o : Lit) (hℓ : ∀ y, ℓ.Reads y → y < N) (hv : v < N) (hJ : J < N)
    (hl : argCode g.left < N + 2) (hr : argCode g.right < N + 2) {r : GateRow} (hrN : RowLt N r)
    (hla : argCode ℓ.arg < N + 2) (e : Equation) (he : ∀ j ∈ e.terms, j < N) (alive : Bool) :
    maskOf (s.erase i) = clearBit (maskOf s) i ∧ maskOf (insert i s) = setBit (maskOf s) i ∧
      absorbNeg (ttOf op) i J = ttOf (fun a b => op (a ^^ i.testBit 0) (b ^^ J.testBit 0)) ∧
      absorbNeg 0 i J = 0 ∧
      absorbNeg (ttOf op) i J < 16 ∧ swapLo (ttOf op) < 16 ∧ swapHi (ttOf op) < 16 ∧
      (argCode (.node v) = v + 2 ↔ Arg.node v = .node v) ∧
      substRow v (argCode ℓ.arg) ℓ.neg.toNat (rowOf g) = rowOf (g.subst v ℓ) ∧
      RowLt N (substRow v (argCode ℓ.arg) ℓ.neg.toNat r) ∧
      substOut v (argCode ℓ.arg) ℓ.neg.toNat (litCode o) = litCode (o.subst v ℓ) ∧
      litWordOf N (argCode ℓ.arg) ℓ.neg.toNat = litWord N ℓ ∧
      affWord N (rowOf g) J = eqnWord N (affEqn g J) true ∧
      (eqnWord N e alive).testBit N = e.rhs ∧
      substWord v (litWord N ℓ) (eqnWord N e alive) = eqnWord N (e.subst v ℓ) alive :=
  ⟨maskOf_erase s i, maskOf_insert s i, absorbNeg_ttOf op i J, absorbNeg_zero i J,
    absorbNeg_lt (ttOf_lt op) i J, swapLo_lt _ (ttOf_lt op), swapHi_lt _ (ttOf_lt op),
    argCode_eq_node, substRow_rowOf g v ℓ, rowLt_substRow hrN hla, substOut_litCode v ℓ o,
    litWordOf_eq hℓ, affWord_rowOf hJ hl hr, by rw [testBit_eqnWord]; simp,
    substWord_eqnWord hv hℓ he alive⟩

/-- Ranges of the literal rows and the rows of a substituted packed state (module clients of
`argWord_lt`, `litWordOf_lt`, `PackedState.getD_gateRows_subst` and
`PackedState.getD_eqnRows_subst`). -/
example {N a ln : ℕ} (v J e : ℕ) (ha : a < N + 2) (hln : ln ≤ 1) (P : PackedState) :
    argWord N a < 2 ^ (N + 1) ∧ litWordOf N a ln < 2 ^ (N + 1) ∧
      (P.subst N v a ln).gateRows.getD J ⟨0, 0, 0⟩ =
        substRow v a ln (P.gateRows.getD J ⟨0, 0, 0⟩) ∧
      (P.subst N v a ln).eqnRows.getD e 0 =
        substWord v (litWordOf N a ln) (P.eqnRows.getD e 0) :=
  ⟨argWord_lt ha, litWordOf_lt ha hln, PackedState.getD_gateRows_subst N v a ln J P,
    PackedState.getD_eqnRows_subst N v a ln e P⟩

/-- Boundedness is preserved by the state operations (module clients of `Bounded.deleteGate`,
`Bounded.restrict`, `Bounded.deleteEqn`, `Bounded.dropEqn`, `Bounded.dropTrivialEqn`,
`Bounded.swap`, `Bounded.addPair` and `Bounded.moveAffine`). -/
example {n N : ℕ} {S : State n} (hB : Bounded N S) (J x e v Q : ℕ) {ℓ : Lit}
    (hℓ : ∀ y, ℓ.Reads y → y < N) (P : Finset ZeroPair) (c : Bool) (T : Finset ℕ)
    (pr : ZeroPair) {K : ℕ} (hK : K ∈ S.gates) (hKN : K < N) :
    Bounded N (S.deleteGate J ℓ) ∧ Bounded N (S.restrict x ℓ P) ∧
      Bounded N (S.deleteEqn e v ℓ) ∧ Bounded N (S.dropEqn e v) ∧
      Bounded N (S.dropTrivialEqn e) ∧ Bounded N (S.swap x Q c T) ∧
      Bounded N (S.addPair pr) ∧ Bounded N (S.moveAffine K e) :=
  ⟨hB.deleteGate J hℓ, hB.restrict x hℓ P, hB.deleteEqn e v hℓ, hB.dropEqn e v,
    hB.dropTrivialEqn e, hB.swap x Q c T, hB.addPair pr, hB.moveAffine hK hKN e⟩

/-- Children are constraints, and partners are below `N` (module clients of
`elim_mem_of_mem_children` and `Rep.partner_lt`). -/
example {n N E : ℕ} {P : PackedState} {S : State n} (h : Rep N E P S) {f : BooleanFunction n}
    (hS : S.Valid f) {p : ℕ} {c : ℕ ⊕ ℕ} (hc : c ∈ S.children p) {pr : ZeroPair}
    (hpr : pr ∈ S.pairs) (x : ℕ) :
    c.elim (· ∈ S.gates) (· ∈ S.eqns) ∧ pr.partner x < N :=
  ⟨elim_mem_of_mem_children hc, h.partner_lt hS hpr x⟩

end CslibFrontierTests.Refuter4nPackedOps
