/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedOps
public meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedOps

/-!
# Tests for the packed operations of the `4n - 9d` refuter

`deleteGate` and `moveAffine` are run on two small circuits at the first step the refuter takes
there, and `restrictAvoid` on fixing a parameter of `xor3Circuit`; the touched masks, gate rows,
equation words and output are compared with the encodings of the state operations, and the rows of
the parameter map by evaluation. Dropping and the reparameterisation are checked on the moved
state, pair creation on the initial packed state, and restriction on a state with a pair.
-/

set_option linter.hashCommand false

public section

namespace CslibFrontierTests.Refuter4nPackedOps

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.AffineDisperser4n Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Algorithms.WordRAM.Refuter4n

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

/-! Restriction with a pair: after adding the pair `(x₀, x₁)` (record `(0, 3)`), fixing `x₀`
drops the record and fixing `x₂` keeps it, as `State.pairsAvoid` does. -/

/-- The initial state of `xor3Circuit` with the pair `⟨0, false, 1, true⟩`. -/
def xorSp : State 3 := (initialState xor3Circuit).addPair ⟨0, false, 1, true⟩

/-- The packed state with that pair. -/
def xorPp : PackedState := xorP.addPair (pairCode ⟨0, false, 1, true⟩)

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

end CslibFrontierTests.Refuter4nPackedOps
