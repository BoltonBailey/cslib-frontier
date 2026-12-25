/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# The succinct circuit value problem (`SuccinctCVP`)

An instance of the *succinct circuit value problem* (`Cslib.Complexity.SuccinctCVPInstance`)
is the library's formulation of succinct circuit value: it pairs a unary gate-index bit-width
`numBits` (describing an acyclic De Morgan Boolean circuit on `2 ^ numBits` gates numbered
`0, …, 2 ^ numBits - 1`) with a compact De Morgan circuit code having `numBits` input wires and
`3 + 2 * numBits` output wires. On the `numBits`-bit low-bit-first encoding of a gate index
`i < 2 ^ numBits`, a single evaluation query emits a 3-bit low-bit-first operation tag decoded via
`Cslib.Complexity.SuccinctCVPInstance.decodeOp` (`0` = `false`, `1` = `true`, `2` = `not`,
`3` = `and`, `4` = `or`, matching `Cslib.Circuits.Boolean.Op.toNat`), followed by two
`numBits`-bit low-bit-first predecessor gate indices `pred1` and `pred2`. Unlike Papadimitriou's
classical encoding [Papadimitriou94, §20.1, pp. 493–494], which uses a neighbor selector and
bounded successor degree, this formulation returns the gate tag and both predecessors in one
query, allows unrestricted fan-out, and uses a unary width `numBits`, strict topological gate
order (`pred < i`), and a fixed final output gate `2 ^ numBits - 1` (exact equivalence with the
textbook encoding is reserved for an explicit encoding bridge and dedicated primary-source review).

An instance is well formed (`Cslib.Complexity.SuccinctCVPInstance.WellFormed`) when `code`
decodes via `Cslib.Circuits.Circuit.ofCode` to a typed De Morgan circuit with arity `numBits`
and `3 + 2 * numBits` outputs (`codeValid`) and every gate `i < 2 ^ numBits` has a valid tag `< 5`
and active predecessor indices `< i` (`gateValid`). Well-formed instances expand to a zero-input
single-output De Morgan circuit (`Cslib.Complexity.SuccinctCVPInstance.toCircuit`) whose output
agrees with bottom-up evaluation (`Cslib.Circuits.Boolean.evalOutput`).

`Cslib.Complexity.SuccinctCVP` lies in `E` (`Cslib.Complexity.SuccinctCVP.mem_E`), and hence in
`EXP` (`Cslib.Complexity.SuccinctCVP.mem_EXP`), by unary padding to `2 ^ numBits` and evaluating
the expanded gate list via `Cslib.Circuits.Boolean.computableInPolyTime_evalOutput`. `EXP`-hardness
and `EXP`-completeness are proved in
`CslibFrontier/Computability/Complexity/Problems/SuccinctCircuitValue/Completeness.lean`,
contrasting the classical result of [Papadimitriou94, §20.1, Corollary 2, p. 495]. Background on
succinct circuit representations of graphs and their complexity appears in [GalperinWigderson1983]
and [PapadimitriouYannakakis1986], and [BalcazarLozanoToran1992, §3] treats succinct encodings of
arbitrary words and a general conversion lemma.

## Main definitions

* `Cslib.Complexity.SuccinctCVPInstance`, `Cslib.Complexity.encSuccinctCVP`: succinct circuit value
  instances and their binary encoding (`numBits` in unary, `code` via `Boolean.encCode`).
* `Cslib.Complexity.SuccinctCVPInstance.decodeOp`, `.gateBits`, `.gateOpTag`, `.gatePred1`,
  `.gatePred2`, `.gateOp`, `.gateArgs`, `.gateValid`: per-gate decoding and local acyclicity check.
* `Cslib.Complexity.SuccinctCVPInstance.codeValid`, `.WellFormed`, `.wellFormed`: syntactic
  circuit check and full DAG well-formedness.
* `Cslib.Complexity.SuccinctCVPInstance.expandGates`, `.toCircuit`: explicit expansion to a
  zero-input De Morgan circuit.
* `Cslib.Complexity.SuccinctCVP`: the succinct circuit value decision problem.

## Main results

* `Cslib.Complexity.SuccinctCVPInstance.codeValid_eq_true_iff`: syntactic check matches typed
  circuit existence.
* `Cslib.Complexity.SuccinctCVPInstance.toCircuit_eval`: evaluation of the expanded typed circuit
  agrees with `Cslib.Circuits.Boolean.evalOutput` on `expandGates`.
* `Cslib.Complexity.SuccinctCVP.mem_E`, `Cslib.Complexity.SuccinctCVP.mem_EXP`: membership in `E`
  and `EXP`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [J. L. Balcázar, A. Lozano, and J. Torán, *The Complexity of Algorithmic Problems on Succinct
  Instances*, Section 3][BalcazarLozanoToran1992]
* [H. Galperin, A. Wigderson, *Succinct Representations of Graphs*][GalperinWigderson1983]
* [C. H. Papadimitriou, *Computational Complexity*, Section 20.1, Corollary 2,
  pp. 493–495][Papadimitriou94]
* [C. H. Papadimitriou and M. Yannakakis, *A Note on Succinct Representations of
  Graphs*][PapadimitriouYannakakis1986]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### 1. Instances, encoding, and gate decoding -/

/-- Library formulation of a succinct circuit value instance: a unary gate-index bit-width
`numBits` (describing an acyclic De Morgan circuit on `2 ^ numBits` gates) and a raw De Morgan
circuit `code` mapping each `numBits`-bit gate index in one query to a 3-bit operation tag and two
`numBits`-bit predecessor indices, with unrestricted fan-out, strict topological order, and fixed
final output gate `2 ^ numBits - 1` (contrasting the neighbor-selector, bounded-successor-degree
encoding of [Papadimitriou94, §20.1, pp. 493–494]). -/
@[ext]
structure SuccinctCVPInstance where
  /-- Bit-width of gate indices; the expanded circuit has `2 ^ numBits` gates. -/
  numBits : ℕ
  /-- Raw De Morgan circuit code describing each gate from its `numBits`-bit index. -/
  code : List (Boolean.Op × List ℕ) × List ℕ
  deriving DecidableEq

/-- Canonical binary encoding of `SuccinctCVPInstance`: `numBits` in unary (`encUnary`) followed by
`code` via `Boolean.encCode`. -/
enc_structure encSuccinctCVP : SuccinctCVPInstance where
  numBits : encUnary,
  code : Boolean.encCode

attribute [fun_prop] encSuccinctCVP_numBits_polyTime
  encSuccinctCVP_code_polyTime
  encSuccinctCVP_mk_polyTime

namespace SuccinctCVPInstance

/-- Decode a 3-bit operation tag into a De Morgan gate operation, inverting `Boolean.Op.toNat`. -/
@[expose] def decodeOp : ℕ → Option Boolean.Op
  | 0 => some (.const false)
  | 1 => some (.const true)
  | 2 => some .not
  | 3 => some .and
  | 4 => some .or
  | _ => none

/-- Decoding `op.toNat` recovers `op`. -/
@[simp] theorem decodeOp_toNat (op : Boolean.Op) : decodeOp op.toNat = some op := by
  cases op with
  | const v => cases v <;> rfl
  | not | and | or => rfl

/-- Raw output bits produced by the succinct circuit on the `numBits`-bit gate index `i`. -/
@[expose] def gateBits (x : SuccinctCVPInstance) (i : ℕ) : List Bool :=
  evalCircuitOutputs x.code (BitString.lowBits x.numBits i)

/-- The 3-bit operation tag emitted for gate `i`. -/
@[expose] def gateOpTag (x : SuccinctCVPInstance) (i : ℕ) : ℕ :=
  ofBits ((x.gateBits i).take 3)

/-- The first `numBits`-bit predecessor index emitted for gate `i`. -/
@[expose] def gatePred1 (x : SuccinctCVPInstance) (i : ℕ) : ℕ :=
  ofBits (((x.gateBits i).drop 3).take x.numBits)

/-- The second `numBits`-bit predecessor index emitted for gate `i`. -/
@[expose] def gatePred2 (x : SuccinctCVPInstance) (i : ℕ) : ℕ :=
  ofBits (((x.gateBits i).drop (3 + x.numBits)).take x.numBits)

/-- The De Morgan operation of gate `i`, defaulting to `.const false` on invalid tags. -/
@[expose] def gateOp (x : SuccinctCVPInstance) (i : ℕ) : Boolean.Op :=
  (decodeOp (x.gateOpTag i)).getD (.const false)

/-- The argument wire list of gate `i`, matching the arity of `x.gateOp i`. -/
@[expose] def gateArgs (x : SuccinctCVPInstance) (i : ℕ) : List ℕ :=
  match x.gateOp i with
  | .const _ => []
  | .not => [x.gatePred1 i]
  | .and | .or => [x.gatePred1 i, x.gatePred2 i]

/-- Local validity of gate `i`: the operation tag is valid (`< 5`) and every active predecessor
index is strictly smaller than `i`. -/
@[expose] def gateValid (x : SuccinctCVPInstance) (i : ℕ) : Bool :=
  match decodeOp (x.gateOpTag i) with
  | none => false
  | some (.const _) => true
  | some .not => decide (x.gatePred1 i < i)
  | some .and | some .or => decide (x.gatePred1 i < i) && decide (x.gatePred2 i < i)

/-- Length of `gateArgs` always equals the arity of `gateOp`. -/
theorem length_gateArgs (x : SuccinctCVPInstance) (i : ℕ) :
    (x.gateArgs i).length = Boolean.signature.Arity (x.gateOp i) := by
  unfold gateArgs
  cases x.gateOp i <;> rfl

/-- When `gateValid x i = true`, every argument wire of gate `i` is strictly less than `i`. -/
theorem lt_of_mem_gateArgs {x : SuccinctCVPInstance} {i w : ℕ}
    (hv : x.gateValid i = true) (hw : w ∈ x.gateArgs i) : w < i := by
  unfold gateValid at hv
  unfold gateArgs gateOp at hw
  cases h : decodeOp (x.gateOpTag i) with
  | none => simp [h] at hv
  | some op =>
    cases op with
    | const _ => simp [h] at hw
    | not =>
      simp only [h, Option.getD_some, List.mem_singleton, decide_eq_true_eq] at hv hw
      exact hw ▸ hv
    | and | or =>
      simp only [h, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true,
        decide_eq_true_eq] at hv hw
      exact hw.elim (· ▸ hv.1) (· ▸ hv.2)

/-- Syntactic validity of the succinct circuit code: it decodes via `Circuit.ofCode` to a typed
De Morgan circuit with `x.numBits` inputs and `3 + 2 * x.numBits` outputs. -/
@[expose] def codeValid (x : SuccinctCVPInstance) : Bool :=
  (Circuit.ofCode (σ := Boolean.signature) x.numBits (3 + 2 * x.numBits) x.code).isSome

/-- `codeValid` holds iff `x.code` is the serialized code of a typed succinct description
circuit. -/
theorem codeValid_eq_true_iff (x : SuccinctCVPInstance) :
    x.codeValid = true ↔
      ∃ c : Circuit Boolean.signature x.numBits (3 + 2 * x.numBits), c.code = x.code := by
  constructor
  · intro h
    exact ⟨_, Circuit.code_of_ofCode_eq_some (Option.some_get h).symm⟩
  · rintro ⟨c, hc⟩
    rw [codeValid, ← hc, Circuit.ofCode_code]
    rfl

/-- Full DAG well-formedness: the succinct circuit is syntactically valid and every gate
`i < 2 ^ x.numBits` has a valid operation tag and strictly earlier predecessor wires. -/
@[expose] def WellFormed (x : SuccinctCVPInstance) : Prop :=
  x.codeValid = true ∧ ∀ i < 2 ^ x.numBits, x.gateValid i = true

/-- Boolean decision procedure for `WellFormed`. -/
@[expose] def wellFormed (x : SuccinctCVPInstance) : Bool :=
  x.codeValid && (List.range (2 ^ x.numBits)).all x.gateValid

/-- `wellFormed` decides `WellFormed`. -/
theorem wellFormed_eq_true_iff (x : SuccinctCVPInstance) :
    x.wellFormed = true ↔ x.WellFormed := by
  simp [wellFormed, WellFormed]

instance (x : SuccinctCVPInstance) : Decidable x.WellFormed :=
  decidable_of_iff (x.wellFormed = true) x.wellFormed_eq_true_iff

/-! ### 2. Explicit circuit expansion and evaluation -/

/-- The expanded list of `2 ^ x.numBits` De Morgan gates described by `x`. -/
@[expose] def expandGates (x : SuccinctCVPInstance) : List (Boolean.Op × List ℕ) :=
  (List.range (2 ^ x.numBits)).map fun i => (x.gateOp i, x.gateArgs i)

/-- The expanded gate list of a well-formed instance is a valid zero-input De Morgan program. -/
theorem isCodeFrom_expandGates {x : SuccinctCVPInstance}
    (hv : ∀ i < 2 ^ x.numBits, x.gateValid i = true) :
    Program.IsCodeFrom Boolean.signature 0 0 x.expandGates := by
  refine Program.isCodeFrom_of_getElem fun i hi => ?_
  simp only [expandGates, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range, Nat.zero_add] at hi ⊢
  exact ⟨x.length_gateArgs i, fun w hw => lt_of_mem_gateArgs (hv i hi) hw⟩

/-- A well-formed instance expands to a valid zero-input single-output De Morgan circuit whose
output wire is the final gate `2 ^ x.numBits - 1`. -/
theorem isSome_ofCode_expandGates {x : SuccinctCVPInstance} (hx : x.WellFormed) :
    (Circuit.ofCode (σ := Boolean.signature) 0 1
      (x.expandGates, [2 ^ x.numBits - 1])).isSome = true := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_expandGates hx.2, rfl, ?_⟩
  simp only [expandGates, List.mem_singleton, List.length_map, List.length_range, Nat.zero_add,
    forall_eq]
  exact Nat.sub_lt (Nat.two_pow_pos x.numBits) (by decide)

/-- The exponentially sized zero-input De Morgan circuit expanded from a well-formed succinct
instance, with output wire `2 ^ x.numBits - 1`. -/
@[expose] def toCircuit (x : SuccinctCVPInstance) (hx : x.WellFormed) :
    Circuit Boolean.signature 0 1 :=
  (Circuit.ofCode 0 1 (x.expandGates, [2 ^ x.numBits - 1])).get (x.isSome_ofCode_expandGates hx)

/-- The serialized code of `x.toCircuit hx` is `(x.expandGates, [2 ^ x.numBits - 1])`. -/
theorem code_toCircuit (x : SuccinctCVPInstance) (hx : x.WellFormed) :
    (x.toCircuit hx).code = (x.expandGates, [2 ^ x.numBits - 1]) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- Evaluating the expanded circuit `x.toCircuit hx` agrees with
`Boolean.evalOutput [] x.expandGates (2 ^ x.numBits - 1)`. -/
theorem toCircuit_eval (x : SuccinctCVPInstance) (hx : x.WellFormed) :
    (x.toCircuit hx).eval Boolean.interpretation Fin.elim0 0 =
      Boolean.evalOutput [] x.expandGates (2 ^ x.numBits - 1) := by
  rw [Circuit.eval_eq_evalOutput]
  have hout : ((x.toCircuit hx).outputs 0).toNat = 2 ^ x.numBits - 1 := by
    simpa [Circuit.code] using congrArg (fun p => p.2.headD 0) (x.code_toCircuit hx)
  rw [hout, x.code_toCircuit hx, List.ofFn_zero]

end SuccinctCVPInstance

/-- **The succinct circuit value problem (`SuccinctCVP`)**: well-formed succinct descriptions of
acyclic De Morgan circuits on `2 ^ numBits` gates whose output gate `2 ^ numBits - 1` evaluates to
`true` under `Boolean.evalOutput`. -/
@[expose] def SuccinctCVP : Set SuccinctCVPInstance :=
  {x | x.WellFormed ∧ Boolean.evalOutput [] x.expandGates (2 ^ x.numBits - 1) = true}

/-- Membership in `SuccinctCVP` is equivalent to well-formedness together with the expanded circuit
evaluating to `true`. -/
theorem mem_SuccinctCVP_iff_toCircuit {x : SuccinctCVPInstance} :
    x ∈ SuccinctCVP ↔
      ∃ hx : x.WellFormed, (x.toCircuit hx).eval Boolean.interpretation Fin.elim0 0 = true := by
  simp only [SuccinctCVP, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx, he⟩ => ⟨hx, (x.toCircuit_eval hx).trans he⟩,
    fun ⟨hx, he⟩ => ⟨hx, (x.toCircuit_eval hx).symm.trans he⟩⟩

instance (x : SuccinctCVPInstance) : Decidable (x ∈ SuccinctCVP) :=
  inferInstanceAs
    (Decidable (x.WellFormed ∧ Boolean.evalOutput [] x.expandGates (2 ^ x.numBits - 1) = true))

/-! ### 3. Membership in `E` and `EXP` via bottom-up evaluation -/

namespace SuccinctCVP

open ComputableInPolyTime

private def decidePadded (p : SuccinctCVPInstance × ℕ) : Bool :=
  p.1.codeValid && (List.range p.2).all p.1.gateValid &&
    Boolean.evalOutput [] ((List.range p.2).map fun i => (p.1.gateOp i, p.1.gateArgs i))
      (p.2 - 1)

private theorem decidePadded_two_pow_eq_true_iff (x : SuccinctCVPInstance) :
    decidePadded (x, 2 ^ x.numBits) = true ↔ x ∈ SuccinctCVP := by
  simp only [decidePadded, SuccinctCVP, SuccinctCVPInstance.WellFormed,
    SuccinctCVPInstance.expandGates, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Set.mem_ofPred_eq, and_assoc]

@[fun_prop]
private theorem computableInPolyTime_gateBits :
    ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => p.1.gateBits p.2)
      (encProd encSuccinctCVP encUnary) encBits :=
  computableInPolyTime_evalCircuitOutputs (by polytime) (by polytime)

@[fun_prop]
private theorem computableInPolyTime_gateOpTag :
    ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => p.1.gateOpTag p.2)
      (encProd encSuccinctCVP encUnary) encNat :=
  Decoder.nat.computableInPolyTime.comp
    (bitsTakeWithInput computableInPolyTime_gateBits (by polytime))

@[fun_prop]
private theorem computableInPolyTime_gatePred1 :
    ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => p.1.gatePred1 p.2)
      (encProd encSuccinctCVP encUnary) encNat :=
  Decoder.nat.computableInPolyTime.comp
    (bitsTakeWithInput (bitsDropWithInput computableInPolyTime_gateBits (by polytime))
      (by polytime))

@[fun_prop]
private theorem computableInPolyTime_gatePred2 :
    ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => p.1.gatePred2 p.2)
      (encProd encSuccinctCVP encUnary) encNat :=
  Decoder.nat.computableInPolyTime.comp
    (bitsTakeWithInput (bitsDropWithInput computableInPolyTime_gateBits (by polytime))
      (by polytime))

@[fun_prop]
private theorem computableInPolyTime_gateValid :
    ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => p.1.gateValid p.2)
      (encProd encSuccinctCVP encUnary) encBool := by
  have hi : ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => p.2)
      (encProd encSuccinctCVP encUnary) encNat := unary_to_binary.comp (by polytime)
  have h : ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ =>
      if p.1.gateOpTag p.2 < 2 then true
      else if p.1.gateOpTag p.2 = 2 then decide (p.1.gatePred1 p.2 < p.2)
      else if p.1.gateOpTag p.2 < 5 then
        decide (p.1.gatePred1 p.2 < p.2) && decide (p.1.gatePred2 p.2 < p.2)
      else false) (encProd encSuccinctCVP encUnary) encBool := by polytime
  refine h.of_enc_eq fun p => congrArg encBool ?_
  unfold SuccinctCVPInstance.gateValid
  rcases p.1.gateOpTag p.2 with _ | _ | _ | _ | _ | n <;> simp [SuccinctCVPInstance.decodeOp]

private theorem computableInPolyTime_gate :
    ComputableInPolyTime
      (fun p : SuccinctCVPInstance × ℕ => (p.1.gateOp p.2, p.1.gateArgs p.2))
      (encProd encSuccinctCVP encUnary) Boolean.encGate := by
  have ht := computableInPolyTime_gateOpTag
  have hp1 := computableInPolyTime_gatePred1
  have hp2 := computableInPolyTime_gatePred2
  have h : ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ =>
      let t := p.1.gateOpTag p.2
      let p₁ := p.1.gatePred1 p.2
      let p₂ := p.1.gatePred2 p.2
      if t = 1 then (Boolean.Op.const true, ([] : List ℕ))
      else if t = 2 then (.not, [p₁])
      else if t = 3 then (.and, [p₁, p₂])
      else if t = 4 then (.or, [p₁, p₂])
      else (.const false, []))
      (encProd encSuccinctCVP encUnary) Boolean.encGate := by polytime
  refine h.of_enc_eq fun p => congrArg Boolean.encGate ?_
  unfold SuccinctCVPInstance.gateArgs SuccinctCVPInstance.gateOp
  generalize p.1.gateOpTag p.2 = t
  rcases t with _ | _ | _ | _ | _ | n <;> simp [SuccinctCVPInstance.decodeOp]

@[fun_prop]
private theorem computableInPolyTime_codeValid :
    ComputableInPolyTime SuccinctCVPInstance.codeValid encSuccinctCVP encBool :=
  Circuits.computableInPolyTime_isSome_ofCode (of_finite Boolean.signature.Arity)
    (by polytime : ComputableInPolyTime SuccinctCVPInstance.numBits encSuccinctCVP encUnary)
    (unary_add' (const 3) (unary_mul' (const 2) (by polytime)))
    (by polytime : ComputableInPolyTime SuccinctCVPInstance.code encSuccinctCVP Boolean.encCode)

private theorem computableInPolyTime_decidePadded :
    ComputableInPolyTime decidePadded (encProd encSuccinctCVP encUnary) encBool := by
  have hproj : ComputableInPolyTime (fun q : (SuccinctCVPInstance × ℕ) × ℕ => (q.1.1, q.2))
      (encProd (encProd encSuccinctCVP encUnary) encUnary) (encProd encSuccinctCVP encUnary) :=
    ((fst encSuccinctCVP encUnary).comp (fst _ _)).prod (snd _ _)
  have hrange : ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ => List.range p.2)
      (encProd encSuccinctCVP encUnary) (encList encUnary) :=
    range.comp' (snd encSuccinctCVP encUnary)
  have hgate : ComputableInPolyTime
      (fun q : (SuccinctCVPInstance × ℕ) × ℕ => (q.1.1.gateOp q.2, q.1.1.gateArgs q.2))
      (encProd (encProd encSuccinctCVP encUnary) encUnary) Boolean.encGate :=
    (computableInPolyTime_gate.comp' hproj).of_enc_eq fun _ => rfl
  have hvalid : ComputableInPolyTime
      (fun q : (SuccinctCVPInstance × ℕ) × ℕ => q.1.1.gateValid q.2)
      (encProd (encProd encSuccinctCVP encUnary) encUnary) encBool :=
    (computableInPolyTime_gateValid.comp' hproj).of_enc_eq fun _ => rfl
  have hexp : ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ =>
      (List.range p.2).map fun i => (p.1.gateOp i, p.1.gateArgs i))
      (encProd encSuccinctCVP encUnary) (encList Boolean.encGate) :=
    mapWithInput hrange hgate
  have hall : ComputableInPolyTime
      (fun p : SuccinctCVPInstance × ℕ => (List.range p.2).all p.1.gateValid)
      (encProd encSuccinctCVP encUnary) encBool :=
    allWithInput hrange hvalid
  have hout : ComputableInPolyTime (fun p : SuccinctCVPInstance × ℕ =>
      Boolean.evalOutput []
        ((List.range p.2).map fun i => (p.1.gateOp i, p.1.gateArgs i)) (p.2 - 1))
      (encProd encSuccinctCVP encUnary) encBool :=
    Boolean.computableInPolyTime_evalOutput (const []) hexp
      (unary_to_binary.comp' (unary_sub.comp' ((snd encSuccinctCVP encUnary).prod (const 1))))
  exact ((computableInPolyTime_codeValid.comp' (fst encSuccinctCVP encUnary)).bool_and'
    hall).bool_and' hout

/-- **`SuccinctCVP` belongs to `E`**: padding with `2 ^ numBits` in unary and evaluating all
`2 ^ numBits` gates bottom-up via `Boolean.evalOutput` runs in time
`2 ^ O(|encSuccinctCVP x|)`. -/
theorem mem_E : SuccinctCVP ∈ E encSuccinctCVP := by
  obtain ⟨C, D, h⟩ := computableInPolyTime_decidePadded.exists_computableInO_pad
    (encSuccinctCVP_numBits_polyTime id')
  have hset : SuccinctCVP = {x | decidePadded (x, 2 ^ x.numBits) = true} :=
    Set.ext fun x => (decidePadded_two_pow_eq_true_iff x).symm
  rw [hset]
  refine mem_E_iff.2 ⟨2 * D, DTIME_mono_of_le_mul_add (C := C) (fun _ => le_rfl)
    (setOf_mem_DTIME_of_computableInO (t := fun n => C * 2 ^ (2 * D * n) + C) h fun x => ?_)⟩
  have hnum : x.numBits ≤ (encSuccinctCVP x).length := by
    have h1 := length_le_encProd_left encUnary Boolean.encCode (x.numBits, x.code)
    exact (by simpa only [encUnary_apply, List.length_replicate] using h1 :
      x.numBits ≤ (encProd encUnary Boolean.encCode (x.numBits, x.code)).length)
  calc C * 2 ^ (D * x.numBits) * ((encSuccinctCVP x).length + 1) ^ D
      ≤ C * 2 ^ (D * (encSuccinctCVP x).length) * (2 ^ (encSuccinctCVP x).length) ^ D := by
        gcongr
        exact Nat.lt_two_pow_self
    _ = C * 2 ^ (2 * D * (encSuccinctCVP x).length) := by ring
    _ ≤ _ := Nat.le_add_right _ _

/-- **`SuccinctCVP` belongs to `EXP`**, as `E ⊆ EXP`. -/
theorem mem_EXP : SuccinctCVP ∈ EXP encSuccinctCVP :=
  E_subset_EXP mem_E

end SuccinctCVP

end Cslib.Complexity
