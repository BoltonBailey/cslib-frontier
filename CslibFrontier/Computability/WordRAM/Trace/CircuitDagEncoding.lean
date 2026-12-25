/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPredSearch
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.SubstExprPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugFamily
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagClockBuilders
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Compact encodings of circuit DAGs over `AugFamily`

The register-trace compiler describes its circuit as a `Dag WireExpr SubstExpr AugFamily`, which
its polynomial-time machines build and query. This file fixes the encodings they work with. Node
indices and the key and value widths of a family are written in unary, and input, output and
member counts in binary, so the counts may be exponential in the length of the encoding. Wire and
substitution expressions use `eWireExpr` and `eSubstExpr`, and raw gate codes use `encCode`.

The form of `enc_inductive` that generates a case rule (`eT_elim_polyTime`) takes a bare type
name. `DagNode WireExpr SubstExpr AugFamily` is an applied type, and the parameterized form of the
command generates per-constructor matchers and projections but no case rule. So the node type is
encoded through the monomorphic mirror `AugNodeData`, and the case rule of `eAugNodeData` gives
`augNode_cases_polyTime`, case analysis on a computed node.

On the family side, the member code, the three closed-form prefix sums and `outputsAllGates` of
an `AugFamily` are polynomial-time. `AugFamily.inputMembers` falls back to `List.range m` when the
family parameters do not fit the input block, which is exponential in the binary input `m`.
`AugFamily.inputMembersBounded` returns `[]` there instead. It is polynomial-time, and it agrees
with `AugFamily.inputMembers` under `AugFamily.ValidBounds`.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eAugFamily`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eAugNode`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eAugDag`: the encodings of families, nodes and
  DAGs.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eDagCache`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eClockLeaves`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.ePrevResult`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.ePredStep`: the encodings of the size caches,
  clock leaves and search states that the compiler's polynomial-time machines carry.
* `Cslib.WordRAM.RegisterTrace.Compiler.AugFamily.ValidBounds`,
  `Cslib.WordRAM.RegisterTrace.Compiler.AugFamily.inputMembersBounded`: the parameters for which
  `AugFamily.inputMembers` is short, and the input-member query without its fallback.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.AugNodeFamOk`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.AllNodesFamOk`: the family conditions on a
  node, and on every node of a DAG, under a size cache and an output cap.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.augNode_cases_polyTime`: for a node computed
  under `eAugNode`, case analysis is polynomial-time when each branch is, as a function of the
  input and the constructor's fields under the encodings of `eAugNodeData`.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.augNode_comp_polyTime`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.augNode_append_polyTime`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.augNode_parallel_polyTime`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.augNode_wire_polyTime`: computed `.comp`,
  `.append`, `.parallel` and `.wire` nodes are polynomial-time under `eAugNode`.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.augFamily_memberCode_polyTime`: for a family
  computed under `eAugFamily` and a member index in binary, the member code is polynomial-time
  under `encCode`.
* `Cslib.WordRAM.RegisterTrace.Compiler.AugFamily.inputMembersBounded_eq` and
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.augFamily_inputMembersBounded_polyTime`: under
  `AugFamily.ValidBounds`, the bounded input-member query agrees with the `inputMembers` of the
  `DagCodeFamilyPrev` instance. For a family under `eAugFamily` and binary `n`, `m` and `w`, it is
  polynomial-time with output under `encList encNat`.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean

namespace AugFamily

/-- Family parameters for which `AugFamily.inputMembers fam n m` does not fall back to
`List.range m`: the `n` input wires fit in the records of the family, and for source seeds the
record count is nonzero and the `m` members exist. -/
@[expose] def ValidBounds : AugFamily → ℕ → ℕ → Prop
  | .broadcastSources count k width, n, m =>
    count ≠ 0 ∧ n ≤ count * (k + 1 + width) ∧ m ≤ width * count
  | .broadcastLinks count k width, n, _ => n ≤ count * (k + 1 + width)
  | .adjacentRow n' a w, n, _ => n ≤ n' * ((a + (w + w)) + 1)

/-- `AugFamily.inputMembers` with `[]` in place of the fallback `List.range m`. -/
@[expose] def inputMembersBounded : AugFamily → ℕ → ℕ → ℕ → List ℕ
  | .broadcastSources count k width, n, m, w =>
    let R := k + 1 + width
    if count = 0 ∨ count * R < n ∨ width * count < m then []
    else
      let r := w / R
      let off := w % R
      if off = k then (List.range width).map fun bit => r + count * bit
      else if k + 1 ≤ off then [r + count * (off - (k + 1))]
      else []
  | .broadcastLinks count k width, n, _, w =>
    let R := k + 1 + width
    if count * R < n then []
    else
      let r := w / R
      let off := w % R
      if off < k then [r, r + 1] else []
  | .adjacentRow n' a w, n, _, wire =>
    let R := (a + (w + w)) + 1
    if n' * R < n then []
    else
      let r := wire / R
      [r, r + 1]

/-- Under `AugFamily.ValidBounds`, the bounded query agrees with `DagCodeFamilyPrev.inputMembers`,
the input-member query of the `DagCodeFamilyPrev` instance. -/
theorem inputMembersBounded_eq {fam : AugFamily} {n m w : ℕ} (h : fam.ValidBounds n m) :
    fam.inputMembersBounded n m w = DagCodeFamilyPrev.inputMembers fam n m w := by
  cases fam <;> simp only [ValidBounds] at h <;>
    simp only [inputMembersBounded, DagCodeFamilyPrev.inputMembers, inputMembers] <;>
    split_ifs <;> first | rfl | omega

end AugFamily

namespace DagPolyTime

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Encodings -/

/-- Encoding of `AugFamily`: the record count `count` or `n` in binary, the widths `k`, `width`,
`a` and `w` in unary. -/
enc_inductive eAugFamily : AugFamily where
  | broadcastSources : encNat, encUnary, encUnary
  | broadcastLinks : encNat, encUnary, encUnary
  | adjacentRow : encNat, encUnary, encUnary

attribute [nolint defsWithUnderscore] eAugFamily_toSum eAugFamily_elim

/-- Monomorphic mirror of `DagNode WireExpr SubstExpr AugFamily`, so that `enc_inductive`
applies. -/
inductive AugNodeData where
  /-- Mirror of `DagNode.leaf`: an explicit code on `n` inputs. -/
  | leaf (n : ℕ) (code : List (Circuits.Boolean.Op × List ℕ) × List ℕ)
  /-- Mirror of `DagNode.gen`: member `t` of a family on `n` inputs. -/
  | gen (n : ℕ) (fam : AugFamily) (t : ℕ)
  /-- Mirror of `DagNode.comp`: node `d` after node `c`, where `c` has `n` inputs. -/
  | comp (n d c : ℕ)
  /-- Mirror of `DagNode.append`: nodes `c` and `d` on the same `n` inputs. -/
  | append (n c d : ℕ)
  /-- Mirror of `DagNode.replicate`: `k` copies of node `c` on `n` inputs each. -/
  | replicate (n k c : ℕ)
  /-- Mirror of `DagNode.parallel`: node `a` on `n` inputs beside node `b` on `p` inputs. -/
  | parallel (n p a b : ℕ)
  /-- Mirror of `DagNode.wire`: `m` outputs selected from `n` inputs by `f`. -/
  | wire (n m : ℕ) (f : WireExpr)
  /-- Mirror of `DagNode.subst`: `m` outputs, each an input among `n` or a shared constant. -/
  | subst (n m : ℕ) (ρ : SubstExpr)
  /-- Mirror of `DagNode.pi`: members `0, …, k - 1` of a family on the same `n` inputs. -/
  | pi (n k : ℕ) (fam : AugFamily)
  /-- Mirror of `DagNode.balanced`: members `0, …, k - 1` of a family on `n` inputs, combined by
  node `op` along a balanced tree, or node `unit` if `k = 0`. -/
  | balanced (n op unit k : ℕ) (fam : AugFamily)
  /-- Mirror of `DagNode.propagate`: the OR-propagation chain on `count + count` inputs. -/
  | propagate (count : ℕ)

/-- The mirror of a node. -/
@[expose] def augNodeToData : DagNode WireExpr SubstExpr AugFamily → AugNodeData
  | .leaf n cd => .leaf n cd
  | .gen n fam t => .gen n fam t
  | .comp n d c => .comp n d c
  | .append n c d => .append n c d
  | .replicate n k c => .replicate n k c
  | .parallel n p a b => .parallel n p a b
  | .wire n m f => .wire n m f
  | .subst n m ρ => .subst n m ρ
  | .pi n k fam => .pi n k fam
  | .balanced n op unit k fam => .balanced n op unit k fam
  | .propagate count => .propagate count

/-- Encoding of `AugNodeData`: the node indices `d`, `c`, `a`, `b`, `op` and `unit` in unary;
input, output, copy and member counts in binary. -/
enc_inductive eAugNodeData : AugNodeData where
  | leaf : encNat, encCode
  | gen : encNat, eAugFamily, encNat
  | comp : encNat, encUnary, encUnary
  | append : encNat, encUnary, encUnary
  | replicate : encNat, encNat, encUnary
  | parallel : encNat, encNat, encUnary, encUnary
  | wire : encNat, encNat, eWireExpr
  | subst : encNat, encNat, eSubstExpr
  | pi : encNat, encNat, eAugFamily
  | balanced : encNat, encUnary, encUnary, encNat, eAugFamily
  | propagate : encNat

attribute [nolint defsWithUnderscore] eAugNodeData_toSum eAugNodeData_elim

/-- Encoding of a circuit-DAG node through its mirror `AugNodeData`. -/
@[expose] def eAugNode : DagNode WireExpr SubstExpr AugFamily ↪ List Bool :=
  ⟨fun x => eAugNodeData (augNodeToData x), eAugNodeData.injective.comp fun x y h => by
    cases x <;> cases y <;> simp_all [augNodeToData]⟩

/-- Encoding of a circuit DAG: its node list under `eAugNode`, and its root index in unary. -/
enc_structure eAugDag : Dag WireExpr SubstExpr AugFamily where
  nodes : (encList eAugNode), root : encUnary

/-- Encoding of `DagCache`: three lists of binary counts. -/
enc_structure eDagCache : DagCache where
  sizes : (encList encNat), outputs : (encList encNat), arities : (encList encNat)

/-- Encoding of `ClockLeaves`: raw codes by `encCode`, the program length in unary, and the
program table in binary. -/
enc_structure eClockLeaves : ClockLeaves where
  addrCode : encCode, familyCode : encCode, aluCode : encCode, allInputsCode : encCode,
  selCode : encCode, cmpCode : encCode, emitCode : encCode, progLen : encUnary,
  opcodes : (encList encNat), argsA : (encList encNat), argsB : (encList encNat),
  argsC : (encList encNat)

/-- Encoding of `PrevResult`, with the index of a hit in binary. -/
enc_inductive ePrevResult : PrevResult where
  | hit : encNat
  | miss
  | unknown

attribute [nolint defsWithUnderscore] ePrevResult_toSum ePrevResult_elim

/-- Encoding of `PredStep`: the shift offset in binary, the node index in unary, and the optional
limit in binary. -/
enc_inductive ePredStep : PredStep where
  | shift : encNat
  | out : encUnary, (encOption encNat)

attribute [nolint defsWithUnderscore] ePredStep_toSum ePredStep_elim

/-! ### Nodes and DAGs -/

section Nodes

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- A node is computed once its mirror is. -/
theorem of_augNodeToData_polyTime {n : γ → DagNode WireExpr SubstExpr AugFamily}
    (hn : ComputableInPolyTime (fun x => augNodeToData (n x)) encIn eAugNodeData) :
    ComputableInPolyTime n encIn eAugNode :=
  hn.of_enc_eq fun _ => rfl

/-- A computed `.comp` node is polynomial-time, with its input count in binary and its two
child indices in unary. -/
theorem augNode_comp_polyTime {n d c : γ → ℕ} (hn : ComputableInPolyTime n encIn encNat)
    (hd : ComputableInPolyTime d encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => (DagNode.comp (n x) (d x) (c x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_comp_polyTime hn hd hc)

/-- A computed `.append` node is polynomial-time, with its input count in binary and its two
child indices in unary. -/
theorem augNode_append_polyTime {n c d : γ → ℕ} (hn : ComputableInPolyTime n encIn encNat)
    (hc : ComputableInPolyTime c encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => (DagNode.append (n x) (c x) (d x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_append_polyTime hn hc hd)

/-- A computed `.parallel` node is polynomial-time, with its two input counts in binary and its
two child indices in unary. -/
theorem augNode_parallel_polyTime {n p a b : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hp : ComputableInPolyTime p encIn encNat)
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => (DagNode.parallel (n x) (p x) (a x) (b x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_parallel_polyTime hn hp ha hb)

/-- A computed `.wire` node is polynomial-time, with its input and output counts in binary and
its wire expression under `eWireExpr`. -/
theorem augNode_wire_polyTime {n m : γ → ℕ} {f : γ → WireExpr}
    (hn : ComputableInPolyTime n encIn encNat) (hm : ComputableInPolyTime m encIn encNat)
    (hf : ComputableInPolyTime f encIn eWireExpr) :
    ComputableInPolyTime (fun x => (DagNode.wire (n x) (m x) (f x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_wire_polyTime hn hm hf)

/-- For a node computed under `eAugNode`, case analysis is polynomial-time when each branch is, as
a function of the input and the constructor's fields under the encodings of `eAugNodeData`. -/
theorem augNode_cases_polyTime {β : Type} {encOut : β ↪ List Bool}
    {node : γ → DagNode WireExpr SubstExpr AugFamily}
    {fLeaf : γ → ℕ → List (Circuits.Boolean.Op × List ℕ) × List ℕ → β}
    {fGen : γ → ℕ → AugFamily → ℕ → β}
    {fComp : γ → ℕ → ℕ → ℕ → β}
    {fAppend : γ → ℕ → ℕ → ℕ → β}
    {fReplicate : γ → ℕ → ℕ → ℕ → β}
    {fParallel : γ → ℕ → ℕ → ℕ → ℕ → β}
    {fWire : γ → ℕ → ℕ → WireExpr → β}
    {fSubst : γ → ℕ → ℕ → SubstExpr → β}
    {fPi : γ → ℕ → ℕ → AugFamily → β}
    {fBalanced : γ → ℕ → ℕ → ℕ → ℕ → AugFamily → β}
    {fPropagate : γ → ℕ → β}
    (hnode : ComputableInPolyTime node encIn eAugNode)
    (hLeaf : ComputableInPolyTime
      (fun p : γ × ℕ × (List (Circuits.Boolean.Op × List ℕ) × List ℕ) => fLeaf p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encNat encCode)) encOut)
    (hGen : ComputableInPolyTime (fun p : γ × ℕ × AugFamily × ℕ =>
      fGen p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd eAugFamily encNat))) encOut)
    (hComp : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ => fComp p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encUnary encUnary))) encOut)
    (hAppend : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ => fAppend p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encUnary encUnary))) encOut)
    (hReplicate : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ =>
      fReplicate p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encNat encUnary))) encOut)
    (hParallel : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × ℕ =>
      fParallel p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encIn (encProd encNat (encProd encNat (encProd encUnary encUnary)))) encOut)
    (hWire : ComputableInPolyTime (fun p : γ × ℕ × ℕ × WireExpr =>
      fWire p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encNat eWireExpr))) encOut)
    (hSubst : ComputableInPolyTime (fun p : γ × ℕ × ℕ × SubstExpr =>
      fSubst p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encNat eSubstExpr))) encOut)
    (hPi : ComputableInPolyTime (fun p : γ × ℕ × ℕ × AugFamily => fPi p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encNat eAugFamily))) encOut)
    (hBalanced : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × ℕ × AugFamily =>
      fBalanced p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encIn (encProd encNat (encProd encUnary (encProd encUnary
        (encProd encNat eAugFamily))))) encOut)
    (hPropagate : ComputableInPolyTime (fun p : γ × ℕ => fPropagate p.1 p.2)
      (encProd encIn encNat) encOut) :
    ComputableInPolyTime (fun x => DagNode.casesOn (node x)
      (fLeaf x) (fGen x) (fComp x) (fAppend x) (fReplicate x) (fParallel x)
      (fWire x) (fSubst x) (fPi x) (fBalanced x) (fPropagate x)) encIn encOut :=
  ((eAugNodeData_elim_polyTime hLeaf hGen hComp hAppend hReplicate hParallel hWire hSubst hPi
    hBalanced hPropagate).comp (id'.prod (hnode.of_enc_eq fun _ => rfl))).of_enc_eq fun x => by
    dsimp only [Function.comp_apply]
    cases node x <;> rfl

end Nodes

/-! ### Family queries -/

section Families

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- A function of a computed family is polynomial-time when it is on each constructor, as a
function of the input and the constructor's three fields under `eAugFamily`. -/
private theorem augFamily_polyTime {β : Type} {encOut : β ↪ List Bool}
    {fam : γ → AugFamily} {g : γ → AugFamily → β}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hSources : ComputableInPolyTime
      (fun p : γ × ℕ × ℕ × ℕ => g p.1 (.broadcastSources p.2.1 p.2.2.1 p.2.2.2))
      (encProd encIn (encProd encNat (encProd encUnary encUnary))) encOut)
    (hLinks : ComputableInPolyTime
      (fun p : γ × ℕ × ℕ × ℕ => g p.1 (.broadcastLinks p.2.1 p.2.2.1 p.2.2.2))
      (encProd encIn (encProd encNat (encProd encUnary encUnary))) encOut)
    (hRow : ComputableInPolyTime
      (fun p : γ × ℕ × ℕ × ℕ => g p.1 (.adjacentRow p.2.1 p.2.2.1 p.2.2.2))
      (encProd encIn (encProd encNat (encProd encUnary encUnary))) encOut) :
    ComputableInPolyTime (fun x => g x (fam x)) encIn encOut :=
  ((eAugFamily_elim_polyTime hSources hLinks hRow).comp (id'.prod hfam)).of_enc_eq fun x => by
    dsimp only [Function.comp_apply]
    cases fam x <;> rfl

/-- `EqualBitsCode.gates` is polynomial-time when its comparands are, as functions of the input
and the coordinate under `encWithFinUnary`. -/
private theorem equalBitsCode_gates_polyTime {frontier k : γ → ℕ}
    {left right : (x : γ) → Fin (k x) → ℕ}
    (hf : ComputableInPolyTime frontier encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hl : ComputableInPolyTime (fun q : Σ x, Fin (k x) => left q.1 q.2)
      (Circuit.encWithFinUnary encIn k) encNat)
    (hr : ComputableInPolyTime (fun q : Σ x, Fin (k x) => right q.1 q.2)
      (Circuit.encWithFinUnary encIn k) encNat) :
    ComputableInPolyTime (fun x => EqualBitsCode.gates (frontier x) (left x) (right x))
      encIn (encList encGate) := by
  unfold EqualBitsCode.gates EqualBitsCode.bitTests EqualBitsCode.joins EqualBitsCode.bitTest
  refine listAppend' (listAppend' ((flatten _).comp (Circuit.computableInPolyTime_ofFn_unary hk
    ?_)) (const _)) (Circuit.computableInPolyTime_ofFn_unary hk ?_) <;> polytime

/-- For a family computed under `eAugFamily` and a member index in binary, the member code is
polynomial-time under `encCode`. -/
theorem augFamily_memberCode_polyTime {fam : γ → AugFamily} {t : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => (fam x).memberCode (t x)) encIn encCode := by
  refine augFamily_polyTime (g := fun x f => f.memberCode (t x)) hfam ?_ ?_ ?_
  · simp only [AugFamily.memberCode]
    polytime
  · simp only [AugFamily.memberCode]
    refine ite_decide (by polytime) (by polytime) (prod (equalBitsCode_gates_polyTime
      (by polytime) (by polytime) (by polytime) (by polytime)) (by polytime))
  · simp only [AugFamily.memberCode, Probe.AdjacentCode.row, ite_apply,
      apply_ite Probe.AdjacentCode.Fragment.gates, apply_ite Probe.AdjacentCode.Fragment.output]
    simp only [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.neg,
      Probe.AdjacentCode.negate, Probe.AdjacentCode.compare, Probe.AdjacentCode.input,
      EqualBitsCode.length_gates, List.length_append, List.length_nil, List.length_singleton,
      List.nil_append]
    repeat' (first | apply ite_decide | apply prod | apply equalBitsCode_gates_polyTime |
      apply listAppend' | apply cons' | apply binary_add' | polytime)

/-- The closed-form prefix sum of member gate counts is polynomial-time. -/
theorem augFamily_sizeSum_polyTime {fam : γ → AugFamily} {m : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun x => (fam x).sizeSum (m x)) encIn encNat :=
  augFamily_polyTime (g := fun x f => f.sizeSum (m x)) hfam
    (by simp only [AugFamily.sizeSum]; polytime) (by simp only [AugFamily.sizeSum]; polytime)
    (by simp only [AugFamily.sizeSum]; polytime)

/-- The closed-form prefix sum of member output counts, which is its argument, is
polynomial-time. -/
theorem augFamily_outputSum_polyTime {fam : γ → AugFamily} {m : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun x => (fam x).outputSum (m x)) encIn encNat :=
  hm.of_enc_eq fun _ => rfl

/-- The closed-form prefix sum of member argument counts is polynomial-time. -/
theorem augFamily_aritySum_polyTime {fam : γ → AugFamily} {m : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun x => (fam x).aritySum (m x)) encIn encNat :=
  augFamily_polyTime (g := fun x f => f.aritySum (m x)) hfam
    (by simp only [AugFamily.aritySum]; polytime) (by simp only [AugFamily.aritySum]; polytime)
    (by simp only [AugFamily.aritySum]; polytime)

/-- The test that every member output of a family is a gate is polynomial-time. -/
theorem augFamily_outputsAllGates_polyTime {fam : γ → AugFamily} {n m : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => DagCodeFamilyGates.outputsAllGates (fam x) (n x) (m x))
      encIn encBool :=
  augFamily_polyTime (g := fun x f => DagCodeFamilyGates.outputsAllGates f (n x) (m x)) hfam
    (by simp only [DagCodeFamilyGates.outputsAllGates]; polytime)
    (by simp only [DagCodeFamilyGates.outputsAllGates]; polytime)
    (by simp only [DagCodeFamilyGates.outputsAllGates]; polytime)

/-- For a family computed under `eAugFamily` and `n`, `m` and `w` in binary, the bounded
input-member query is polynomial-time with output under `encList encNat`. -/
theorem augFamily_inputMembersBounded_polyTime {fam : γ → AugFamily} {n m w : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hn : ComputableInPolyTime n encIn encNat)
    (hm : ComputableInPolyTime m encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => (fam x).inputMembersBounded (n x) (m x) (w x))
      encIn (encList encNat) := by
  refine augFamily_polyTime (g := fun x f => f.inputMembersBounded (n x) (m x) (w x)) hfam
    ?_ ?_ ?_ <;>
    simp only [AugFamily.inputMembersBounded] <;>
    repeat' (first | apply ite_decide | apply decide_or | apply binary_lt' | polytime)

end Families

/-! ### Family conditions of the nodes -/

/-- The family conditions on a node `x` that the argument-predecessor search reads: if `x` is a
`.pi` or `.balanced` node on `n` inputs with at least one of its `m` members, its family satisfies
`AugFamily.ValidBounds fam n m`, and if `x` is a `.balanced` node with at least two members, its
operator node `op` has at most `cap` outputs under the cache `K`. A node without members has no
candidate member to look up, and a `.balanced` node with one member is searched without its
operator. Other nodes satisfy the conditions trivially. -/
@[expose] def AugNodeFamOk (K : DagCache) (cap : ℕ) : DagNode WireExpr SubstExpr AugFamily → Prop
  | .pi n m fam => 0 < m → fam.ValidBounds n m
  | .balanced n op _ m fam => (0 < m → fam.ValidBounds n m) ∧ (2 ≤ m → K.outputCount op ≤ cap)
  | _ => True

/-- Every node of `D` satisfies `AugNodeFamOk K cap`. -/
@[expose] def AllNodesFamOk (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache) (cap : ℕ) :
    Prop :=
  ∀ x ∈ D.nodes, AugNodeFamOk K cap x

/-! The boundary cases of `AugNodeFamOk`: a `.pi` or `.balanced` node without members satisfies it
even when its layout fails `AugFamily.ValidBounds`, and a `.balanced` node with one member
satisfies it at cap `0` even when its operator has one output. -/

example : ¬ AugFamily.ValidBounds (.adjacentRow 0 0 0) 1 0 ∧
    AugNodeFamOk ⟨[], [], []⟩ 0 (.pi 1 0 (.adjacentRow 0 0 0)) ∧
    AugNodeFamOk ⟨[], [], []⟩ 0 (.balanced 1 0 0 0 (.adjacentRow 0 0 0)) := by
  simp [AugNodeFamOk, AugFamily.ValidBounds]

example : ¬ DagCache.outputCount ⟨[1], [1], [2]⟩ 0 ≤ 0 ∧
    AugNodeFamOk ⟨[1], [1], [2]⟩ 0 (.balanced 1 0 0 1 (.adjacentRow 1 0 0)) := by
  simp [AugNodeFamOk, AugFamily.ValidBounds, DagCache.outputCount]

end DagPolyTime

end Cslib.WordRAM.RegisterTrace.Compiler
