/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagChecker
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEncoding
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEventBuilders
import CslibFrontier.Computability.Circuit.Boolean.CodeTemplate
import CslibFrontier.Computability.Circuit.Boolean.Sorting.LayerEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time builders for sorters, memory checkers and event circuitry

The register-trace compiler builds its circuit as a `Dag WireExpr SubstExpr AugFamily` by appending
nodes to a `DagState`. This module shows that its builders run in polynomial time, as functions of
the state under `eDagState` and of their parameters: the traced bitonic sorter and its inverse,
from `CircuitDagSortBuilder`, the memory checkers, from `CircuitDagChecker`, the value routing,
from `CircuitDagBroadcast`, and the event circuitry of a clock, from `CircuitDagEventBuilders`.
A sorter has `2 ^ d` records, so its depth `d` is given in unary, and the forward sorter's record
width in binary; the inverse sorter's switch leaf has a code linear in the record width, so it
takes the width in unary. The record count and trace size are exponential in `d`, so they are
computed in binary.

The builder `DagState.buildSortTraceAux` appends a fixed number of nodes per level of the sorter.
Each node's encoding has length linear in the number of nodes so far and in the bit lengths of the
level's widths, which are linear in the depth. So the state grows by a polynomial amount per level,
and the `d`-fold iteration of one level is polynomial-time by `iterateWith_spec`. The inverse
sorter `DagState.buildUnsortAux` is handled the same way.

The event circuitry reads its leaf codes and its program table from a `ClockLeaves` table, so its
builder is polynomial-time in the encoded table, and the table of fixed uniform families and a
fixed program is polynomial-time in the word width and bus width.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eDagState`: the encoding of a builder state by
  its node list under `eAugNode`.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.buildSortTrace_polyTime`: the traced bitonic
  sorter builder `DagState.buildSortTrace` is polynomial-time for a unary depth, a binary record
  width and polynomial-time comparator codes.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.buildUnsort_polyTime`: the inverse sorter
  builder `DagState.buildUnsort` is polynomial-time for a unary record width and depth.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.buildTraceCheck_polyTime`: the memory checker
  builder `DagState.buildTraceCheck` is polynomial-time for a unary depth, address width and word
  width.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.buildAdviceTraceCheckSlice_polyTime` and
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.buildAugmentedWriterCheck_nil_polyTime`: the
  advice checker on a slice of the advice lists, and the writer's checker without advice.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.buildEventCircuitryRaw_polyTime`: the event
  circuitry builder `DagState.buildEventCircuitryRaw` is polynomial-time for computed clock
  leaves.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.clockLeaves_ofFamilies_polyTime`: the clock
  leaves `ClockLeaves.ofFamilies` of fixed families and a fixed program.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open BitonicSort (arity arity_eq_two_pow mergeTraceSize sortTraceSize
  two_mul_mergeTraceSize four_mul_sortTraceSize)
open bitonicSortTraceCircuit (comparator)

/-! ### Sizes of the bitonic sorter -/

section ArithPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The record count `arity d = 2 ^ d` of a bitonic sorter, in binary from a unary depth. -/
theorem arity_polyTime {d : γ → ℕ} (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => arity (d x)) encIn encNat :=
  (binary_two_pow.comp hd).of_enc_eq fun x => congrArg encNat (arity_eq_two_pow (d x))

/-- The trace size of a bitonic merger, in binary from a unary depth. -/
theorem mergeTraceSize_polyTime {d : γ → ℕ} (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => mergeTraceSize (d x)) encIn encNat := by
  have he (i : ℕ) : mergeTraceSize i = i * 2 ^ i / 2 := by
    have := two_mul_mergeTraceSize i
    omega
  simp only [he]
  polytime

/-- The trace size of a bitonic sorter, in binary from a unary depth. -/
theorem sortTraceSize_polyTime {d : γ → ℕ} (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => sortTraceSize (d x)) encIn encNat := by
  have he (i : ℕ) : sortTraceSize i = i * (i + 1) * 2 ^ i / 4 := by
    have := four_mul_sortTraceSize i
    omega
  simp only [he]
  polytime

/-- The program-counter width `pcBits len`, in unary from a unary instruction count. -/
theorem pcBits_polyTime {len : γ → ℕ} (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun x => pcBits (len x)) encIn encUnary := by
  unfold pcBits
  polytime

/-- The sorting depth of a batch lookup, in unary from a binary request count and a unary key
width. -/
theorem batchLookupDepth_polyTime {req k : γ → ℕ} (hreq : ComputableInPolyTime req encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => batchLookupCircuit.depth (req x) (k x)) encIn encUnary :=
  binary_clog_two.comp (binary_add' hreq (binary_two_pow.comp hk))

end ArithPolyTime

/-! ### Builder states and node constructors -/

/-- Encoding of a builder state by its node list under `eAugNode`. -/
enc_structure eDagState : Boolean.DagState WireExpr SubstExpr AugFamily where
  nodes : (encList eAugNode)

section DagStatePrimitives

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- Appending a computed node to a computed state is polynomial-time; the index of the new node
is returned in unary. -/
theorem dagState_push_polyTime {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily}
    {nd : γ → DagNode WireExpr SubstExpr AugFamily}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hnd : ComputableInPolyTime nd encIn eAugNode) :
    ComputableInPolyTime (fun x => (s x).push (nd x)) encIn (encProd eDagState encUnary) := by
  polytime [DagState.push]

private theorem augNode_leaf_polyTime {n : γ → ℕ}
    {cd : γ → List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hcd : ComputableInPolyTime cd encIn encCode) :
    ComputableInPolyTime (fun x => (DagNode.leaf (n x) (cd x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_leaf_polyTime hn hcd)

private theorem augNode_comp_polyTime {n d c : γ → ℕ} (hn : ComputableInPolyTime n encIn encNat)
    (hd : ComputableInPolyTime d encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => (DagNode.comp (n x) (d x) (c x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_comp_polyTime hn hd hc)

private theorem augNode_append_polyTime {n c d : γ → ℕ} (hn : ComputableInPolyTime n encIn encNat)
    (hc : ComputableInPolyTime c encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => (DagNode.append (n x) (c x) (d x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_append_polyTime hn hc hd)

private theorem augNode_replicate_polyTime {n k c : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hk : ComputableInPolyTime k encIn encNat)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => (DagNode.replicate (n x) (k x) (c x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_replicate_polyTime hn hk hc)

private theorem augNode_parallel_polyTime {n p a b : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hp : ComputableInPolyTime p encIn encNat)
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => (DagNode.parallel (n x) (p x) (a x) (b x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_parallel_polyTime hn hp ha hb)

private theorem augNode_wire_polyTime {n m : γ → ℕ} {f : γ → WireExpr}
    (hn : ComputableInPolyTime n encIn encNat) (hm : ComputableInPolyTime m encIn encNat)
    (hf : ComputableInPolyTime f encIn eWireExpr) :
    ComputableInPolyTime (fun x => (DagNode.wire (n x) (m x) (f x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_wire_polyTime hn hm hf)

private theorem augNode_subst_polyTime {n m : γ → ℕ} {ρ : γ → SubstExpr}
    (hn : ComputableInPolyTime n encIn encNat) (hm : ComputableInPolyTime m encIn encNat)
    (hρ : ComputableInPolyTime ρ encIn eSubstExpr) :
    ComputableInPolyTime (fun x => (DagNode.subst (n x) (m x) (ρ x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_subst_polyTime hn hm hρ)

private theorem augNode_pi_polyTime {n k : γ → ℕ} {fam : γ → AugFamily}
    (hn : ComputableInPolyTime n encIn encNat) (hk : ComputableInPolyTime k encIn encNat)
    (hfam : ComputableInPolyTime fam encIn eAugFamily) :
    ComputableInPolyTime (fun x => (DagNode.pi (n x) (k x) (fam x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_pi_polyTime hn hk hfam)

private theorem augNode_balanced_polyTime {n op unit k : γ → ℕ} {fam : γ → AugFamily}
    (hn : ComputableInPolyTime n encIn encNat) (hop : ComputableInPolyTime op encIn encUnary)
    (hunit : ComputableInPolyTime unit encIn encUnary) (hk : ComputableInPolyTime k encIn encNat)
    (hfam : ComputableInPolyTime fam encIn eAugFamily) :
    ComputableInPolyTime (fun x => (DagNode.balanced (n x) (op x) (unit x) (k x) (fam x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_balanced_polyTime hn hop hunit hk hfam)

private theorem augNode_propagate_polyTime {count : γ → ℕ}
    (hc : ComputableInPolyTime count encIn encNat) :
    ComputableInPolyTime (fun x => (DagNode.propagate (count x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_propagate_polyTime hc)

end DagStatePrimitives

/-! ### Encoding growth of one sorter level -/

/-- In arithmetic wiring, every token is affine, a digit split or a conditional.
It suffices to bound the binary parameters and unary subtree lengths. -/
private theorem length_arithmeticWire_le (f : WireExpr) (B : ℕ)
    (h : ∀ t ∈ wireToFlat f, match t with
      | .affine a b => 2 * a.size + b.size + 4 ≤ B
      | .digits R hi => 2 * R.size + hi + 5 ≤ B
      | .cond R c lo => 2 * R.size + 2 * c.size + lo + 7 ≤ B
      | _ => False) :
    (eWireExpr f).length ≤ (wireToFlat f).length * (2 * B + 1) :=
  length_encList_le eWireTok (wireToFlat f) (b := B) fun t ht => by
    specialize h t ht
    cases t with
    | affine a b | digits R hi | cond R c lo =>
      enc_len [eWireTok_apply, eWireTok_toSum, length_encNat_eq_size]
    | comp | table => exact False.elim h

local macro "enc_aug_len" : tactic =>
  `(tactic| enc_len [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
    eAugNodeData_toSum, length_encNat_eq_size])

local macro "step_enc " v:ident " := " t:term " by " e:term : tactic =>
  `(tactic| (
    have h := $e
    generalize $t = $v at h ⊢))

/-- Appending a node grows the state encoding by the node's encoding and one frame bit per bit. -/
private theorem length_eDagState_push (s : Boolean.DagState WireExpr SubstExpr AugFamily)
    (x : DagNode WireExpr SubstExpr AugFamily) :
    (eDagState (s.push x).1).length = (eDagState s).length + (2 * (eAugNode x).length + 1) := by
  simp only [eDagState_apply, DagState.push]
  enc_len [encList_append]

/-- Unfold the builder `b` into its pushes and bound the encodings of the pushed nodes. -/
local macro "build_enc " b:ident : tactic =>
  `(tactic| (
    dsimp only [$b:ident]
    refine ⟨DagState.push_lt _ _, by simp only [DagState.push_length], ?_⟩
    simp only [length_eDagState_push, DagState.push_length, DagState.push_index]
    enc_aug_len))

private theorem size_mergeTraceSize_le (d : ℕ) : (mergeTraceSize d).size ≤ 2 * d + 2 := by
  have hm := two_mul_mergeTraceSize d
  have hle : mergeTraceSize d ≤ d * 2 ^ d := by omega
  have h1 := (Nat.size_le_size hle).trans (Nat.size_mul_le d (2 ^ d))
  have h2 := Nat.size_le_self d
  rw [Nat.size_pow] at h1
  omega

private theorem size_sortTraceSize_le (d : ℕ) : (sortTraceSize d).size ≤ 3 * d + 4 := by
  have hs := four_mul_sortTraceSize d
  have hle : sortTraceSize d ≤ d * (d + 1) * 2 ^ d := by omega
  have h1 := (Nat.size_le_size hle).trans (Nat.size_mul_le (d * (d + 1)) (2 ^ d))
  have h2 := Nat.size_mul_le d (d + 1)
  have hd1 := Nat.size_le_self d
  have hd2 := Nat.size_le_self (d + 1)
  rw [Nat.size_pow] at h1
  omega

-- Each level uses the merge size both before and after the depth increment.
private theorem traceLevel_sizes (d : ℕ) :
    let n := arity d
    let mt := mergeTraceSize d
    let st := sortTraceSize d
    n.size = d + 1 ∧ mt.size ≤ 2 * d + 2 ∧ st.size ≤ 3 * d + 4 ∧
      (mergeTraceSize (d + 1)).size ≤ 2 * d + 4 ∧ (n + n).size ≤ d + 2 ∧
      (mt + mt).size ≤ 2 * d + 3 ∧ (st + st).size ≤ 3 * d + 5 := by
  have hn : (arity d).size = d + 1 := by rw [arity_eq_two_pow, Nat.size_pow]
  have hm := size_mergeTraceSize_le d
  have hs := size_sortTraceSize_le d
  have hm' := size_mergeTraceSize_le (d + 1)
  have h2n := Nat.size_add_le_max (arity d) (arity d)
  have h2m := Nat.size_add_le_max (mergeTraceSize d) (mergeTraceSize d)
  have h2s := Nat.size_add_le_max (sortTraceSize d) (sortTraceSize d)
  omega

-- Forward and inverse layers use these row widths and scatter offsets.
private theorem layer_sizes (n r : ℕ) :
    let B := n.size + r.size + 4
    (r + r).size ≤ B ∧ (2 + r).size ≤ B ∧ (2 + (r + r)).size ≤ B ∧
    (n * 2).size ≤ B ∧ (n * r).size ≤ B ∧ ((n + n) * r).size ≤ B ∧
    (n * (r + r)).size ≤ B ∧ (n * (2 + (r + r))).size ≤ B ∧
    (n * 2 + n * r).size ≤ B ∧ (n * 2 + (n + n) * r).size ≤ B := by
  have h2 : (2 : ℕ).size = 2 := by decide
  have hrr := Nat.size_add_le_max r r
  have h2r := Nat.size_add_le_max 2 r
  have h2rr := Nat.size_add_le_max 2 (r + r)
  have hnn := Nat.size_add_le_max n n
  have hn2 := Nat.size_mul_le n 2
  have hnr := Nat.size_mul_le n r
  have hnnr := Nat.size_mul_le (n + n) r
  have hnrr := Nat.size_mul_le n (r + r)
  have hn2rr := Nat.size_mul_le n (2 + (r + r))
  have hleft := Nat.size_add_le_max (n * 2) (n * r)
  have hright := Nat.size_add_le_max (n * 2) ((n + n) * r)
  omega

-- The wirings of forward and inverse layers have length linear in the bit lengths of `n` and `r`.
private theorem length_layerWires_le (n r : ℕ) :
    let B := r.size + n.size + 20
    (eWireExpr (DagSort.gatherExpr n r)).length ≤ 14 * (12 * B) ∧
      (eWireExpr (DagSort.layerScatterExpr n r)).length ≤ 18 * (12 * B) ∧
      (eWireExpr (DagSort.unlayerGatherExpr n r)).length ≤ 22 * (12 * B) ∧
      (eWireExpr (DagSort.scatterExpr n r)).length ≤ 10 * (12 * B) := by
  intro B
  have h2s : (2 : ℕ).size = 2 := by decide
  obtain ⟨hrr, h2r, h2rr, hn2, hnr, hnnr, hnrr, hn2rr, hleft, hright⟩ := layer_sizes n r
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (length_arithmeticWire_le _ (5 * B) ?_).trans ?_ <;>
    simp [DagSort.gatherExpr, DagSort.layerScatterExpr, DagSort.unlayerGatherExpr,
      DagSort.scatterExpr, wireToFlat] <;> omega

private theorem length_buildLayer_enc (s : Boolean.DagState WireExpr SubstExpr AugFamily)
    (r n cmp : ℕ) (hcmp : cmp ≤ s.nodes.length) :
    let (next, root) := s.buildLayer r n cmp
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 5 ∧
      (eDagState next).length ≤
        (eDagState s).length + 800 * (s.nodes.length + r.size + n.size + 20) := by
  have h2s : (2 : ℕ).size = 2 := by decide
  obtain ⟨hrr, h2r, h2rr, hn2, hnr, hnnr, hnrr, hn2rr, hleft, hright⟩ := layer_sizes n r
  obtain ⟨hgE, hsE, -, -⟩ := length_layerWires_le n r
  build_enc DagState.buildLayer

-- The halves and chain steps use these routing widths.
private theorem routing_sizes (a b n r : ℕ) :
    let B := a.size + b.size + n.size + r.size + 4
    (a * 2 + n * r).size ≤ B ∧ (b * 2 + n * r).size ≤ B ∧
    ((n + n) * r).size ≤ B ∧ ((a + b) * 2 + (n + n) * r).size ≤ B ∧
    (a * 2).size ≤ B ∧ ((a + b) * 2 + n * r).size ≤ B := by
  have h2 : (2 : ℕ).size = 2 := by decide
  have ha := Nat.size_mul_le a 2
  have hb := Nat.size_mul_le b 2
  have hab := Nat.size_add_le_max a b
  have hab2 := Nat.size_mul_le (a + b) 2
  have hnr := Nat.size_mul_le n r
  have hnn := Nat.size_add_le_max n n
  have hnnr := Nat.size_mul_le (n + n) r
  have hleft := Nat.size_add_le_max (a * 2) (n * r)
  have hright := Nat.size_add_le_max (b * 2) (n * r)
  have hchain := Nat.size_add_le_max ((a + b) * 2) (n * r)
  have hout := Nat.size_add_le_max ((a + b) * 2) ((n + n) * r)
  omega

private theorem length_buildHalves_enc (s : Boolean.DagState WireExpr SubstExpr AugFamily)
    (a b n r l rt : ℕ) (hl : l ≤ s.nodes.length) (hrt : rt ≤ s.nodes.length) :
    let (next, root) := s.buildHalves a b n r l rt
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 3 ∧
      (eDagState next).length ≤
        (eDagState s).length + 400 * (s.nodes.length + a.size + b.size + n.size + r.size + 20) := by
  set B := s.nodes.length + a.size + b.size + n.size + r.size + 20
  have h2s : (2 : ℕ).size = 2 := by decide
  obtain ⟨hleft, hright, hnnr, hout, -⟩ := routing_sizes a b n r
  have ha2 := Nat.size_mul_le a 2
  have hb2 := Nat.size_mul_le b 2
  have hnr := Nat.size_mul_le n r
  have hin := Nat.size_add_le_max (a * 2 + n * r) (b * 2 + n * r)
  have hoff := Nat.size_add_le_max (a * 2 + n * r) (b * 2)
  have hcE : (eWireExpr (DagSort.collectExpr a b n r)).length ≤ 14 * (12 * B) := by
    refine (length_arithmeticWire_le (DagSort.collectExpr a b n r) (5 * B) ?_).trans ?_ <;>
      simp [DagSort.collectExpr, wireToFlat] <;> omega
  build_enc DagState.buildHalves

private theorem length_idWire_le : (eWireExpr WireExpr.idE).length ≤ 15 :=
  length_arithmeticWire_le WireExpr.idE 7 (by simp [wireToFlat])

private theorem length_buildChain_enc (s : Boolean.DagState WireExpr SubstExpr AugFamily)
    (input a b n m r fst snd : ℕ) (hfst : fst ≤ s.nodes.length) (hsnd : snd ≤ s.nodes.length) :
    let (next, root) := s.buildChain input a b n m r fst snd
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 5 ∧
      (eDagState next).length ≤
        (eDagState s).length + 200 *
          (s.nodes.length + input.size + a.size + b.size + n.size + m.size + r.size + 20) := by
  obtain ⟨-, hright, -, -, ha2, hout⟩ := routing_sizes a b m r
  have hidE := length_idWire_le
  have hnr := Nat.size_mul_le n r
  have hin := Nat.size_add_le_max (a * 2) (b * 2 + m * r)
  build_enc DagState.buildChain

private theorem length_buildUnlayer_enc (s : Boolean.DagState WireExpr SubstExpr AugFamily)
    (r n sw : ℕ) (hsw : sw ≤ s.nodes.length) :
    let (next, root) := s.buildUnlayer r n sw
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 5 ∧
      (eDagState next).length ≤
        (eDagState s).length + 800 * (s.nodes.length + r.size + n.size + 20) := by
  have h2s : (2 : ℕ).size = 2 := by decide
  obtain ⟨hrr, h2r, h2rr, hn2, hnr, hnnr, hnrr, hn2rr, hleft, hright⟩ := layer_sizes n r
  obtain ⟨-, -, hugE, hscE⟩ := length_layerWires_le n r
  build_enc DagState.buildUnlayer

private theorem length_eWireExpr_selectExpr_le (a t r α β : ℕ) :
    (eWireExpr (DagSort.selectExpr a t r α β)).length ≤
      24 * (a.size + t.size + r.size + α.size + β.size + 15) := by
  set B := a.size + t.size + r.size + α.size + β.size + 15
  have h2s : (2 : ℕ).size = 2 := by decide
  have ha2 := Nat.size_mul_le a 2
  have hα2 := Nat.size_mul_le α 2
  have ht2 := Nat.size_mul_le t 2
  have hβr := Nat.size_mul_le β r
  have hsum := Nat.size_add_le_max (t * 2) (β * r)
  refine (length_arithmeticWire_le (DagSort.selectExpr a t r α β) (3 * B) ?_).trans ?_ <;>
    simp [DagSort.selectExpr, wireToFlat] <;> omega

private theorem length_buildUnhalves_enc (s : Boolean.DagState WireExpr SubstExpr AugFamily)
    (a b n r l rt : ℕ) (hl : l ≤ s.nodes.length) (hrt : rt ≤ s.nodes.length) :
    let (next, root) := s.buildUnhalves a b n r l rt
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 7 ∧
      (eDagState next).length ≤
        (eDagState s).length + 300 * (s.nodes.length + a.size + b.size + n.size + r.size + 20) := by
  obtain ⟨hleft, hright, hnnr, hin, -⟩ := routing_sizes a b n r
  have hab := Nat.size_add_le_max a b
  have hidE := length_idWire_le
  have hnr := Nat.size_mul_le n r
  have hout := Nat.size_add_le_max (n * r) (n * r)
  have hs1 := length_eWireExpr_selectExpr_le a (a + b) r 0 0
  have hs2 := length_eWireExpr_selectExpr_le b (a + b) r a n
  simp only [Nat.size_zero] at hs1
  build_enc DagState.buildUnhalves

private theorem length_buildUnchain_enc (s : Boolean.DagState WireExpr SubstExpr AugFamily)
    (a b n r fst snd : ℕ) (hfst : fst ≤ s.nodes.length) (hsnd : snd ≤ s.nodes.length) :
    let (next, root) := s.buildUnchain a b n r fst snd
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 5 ∧
      (eDagState next).length ≤
        (eDagState s).length + 250 * (s.nodes.length + a.size + b.size + n.size + r.size + 20) := by
  obtain ⟨-, hright, -, -, ha2, hin⟩ := routing_sizes a b n r
  have hab := Nat.size_add_le_max a b
  have hidE := length_idWire_le
  have hs1 := length_eWireExpr_selectExpr_le b (a + b) r a 0
  simp only [Nat.size_zero] at hs1
  build_enc DagState.buildUnchain

/-! ### The traced bitonic sorter -/

section BuildersPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] arity_polyTime mergeTraceSize_polyTime sortTraceSize_polyTime
  pcBits_polyTime batchLookupDepth_polyTime dagState_push_polyTime augNode_leaf_polyTime
  augNode_comp_polyTime augNode_append_polyTime augNode_replicate_polyTime
  augNode_parallel_polyTime augNode_wire_polyTime augNode_subst_polyTime augNode_pi_polyTime
  augNode_balanced_polyTime augNode_propagate_polyTime wireExpr_affine_polyTime
  wireExpr_digits_polyTime wireExpr_cond_polyTime wireExpr_comp_polyTime substExpr_inp_polyTime
  substExpr_const_polyTime substExpr_bit_polyTime substExpr_adv_polyTime substExpr_bitLsb_polyTime
  substExpr_advLsb_polyTime substExpr_cond_polyTime substExpr_bind_polyTime
  eAugFamily_broadcastSources_polyTime eAugFamily_broadcastLinks_polyTime

-- The `d` levels of a sorter or inverse sorter builder append a fixed number of nodes each. Fix
-- the root tuple and the encoding bound of one level, and charge each level against the final
-- depth.
private theorem iterate_levels_polyTime {π ι : Type} {encPar : π ↪ List Bool}
    {encRoots : ι ↪ List Bool} {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily} {r d : γ → ℕ}
    {par : γ → π} {init : γ → Boolean.DagState WireExpr SubstExpr AugFamily × ι}
    {step : π → ℕ × Boolean.DagState WireExpr SubstExpr AugFamily × ι →
      ℕ × Boolean.DagState WireExpr SubstExpr AugFamily × ι}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat) (hd : ComputableInPolyTime d encIn encUnary)
    (hpar : ComputableInPolyTime par encIn encPar)
    (hinit : ComputableInPolyTime init encIn (encProd eDagState encRoots))
    (hstep : ComputableInPolyTime
        (fun q : π × (ℕ × Boolean.DagState WireExpr SubstExpr AugFamily × ι) => step q.1 q.2)
      (encProd encPar (encProd encUnary (encProd eDagState encRoots)))
      (encProd encUnary (encProd eDagState encRoots)))
    (nodes rate weight : ℕ) (fits : ℕ → ι → Prop)
    (hroots : ∀ n roots, fits n roots → (encRoots roots).length ≤ weight * n + 18)
    (hbase : ∀ x, (init x).1.nodes.length = (s x).nodes.length + 1 ∧
      fits (init x).1.nodes.length (init x).2)
    (hlevel : ∀ x k (cur : Boolean.DagState WireExpr SubstExpr AugFamily) roots, k < d x →
      cur.nodes.length = (s x).nodes.length + 1 + nodes * k → fits cur.nodes.length roots →
      let (j, next, indices) := step (par x) (k, cur, roots)
      j = k + 1 ∧ next.nodes.length = cur.nodes.length + nodes ∧ fits next.nodes.length indices ∧
      (eDagState next).length ≤ (eDagState cur).length +
        rate * ((s x).nodes.length + 1 + nodes * d x + (r x).size + 50)) :
    ComputableInPolyTime (fun x => ((step (par x))^[d x] (0, init x)).2)
      encIn (encProd eDagState encRoots) := by
  have hsize : PolyBounded (fun x => (encIn x).length) (fun x =>
      let N := (eDagState (s x)).length + 1 + nodes * d x
      let B := N + (encNat (r x)).length + 50
      2 * d x + 2 * ((eDagState (init x).1).length + d x * (rate * B)) + weight * N + 20) := by
    growth_poly
  refine snd' (iterateWith_spec (step := step) hpar hd ((const 0).prod hinit) hstep
    (fun x k st =>
      let (j, state, roots) := st
      let B := (s x).nodes.length + 1 + nodes * d x + (r x).size + 50
      j = k ∧ state.nodes.length = (s x).nodes.length + 1 + nodes * k ∧
      fits state.nodes.length roots ∧
      (eDagState state).length ≤ (eDagState (init x).1).length + k * (rate * B))
    ?_ ?_ hsize ?_).1
  · intro x
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, le_refl, and_true, true_and]
      using hbase x
  · rintro x k ⟨j, cur, roots⟩ hk h
    obtain ⟨rfl, hlen, hfit, henc⟩ := h
    have hnext := hlevel x j cur roots hk hlen hfit
    generalize step (par x) (j, cur, roots) = result at hnext ⊢
    rcases result with ⟨k, next, indices⟩
    obtain ⟨rfl, hlen', hfit', henc'⟩ := hnext
    refine ⟨rfl, ?_, hfit', ?_⟩
    · rw [Nat.mul_succ, hlen', hlen, Nat.add_assoc]
    · rw [Nat.succ_mul j]
      omega
  · rintro x k ⟨j, cur, roots⟩ hk h
    obtain ⟨rfl, hlen, hfit, henc⟩ := h
    have hn : (s x).nodes.length ≤ (eDagState (s x)).length := by
      simpa only [eDagState_apply] using length_le_length_encList eAugNode (s x).nodes
    have hidx := hroots _ _ hfit
    have hcnt := Nat.mul_le_mul_left nodes hk
    have hw := Nat.mul_le_mul_left weight (show cur.nodes.length ≤
      (eDagState (s x)).length + 1 + nodes * d x by omega)
    have hb : j * (rate * ((s x).nodes.length + 1 + nodes * d x + (r x).size + 50)) ≤
        d x * (rate * ((eDagState (s x)).length + 1 + nodes * d x + (encNat (r x)).length + 50)) :=
      Nat.mul_le_mul hk (Nat.mul_le_mul_left _ (by rw [length_encNat_eq_size]; omega))
    enc_len

/-- One level of `DagState.buildSortTraceAux`, on the depth and the state with its four roots. -/
private def sortTraceAuxStep (par : ℕ × ℕ × ℕ)
    (st : ℕ × (Boolean.DagState WireExpr SubstExpr AugFamily × ℕ × ℕ × ℕ × ℕ)) :
    ℕ × (Boolean.DagState WireExpr SubstExpr AugFamily × ℕ × ℕ × ℕ × ℕ) :=
  let (r, cmpT, cmpF) := par
  let (d, s, mT, mF, sT, sF) := st
  let n := arity d
  let mt := mergeTraceSize d
  let stz := sortTraceSize d
  let (s, lT) := s.buildLayer r n cmpT
  let (s, lF) := s.buildLayer r n cmpF
  let (s, hmT) := s.buildHalves mt mt n r mT mT
  let (s, hmF) := s.buildHalves mt mt n r mF mF
  let (s, mT') := s.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lT hmT
  let (s, mF') := s.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lF hmF
  let (s, hs) := s.buildHalves stz stz n r sT sF
  let (s, sT') := s.buildChain ((n + n) * r) (stz + stz) (mergeTraceSize (d + 1))
    (n + n) (n + n) r hs mT'
  let (s, sF') := s.buildChain ((n + n) * r) (stz + stz) (mergeTraceSize (d + 1))
    (n + n) (n + n) r hs mF'
  (d + 1, (s, mT', mF', sT', sF'))

private theorem sortTraceAuxStep_iter (r cmpT cmpF : ℕ)
    (s : Boolean.DagState WireExpr SubstExpr AugFamily) :
    ∀ d, (sortTraceAuxStep (r, cmpT, cmpF))^[d]
        (0, DagState.buildSortTraceAux r cmpT cmpF 0 s) =
      (d, DagState.buildSortTraceAux r cmpT cmpF d s)
  | 0 => rfl
  | d + 1 => by
    rw [Function.iterate_succ_apply', sortTraceAuxStep_iter r cmpT cmpF s d]
    dsimp only [DagState.buildSortTraceAux, sortTraceAuxStep]

local macro "step_layer " v:ident " := " s:term:max r:term:max n:term:max c:term:max : tactic =>
  `(tactic| step_enc $v := ($s).buildLayer $r $n $c by length_buildLayer_enc $s $r $n $c (by omega))

local macro "step_halves " v:ident " := " s:term:max a:term:max b:term:max n:term:max r:term:max
    l:term:max ri:term:max : tactic =>
  `(tactic| step_enc $v := ($s).buildHalves $a $b $n $r $l $ri by
    length_buildHalves_enc $s $a $b $n $r $l $ri (by omega) (by omega))

local macro "step_chain " v:ident " := " s:term:max inp:term:max a:term:max b:term:max
    n1:term:max n2:term:max r:term:max l:term:max ri:term:max : tactic =>
  `(tactic| step_enc $v := ($s).buildChain $inp $a $b $n1 $n2 $r $l $ri by
    length_buildChain_enc $s $inp $a $b $n1 $n2 $r $l $ri (by omega) (by omega))

private theorem buildSortTraceAux_polyTime {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily}
    {r cmpT cmpF d : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hcT : ComputableInPolyTime cmpT encIn encUnary)
    (hcF : ComputableInPolyTime cmpF encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcmpLe : ∀ x, cmpT x ≤ (s x).nodes.length ∧ cmpF x ≤ (s x).nodes.length) :
    ComputableInPolyTime
      (fun x => DagState.buildSortTraceAux (r x) (cmpT x) (cmpF x) (d x) (s x)) encIn
      (encProd eDagState (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))) := by
  let encIdx4 := encProd encUnary (encProd encUnary (encProd encUnary encUnary))
  let encRes := encProd eDagState encIdx4
  let encPar := encProd encNat (encProd encUnary encUnary)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) ×
          (ℕ × (Boolean.DagState WireExpr SubstExpr AugFamily × ℕ × ℕ × ℕ × ℕ)) =>
        sortTraceAuxStep q.1 q.2)
      (encProd encPar (encProd encUnary encRes)) (encProd encUnary encRes) := by
    dsimp only [sortTraceAuxStep, DagState.buildLayer, DagSort.gatherExpr,
      DagSort.layerScatterExpr, DagState.buildHalves, DagSort.collectExpr, DagState.buildChain]
    fun_prop
  have hinit0 : ComputableInPolyTime
      (fun x => DagState.buildSortTraceAux (r x) (cmpT x) (cmpF x) 0 (s x)) encIn encRes := by
    dsimp only [DagState.buildSortTraceAux]
    fun_prop
  have hres := iterate_levels_polyTime (step := sortTraceAuxStep) hs hr hd
    (hr.prod (hcT.prod hcF)) hinit0 hstep (nodes := 39) (rate := 40000) (weight := 16)
    (fun n ⟨mT, mF, sT, sF⟩ => mT ≤ n ∧ mF ≤ n ∧ sT ≤ n ∧ sF ≤ n)
    (fun n ⟨mT, mF, sT, sF⟩ h => by
      enc_len [encIdx4])
    (fun x => by simp [DagState.buildSortTraceAux, DagState.push_length, DagState.push_index])
    (fun x depth s0 ⟨mT, mF, sT, sF⟩ hk hnodes hroots => by
      dsimp only [sortTraceAuxStep] at hroots ⊢
      have hcLe := hcmpLe x
      have sizes := traceLevel_sizes depth
      generalize arity depth = n, mergeTraceSize depth = mt, sortTraceSize depth = stz,
        mergeTraceSize (depth + 1) = mt1 at sizes ⊢
      have hinp := Nat.size_mul_le (n + n) (r x)
      step_layer lT := s0 (r x) n (cmpT x)
      step_layer lF := lT.1 (r x) n (cmpF x)
      step_halves halfT := lF.1 mt mt n (r x) mT mT
      step_halves halfF := halfT.1 mt mt n (r x) mF mF
      step_chain mergeT := halfF.1 ((n + n) * r x) n (mt + mt) (n + n) (n + n) (r x) lT.2 halfT.2
      step_chain mergeF := mergeT.1 ((n + n) * r x) n (mt + mt) (n + n) (n + n) (r x) lF.2 halfF.2
      step_halves halves := mergeF.1 stz stz n (r x) sT sF
      step_chain sortT := halves.1 ((n + n) * r x) (stz + stz) mt1 (n + n) (n + n) (r x)
        halves.2 mergeT.2
      step_chain sortF := sortT.1 ((n + n) * r x) (stz + stz) mt1 (n + n) (n + n) (r x)
        halves.2 mergeF.2
      omega)
  refine hres.of_enc_eq fun x => ?_
  simp only [sortTraceAuxStep_iter, encIdx4]

/-- The traced bitonic sorter builder `DagState.buildSortTrace` is polynomial-time, for a unary
depth, a binary record width and polynomial-time codes of the ascending and descending
comparators. The index of the sorter's node is returned in unary. -/
theorem buildSortTrace_polyTime {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily}
    {k r : γ → ℕ} {key : (x : γ) → Fin (k x) → Fin (r x)} {d : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hcT : ComputableInPolyTime (fun x => (comparator (key x) true).code) encIn encCode)
    (hcF : ComputableInPolyTime (fun x => (comparator (key x) false).code) encIn encCode)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildSortTrace (key x) (d x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildSortTrace
  have h1 := dagState_push_polyTime hs (augNode_leaf_polyTime (binary_add' hr hr) hcT)
  have h2 := dagState_push_polyTime (fst' h1) (augNode_leaf_polyTime (binary_add' hr hr) hcF)
  have haux := buildSortTraceAux_polyTime (fst' h2) hr (snd' h1) (snd' h2) hd (fun x => by
    simp only [DagState.push_length, DagState.push_index]
    omega)
  fun_prop

/-! ### The inverse sorter -/

/-- One level of `DagState.buildUnsortAux`, on the depth and the state with its two roots. -/
private def unsortAuxStep (par : ℕ × ℕ)
    (st : ℕ × (Boolean.DagState WireExpr SubstExpr AugFamily × ℕ × ℕ)) :
    ℕ × (Boolean.DagState WireExpr SubstExpr AugFamily × ℕ × ℕ) :=
  let (r, sw) := par
  let (d, s, um, us) := st
  let n := arity d
  let mt := mergeTraceSize d
  let stz := sortTraceSize d
  let (s, ul) := s.buildUnlayer r n sw
  let (s, uhm) := s.buildUnhalves mt mt n r um um
  let (s, um') := s.buildUnchain n (mt + mt) (n + n) r ul uhm
  let (s, uhs) := s.buildUnhalves stz stz n r us us
  let (s, us') := s.buildUnchain (stz + stz) (mergeTraceSize (d + 1)) (n + n) r uhs um'
  (d + 1, (s, um', us'))

private theorem unsortAuxStep_iter (r sw : ℕ) (s : Boolean.DagState WireExpr SubstExpr AugFamily) :
    ∀ d, (unsortAuxStep (r, sw))^[d] (0, DagState.buildUnsortAux r sw 0 s) =
      (d, DagState.buildUnsortAux r sw d s)
  | 0 => rfl
  | d + 1 => by
    rw [Function.iterate_succ_apply', unsortAuxStep_iter r sw s d]
    dsimp only [DagState.buildUnsortAux, unsortAuxStep]

private theorem buildUnsortAux_polyTime {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily}
    {r sw d : γ → ℕ} (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat) (hsw : ComputableInPolyTime sw encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) (hswLe : ∀ x, sw x ≤ (s x).nodes.length) :
    ComputableInPolyTime (fun x => DagState.buildUnsortAux (r x) (sw x) (d x) (s x))
      encIn (encProd eDagState (encProd encUnary encUnary)) := by
  let encRes := encProd eDagState (encProd encUnary encUnary)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × (Boolean.DagState WireExpr SubstExpr AugFamily × ℕ × ℕ)) =>
        unsortAuxStep q.1 q.2)
      (encProd (encProd encNat encUnary) (encProd encUnary encRes)) (encProd encUnary encRes) := by
    dsimp only [unsortAuxStep, DagState.buildUnlayer, DagSort.unlayerGatherExpr,
      DagSort.scatterExpr, DagState.buildUnhalves, DagState.buildUnchain, DagSort.selectExpr]
    fun_prop
  have hinit0 : ComputableInPolyTime
      (fun x => DagState.buildUnsortAux (r x) (sw x) 0 (s x)) encIn encRes := by
    dsimp only [DagState.buildUnsortAux]
    fun_prop
  have hres := iterate_levels_polyTime (step := unsortAuxStep) hs hr hd (hr.prod hsw)
    hinit0 hstep (nodes := 29) (rate := 25000) (weight := 6)
    (fun n ⟨um, us⟩ => um ≤ n ∧ us ≤ n)
    (fun n ⟨um, us⟩ h => by enc_len)
    (fun x => by simp [DagState.buildUnsortAux, DagState.push_length, DagState.push_index])
    (fun x depth s0 ⟨um, us⟩ hk hnodes hroots => by
      dsimp only [unsortAuxStep] at hroots ⊢
      have hswL := hswLe x
      have sizes := traceLevel_sizes depth
      generalize arity depth = n, mergeTraceSize depth = mt, sortTraceSize depth = stz,
        mergeTraceSize (depth + 1) = mt1 at sizes ⊢
      step_enc layer := s0.buildUnlayer (r x) n (sw x) by
        length_buildUnlayer_enc s0 (r x) n (sw x) (by omega)
      step_enc halves := layer.1.buildUnhalves mt mt n (r x) um um by
        length_buildUnhalves_enc layer.1 mt mt n (r x) um um (by omega) (by omega)
      step_enc unmerge := halves.1.buildUnchain n (mt + mt) (n + n) (r x) layer.2 halves.2 by
        length_buildUnchain_enc halves.1 n (mt + mt) (n + n) (r x) layer.2 halves.2
          (by omega) (by omega)
      step_enc both := unmerge.1.buildUnhalves stz stz n (r x) us us by
        length_buildUnhalves_enc unmerge.1 stz stz n (r x) us us (by omega) (by omega)
      step_enc unsort := both.1.buildUnchain (stz + stz) mt1 (n + n) (r x) both.2 unmerge.2 by
        length_buildUnchain_enc both.1 (stz + stz) mt1 (n + n) (r x) both.2 unmerge.2
          (by omega) (by omega)
      omega)
  refine hres.of_enc_eq fun x => ?_
  simp only [unsortAuxStep_iter]

/-- The inverse traced bitonic sorter builder `DagState.buildUnsort` is polynomial-time, for a
unary record width and a unary depth. The index of the inverse sorter's node is returned in
unary. -/
@[local fun_prop]
theorem buildUnsort_polyTime {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily}
    {width d : γ → ℕ} (hs : ComputableInPolyTime s encIn eDagState)
    (hw : ComputableInPolyTime width encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildUnsort (width x) (d x))
      encIn (encProd eDagState encUnary) := by
  have hwB := unary_to_binary.comp hw
  have h1 := dagState_push_polyTime hs (augNode_leaf_polyTime
    (binary_add' (const 2) (binary_add' hwB hwB)) (bitonicSortTraceCircuit.switch_uniform hw))
  have haux := buildUnsortAux_polyTime (fst' h1) hwB (snd' h1) hd (fun x => by
    simp [DagState.push_length, DagState.push_index])
  exact (fst' haux).prod (snd' (snd' haux))

/-! ### The memory checker -/

/-- Prefix-key comparator code `(comparator (Fin.castAdd p) up).code` in unary `(k, p)`. -/
private theorem comparator_prefix_code_polyTime (up : Bool) {k p : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime
      (fun x => (comparator (Fin.castAdd (p x) : Fin (k x) → Fin (k x + p x)) up).code)
      encIn encCode :=
  bitonicSortTraceCircuit.comparator_uniform (key := fun x => Fin.castAdd (p x))
    up (unary_add' hk hp) hk (Circuit.computableInPolyTime_withFinUnary_val_binary id')

/-- The memory checker builder `DagState.buildTraceCheck` is polynomial-time, for a unary depth,
address width and word width. The index of the checker's node is returned in unary. -/
theorem buildTraceCheck_polyTime {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily}
    {d a w : γ → ℕ} (hs : ComputableInPolyTime s encIn eDagState)
    (hd : ComputableInPolyTime d encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildTraceCheck (d x) (a x) (w x))
      encIn (encProd eDagState encUnary) := by
  dsimp only [DagState.buildTraceCheck, DagState.buildBitonicSort,
    DagBroadcast.answerWiringExpr]
  simp only [Nat.add_one_ne_zero, ite_false]
  have hkU : ComputableInPolyTime (fun x => a x + d x) encIn encUnary := by polytime
  have hrU : ComputableInPolyTime (fun x => a x + (w x + w x) + 1) encIn encUnary := by polytime
  have h1 := buildSortTrace_polyTime hs (by polytime) (comparator_prefix_code_polyTime true hkU hrU)
    (comparator_prefix_code_polyTime false hkU hrU) hd
  have hunit := computableInPolyTime_code_const_toCircuit true
    (n := fun x => 2 ^ d x * (a x + (w x + w x) + 1)) (by polytime)
  polytime

attribute [local fun_prop] buildTraceCheck_polyTime

/-- The advice checker builder `DagState.buildAdviceTraceCheckSlice` is polynomial-time, for a
unary address width and word width, a binary live-row count, advice length and slice start, and
the advice slices as lists of binary numbers. The indices of the checker's root and of its
substitution node are returned in unary. -/
theorem buildAdviceTraceCheckSlice_polyTime
    {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily} {a w n adviceLen base : γ → ℕ}
    {addrs vals : γ → List ℕ} (hs : ComputableInPolyTime s encIn eDagState)
    (ha : ComputableInPolyTime a encIn encUnary) (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat) (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (hbase : ComputableInPolyTime base encIn encNat)
    (haddrs : ComputableInPolyTime addrs encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn (encList encNat)) :
    ComputableInPolyTime
      (fun x => (s x).buildAdviceTraceCheckSlice (a x) (w x) (n x) (adviceLen x) (base x)
        (addrs x) (vals x))
      encIn (encProd (encProd eDagState encUnary) encUnary) := by
  have hd : ComputableInPolyTime (fun x => Nat.clog 2 (adviceLen x + n x)) encIn encUnary :=
    binary_clog_two.comp (binary_add' hadv hn)
  have hsub : ComputableInPolyTime (fun x => DagWires.adviceSubstSliceExpr (a x) (w x)
      (adviceLen x) (n x) (base x) (addrs x) (vals x)) encIn eSubstExpr := by
    dsimp only [DagWires.adviceSubstSliceExpr, DagWires.advicePrefixExpr, DagWires.recordExpr]
    fun_prop
  dsimp only [DagState.buildAdviceTraceCheckSlice]
  fun_prop

attribute [local fun_prop] buildAdviceTraceCheckSlice_polyTime

/-- The writer's checker builder `DagState.buildAugmentedWriterCheck` without advice is
polynomial-time, for a unary address width and word width, binary numbers of commands, writer
rows and final reads, a computed source expression and a binary first read address. The index of
the checker's node is returned in unary. -/
theorem buildAugmentedWriterCheck_nil_polyTime
    {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily} {a w d u n base : γ → ℕ}
    {src : γ → WireExpr} (hs : ComputableInPolyTime s encIn eDagState)
    (ha : ComputableInPolyTime a encIn encUnary) (hw : ComputableInPolyTime w encIn encUnary)
    (hd : ComputableInPolyTime d encIn encNat) (hu : ComputableInPolyTime u encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) (hsrc : ComputableInPolyTime src encIn eWireExpr)
    (hbase : ComputableInPolyTime base encIn encNat) :
    ComputableInPolyTime
      (fun x => (s x).buildAugmentedWriterCheck (a := a x) (w := w x) (d x) (u x) (n x) []
        (src x) (base x))
      encIn (encProd eDagState encUnary) := by
  have hcmd : ComputableInPolyTime
      (fun x => DagWires.commandExpr (a x) (w x) (d x) (u x) (src x)) encIn eSubstExpr := by
    dsimp only [DagWires.commandExpr]
    fun_prop
  have hread : ComputableInPolyTime
      (fun x => DagWires.readTraceExpr (a x) (w x) (d x + u x) (base x)) encIn eSubstExpr := by
    dsimp only [DagWires.readTraceExpr]
    fun_prop
  simp only [DagState.buildAugmentedWriterCheck, DagState.buildAugmentedReadCheck,
    DagState.buildAdviceTraceCheck, List.length_nil, List.map_nil]
  fun_prop

/-! ### Value routing and the event circuitry -/

/-- Matching-selector comparator code of `DagState.buildRouteValues`, in unary `(k, width)`. -/
private theorem comparator_matching_code_polyTime (up : Bool) {k width : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hw : ComputableInPolyTime width encIn encUnary) :
    ComputableInPolyTime
      (fun x => (comparator
        (routeValuesCircuit.matchingSelector (Fin.castSucc : Fin (k x) → Fin (k x + 1))
          (Fin.last (k x)) (width x)) up).code)
      encIn encCode := by
  have hk1 := unary_add' hk (const 1)
  refine bitonicSortTraceCircuit.comparator_uniform (key := fun x =>
    routeValuesCircuit.matchingSelector (Fin.castSucc : Fin (k x) → Fin (k x + 1))
      (Fin.last (k x)) (width x)) up (unary_add' hk1 hw) hk1 ?_
  let ekey := Circuit.encWithFinUnary encIn (fun x => k x + 1)
  refine (Circuit.computableInPolyTime_withFinUnary_val_binary
    (id' (encIn := ekey))).of_enc_eq fun ⟨x, j⟩ => congrArg _ ?_
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [routeValuesCircuit.matchingSelector]

/-- One bit of `DagBroadcast.scansWireExpr`, on the bit count so far and the expression. -/
private def scansStep (par : ℕ × ℕ) (st : ℕ × WireExpr) : ℕ × WireExpr :=
  let rem := st.1
  let bit := par.2 - (rem + 1)
  (rem + 1, WireExpr.cond 0 (2 * par.1)
    (WireExpr.cond 0 par.1 (WireExpr.shiftE (bit * par.1)) (WireExpr.shiftE (par.2 * par.1)))
    st.2)

private theorem scansStep_iter (count width : ℕ) :
    ∀ k, (scansStep (count, width))^[k] (0, WireExpr.idE) =
      (k, DagBroadcast.scansWireExpr count width k)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', scansStep_iter count width k]
    rfl

-- One scan bit prepends two conditional tokens and two shifts. The accumulated
-- expression occurs once, so its length cancels from this growth estimate.
private theorem scansStep_growth (count width : ℕ) (st : ℕ × WireExpr) :
    (encProd encUnary eWireExpr (scansStep (count, width) st)).length ≤
      (encProd encUnary eWireExpr st).length + 20 * ((encNat count).length + width + 20) := by
  rcases st with ⟨k, acc⟩
  have hshift (j : ℕ) (hj : j ≤ width) : (j * count).size ≤ width + count.size :=
    (Nat.size_mul_le _ _).trans (Nat.add_le_add_right ((Nat.size_le_self _).trans hj) _)
  have hbit := hshift _ (Nat.sub_le width (k + 1))
  have hwidth := hshift width le_rfl
  have hdouble := Nat.size_mul_le 2 count
  have hone : (1 : ℕ).size = 1 := rfl
  have htwo : (2 : ℕ).size = 2 := rfl
  enc_len [scansStep, eWireExpr, Function.Embedding.coeFn_mk, WireExpr.shiftE, wireToFlat,
    encList_append, eWireTok_apply, eWireTok_toSum, length_encNat_eq_size, Nat.size_zero]

@[local fun_prop]
private theorem scansWireExpr_polyTime {count width rem : γ → ℕ}
    (hc : ComputableInPolyTime count encIn encNat)
    (hw : ComputableInPolyTime width encIn encUnary)
    (hrem : ComputableInPolyTime rem encIn encUnary) :
    ComputableInPolyTime (fun x => DagBroadcast.scansWireExpr (count x) (width x) (rem x))
      encIn eWireExpr := by
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × WireExpr) => scansStep q.1 q.2)
      (encProd (encProd encNat encUnary) (encProd encUnary eWireExpr))
      (encProd encUnary eWireExpr) := by
    dsimp only [scansStep]
    fun_prop
  have hiter := iterateWith_of_bounded_growth (step := scansStep) (hc.prod hw) hrem
    ((const (encOut := encUnary) 0).prod (const WireExpr.idE)) hstep (by growth_poly)
    (fun x => scansStep_growth (count x) (width x))
  exact (snd' hiter).of_enc_eq fun x => by simp only [scansStep_iter]

@[local fun_prop]
private theorem buildBroadcast_polyTime {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily}
    {count k width : γ → ℕ} (hs : ComputableInPolyTime s encIn eDagState)
    (hc : ComputableInPolyTime count encIn encNat) (hk : ComputableInPolyTime k encIn encUnary)
    (hw : ComputableInPolyTime width encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildBroadcast (count x) (k x) (width x))
      encIn (encProd eDagState encUnary) := by
  have hout : ComputableInPolyTime
      (fun x => DagBroadcast.broadcastOutputExpr (count x) (k x + 1) (width x))
      encIn eWireExpr := by
    unfold DagBroadcast.broadcastOutputExpr
    polytime
  have hwB := unary_to_binary.comp hw
  have hkB := unary_to_binary.comp hk
  dsimp only [DagState.buildBroadcast]
  fun_prop

@[local fun_prop]
private theorem buildRouteValues_polyTime {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily}
    {k d width : γ → ℕ} (hs : ComputableInPolyTime s encIn eDagState)
    (hk : ComputableInPolyTime k encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hw : ComputableInPolyTime width encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildRouteValues (k x) (d x) (width x))
      encIn (encProd eDagState encUnary) := by
  have h1 := buildSortTrace_polyTime hs (by polytime) (comparator_matching_code_polyTime true hk hw)
    (comparator_matching_code_polyTime false hk hw) hd
  have haw : ComputableInPolyTime (fun x => DagBroadcast.answerWiringExpr (k x + 1) (width x))
      encIn eWireExpr := by
    unfold DagBroadcast.answerWiringExpr
    polytime
  have hwB := unary_to_binary.comp hw
  have hkB := unary_to_binary.comp hk
  dsimp only [DagState.buildRouteValues]
  fun_prop

@[local fun_prop]
private theorem compactLookupSubstExpr_polyTime {w ticks progLen : γ → ℕ}
    {opcodes argsA argsB argsC : γ → List ℕ} (hw : ComputableInPolyTime w encIn encUnary)
    (ht : ComputableInPolyTime ticks encIn encNat)
    (hpl : ComputableInPolyTime progLen encIn encUnary)
    (hop : ComputableInPolyTime opcodes encIn (encList encNat))
    (haA : ComputableInPolyTime argsA encIn (encList encNat))
    (haB : ComputableInPolyTime argsB encIn (encList encNat))
    (haC : ComputableInPolyTime argsC encIn (encList encNat)) :
    ComputableInPolyTime (fun x => DagWires.compactLookupSubstExpr (w x) (ticks x) (progLen x)
      (opcodes x) (argsA x) (argsB x) (argsC x)) encIn eSubstExpr := by
  have hwB := unary_to_binary.comp hw
  have hkB := unary_to_binary.comp (pcBits_polyTime hpl)
  dsimp only [DagWires.compactLookupSubstExpr]
  polytime

@[local fun_prop]
private theorem buildFetchRowsRaw_polyTime {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily}
    {w k t : γ → ℕ} {L : γ → ClockLeaves} (hs : ComputableInPolyTime s encIn eDagState)
    (hw : ComputableInPolyTime w encIn encUnary) (hk : ComputableInPolyTime k encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildFetchRowsRaw (w x) (k x) (t x) (L x))
      encIn (encProd eDagState encUnary) := by
  have hpl := eClockLeaves_progLen_polyTime hL
  have hwB : ComputableInPolyTime w encIn encNat := by polytime
  have hkB : ComputableInPolyTime (fun x => pcBits (L x).progLen) encIn encNat := by
    unfold pcBits
    polytime
  dsimp only [DagState.buildFetchRowsRaw, DagState.buildFetchRaw, DagState.buildCompactLookup,
    DagState.buildInstructionDecoder]
  fun_prop

@[local fun_prop]
private theorem buildActionClockRaw_polyTime
    {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily} {r w k t : γ → ℕ}
    {L : γ → ClockLeaves} (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat) (hw : ComputableInPolyTime w encIn encUnary)
    (hk : ComputableInPolyTime k encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildActionClockRaw (r x) (w x) (k x) (t x) (L x))
      encIn (encProd eDagState encUnary) := by
  have hwB := unary_to_binary.comp hw
  dsimp only [DagState.buildActionClockRaw, DagState.buildShiftRows, DagState.buildPrepare,
    DagState.buildJointRaw, DagState.buildAfterFetch, DagWires.regPinsExpr, DagWires.rowPinsExpr]
  fun_prop

/-- The event circuitry builder `DagState.buildEventCircuitryRaw` is polynomial-time, for a
binary register count, a unary word width, a binary bus width and tick count, and computed clock
leaves. The index of the circuitry's node is returned in unary. -/
theorem buildEventCircuitryRaw_polyTime
    {s : γ → Boolean.DagState WireExpr SubstExpr AugFamily} {r w k t : γ → ℕ}
    {L : γ → ClockLeaves} (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat) (hw : ComputableInPolyTime w encIn encUnary)
    (hk : ComputableInPolyTime k encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildEventCircuitryRaw (r x) (w x) (k x) (t x) (L x))
      encIn (encProd eDagState encUnary) := by
  have hwB := unary_to_binary.comp hw
  dsimp only [DagState.buildEventCircuitryRaw, DagState.buildRowAux, DagState.buildShiftRows,
    DagState.buildJoin, DagState.buildComparisonBankRaw, DagState.buildEmitRowRaw,
    DagWires.rowPinsExpr, DagWires.emitterPinsExpr]
  fun_prop

/-- The clock leaves `ClockLeaves.ofFamilies` of fixed families and a fixed program are
polynomial-time in a unary word width and bus width. -/
theorem clockLeaves_ofFamilies_polyTime (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Jobs.Instruction .exact r)) {w k : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime
      (fun x => ClockLeaves.ofFamilies emit addr sel cmp family alu (w x) (k x) p)
      encIn eClockLeaves :=
  eClockLeaves_mk_polyTime (addr.uniform.comp ((const p.length).prod hk))
    (family.uniform.comp ((const r).prod hw)) (alu.uniform.comp ((const r).prod hw))
    (OutputBuses.allInputs_uniform (const r) hw hk) (sel.uniform.comp ((const 0).prod hk))
    (cmp.uniform.comp ((const r).prod hk)) (emit.uniform.comp (hw.prod hk)) (const p.length)
    (const _) (const _) (const _) (const _)

end BuildersPolyTime

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
