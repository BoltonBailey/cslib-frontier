/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagChecker
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEncoding
import CslibFrontier.Computability.Circuit.Boolean.CodeTemplate
import CslibFrontier.Computability.Circuit.Boolean.Sorting.LayerEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time builders for traced bitonic sorters and the memory checker

The register-trace compiler builds its circuit as a `Dag WireExpr SubstExpr AugFamily` by appending
nodes to a `DagState`. This module shows that the builders of the traced bitonic sorter, from
`CircuitDagSortBuilder`, and of the memory checker, from `CircuitDagChecker`, run in polynomial
time, as functions of the state under `eDagState` and of their parameters. The sorter has `2 ^ d`
records, so its depth `d` is given in unary and the record width in binary. The record count and
trace size are exponential in `d`, so they are computed in binary.

The builder `DagState.buildSortTraceAux` appends a fixed number of nodes per level of the sorter.
Each node's encoding has length linear in the number of nodes so far and in the bit lengths of the
level's widths, which are linear in the depth. So the state grows by a polynomial amount per level,
and the `d`-fold iteration of one level is polynomial-time by `iterateWith_spec`.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eDagState`: the encoding of a builder state by
  its node list under `eAugNode`.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.buildSortTrace_polyTime`: the traced bitonic
  sorter builder `DagState.buildSortTrace` is polynomial-time for a unary depth, a binary record
  width and polynomial-time comparator codes.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.buildTraceCheck_polyTime`: the memory checker
  builder `DagState.buildTraceCheck` is polynomial-time for a unary depth, address width and word
  width.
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

private theorem augNode_balanced_polyTime {n op unit k : γ → ℕ} {fam : γ → AugFamily}
    (hn : ComputableInPolyTime n encIn encNat) (hop : ComputableInPolyTime op encIn encUnary)
    (hunit : ComputableInPolyTime unit encIn encUnary) (hk : ComputableInPolyTime k encIn encNat)
    (hfam : ComputableInPolyTime fam encIn eAugFamily) :
    ComputableInPolyTime (fun x => (DagNode.balanced (n x) (op x) (unit x) (k x) (fam x) :
      DagNode WireExpr SubstExpr AugFamily)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_balanced_polyTime hn hop hunit hk hfam)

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

-- A layer uses these row widths and scatter offsets.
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

private theorem length_buildLayer_enc (s : Boolean.DagState WireExpr SubstExpr AugFamily)
    (r n cmp : ℕ) (hcmp : cmp ≤ s.nodes.length) :
    let (next, root) := s.buildLayer r n cmp
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 5 ∧
      (eDagState next).length ≤
        (eDagState s).length + 800 * (s.nodes.length + r.size + n.size + 20) := by
  set B := s.nodes.length + r.size + n.size + 20
  have h2s : (2 : ℕ).size = 2 := by decide
  obtain ⟨hrr, h2r, h2rr, hn2, hnr, hnnr, hnrr, hn2rr, hleft, hright⟩ := layer_sizes n r
  have hgE : (eWireExpr (DagSort.gatherExpr n r)).length ≤ 14 * (12 * B) := by
    refine (length_arithmeticWire_le (DagSort.gatherExpr n r) (5 * B) ?_).trans ?_ <;>
      simp [DagSort.gatherExpr, wireToFlat] <;> omega
  have hsE : (eWireExpr (DagSort.layerScatterExpr n r)).length ≤ 18 * (12 * B) := by
    refine (length_arithmeticWire_le (DagSort.layerScatterExpr n r) (5 * B) ?_).trans ?_ <;>
      simp [DagSort.layerScatterExpr, wireToFlat] <;> omega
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

private theorem length_buildChain_enc (s : Boolean.DagState WireExpr SubstExpr AugFamily)
    (input a b n m r fst snd : ℕ) (hfst : fst ≤ s.nodes.length) (hsnd : snd ≤ s.nodes.length) :
    let (next, root) := s.buildChain input a b n m r fst snd
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 5 ∧
      (eDagState next).length ≤
        (eDagState s).length + 200 *
          (s.nodes.length + input.size + a.size + b.size + n.size + m.size + r.size + 20) := by
  obtain ⟨-, hright, -, -, ha2, hout⟩ := routing_sizes a b m r
  have hidE : (eWireExpr WireExpr.idE).length ≤ 15 :=
    length_arithmeticWire_le WireExpr.idE 7 (by simp [wireToFlat])
  have hnr := Nat.size_mul_le n r
  have hin := Nat.size_add_le_max (a * 2) (b * 2 + m * r)
  build_enc DagState.buildChain

/-! ### The traced bitonic sorter -/

section BuildersPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] arity_polyTime mergeTraceSize_polyTime sortTraceSize_polyTime
  dagState_push_polyTime augNode_leaf_polyTime augNode_comp_polyTime augNode_replicate_polyTime
  augNode_parallel_polyTime augNode_wire_polyTime augNode_balanced_polyTime
  wireExpr_affine_polyTime wireExpr_digits_polyTime wireExpr_cond_polyTime

-- The `d` levels of a sorter builder append a fixed number of nodes each. Fix the root tuple and
-- the encoding bound of one level, and charge each level against the final depth.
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

end BuildersPolyTime

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
