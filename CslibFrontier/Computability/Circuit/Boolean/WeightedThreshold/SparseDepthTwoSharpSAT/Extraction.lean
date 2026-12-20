/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.PolyTime

/-!
# Depth-Two Sparse Threshold Normal Form Extraction

Implements executable extraction of depth-`≤ 2` integer-weight threshold circuits into a flat
sparse normal form (`extractSparseForm`, using strict integer inequality `bias < ∑ wᵢ xᵢ`,
equivalent over `ℤ` to `bias + 1 ≤ ∑ wᵢ xᵢ`), together with the syntactic wire-sparsity guard
(`sparseDepthTwoGuard`, `sparseDepthTwoGuardBool`), unconditional structural and degree bounds
(`extractSparseForm_invariants`), exact Boolean semantic equivalence (`eval_extractSparseForm`,
bridging `Circuit.eval_eq_getD` and `evalCode` over `x.2.code.1`), and `ComputableInPolyTime`
certificates (`computableInPolyTime_sparseDepthTwoGuardBool`,
`computableInPolyTime_extractSparseForm`).

`sparseDepthTwoGuard c x` permits depth-`0` direct-input outputs as well as depth-`1`/`2` gates
and charges every raw gate argument slot (`x.2.program.cost IntThreshold.Op.arity ≤ c * x.1`),
including top-gate and dead-gate slots.

This module is Layer 1 of the sparse depth-2 threshold `#SAT` pipeline, supporting subsequent
variable-partitioning and dominance-counting layers.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.BottomGate`, `SparseCircuitForm`:
  flat depth-two normal-form records, encoded with unary input arity (`n : encUnary`) and signed
  binary weights and biases (`encIntBin`).
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.gateDeg`: nonzero input-weight count
  of a `BottomGate`.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.sparseDepthTwoGuard`,
  `sparseDepthTwoGuardBool`: depth `≤ 2` and syntactic wire-cost `≤ c * n` guard.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.extractSparseForm`: depth-`≤ 2` normal
  form extraction from `Circuit IntThreshold.signature n 1`.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.evalBottomGate`, `evalSparseForm`:
  Boolean evaluation of normal-form circuits.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.sparseDepthTwoGuardBool_eq`:
  correctness of the Boolean guard checker.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.extractSparseForm_n`,
  `extractSparseForm_invariants`: unconditional input-arity preservation, dense weight-list lengths,
  and bottom-layer degree bounded by raw circuit wire cost.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.eval_extractSparseForm`: semantic
  equivalence of `extractSparseForm` on depth-`≤ 2` circuits.
* `Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo.computableInPolyTime_extractSparseForm`,
  `computableInPolyTime_sparseDepthTwoGuardBool`: polynomial-time multi-tape TM certificates.
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo

open Turing.MultiTapeTM Cslib.Circuits

/-- A bottom-layer integer-weight threshold gate together with its aggregated top-gate weight. -/
structure BottomGate where
  /-- Aggregated weight of this gate inside the top threshold gate. -/
  topW : ℤ
  /-- Dense length-`n` list of input-variable weights. -/
  weights : List ℤ
  /-- Strict integer threshold bias (`bias < ∑ w_i * x_i`). -/
  bias : ℤ
  deriving DecidableEq, Inhabited

/-- Multi-tape encoding of `BottomGate` (`topW`, `weights`, `bias` in signed binary `encIntBin`). -/
enc_structure encBottomGate : BottomGate where
  topW : encIntBin,
  weights : (encList encIntBin),
  bias : encIntBin

/-- Normal form of a depth-`≤ 2` single-output `IntThreshold` circuit over `n` Boolean inputs. -/
structure SparseCircuitForm where
  /-- Number of input variables. -/
  n : ℕ
  /-- Direct input-wire weights into the top threshold gate (length `n`). -/
  topDirect : List ℤ
  /-- Strict integer bias of the top threshold gate. -/
  topBias : ℤ
  /-- Deduplicated bottom-layer threshold gates reachable from the top gate. -/
  bottomGates : List BottomGate
  deriving DecidableEq, Inhabited

/-- Multi-tape encoding of `SparseCircuitForm` (unary input arity `n : encUnary`, signed binary
`topDirect`/`topBias` in `encIntBin`, and `bottomGates`). -/
enc_structure encSparseCircuitForm : SparseCircuitForm where
  n : encUnary,
  topDirect : (encList encIntBin),
  topBias : encIntBin,
  bottomGates : (encList encBottomGate)

/-- Wire-sparsity and depth-two promise on `Circuit IntThreshold.signature n 1`: depth at most `2`
and total gate arity (wire count) at most `c * n`. -/
@[expose] def sparseDepthTwoGuard (c : ℕ) (x : Σ n, Circuit IntThreshold.signature n 1) : Prop :=
  x.2.depth ≤ 2 ∧ x.2.program.cost IntThreshold.Op.arity ≤ c * x.1

/-- Decidable Boolean checker for `sparseDepthTwoGuard c x`. -/
def sparseDepthTwoGuardBool (c : ℕ)
    (x : Σ n, Circuit IntThreshold.signature n 1) : Bool :=
  decide (x.2.depth ≤ 2) && decide ((x.2.code.1.map fun g => g.2.length).sum ≤ c * x.1)

private theorem sum_code_lengths_eq_cost {n m : ℕ} (C : Circuit IntThreshold.signature n m) :
    (C.code.1.map fun g => g.2.length).sum = C.program.cost IntThreshold.Op.arity := by
  change (C.program.code.map fun g => g.2.length).sum = C.program.cost IntThreshold.Op.arity
  rw [Program.code_eq_ofFn_lines, Program.cost_eq_sum, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def, Line.length_code_snd]

/-- `sparseDepthTwoGuardBool c x` decides `sparseDepthTwoGuard c x`. -/
theorem sparseDepthTwoGuardBool_eq (c : ℕ) (x : Σ n, Circuit IntThreshold.signature n 1) :
    sparseDepthTwoGuardBool c x = true ↔ sparseDepthTwoGuard c x := by
  simp only [sparseDepthTwoGuardBool, Bool.and_eq_true, decide_eq_true_eq, sparseDepthTwoGuard]
  rw [sum_code_lengths_eq_cost]

private theorem computableInPolyTime_arity :
    ComputableInPolyTime (fun x : Σ n, Circuit IntThreshold.signature n 1 => x.1)
      (encIntThresholdCircuit 1) encUnary :=
  (Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
    encIntThresholdOp 1).fst'

private theorem computableInPolyTime_code_fst :
    ComputableInPolyTime (fun x : Σ n, Circuit IntThreshold.signature n 1 => x.2.code.1)
      (encIntThresholdCircuit 1) (encList (encProd encIntThresholdOp (encList encNat))) :=
  (Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
    encIntThresholdOp 1).snd'.fst'

private theorem computableInPolyTime_code_snd :
    ComputableInPolyTime (fun x : Σ n, Circuit IntThreshold.signature n 1 => x.2.code.2)
      (encIntThresholdCircuit 1) (encList encNat) :=
  (Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
    encIntThresholdOp 1).snd'.snd'

/-- Polynomial-time computability of `sparseDepthTwoGuardBool c`. -/
theorem computableInPolyTime_sparseDepthTwoGuardBool (c : ℕ) :
    ComputableInPolyTime (sparseDepthTwoGuardBool c) (encIntThresholdCircuit 1) encBool := by
  have _ := Circuit.computableInPolyTime_circuitDepth (σ := IntThreshold.signature)
    encIntThresholdOp 1
  have _ := computableInPolyTime_arity
  have _ := computableInPolyTime_code_fst
  polytime [sparseDepthTwoGuardBool]

/-! ### Depth-Two Normal Form Extraction -/

/-- Internal decoded representation of an `IntThreshold` gate before wire aggregation. -/
private structure RawGate where
  /-- Dense weight list of the gate (`List.ofFn op.weight`). -/
  weights : List ℤ
  /-- Strict integer threshold bias (`op.bias`). -/
  bias : ℤ
  /-- Input wire indices of the gate. -/
  inputs : List ℕ
  deriving DecidableEq

private instance : Inhabited RawGate := ⟨⟨[], 0, []⟩⟩

/-- Multi-tape encoding of `RawGate` (`weights`/`bias` in signed binary, `inputs` in binary). -/
private enc_structure encRawGate : RawGate where
  weights : (encList encIntBin),
  bias : encIntBin,
  inputs : (encList encNat)

/-- Aggregate edge weights targeting each input wire `0 .. n - 1` into a dense length-`n` list. -/
private def aggWeightsForWire (n : ℕ) (pairs : List (ℤ × ℕ)) : List ℤ :=
  (List.range n).map fun v => ((pairs.filter fun p => p.2 == v).map Prod.fst).sum

/-- Convert a `RawGate` with top-gate weight `tw` into a `BottomGate`. -/
private def rawGateToBottom (n : ℕ) (tw : ℤ) (rg : RawGate) : BottomGate :=
  ⟨tw, aggWeightsForWire n (rg.weights.zip rg.inputs), rg.bias⟩

/-- Decode all gates of `x` into `RawGate` records. -/
private def rawGateList (x : Σ n, Circuit IntThreshold.signature n 1) : List RawGate :=
  x.2.code.1.map fun g => RawGate.mk (List.ofFn g.1.weight) g.1.bias g.2

/-- Primary output wire index of `x`. -/
private def rawOutWire (x : Σ n, Circuit IntThreshold.signature n 1) : ℕ :=
  x.2.code.2.getD 0 0

/-- Top gate record selected by `rawOutWire x - x.1`. -/
private def rawTopGate (x : Σ n, Circuit IntThreshold.signature n 1) : RawGate :=
  (rawGateList x).getD (rawOutWire x - x.1) default

/-- Aggregated top-gate weight targeting bottom gate `idx` in `x`. -/
private def extractTopW (x : Σ n, Circuit IntThreshold.signature n 1) (idx : ℕ) : ℤ :=
  let topGate := rawTopGate x
  (((topGate.weights.zip topGate.inputs).filter fun r => r.2 == x.1 + idx).map Prod.fst).sum

/-- Extract `SparseCircuitForm` from any `Circuit IntThreshold.signature n 1`. -/
def extractSparseForm (x : Σ n, Circuit IntThreshold.signature n 1) :
    SparseCircuitForm :=
  let cands := (rawGateList x).zipIdx.map fun p =>
    rawGateToBottom x.1 (extractTopW x p.2) p.1
  ⟨x.1,
    if rawOutWire x < x.1 then
      (List.range x.1).map fun v => if v == rawOutWire x then (1 : ℤ) else 0
    else aggWeightsForWire x.1 ((rawTopGate x).weights.zip (rawTopGate x).inputs),
    if rawOutWire x < x.1 then 0 else (rawTopGate x).bias,
    if rawOutWire x < x.1 then [] else cands.filter fun g => decide (g.topW ≠ 0)⟩

/-- Evaluate a `BottomGate` on an assignment `x : Fin n → Bool`. -/
@[expose] def evalBottomGate {n : ℕ} (g : BottomGate) (x : Fin n → Bool) : Bool :=
  decide (g.bias < ∑ i : Fin n, g.weights.getD i.val 0 * ((x i).toNat : ℤ))

/-- Evaluate a `SparseCircuitForm` on an assignment `x : Fin F.n → Bool`. -/
@[expose] def evalSparseForm (F : SparseCircuitForm) (x : Fin F.n → Bool) : Bool :=
  decide (F.topBias <
    (∑ i : Fin F.n, F.topDirect.getD i.val 0 * ((x i).toNat : ℤ)) +
    (F.bottomGates.map fun g => if evalBottomGate g x then g.topW else 0).sum)

/-- Number of nonzero input weights in a bottom gate. -/
@[expose] def gateDeg (g : BottomGate) : ℕ := g.weights.countP (· != 0)

private theorem length_aggWeightsForWire (n : ℕ) (pairs : List (ℤ × ℕ)) :
    (aggWeightsForWire n pairs).length = n := by
  simp only [aggWeightsForWire, List.length_map, List.length_range]

private theorem getD_aggWeightsForWire {n : ℕ} (pairs : List (ℤ × ℕ)) {v : ℕ} (hv : v < n) :
    (aggWeightsForWire n pairs).getD v 0 =
      ((pairs.filter fun p => p.2 == v).map Prod.fst).sum := by
  simp only [aggWeightsForWire, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hv, Option.map_some, Option.getD_some]

private theorem mem_of_filter_zip_sum_ne_zero {w : List ℤ} {wires : List ℕ} {v : ℕ}
    (h : (((w.zip wires).filter fun p => p.2 == v).map Prod.fst).sum ≠ 0) : v ∈ wires := by
  by_contra hv
  have hnil : (w.zip wires).filter (fun p => p.2 == v) = [] :=
    List.filter_eq_nil_iff.mpr fun p hp hbeq => hv (beq_iff_eq.mp hbeq ▸ (List.of_mem_zip hp).2)
  exact h (by simp only [hnil, List.map_nil, List.sum_nil])

private theorem countP_aggWeights_le {n : ℕ} (w : List ℤ) (wires : List ℕ) :
    (aggWeightsForWire n (w.zip wires)).countP (· != 0) ≤ wires.length := by
  rw [aggWeightsForWire, List.countP_map, List.countP_eq_length_filter]
  set sub := (List.range n).filter fun v =>
    (((w.zip wires).filter fun p => p.2 == v).map Prod.fst).sum != 0
  calc sub.length = sub.toFinset.card :=
        (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm
    _ ≤ wires.toFinset.card := Finset.card_le_card fun v hv =>
        List.mem_toFinset.mpr (mem_of_filter_zip_sum_ne_zero
          (bne_iff_ne.mp (List.mem_filter.mp (List.mem_toFinset.mp hv)).2))
    _ ≤ wires.length := List.toFinset_card_le wires

private theorem filter_zip_sum_eq_sum_fin (w : List ℤ) (wires : List ℕ)
    (hlen : w.length = wires.length) (t : ℕ) :
    (((w.zip wires).filter fun p => p.2 == t).map Prod.fst).sum =
      ∑ k : Fin wires.length with wires.getD k.val 0 = t, w.getD k.val 0 := by
  induction w generalizing wires with
  | nil => cases wires <;> simp_all
  | cons a w ih =>
    cases wires with
    | nil => simp at hlen
    | cons u us =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.length_cons, Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        List.getD_cons_zero, List.getD_cons_succ]
      rw [← Finset.sum_filter, ← ih us hlen]
      by_cases hut : u = t <;> simp [hut]

private theorem eval_gate_code_eq {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (a : Fin n → Bool) {j : ℕ} (hj : j < C.size) :
    let trace := evalCode IntThreshold.interpretation false (List.ofFn a) C.code.1
    let g := C.code.1[j]'(by rw [Circuit.length_code_fst]; exact hj)
    trace.getD (n + j) false =
      decide (g.1.bias < ∑ k : Fin g.2.length,
        (List.ofFn g.1.weight).getD k.val 0 *
          ((trace.getD (g.2.getD k.val 0) false).toNat : ℤ)) := by
  intro trace g
  have hcLen : C.code.1.length = C.size := Circuit.length_code_fst C
  have hget := getD_evalCode (σ := IntThreshold.signature) IntThreshold.interpretation false
    (List.ofFn a) ((List.length_ofFn (f := a)).symm ▸ C.isCodeFrom_code)
    (List.getElem?_eq_getElem (hcLen.symm ▸ hj))
  have har : g.2.length = g.1.arity := (C.isCodeFrom_code.getElem j (hcLen.symm ▸ hj)).1
  rw [List.length_ofFn] at hget
  rw [hget]
  dsimp only [IntThreshold.interpretation, g, trace]
  congr 2
  refine Fintype.sum_equiv (finCongr har).symm _ _ fun k => ?_
  have hk1 : k.val < (C.code.1[j]'(hcLen.symm ▸ hj)).1.arity := k.isLt
  have hk2 : k.val < (C.code.1[j]'(hcLen.symm ▸ hj)).2.length := k.isLt.trans_eq har.symm
  simp only [finCongr_symm_apply, Fin.val_cast, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hk1, ↓reduceDIte, Option.getD_some,
    List.getElem?_eq_getElem hk2, Option.elim_some, Fin.eta]

/-- Unconditional structural invariants of `extractSparseForm x`: input-arity preservation, dense
weight lengths, and bottom-layer degree bounded by raw circuit wire cost. -/
theorem extractSparseForm_invariants (x : Σ n, Circuit IntThreshold.signature n 1) :
    (extractSparseForm x).n = x.1 ∧
    (extractSparseForm x).topDirect.length = x.1 ∧
    (∀ g ∈ (extractSparseForm x).bottomGates, g.weights.length = x.1) ∧
    ((extractSparseForm x).bottomGates.map gateDeg).sum ≤
      x.2.program.cost IntThreshold.Op.arity := by
  dsimp only [extractSparseForm]
  split_ifs
  · simp
  · refine ⟨rfl, length_aggWeightsForWire _ _, fun g hg => ?_, ?_⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hg).1
      exact length_aggWeightsForWire _ _
    · refine (List.Sublist.sum_le_sum (List.filter_sublist.map gateDeg)
        fun _ _ => Nat.zero_le _).trans ?_
      have hcost : ((rawGateList x).zipIdx.map fun p => p.1.inputs.length).sum =
          x.2.program.cost IntThreshold.Op.arity := by
        rw [show (fun p : RawGate × ℕ => p.1.inputs.length) =
            (fun bg : RawGate => bg.inputs.length) ∘ Prod.fst from rfl,
          ← List.map_map, List.zipIdx_map_fst, rawGateList, List.map_map]
        exact sum_code_lengths_eq_cost x.2
      rw [← hcost, List.map_map]
      exact List.sum_le_sum fun p _ => countP_aggWeights_le _ _

private theorem bottom_gate_wires_lt_n {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (hd : C.depth ≤ 2) {outWire j : ℕ}
    (htopIdx : outWire - n < C.size) (hadd : n + (outWire - n) = outWire)
    (hout_mem : outWire ∈ C.code.2) (hj : j < C.size)
    (hjIn : n + j ∈ (C.code.1[outWire - n]'(by rw [Circuit.length_code_fst]; exact htopIdx)).2) :
    ∀ u ∈ (C.code.1[j]'(by rw [Circuit.length_code_fst]; exact hj)).2, u < n := by
  have hcLen : C.code.1.length = C.size := Circuit.length_code_fst C
  have hdepthTop : (Circuit.rawDepthTable n C.code.1).getD outWire 0 ≤ 2 := by
    refine le_trans ?_ ((Circuit.rawDepthCode_code_eq_depth C).symm ▸ hd)
    rw [Circuit.rawDepthCode, Circuit.rawDepthWithCode, ← List.foldl_map]
    exact List.mem_le_foldl_max (List.mem_map_of_mem hout_mem)
  have hd_j := Circuit.getD_rawDepthTable_wire_lt n C.code.1 (hcLen.symm ▸ htopIdx) hjIn
    ((C.isCodeFrom_code.getElem (outWire - n) (hcLen.symm ▸ htopIdx)).2 _ hjIn)
  rw [hadd] at hd_j
  intro u hu
  have hu_lt := (C.isCodeFrom_code.getElem j (hcLen.symm ▸ hj)).2 u hu
  have hd_u := Circuit.getD_rawDepthTable_wire_lt n C.code.1 (hcLen.symm ▸ hj) hu hu_lt
  by_contra hge
  have h1 := Circuit.one_le_getD_rawDepthTable_gate n C.code.1 (g := u - n) (by omega)
  rw [show n + (u - n) = u by omega] at h1
  omega

private theorem output_toNat_eq_getD_code {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    (C.outputs 0).toNat = C.code.2.getD 0 0 := by
  simp [Circuit.code, List.getD_eq_getElem?_getD]

private theorem getD_evalCode_input {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (a : Fin n → Bool) {u : ℕ} (hu : u < n) :
    (evalCode IntThreshold.interpretation false (List.ofFn a) C.code.1).getD u false =
      a ⟨u, hu⟩ := by
  rw [getD_evalCode_of_lt _ _ _ _ (by rw [List.length_ofFn]; exact hu)]
  simp [List.getD_eq_getElem?_getD, hu]

private theorem eval_extractSparseForm_gate_top {n m : ℕ} (w : List ℤ) (wires : List ℕ)
    (hlen : w.length = wires.length) (a : Fin n → Bool) (trace : List Bool)
    (htr_in : ∀ u (hu : u < n), trace.getD u false = a ⟨u, hu⟩)
    (hw : ∀ u ∈ wires, u < n ∨ ∃ j < m, u = n + j) :
    (∑ k : Fin wires.length, w.getD k.val 0 * ((trace.getD (wires.getD k.val 0) false).toNat : ℤ)) =
      (∑ i : Fin n, (aggWeightsForWire n (w.zip wires)).getD i.val 0 * ((a i).toNat : ℤ)) +
      (∑ j : Fin m, (((w.zip wires).filter fun p => p.2 == n + j.val).map Prod.fst).sum *
        ((trace.getD (n + j.val) false).toNat : ℤ)) := by
  simp only [getD_aggWeightsForWire, Fin.isLt, filter_zip_sum_eq_sum_fin _ _ hlen,
    Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, add_comm, Finset.sum_comm, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases hw _ (List.getD_mem 0 k.isLt) with hlt | ⟨j, hj, hEq⟩
  · rw [Finset.sum_eq_single_of_mem ⟨_, hlt⟩ (Finset.mem_univ _)
        (fun i _ hi => ite_eq_right fun h => absurd (Fin.ext h.symm) hi),
      Finset.sum_eq_zero (fun j _ => ite_eq_right fun _ => by omega)]
    simp only [↓reduceIte, add_zero, htr_in _ hlt]
  · rw [hEq, Finset.sum_eq_zero (fun i _ => ite_eq_right fun _ => by omega),
      Finset.sum_eq_single_of_mem ⟨j, hj⟩ (Finset.mem_univ _)
        (fun j' _ hj' => ite_eq_right fun h => absurd (Fin.ext (Nat.add_left_cancel h.symm)) hj')]
    simp only [↓reduceIte, zero_add]

private theorem eval_extractSparseForm_bottom {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (a : Fin n → Bool) (hd : C.depth ≤ 2) {outWire j : ℕ}
    (htopIdx : outWire - n < C.size) (hadd : n + (outWire - n) = outWire)
    (hout_mem : outWire ∈ C.code.2) (hj : j < C.size)
    (hjIn : n + j ∈ (C.code.1[outWire - n]'(by rw [Circuit.length_code_fst]; exact htopIdx)).2)
    (tw : ℤ) :
    let trace := evalCode IntThreshold.interpretation false (List.ofFn a) C.code.1
    let bg := C.code.1[j]'(by rw [Circuit.length_code_fst]; exact hj)
    evalBottomGate ⟨tw, aggWeightsForWire n ((List.ofFn bg.1.weight).zip bg.2), bg.1.bias⟩ a =
      trace.getD (n + j) false := by
  intro trace bg
  have hsum := eval_extractSparseForm_gate_top (m := 0) (List.ofFn bg.1.weight) bg.2
    ((List.length_ofFn (f := bg.1.weight)).trans
      (C.isCodeFrom_code.getElem j (Circuit.length_code_fst C ▸ hj)).1.symm)
    a trace (fun _ hu => getD_evalCode_input C a hu)
    fun u hu => Or.inl (bottom_gate_wires_lt_n C hd htopIdx hadd hout_mem hj hjIn u hu)
  rw [Fin.sum_univ_zero, add_zero] at hsum
  rw [eval_gate_code_eq C a hj, evalBottomGate, hsum]

private theorem sum_filter_nonzero_topW {n : ℕ} (cands : List BottomGate) (a : Fin n → Bool) :
    ((cands.filter fun g => decide (g.topW ≠ 0)).map
      fun g => if evalBottomGate g a then g.topW else 0).sum =
      (cands.map fun g => if evalBottomGate g a then g.topW else 0).sum := by
  induction cands with
  | nil => rfl
  | cons g gs ih =>
    by_cases h0 : g.topW = 0
    · simp only [List.filter_cons, h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons, ite_self, zero_add, ih]
    · simp only [List.filter_cons, decide_eq_true h0, ↓reduceIte, List.map_cons, List.sum_cons, ih]

private theorem eval_extractSparseForm_gate_sum (x : Σ n, Circuit IntThreshold.signature n 1)
    (hd : x.2.depth ≤ 2) (a : Fin x.1 → Bool) {outWire : ℕ}
    (htopIdx : outWire - x.1 < x.2.size) (hadd : x.1 + (outWire - x.1) = outWire)
    (hout_mem : outWire ∈ x.2.code.2) :
    let trace := evalCode IntThreshold.interpretation false (List.ofFn a) x.2.code.1
    let hcLen : x.2.code.1.length = x.2.size := Circuit.length_code_fst x.2
    let topGate := x.2.code.1[outWire - x.1]'(hcLen.symm ▸ htopIdx)
    let topPairs := (List.ofFn topGate.1.weight).zip topGate.2
    let cands := (rawGateList x).zipIdx.map fun p =>
      let tw := ((topPairs.filter fun q => q.2 == x.1 + p.2).map Prod.fst).sum
      rawGateToBottom x.1 tw p.1
    ((cands.filter fun g => decide (g.topW ≠ 0)).map
        fun g => if evalBottomGate g a then g.topW else 0).sum =
      ∑ j : Fin x.2.size, ((topPairs.filter fun p => p.2 == x.1 + j.val).map Prod.fst).sum *
        ((trace.getD (x.1 + j.val) false).toNat : ℤ) := by
  intro trace hcLen topGate topPairs cands
  rw [sum_filter_nonzero_topW, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp [cands, rawGateList, hcLen]) fun j hj _ => ?_
  simp only [cands, rawGateList, List.length_map, List.length_zipIdx, hcLen] at hj
  simp only [cands, rawGateList, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn,
    Nat.zero_add, rawGateToBottom]
  set tw := ((topPairs.filter fun q => q.2 == x.1 + j).map Prod.fst).sum
  by_cases htw : tw = 0
  · simp [htw]
  · rw [eval_extractSparseForm_bottom x.2 a hd htopIdx hadd hout_mem hj
      (mem_of_filter_zip_sum_ne_zero htw) tw]
    cases trace.getD (x.1 + j) false <;> simp

/-- The extracted normal form preserves the input wire count `x.1`. -/
theorem extractSparseForm_n (x : Σ n, Circuit IntThreshold.signature n 1) :
    (extractSparseForm x).n = x.1 := by
  dsimp only [extractSparseForm]

private theorem evalSparseForm_eq_mk {F : SparseCircuitForm} {n : ℕ} (hn : F.n = n)
    (a : Fin n → Bool) :
    evalSparseForm F (fun i => a (Fin.cast hn i)) =
      decide (F.topBias <
        (∑ i : Fin n, F.topDirect.getD i.val 0 * ((a i).toNat : ℤ)) +
        (F.bottomGates.map fun g => if evalBottomGate g a then g.topW else 0).sum) := by
  subst hn
  rfl

private theorem eval_extractSparseForm_gate (x : Σ n, Circuit IntThreshold.signature n 1)
    (hd : x.2.depth ≤ 2) (a : Fin x.1 → Bool)
    (hnle : ¬ rawOutWire x < x.1) :
    evalSparseForm (extractSparseForm x) (fun i => a (Fin.cast (extractSparseForm_n x) i)) =
      x.2.eval IntThreshold.interpretation a 0 := by
  let trace := evalCode IntThreshold.interpretation false (List.ofFn a) x.2.code.1
  have houtEq := output_toNat_eq_getD_code x.2
  rw [Circuit.eval_eq_getD x.2 IntThreshold.interpretation false a 0, houtEq]
  set outWire := x.2.code.2.getD 0 0
  have hnle' : ¬ outWire < x.1 := hnle
  have hbound : outWire < x.1 + x.2.size := houtEq ▸ (x.2.outputs 0).toNat_lt
  have htopIdx : outWire - x.1 < x.2.size := by omega
  have hadd : x.1 + (outWire - x.1) = outWire := by omega
  have hcLen : x.2.code.1.length = x.2.size := Circuit.length_code_fst x.2
  set topGate := x.2.code.1[outWire - x.1]'(hcLen.symm ▸ htopIdx)
  have hrawTop : (rawGateList x).getD (outWire - x.1) default =
      ⟨List.ofFn topGate.1.weight, topGate.1.bias, topGate.2⟩ := by
    simp [rawGateList, topGate, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hcLen.symm ▸ htopIdx)]
  have hfinEq := eval_extractSparseForm_gate_top (m := x.2.size) (List.ofFn topGate.1.weight)
    topGate.2 ((List.length_ofFn (f := topGate.1.weight)).trans
      (x.2.isCodeFrom_code.getElem (outWire - x.1) (hcLen.symm ▸ htopIdx)).1.symm)
    a trace (fun _ hu => getD_evalCode_input x.2 a hu) fun u hu => by
      have := (x.2.isCodeFrom_code.getElem (outWire - x.1) (hcLen.symm ▸ htopIdx)).2 u hu
      exact if hun : u < x.1 then Or.inl hun else Or.inr ⟨u - x.1, by omega, by omega⟩
  rw [← hadd, eval_gate_code_eq x.2 a htopIdx, evalSparseForm_eq_mk (extractSparseForm_n x) a,
    Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  dsimp only [extractSparseForm]
  simp only [hnle, ↓reduceIte]
  dsimp only [rawTopGate, extractTopW, rawOutWire]
  rw [show x.2.code.2.getD 0 0 = outWire from rfl, hrawTop]
  dsimp only
  rw [hfinEq, eval_extractSparseForm_gate_sum x hd a htopIdx hadd
    (houtEq ▸ List.mem_ofFn.mpr ⟨0, rfl⟩)]

/-- Semantic equivalence of `extractSparseForm` on any `Circuit IntThreshold.signature n 1`
with depth at most `2`. -/
theorem eval_extractSparseForm (x : Σ n, Circuit IntThreshold.signature n 1)
    (hd : x.2.depth ≤ 2) (a : Fin x.1 → Bool) :
    evalSparseForm (extractSparseForm x) (fun i => a (Fin.cast (extractSparseForm_n x) i)) =
      x.2.eval IntThreshold.interpretation a 0 := by
  by_cases hlt : rawOutWire x < x.1
  · rw [Circuit.eval_eq_getD x.2 IntThreshold.interpretation false a 0,
      output_toNat_eq_getD_code x.2, evalSparseForm_eq_mk (extractSparseForm_n x) a]
    dsimp only [extractSparseForm]
    simp only [hlt, ↓reduceIte, List.map_nil, List.sum_nil, add_zero]
    rw [getD_evalCode_input x.2 a (u := x.2.code.2.getD 0 0) hlt,
      Finset.sum_eq_single_of_mem ⟨rawOutWire x, hlt⟩ (Finset.mem_univ _) fun i _ hne => by
        simp [List.getD_eq_getElem?_getD, Fin.val_ne_of_ne hne]]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some, beq_self_eq_true, ↓reduceIte, one_mul]
    exact (show ∀ b : Bool, decide ((0 : ℤ) < b.toNat) = b from fun b => by cases b <;> decide) _
  · exact eval_extractSparseForm_gate x hd a hlt

@[local fun_prop]
private theorem computableInPolyTime_aggWeightsForWire :
    ComputableInPolyTime (fun p : ℕ × List (ℤ × ℕ) => aggWeightsForWire p.1 p.2)
      (encProd encUnary (encList (encProd encIntBin encNat))) (encList encIntBin) := by
  have _ := ComputableInPolyTime.range_binary'
    (ComputableInPolyTime.fst encUnary (encList (encProd encIntBin encNat)))
  polytime [aggWeightsForWire]

@[local fun_prop]
private theorem computableInPolyTime_gateToRawGate :
    ComputableInPolyTime
      (fun g : IntThreshold.Op × List ℕ => RawGate.mk (List.ofFn g.1.weight) g.1.bias g.2)
      (encProd encIntThresholdOp (encList encNat)) encRawGate := by
  have hop : ComputableInPolyTime (fun op : IntThreshold.Op => (List.ofFn op.weight, op.bias))
      encIntThresholdOp (encProd (encList encIntBin) encIntBin) :=
    ComputableInPolyTime.of_eq fun op => (encIntThresholdOp_apply op).symm
  have _ : ComputableInPolyTime (fun g : IntThreshold.Op × List ℕ => List.ofFn g.1.weight)
      (encProd encIntThresholdOp (encList encNat)) (encList encIntBin) :=
    hop.fst'.comp (ComputableInPolyTime.fst _ _)
  have _ : ComputableInPolyTime (fun g : IntThreshold.Op × List ℕ => g.1.bias)
      (encProd encIntThresholdOp (encList encNat)) encIntBin :=
    hop.snd'.comp (ComputableInPolyTime.fst _ _)
  polytime

@[local fun_prop]
private theorem computableInPolyTime_rawGateList :
    ComputableInPolyTime rawGateList (encIntThresholdCircuit 1) (encList encRawGate) := by
  have _ := computableInPolyTime_code_fst
  polytime [rawGateList]

@[local fun_prop]
private theorem computableInPolyTime_rawOutWire :
    ComputableInPolyTime rawOutWire (encIntThresholdCircuit 1) encNat := by
  have _ := computableInPolyTime_code_snd
  polytime [rawOutWire]

@[local fun_prop]
private theorem computableInPolyTime_rawTopGate :
    ComputableInPolyTime rawTopGate (encIntThresholdCircuit 1) encRawGate :=
  ComputableInPolyTime.listGetD_binary (encA := encRawGate) (default : RawGate)
    computableInPolyTime_rawGateList (by have _ := computableInPolyTime_arity; polytime)

@[local fun_prop]
private theorem computableInPolyTime_extractTopW :
    ComputableInPolyTime
      (fun q : (Σ n, Circuit IntThreshold.signature n 1) × ℕ => extractTopW q.1 q.2)
      (encProd (encIntThresholdCircuit 1) encUnary) encIntBin := by
  have _ := computableInPolyTime_arity
  polytime [extractTopW]

/-- Polynomial-time computability of `extractSparseForm` (with unary input arity `x.1` and signed
binary output weights/biases). -/
theorem computableInPolyTime_extractSparseForm :
    ComputableInPolyTime extractSparseForm (encIntThresholdCircuit 1) encSparseCircuitForm := by
  have _ := computableInPolyTime_arity
  have hcond : ComputableInPolyTime
      (fun x : Σ n, Circuit IntThreshold.signature n 1 => decide (rawOutWire x < x.1))
      (encIntThresholdCircuit 1) encBool :=
    ComputableInPolyTime.binary_lt' computableInPolyTime_rawOutWire
      (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_arity)
  have _ := ComputableInPolyTime.range_binary' computableInPolyTime_arity
  have _ := (ComputableInPolyTime.zipIdx encRawGate).comp computableInPolyTime_rawGateList
  unfold extractSparseForm
  refine encSparseCircuitForm_mk_polyTime computableInPolyTime_arity
    (ComputableInPolyTime.ite_decide hcond (by polytime) (by polytime))
    (ComputableInPolyTime.ite_decide hcond (by polytime) (by polytime))
    (ComputableInPolyTime.ite_decide hcond (by polytime) (by polytime [rawGateToBottom]))

private def sampleCancelOp0 : IntThreshold.Op :=
  ⟨2, fun i => if i.val = 0 then 2 else -1, 0⟩

private def sampleCancelOpDead : IntThreshold.Op :=
  ⟨5, fun _ => 1, 0⟩

private def sampleCancelOpTop : IntThreshold.Op :=
  ⟨2, fun i => if i.val = 0 then 1 else -1, 0⟩

private def sampleCancelCircuit : Circuit IntThreshold.signature 2 1 :=
  ⟨((Program.empty.gate ⟨sampleCancelOp0, fun _ => Wire.input 0⟩).gate
      ⟨sampleCancelOpDead, fun i => if i.val < 2 then Wire.input 0 else Wire.input 1⟩).gate
      ⟨sampleCancelOpTop, fun i => if i.val = 0 then Wire.gate 0 else Wire.input 1⟩,
    fun _ => Wire.gate 2⟩

private def sampleDirectOutputCircuit : Circuit IntThreshold.signature 2 1 :=
  ⟨Program.empty, fun _ => Wire.input 1⟩

private def sampleNullaryOutputCircuit : Circuit IntThreshold.signature 1 1 :=
  ⟨Program.empty.gate ⟨⟨0, Fin.elim0, -1⟩, Fin.elim0⟩, fun _ => Wire.gate 0⟩

-- Boundary checks for extraction, sharp raw-slot guard (`c = 5` vs `4`), repeated/canceling
-- weights, dead gate pruning, direct-input output, and zero-arity output gate.
private example :
    let xCancel : Σ n, Circuit IntThreshold.signature n 1 := ⟨2, sampleCancelCircuit⟩
    let xDirect : Σ n, Circuit IntThreshold.signature n 1 := ⟨2, sampleDirectOutputCircuit⟩
    let xNullary : Σ n, Circuit IntThreshold.signature n 1 := ⟨1, sampleNullaryOutputCircuit⟩
    sparseDepthTwoGuard 5 xCancel ∧
    ¬ sparseDepthTwoGuard 4 xCancel ∧
    extractSparseForm xCancel = ⟨2, [0, -1], 0, [⟨1, [1, 0], 0⟩]⟩ ∧
    evalSparseForm ⟨2, [0, -1], 0, [⟨1, [1, 0], 0⟩]⟩ (fun i => decide (i.val = 0)) = true ∧
    evalSparseForm ⟨2, [0, -1], 0, [⟨1, [1, 0], 0⟩]⟩ (fun _ => true) = false ∧
    xCancel.2.eval IntThreshold.interpretation (fun i => decide (i.val = 0)) 0 = true ∧
    xCancel.2.eval IntThreshold.interpretation (fun _ => true) 0 = false ∧
    sparseDepthTwoGuard 0 xDirect ∧
    extractSparseForm xDirect = ⟨2, [0, 1], 0, []⟩ ∧
    xDirect.2.eval IntThreshold.interpretation (fun i => decide (i.val = 1)) 0 = true ∧
    sparseDepthTwoGuard 0 xNullary ∧
    extractSparseForm xNullary = ⟨1, [0], -1, []⟩ ∧
    xNullary.2.eval IntThreshold.interpretation (fun _ => false) 0 = true := by
  intro xCancel xDirect xNullary
  refine ⟨⟨by decide, by decide⟩, fun ⟨_, h⟩ => ?_, ?_, by decide, by decide,
    by decide, by decide, ⟨by decide, by decide⟩, ?_, by decide, ⟨by decide, by decide⟩, ?_,
    by decide⟩
  · have hc9 : sampleCancelCircuit.program.cost IntThreshold.Op.arity = 9 := by decide
    dsimp only [xCancel] at h
    omega
  all_goals
    dsimp only [extractSparseForm, rawGateList, rawOutWire, rawTopGate, extractTopW]
    decide

end Cslib.Circuits.Boolean.WeightedThreshold.SparseDepthTwo
