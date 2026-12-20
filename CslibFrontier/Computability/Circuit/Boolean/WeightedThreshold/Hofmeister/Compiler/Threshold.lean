/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.SinglePrime
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Compiler.Internal.Layer
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Compiler.Internal.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Foundations.Data.List.FoldMax
import Mathlib.Data.List.GetD

/-!
# Executable DAG-shared depth-`d` Hofmeister compiler targeting `Threshold.signature`

Defines `compileIntThrDepthCircuit` / `compileIntThrDepth` compiling depth-`d` integer-weight
threshold circuits to unweighted depth-`(d + 1)` threshold circuits with `O(d)`-degree gate/wire
bounds and native `Turing.MultiTapeTM.ComputableInPolyTime` computability.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.compileIntThrDepthCircuit`: compiled unweighted
  threshold circuit for a fixed input arity `n`.
* `Cslib.Circuits.Boolean.WeightedThreshold.compileIntThrDepth`: executable DAG-shared depth-`d`
  Hofmeister compiler targeting unweighted `Threshold.signature`.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.eval_compileIntThrDepth`: exact semantic correctness on
  all circuits of depth `≤ d`.
* `Cslib.Circuits.Boolean.WeightedThreshold.thresholdDepth_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depth_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.totalFanIn_compileIntThrDepth_le`: depth, gate-count,
  and wire-count bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.computableInPolyTime_compileIntThrDepth`: native
  `MultiTapeTM` polynomial-time computability at every fixed constant depth `d`.
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Turing.MultiTapeTM Hofmeister.Internal

private theorem hofRawMax_eq {n m : ℕ} (c : Circuit IntThreshold.signature n m)
    (f : IntThreshold.Op → ℕ) :
    c.code.1.foldl (fun acc g => max acc (f g.1)) 0 =
      (List.ofFn fun i => f (c.program.lines i).op).foldl max 0 := by
  simp only [← List.foldl_map, Circuit.code, Program.code_eq_ofFn_lines, List.map_ofFn]
  rfl

private theorem hofLayerPrecision_le_cap (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    hofLayerPrecision (hofK C) (hofE C) d ≤
      hofLayerPrecision (hofK C) (hofCollisionCap (hofK C) (hofB C)) d := by
  refine hofLayerPrecision_mono_E ?_ d
  rw [hofE, hofRawMaxCollision, ← List.foldl_map]
  exact List.foldl_max_le (Nat.zero_le _) fun _ hx =>
    let ⟨_, hg, h⟩ := List.mem_map.mp hx
    h ▸ hofCollisionBound_le_cap
      (le_foldl_max_zero (f := fun x : IntThreshold.Op × List ℕ => x.1.arity) hg)

private theorem totalFanIn_eq_sum_code {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    c.totalFanIn = (c.code.1.map fun g => σ.Arity g.1).sum := by
  simp only [Circuit.totalFanIn, Program.cost_eq_sum, Circuit.code, Program.code_eq_ofFn_lines,
    List.map_ofFn, List.sum_ofFn]
  rfl

private theorem outWire_eq_and_lt {σ : Signature} {n : ℕ} (C : Circuit σ n 1) :
    C.code.2.getD 0 0 = (C.outputs 0).toNat ∧ C.code.2.getD 0 0 < n + C.code.1.length :=
  have heq : C.code.2.getD 0 0 = (C.outputs 0).toNat := by simp [Circuit.code, List.ofFn_succ]
  ⟨heq, heq ▸ C.toNat_outputs_lt 0⟩

private theorem hofSLe_SCol_le_size {n : ℕ} (C : Circuit IntThreshold.signature n 1) (d : ℕ) :
    hofSLe C d ≤ C.size ∧ hofSCol C d ≤ C.size :=
  ⟨List.countP_le_length.trans_eq (List.length_range.trans C.length_code_fst),
   List.countP_le_length.trans_eq (List.length_range.trans C.length_code_fst)⟩

private theorem compileIntThrCode_cases {d n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (P : List (Threshold.Op × List ℕ) → List ℕ → Prop)
    (hconstF : d < (hofDT C).getD (C.code.2.getD 0 0) 0 → P [(.threshold 0 1, [])] [n])
    (hinput : C.code.2.getD 0 0 < n → P [] [C.code.2.getD 0 0])
    (htop : HofLayerInv d C d → ∀ (hg : C.code.2.getD 0 0 - n < C.code.1.length),
      let b := (hofSt d C d).bundleTab.getD (C.code.2.getD 0 0) (0, 0)
      (b.snd = hofBundleOff (hofLayerPrecision (hofK C) (hofE C) 0)
          C.code.1[C.code.2.getD 0 0 - n].1.arity (hofB C) ∧
        b.fst + 4 * b.snd ≤ n + (hofSt d C d).accGates.length ∧
        ∀ x : BitString n,
          HofBundleEval (hofEv d C d x) b.fst b.snd (hofLayerPrecision (hofK C) (hofE C) 0)
            (hofE C) ((hofOrig C x).getD (C.code.2.getD 0 0) false)) →
      P ((hofSt d C d).accGates ++
          [(.threshold (2 * b.snd) (b.snd + hofE C + 1), hofPosLane b.fst b.snd)])
        [n + (hofSt d C d).accGates.length])
    (hmid : HofLayerInv d C d →
      (((hofSt d C d).exactTab.getD (C.code.2.getD 0 0) (0, 0)).fst <
          n + (hofSt d C d).accGates.length ∧
        ((hofSt d C d).exactTab.getD (C.code.2.getD 0 0) (0, 0)).snd <
          n + (hofSt d C d).accGates.length ∧
        ∀ x : BitString n,
          HofExactEval (hofEv d C d x) ((hofSt d C d).exactTab.getD (C.code.2.getD 0 0) (0, 0))
            ((hofOrig C x).getD (C.code.2.getD 0 0) false)) →
      P (hofSt d C d).accGates [((hofSt d C d).exactTab.getD (C.code.2.getD 0 0) (0, 0)).fst]) :
    P (compileIntThrCode d n C.code.1 C.code.2).1 (compileIntThrCode d n C.code.1 C.code.2).2 := by
  have hout_lt := (outWire_eq_and_lt C).2
  dsimp only [compileIntThrCode, compileIntThrOutput]
  split_ifs with hgt h0 hlt hdd
  · exact hconstF hgt
  · exact hinput hlt
  · have hpos := Circuit.one_le_getD_rawDepthTable_gate n C.code.1
      (by omega : C.code.2.getD 0 0 - n < C.code.1.length)
    rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)] at hpos
    omega
  · obtain ⟨hg, hb⟩ :=
      hofLayerInv_bundleOk_of_wire (hofEmitLayers_inv d C d le_rfl) hout_lt (by omega) hdd
    exact htop (hofEmitLayers_inv d C d le_rfl) hg (by simpa only [Nat.sub_self] using hb)
  · exact hmid (hofEmitLayers_inv d C d le_rfl) ((hofEmitLayers_inv d C d le_rfl).exactOk _ hout_lt
      (Or.inr ⟨by dsimp only [hofDT]; omega, by dsimp only [hofDT]; omega⟩))

private theorem isSome_ofCode_compileIntThrCode (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (Circuit.ofCode (σ := Threshold.signature) c.fst 1
      (compileIntThrCode d c.fst c.snd.code.fst c.snd.code.snd)).isSome :=
  Circuit.isSome_ofCode_iff.mpr <| compileIntThrCode_cases c.snd
    (fun gates outs => Program.IsCodeFrom Threshold.signature c.fst 0 gates ∧
      outs.length = 1 ∧ ∀ i ∈ outs, i < c.fst + gates.length)
    (fun _ => ⟨⟨⟨rfl, fun _ h => by cases h⟩, trivial⟩, rfl, by simp⟩)
    (fun hlt => ⟨trivial, rfl, by
      simpa only [List.mem_singleton, forall_eq, List.length_nil, add_zero] using hlt⟩)
    (fun hinv _ hb => ⟨(Program.isCodeFrom_append 0 _ _).mpr
      ⟨hinv.wf, ⟨⟨length_hofPosLane ..,
        fun _ hw => by simpa only [zero_add] using mem_hofPosLane_lt hb.2.1 hw⟩,
        trivial⟩⟩, rfl, by simp⟩)
    (fun hinv hex => ⟨hinv.wf, rfl, by simpa only [List.mem_singleton, forall_eq] using hex.1⟩)

/-- Compiled depth-`d` unweighted threshold circuit for a fixed input arity `n`. -/
def compileIntThrDepthCircuit (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    Circuit Threshold.signature n 1 :=
  (Circuit.ofCode (σ := Threshold.signature) n 1
    (compileIntThrCode d n C.code.fst C.code.snd)).get
    (isSome_ofCode_compileIntThrCode d ⟨n, C⟩)

/-- Executable DAG-shared depth-`d` Hofmeister compiler from `IntThreshold.signature` to unweighted
`Threshold.signature` (falling back to constant `false` on `depth > d`). -/
@[expose] def compileIntThrDepth (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    Σ n, Circuit Threshold.signature n 1 :=
  ⟨c.fst, compileIntThrDepthCircuit d c.snd⟩

private theorem code_compileIntThrDepth (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.code =
      compileIntThrCode d c.fst c.snd.code.fst c.snd.code.snd :=
  Circuit.code_of_ofCode_eq_some (Option.some_get (isSome_ofCode_compileIntThrCode d c)).symm

/-- Exact semantic correctness of `compileIntThrDepth d` on all circuits of depth `≤ d`. -/
theorem eval_compileIntThrDepth {d : ℕ} (c : Σ n, Circuit IntThreshold.signature n 1)
    (hd : c.snd.depth ≤ d) :
    (compileIntThrDepth d c).snd.eval Threshold.interpretation =
      c.snd.eval IntThreshold.interpretation := by
  rcases c with ⟨n, C⟩
  dsimp only [compileIntThrDepth] at hd ⊢
  funext x o
  have hcode : (compileIntThrDepthCircuit d C).code = compileIntThrCode d n C.code.1 C.code.2 :=
    code_compileIntThrDepth d ⟨n, C⟩
  rw [Subsingleton.elim o 0, Circuit.eval_eq_getD _ Threshold.interpretation false x 0,
    Circuit.eval_eq_getD C IntThreshold.interpretation false x 0,
    ← (outWire_eq_and_lt (compileIntThrDepthCircuit d C)).1, ← (outWire_eq_and_lt C).1,
    congrArg Prod.fst hcode, congrArg Prod.snd hcode]
  have hdep_eq : (hofDT C).getD (C.code.2.getD 0 0) 0 = C.depth := by
    simpa only [Circuit.rawDepthCode, Circuit.rawDepthWithCode, hofDT, Circuit.rawDepthTable,
      show C.code.2 = [(C.outputs 0).toNat] by simp [Circuit.code, List.ofFn_succ],
      List.foldl_cons, List.foldl_nil, Nat.zero_max, List.getD_cons_zero] using
      Circuit.rawDepthCode_code_eq_depth C
  refine compileIntThrCode_cases C
    (fun gates outs => (evalCode Threshold.interpretation false (List.ofFn x) gates).getD
        (outs.getD 0 0) false = (hofOrig C x).getD (C.code.2.getD 0 0) false)
    (fun hgt => by omega)
    (fun hlt => (getD_evalCode_of_lt _ _ _ _ ((List.length_ofFn (f := x)).symm ▸ hlt)).symm)
    (fun _ _ hb => ?_)
    (fun _ hex => (hex.2.2 x).1)
  have hev_len : (hofEv d C d x).length = n + (hofSt d C d).accGates.length :=
    (length_evalCode ..).trans (congrArg (· + _) List.length_ofFn)
  rw [List.getD_cons_zero, evalCode_append_singleton, List.getD_append_right _ _ _ _ hev_len.le,
    hev_len, Nat.sub_self, List.getD_cons_zero, eval_threshold_hofPosLane]
  exact hof_eval_collapsed_pos (hb.2.2 x).2.1 (hb.2.2 x).2.2 le_rfl

private theorem depthWith_compileIntThrDepth_le (d D : ℕ) (cost : Threshold.Op → ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1)
    (hcost : ∀ m k, cost (.threshold m k) ≤ 1)
    (haccD : HofLayerInv d c.snd d →
      ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
        (List.replicate c.fst 0) (hofSt d c.snd d).accGates, v ≤ D) :
    (compileIntThrDepth d c).snd.depthWith cost ≤ D + 1 := by
  rcases c with ⟨n, C⟩
  have hsing {acc : List ℕ} {m k : ℕ} {ws : List ℕ}
      (hw : ∀ w ∈ ws, w < acc.length) (hacc : ∀ v ∈ acc, v ≤ D) :=
    le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := D) (c := 1) cost acc
      [(.threshold m k, ws)]
      (fun g hg => Eq.subst (motive := fun x : Threshold.Op × List ℕ => ∀ w ∈ x.2, w < acc.length)
        (List.mem_singleton.mp hg).symm hw) hacc
      (fun g hg => Eq.subst (motive := fun x : Threshold.Op × List ℕ => cost x.1 ≤ 1)
        (List.mem_singleton.mp hg).symm (hcost m k))
  exact Circuit.depthWith_le_of_evalCode (σ := Threshold.signature) cost _ <|
    (congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩)).symm ▸ compileIntThrCode_cases C
      (fun gates _ => ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
        (List.replicate n 0) gates, v ≤ D + 1)
      (fun _ => hsing (fun _ h => by cases h)
        (fun _ hv => (List.eq_of_mem_replicate hv) ▸ Nat.zero_le D))
      (fun _ _ hv => (List.eq_of_mem_replicate hv) ▸ Nat.zero_le (D + 1))
      (fun hinv _ hb => evalCode_append .. ▸ hsing
        (fun _ hw =>
          (length_evalCode ..).symm ▸ List.length_replicate.symm ▸ mem_hofPosLane_lt hb.2.1 hw)
        (haccD hinv))
      (fun hinv _ v hv => (haccD hinv v hv).trans (Nat.le_succ D))

/-- Exact `+1` threshold depth bound (`thresholdCost`-depth `≤ d + 1`) for all circuits. -/
theorem thresholdDepth_compileIntThrDepth_le (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.depthWith Threshold.thresholdCost ≤ d + 1 :=
  depthWith_compileIntThrDepth_le d d Threshold.thresholdCost c (fun _ _ => le_rfl)
    fun hinv => hinv.tdepth

/-- Raw circuit depth bound (`depth ≤ d + 2`, at most one negation layer on original inputs). -/
theorem depth_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.depth ≤ d + 2 :=
  Circuit.depthWith_one _ ▸
    depthWith_compileIntThrDepth_le d (d + 1) (1 : Threshold.Op → ℕ) c (fun _ _ => le_rfl)
      fun hinv => hinv.rdepth

private theorem hofDagSizeBound_eq (d n s K B : ℕ) :
    hofDagSizeBound d n s K B =
      n + 1 + s * (2 + 4 * hofBundleOff (hofLayerPrecision K (hofCollisionCap K B) d) K B) := by
  simp only [hofDagSizeBound, hofBundleOff, mul_assoc]

private theorem hofDagWireBound_eq (d n s K B : ℕ) :
    let tCap := hofLayerPrecision K (hofCollisionCap K B) d
    let pCap := Nat.chebyshevPrimeBound (hofPrimeFloor K + tCap)
    let offCap := hofBundleOff tCap K B
    hofDagWireBound d n s K B =
      n + 2 * offCap + s * (4 * offCap * (1 + max 1 (2 * K * pCap * offCap))) := by
  simp only [hofDagWireBound, hofBundleOff, mul_assoc]

private theorem hofBaseSize_le (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (hinv : HofLayerInv d C d) :
    (hofSt d C d).accGates.length ≤
      n + C.size * (2 + 4 * hofBundleOff (hofLayerPrecision (hofK C)
        (hofCollisionCap (hofK C) (hofB C)) d) (hofK C) (hofB C)) := by
  obtain ⟨hsLe, hsCol⟩ := hofSLe_SCol_le_size C d
  exact hinv.sizeOk.trans <| (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right 2 hsCol) n)
    (Nat.mul_le_mul hsLe (Nat.mul_le_mul_left 4
      (hofBundleOff_mono (hofLayerPrecision_le_cap d C) le_rfl)))).trans_eq
    (by rw [Nat.add_assoc, ← Nat.mul_add])

/-- Explicit `O(d)`-degree DAG gate-count bound for `compileIntThrDepth d`. -/
theorem size_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.size ≤
      hofDagSizeBound d c.fst c.snd.size
        (intThresholdMaxFanIn c.snd) (intThresholdMaxBitWidth c.snd) := by
  rcases c with ⟨n, C⟩
  rw [← Circuit.length_code_fst, congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩),
    show intThresholdMaxBitWidth C = hofB C from (hofRawMax_eq C intThresholdBitWidth).symm,
    show intThresholdMaxFanIn C = hofK C from (hofRawMax_eq C IntThreshold.Op.arity).symm,
    hofDagSizeBound_eq]
  exact compileIntThrCode_cases C
    (fun gates _ => gates.length ≤ n + 1 + C.size * (2 + 4 * hofBundleOff
      (hofLayerPrecision (hofK C) (hofCollisionCap (hofK C) (hofB C)) d) (hofK C) (hofB C)))
    (fun _ => (Nat.le_add_left 1 n).trans (Nat.le_add_right _ _)) (fun _ => Nat.zero_le _)
    (fun hinv _ _ => (List.length_append ..).trans_le <|
      (Nat.add_le_add_right (hofBaseSize_le d C hinv) 1).trans_eq (Nat.add_right_comm ..))
    (fun hinv _ => (hofBaseSize_le d C hinv).trans (Nat.add_le_add_right (Nat.le_succ n) _))

private theorem hofBaseWire_le (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (hinv : HofLayerInv d C d) :
    let tCap := hofLayerPrecision (hofK C) (hofCollisionCap (hofK C) (hofB C)) d
    let pCap := Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + tCap)
    let offCap := hofBundleOff tCap (hofK C) (hofB C)
    ((hofSt d C d).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
      n + C.size * (4 * offCap * (1 + max 1 (2 * hofK C * pCap * offCap))) := by
  intro tCap pCap offCap
  obtain ⟨hsLe, hsCol⟩ := hofSLe_SCol_le_size C d
  have hoffCap : hofMaxOff d C ≤ offCap := hofBundleOff_mono (hofLayerPrecision_le_cap d C) le_rfl
  exact hinv.wireOk.trans <| (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul hsCol (Nat.mul_le_mul_left 4 hoffCap)) n)
    (Nat.mul_le_mul hsLe (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hoffCap)
      (max_le_max le_rfl (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.chebyshevPrimeBound_mono (Nat.add_le_add_left (hofLayerPrecision_le_cap d C) _)))
        hoffCap))))).trans_eq
    (by rw [Nat.add_assoc, ← Nat.mul_add, Nat.mul_add (4 * offCap) 1, Nat.mul_one])

/-- Explicit `O(d)`-degree DAG total wire-count (`Circuit.totalFanIn`) bound for
`compileIntThrDepth d`. -/
theorem totalFanIn_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.totalFanIn ≤
      hofDagWireBound d c.fst c.snd.size
        (intThresholdMaxFanIn c.snd) (intThresholdMaxBitWidth c.snd) := by
  rcases c with ⟨n, C⟩
  rw [totalFanIn_eq_sum_code, congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩),
    show intThresholdMaxBitWidth C = hofB C from (hofRawMax_eq C intThresholdBitWidth).symm,
    show intThresholdMaxFanIn C = hofK C from (hofRawMax_eq C IntThreshold.Op.arity).symm,
    hofDagWireBound_eq]
  set tCap := hofLayerPrecision (hofK C) (hofCollisionCap (hofK C) (hofB C)) d
  set pCap := Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + tCap)
  set offCap := hofBundleOff tCap (hofK C) (hofB C)
  refine compileIntThrCode_cases C
    (fun gates _ => (gates.map fun g => Threshold.signature.Arity g.1).sum ≤
      n + 2 * offCap + C.size * (4 * offCap * (1 + max 1 (2 * hofK C * pCap * offCap))))
    (fun _ => by simp [Threshold.Op.arity]) (fun _ => Nat.zero_le _)
    (fun hinv hg hb => ?_)
    (fun hinv _ => (hofBaseWire_le d C hinv).trans (Nat.add_le_add_right (Nat.le_add_right n _) _))
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  exact (Nat.add_le_add (hofBaseWire_le d C hinv) (Nat.mul_le_mul_left 2 <|
    hb.1 ▸ hofBundleOff_mono ((hofLayerPrecision_mono (Nat.zero_le d)).trans
      (hofLayerPrecision_le_cap d C))
      (le_foldl_max_zero (f := fun x : IntThreshold.Op × List ℕ => x.1.arity)
        (List.getElem_mem hg)))).trans_eq
    (Nat.add_right_comm ..)

/-- Native `MultiTapeTM` polynomial-time white-box Hofmeister weight-reduction compiler at every
fixed constant depth `d : ℕ`. -/
theorem computableInPolyTime_compileIntThrDepth (d : ℕ) :
    ComputableInPolyTime (compileIntThrDepth d)
      (encIntThresholdCircuit 1) (encThresholdCircuit 1) :=
  ((computableInPolyTime_compileIntThrCode d).comp
    (Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
      encIntThresholdOp 1)).of_enc_eq fun c => by
    rw [encThresholdCircuit, Circuit.encCircuit_apply]
    exact congrArg (encProd encUnary (Circuit.encCode encThresholdOp))
      (Prod.ext rfl (code_compileIntThrDepth d c))

end Cslib.Circuits.Boolean.WeightedThreshold
