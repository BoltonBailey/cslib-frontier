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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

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
  rw [← List.foldl_map]
  change ((c.program.code.map fun g => f g.1).foldl max 0) = _
  rw [Program.code_eq_ofFn_lines, List.map_ofFn]
  rfl

private theorem hofRawMaxCollision_le_cap (B : ℕ) (gates : List (IntThreshold.Op × List ℕ)) :
    hofRawMaxCollision B gates ≤ hofCollisionCap (hofRawMaxFanIn gates) B := by
  unfold hofRawMaxCollision
  rw [← List.foldl_map]
  refine List.foldl_max_le (Nat.zero_le _) fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  exact hofCollisionBound_le_cap
    (le_foldl_max_zero (f := fun x : IntThreshold.Op × List ℕ => x.1.arity) hg)

private theorem totalFanIn_eq_sum_code {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    c.totalFanIn = (c.code.1.map fun g => σ.Arity g.1).sum := by
  unfold Circuit.totalFanIn
  rw [Program.cost_eq_sum]
  change (∑ i : Fin c.size, σ.Arity (c.program.lines i).op) =
    (c.program.code.map fun g => σ.Arity g.1).sum
  rw [Program.code_eq_ofFn_lines, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem outWire_eq_and_lt {σ : Signature} {n : ℕ} (C : Circuit σ n 1) :
    C.code.2.getD 0 0 = (C.outputs 0).toNat ∧ C.code.2.getD 0 0 < n + C.code.1.length := by
  have heq : C.code.2.getD 0 0 = (C.outputs 0).toNat := by
    change (List.ofFn fun j : Fin 1 => (C.outputs j).toNat).getD 0 0 = _
    rw [List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero]
  exact ⟨heq, heq ▸ C.toNat_outputs_lt 0⟩

private theorem hofSLe_SCol_le_size {n : ℕ} (C : Circuit IntThreshold.signature n 1) (d : ℕ) :
    hofSLe C d ≤ C.size ∧ hofSCol C d ≤ C.size := by
  have hs : C.code.1.length = C.size := Circuit.length_code_fst C
  exact ⟨List.countP_le_length.trans_eq (by rw [List.length_range, hs]),
    List.countP_le_length.trans_eq (by rw [List.length_range, hs])⟩

private theorem compileIntThrCode_cases {d n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (P : List (Threshold.Op × List ℕ) → List ℕ → Prop)
    (hconstF : (d < (hofDT C).getD (C.code.2.getD 0 0) 0 ∨
        ((hofDT C).getD (C.code.2.getD 0 0) 0 = 0 ∧ ¬ C.code.2.getD 0 0 < n)) →
      P [(.threshold 0 1, [])] [n])
    (hinput : (hofDT C).getD (C.code.2.getD 0 0) 0 = 0 → C.code.2.getD 0 0 < n →
      P [] [C.code.2.getD 0 0])
    (htop : HofLayerInv d C d → (hofDT C).getD (C.code.2.getD 0 0) 0 ≠ 0 →
      (hofDT C).getD (C.code.2.getD 0 0) 0 = d →
      P ((hofSt d C d).accGates ++
          [(.threshold (2 * ((hofSt d C d).bundleTab.getD (C.code.2.getD 0 0) (0, 0)).snd)
              (((hofSt d C d).bundleTab.getD (C.code.2.getD 0 0) (0, 0)).snd + hofE C + 1),
            hofPosLane ((hofSt d C d).bundleTab.getD (C.code.2.getD 0 0) (0, 0)).fst
              ((hofSt d C d).bundleTab.getD (C.code.2.getD 0 0) (0, 0)).snd)])
        [n + (hofSt d C d).accGates.length])
    (hmid : HofLayerInv d C d → 1 ≤ (hofDT C).getD (C.code.2.getD 0 0) 0 →
      (hofDT C).getD (C.code.2.getD 0 0) 0 < d →
      P (hofSt d C d).accGates [((hofSt d C d).exactTab.getD (C.code.2.getD 0 0) (0, 0)).fst]) :
    P (compileIntThrCode d n C.code.1 C.code.2).1 (compileIntThrCode d n C.code.1 C.code.2).2 := by
  dsimp only [compileIntThrCode, compileIntThrOutput]
  by_cases hgt : d < (hofDT C).getD (C.code.2.getD 0 0) 0
  · rw [ite_eq_left hgt]
    exact hconstF (Or.inl hgt)
  · rw [ite_eq_right hgt]
    by_cases h0 : (hofDT C).getD (C.code.2.getD 0 0) 0 = 0
    · rw [ite_eq_left h0]
      by_cases hlt : C.code.2.getD 0 0 < n
      · rw [ite_eq_left hlt]
        exact hinput h0 hlt
      · rw [ite_eq_right hlt]
        exact hconstF (Or.inr ⟨h0, hlt⟩)
    · rw [ite_eq_right h0]
      have hinv := hofEmitLayers_inv d C d le_rfl
      by_cases hdd : (hofDT C).getD (C.code.2.getD 0 0) 0 = d
      · rw [ite_eq_left hdd]
        exact htop hinv h0 hdd
      · rw [ite_eq_right hdd]
        exact hmid hinv (by omega) (by omega)

private theorem isSome_ofCode_compileIntThrCode (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (Circuit.ofCode (σ := Threshold.signature) c.fst 1
      (compileIntThrCode d c.fst c.snd.code.fst c.snd.code.snd)).isSome := by
  rcases c with ⟨n, C⟩
  rw [Circuit.isSome_ofCode_iff]
  have hout_lt := (outWire_eq_and_lt C).2
  refine compileIntThrCode_cases C
    (fun gates outs => Program.IsCodeFrom Threshold.signature n 0 gates ∧
      outs.length = 1 ∧ ∀ i ∈ outs, i < n + gates.length)
    (fun _ => ⟨⟨⟨rfl, fun _ h => by simp at h⟩, trivial⟩, rfl,
      fun i hi => by rw [List.mem_singleton.mp hi, List.length_singleton]; omega⟩)
    (fun _ hlt => ⟨trivial, rfl, fun i hi => by rw [List.mem_singleton.mp hi]; omega⟩)
    (fun hinv h0 hdd => ?_) (fun hinv h1 hlt => ?_)
  · obtain ⟨_, hb⟩ := hofLayerInv_bundleOk_of_wire hinv hout_lt (by omega) hdd
    refine ⟨(Program.isCodeFrom_append 0 _ _).mpr
        ⟨hinv.wf, ⟨⟨length_hofPosLane .., fun _ hw => by
          rw [zero_add]
          exact mem_hofPosLane_lt hb.2.1 hw⟩, trivial⟩⟩,
      rfl, fun i hi => by rw [List.mem_singleton.mp hi, List.length_append]; simp⟩
  · have hex := hinv.exactOk (C.code.2.getD 0 0) hout_lt (Or.inr ⟨h1, by omega⟩)
    exact ⟨hinv.wf, rfl, fun i hi => by rw [List.mem_singleton.mp hi]; exact hex.1⟩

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
      compileIntThrCode d c.fst c.snd.code.fst c.snd.code.snd := by
  dsimp only [compileIntThrDepth, compileIntThrDepthCircuit]
  exact Circuit.code_of_ofCode_eq_some (Option.some_get (isSome_ofCode_compileIntThrCode d c)).symm

/-- Exact semantic correctness of `compileIntThrDepth d` on all circuits of depth `≤ d`. -/
theorem eval_compileIntThrDepth {d : ℕ} (c : Σ n, Circuit IntThreshold.signature n 1)
    (hd : c.snd.depth ≤ d) :
    (compileIntThrDepth d c).snd.eval Threshold.interpretation =
      c.snd.eval IntThreshold.interpretation := by
  rcases c with ⟨n, C⟩
  dsimp only [compileIntThrDepth] at hd ⊢
  funext x o
  rw [Subsingleton.elim o 0]
  have hcode := code_compileIntThrDepth d ⟨n, C⟩
  change (compileIntThrDepthCircuit d C).code = _ at hcode
  rw [Circuit.eval_eq_getD _ Threshold.interpretation false x 0,
    Circuit.eval_eq_getD C IntThreshold.interpretation false x 0,
    ← (outWire_eq_and_lt (compileIntThrDepthCircuit d C)).1,
    congrArg Prod.fst hcode, congrArg Prod.snd hcode]
  obtain ⟨hout_eq, hout_lt⟩ := outWire_eq_and_lt C
  have hdep_eq : (hofDT C).getD (C.code.2.getD 0 0) 0 = C.depth := by
    have hraw := Circuit.rawDepthCode_code_eq_depth C
    have hc2 : C.code.2 = [(C.outputs 0).toNat] := by simp [Circuit.code, List.ofFn_succ]
    simp only [Circuit.rawDepthCode, Circuit.rawDepthWithCode, hc2, List.foldl_cons,
      List.foldl_nil, Nat.zero_max] at hraw
    simpa only [hofDT, Circuit.rawDepthTable, hc2, List.getD_cons_zero] using hraw
  refine compileIntThrCode_cases C
    (fun gates outs => (evalCode Threshold.interpretation false (List.ofFn x) gates).getD
        (outs.getD 0 0) false = (hofOrig C x).getD (C.outputs 0).toNat false)
    (fun hfb => ?_) (fun _ hlt => ?_) (fun hinv h0 hdd => ?_) (fun hinv h1 hlt => ?_)
  · rcases hfb with hgt | ⟨h0, hge⟩
    · omega
    · exfalso
      have hpos := Circuit.one_le_getD_rawDepthTable_gate n C.code.1
        (by omega : C.code.2.getD 0 0 - n < C.code.1.length)
      rw [show n + (C.code.2.getD 0 0 - n) = C.code.2.getD 0 0 by omega] at hpos
      dsimp only [hofDT] at h0
      omega
  · simp only [List.getD_cons_zero, ← hout_eq]
    exact (getD_evalCode_of_lt _ _ _ _
      (by rw [length_evalCode, List.length_ofFn, List.length_nil, add_zero]; exact hlt)).symm
  · simp only [List.getD_cons_zero]
    obtain ⟨_, hb⟩ := hofLayerInv_bundleOk_of_wire hinv hout_lt (by omega) hdd
    have hev_len : (hofEv d C d x).length = n + (hofSt d C d).accGates.length := by
      rw [hofEv, length_evalCode, List.length_ofFn]
    rw [evalCode_append_singleton, List.getD_append_right _ _ _ _ hev_len.le,
      hev_len, Nat.sub_self, List.getD_cons_zero, eval_threshold_hofPosLane, ← hout_eq]
    have hbm := hb.2.2 x
    rw [show hofLayerPrecision (hofK C) (hofE C) (d - d) = hofE C + 1 by
      simp [hofLayerPrecision]] at hbm
    exact hof_eval_collapsed_pos hbm.2.1 hbm.2.2 le_rfl
  · simp only [List.getD_cons_zero, ← hout_eq]
    exact ((hinv.exactOk (C.code.2.getD 0 0) hout_lt (Or.inr ⟨h1, by omega⟩)).2.2 x).1

private theorem depthWith_compileIntThrDepth_le (d D : ℕ) (cost : Threshold.Op → ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1)
    (hcost : ∀ m k, cost (.threshold m k) ≤ 1)
    (haccD : HofLayerInv d c.snd d →
      ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
        (List.replicate c.fst 0) (hofSt d c.snd d).accGates, v ≤ D) :
    (compileIntThrDepth d c).snd.depthWith cost ≤ D + 1 := by
  rcases c with ⟨n, C⟩
  refine Circuit.depthWith_le_of_evalCode (σ := Threshold.signature) cost _ ?_
  rw [congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩)]
  have hout_lt := (outWire_eq_and_lt C).2
  refine compileIntThrCode_cases C
    (fun gates _ => ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
      (List.replicate n 0) gates, v ≤ D + 1)
    (fun _ => le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := D) (c := 1) cost _ _
      (fun g hg _ hw => by rcases List.mem_singleton.mp hg with rfl; cases hw)
      (fun v hv => by rw [List.eq_of_mem_replicate hv]; omega)
      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hcost 0 1))
    (fun _ _ v hv => by rw [List.eq_of_mem_replicate hv]; omega)
    (fun hinv h0 hdd => ?_) (fun hinv _ _ v hv => (haccD hinv v hv).trans (Nat.le_succ D))
  obtain ⟨_, hb⟩ := hofLayerInv_bundleOk_of_wire hinv hout_lt (by omega) hdd
  rw [evalCode_append]
  refine le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := D) (c := 1) cost _ _
    (fun gate hgate w hw => ?_) (haccD hinv)
    (fun gate hgate => by rcases List.mem_singleton.mp hgate with rfl; exact hcost _ _)
  rcases List.mem_singleton.mp hgate with rfl
  rw [length_evalCode, List.length_replicate]
  exact mem_hofPosLane_lt hb.2.1 hw

/-- Exact `+1` threshold depth bound (`thresholdCost`-depth `≤ d + 1`) for all circuits. -/
theorem thresholdDepth_compileIntThrDepth_le (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.depthWith Threshold.thresholdCost ≤ d + 1 :=
  depthWith_compileIntThrDepth_le d d Threshold.thresholdCost c (fun _ _ => le_rfl)
    fun hinv => hinv.tdepth

/-- Raw circuit depth bound (`depth ≤ d + 2`, at most one negation layer on original inputs). -/
theorem depth_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.depth ≤ d + 2 := by
  rw [← Circuit.depthWith_one]
  exact depthWith_compileIntThrDepth_le d (d + 1) (1 : Threshold.Op → ℕ) c (fun _ _ => le_rfl)
    fun hinv => hinv.rdepth

private theorem hofBaseSize_le (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (hinv : HofLayerInv d C d) :
    (hofSt d C d).accGates.length ≤
      n + C.size * (2 + 4 * hofBundleOff (hofLayerPrecision (hofK C)
        (hofCollisionCap (hofK C) (hofB C)) d) (hofK C) (hofB C)) := by
  obtain ⟨hsLe, hsCol⟩ := hofSLe_SCol_le_size C d
  have htCap := hofLayerPrecision_mono_E (K := hofK C)
    (hofRawMaxCollision_le_cap (hofB C) C.code.1) d
  have h1 : hofSCol C d * 2 ≤ C.size * 2 := Nat.mul_le_mul_right 2 hsCol
  have h2 : hofSLe C d * (4 * hofMaxOff d C) ≤
      C.size * (4 * hofBundleOff (hofLayerPrecision (hofK C)
        (hofCollisionCap (hofK C) (hofB C)) d) (hofK C) (hofB C)) :=
    Nat.mul_le_mul hsLe (Nat.mul_le_mul_left 4 (hofBundleOff_mono htCap le_rfl))
  have hsz := hinv.sizeOk
  linarith

/-- Explicit `O(d)`-degree DAG gate-count bound for `compileIntThrDepth d`. -/
theorem size_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.size ≤
      hofDagSizeBound d c.fst c.snd.size
        (intThresholdMaxFanIn c.snd) (intThresholdMaxBitWidth c.snd) := by
  rcases c with ⟨n, C⟩
  rw [← Circuit.length_code_fst, congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩),
    show intThresholdMaxBitWidth C = hofB C from (hofRawMax_eq C intThresholdBitWidth).symm,
    show intThresholdMaxFanIn C = hofK C from (hofRawMax_eq C IntThreshold.Op.arity).symm]
  refine compileIntThrCode_cases C
    (fun gates _ => gates.length ≤ hofDagSizeBound d n C.size (hofK C) (hofB C))
    (fun _ => by simp only [hofDagSizeBound, List.length_singleton]; omega)
    (fun _ _ => Nat.zero_le _)
    (fun hinv _ _ => ?_) (fun hinv _ _ => ?_)
  · have hbase := hofBaseSize_le d C hinv
    simp only [hofDagSizeBound, hofBundleOff, mul_assoc] at hbase ⊢
    rw [List.length_append, List.length_singleton]
    omega
  · have hbase := hofBaseSize_le d C hinv
    simp only [hofDagSizeBound, hofBundleOff, mul_assoc] at hbase ⊢
    omega

private theorem hofBaseWire_le (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (hinv : HofLayerInv d C d) :
    let tCap := hofLayerPrecision (hofK C) (hofCollisionCap (hofK C) (hofB C)) d
    let pCap := Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + tCap)
    let gateCap := max 1 (2 * hofK C * pCap * hofBundleOff tCap (hofK C) (hofB C))
    ((hofSt d C d).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
      n + C.size * (4 * hofBundleOff tCap (hofK C) (hofB C) * (1 + gateCap)) := by
  intro tCap pCap gateCap
  obtain ⟨hsLe, hsCol⟩ := hofSLe_SCol_le_size C d
  set tMax := hofLayerPrecision (hofK C) (hofE C) d
  have htCap : tMax ≤ tCap :=
    hofLayerPrecision_mono_E (K := hofK C) (hofRawMaxCollision_le_cap (hofB C) C.code.1) d
  have hpCap : Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + tMax) ≤ pCap :=
    Nat.chebyshevPrimeBound_mono (Nat.add_le_add_left htCap _)
  have hoffCap : hofBundleOff tMax (hofK C) (hofB C) ≤ hofBundleOff tCap (hofK C) (hofB C) :=
    hofBundleOff_mono htCap le_rfl
  have hgateCap : hofMaxGateFanIn d C ≤ gateCap := by
    dsimp only [hofMaxGateFanIn, gateCap]
    exact max_le_max le_rfl (by gcongr)
  have h1 : hofSCol C d * (4 * hofBundleOff tMax (hofK C) (hofB C)) ≤
      C.size * (4 * hofBundleOff tCap (hofK C) (hofB C)) := by gcongr
  have h2 : hofSLe C d * (4 * hofBundleOff tMax (hofK C) (hofB C) * hofMaxGateFanIn d C) ≤
      C.size * (4 * hofBundleOff tCap (hofK C) (hofB C) * gateCap) := by gcongr
  have hw := hinv.wireOk
  linarith

/-- Explicit `O(d)`-degree DAG total wire-count (`Circuit.totalFanIn`) bound for
`compileIntThrDepth d`. -/
theorem totalFanIn_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.totalFanIn ≤
      hofDagWireBound d c.fst c.snd.size
        (intThresholdMaxFanIn c.snd) (intThresholdMaxBitWidth c.snd) := by
  rcases c with ⟨n, C⟩
  rw [totalFanIn_eq_sum_code, congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩),
    show intThresholdMaxBitWidth C = hofB C from (hofRawMax_eq C intThresholdBitWidth).symm,
    show intThresholdMaxFanIn C = hofK C from (hofRawMax_eq C IntThreshold.Op.arity).symm]
  have hout_lt := (outWire_eq_and_lt C).2
  refine compileIntThrCode_cases C
    (fun gates _ => (gates.map fun g => Threshold.signature.Arity g.1).sum ≤
      hofDagWireBound d n C.size (hofK C) (hofB C))
    (fun _ => by simp [Threshold.Op.arity]) (fun _ _ => Nat.zero_le _)
    (fun hinv h0 hdd => ?_) (fun hinv _ _ => ?_)
  · have hbase := hofBaseWire_le d C hinv
    obtain ⟨hg, hb⟩ := hofLayerInv_bundleOk_of_wire hinv hout_lt (by omega) hdd
    have htCap := hofLayerPrecision_mono_E (K := hofK C)
      (hofRawMaxCollision_le_cap (hofB C) C.code.1) d
    have hoff_le : ((hofSt d C d).bundleTab.getD (C.code.2.getD 0 0) (0, 0)).snd ≤
        hofBundleOff (hofLayerPrecision (hofK C) (hofCollisionCap (hofK C) (hofB C)) d)
          (hofK C) (hofB C) :=
      hb.1 ▸ hofBundleOff_mono ((hofLayerPrecision_mono (Nat.sub_le d d)).trans htCap)
        (le_foldl_max_zero (f := fun x : IntThreshold.Op × List ℕ => x.1.arity)
          (List.getElem_mem hg))
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    change ((hofSt d C d).accGates.map fun g => Threshold.signature.Arity g.1).sum +
      2 * ((hofSt d C d).bundleTab.getD (C.code.2.getD 0 0) (0, 0)).snd ≤ _
    simp only [hofDagWireBound, hofBundleOff, mul_assoc] at hbase hoff_le ⊢
    linarith
  · have hbase := hofBaseWire_le d C hinv
    simp only [hofDagWireBound, hofBundleOff, mul_assoc] at hbase ⊢
    omega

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
