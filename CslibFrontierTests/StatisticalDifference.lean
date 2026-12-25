/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Boolean.Polarization.PolyTime
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Overlap
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Padding
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.PolyTime
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.StatisticalDistance.ClosedForm

/-!
# Statistical Difference and circuit polarization tests

Concrete `decide`, `fun_prop`, and boundary checks for `parityComplete`, `xorMixCircuit`,
`SDInstance` (`far` vs `near`, `affineOverlapCount`, `encSDInstance`), `replicateCode` (incl. zero
copies), `muxCircuit`, and `BooleanSampler.pad` / `GeneralSDInstance` /
`GeneralStatisticalDifference` (incl. `0`-input, `0`-output, mismatched-arity, and gap-interior
circuits).
-/

namespace CslibFrontierTests.StatisticalDifference

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Probability.PMF Turing.MultiTapeTM

-- Completion to a parity (incl. empty input), replicated codes (2 & 0 copies), and `muxCircuit`.
example :
    parityComplete true (![true, true] : BitString 2) = ![true, true, true] ∧
    parityComplete false (![true, false] : BitString 2) = ![true, false, true] ∧
    parityComplete false (fun i : Fin 0 => i.elim0) = ![false] ∧
    replicateCode 1 2 ([(.not, [0])], [1]) = ([(.not, [0]), (.not, [1])], [2, 3]) ∧
    replicateCode 1 0 ([(.not, [0])], [1]) = ([], []) ∧
    (muxCircuit 2).code.1.length = 7 := by
  decide

example : ComputableInPolyTime (fun w => (muxCircuit w).code) encUnary encCode := by
  fun_prop

private def constCircuit (b : Bool) : Circuit signature 0 1 :=
  ⟨Program.empty.gate ⟨.const b, Fin.elim0⟩, fun _ => .gate (Fin.last 0)⟩

private theorem eval_constCircuit (b : Bool) :
    (constCircuit b).eval interpretation = Function.const _ (fun _ => b) := by
  funext x i
  exact (Program.eval_gate_last _ _ interpretation x).trans rfl

private theorem outputDist_constCircuit (b : Bool) :
    (constCircuit b).outputDist interpretation = PMF.pure (fun _ => b) := by
  rw [Circuit.outputDist, eval_constCircuit, PMF.map_const]

private theorem dist_pure_const : dist (PMF.pure (fun _ : Fin 1 => false))
    (PMF.pure (fun _ : Fin 1 => true)) = 1 := by
  rw [dist_pure_left, PMF.pure_apply_of_ne]
  · simp
  · intro h; simpa using congrFun h 0

-- Concrete `xorMixCircuit` evaluation for both parities (`true` → `[false, true]`,
-- `false` → `[false, false]`).
example (d : Fin 2 → BitString 0) :
    BitString.block ((xorMixCircuit (constCircuit false) (constCircuit true) 1 true).eval
      interpretation (Fin.append ![false] (BitString.blocksEquiv.symm d))) =
      (![fun _ => false, fun _ => true] : Fin 2 → BitString 1) ∧
    BitString.block ((xorMixCircuit (constCircuit false) (constCircuit true) 1 false).eval
      interpretation (Fin.append ![false] (BitString.blocksEquiv.symm d))) =
      (![fun _ => false, fun _ => false] : Fin 2 → BitString 1) := by
  have ht : parityComplete true (![false] : BitString 1) = ![false, true] := by decide
  have hf : parityComplete false (![false] : BitString 1) = ![false, false] := by decide
  constructor
  · rw [eval_xorMixCircuit, eval_constCircuit, eval_constCircuit, ht]
    funext i; fin_cases i <;> rfl
  · rw [eval_xorMixCircuit, eval_constCircuit, eval_constCircuit, hf]
    funext i; fin_cases i <;> rfl

-- `far` (`Δ = 1`, overlap `0`) vs `near` (`Δ = 0`, overlap `1`) and encoding separation.
private def far : SDInstance := ⟨0, 1, constCircuit false, constCircuit true⟩
private def near : SDInstance := ⟨0, 1, constCircuit false, constCircuit false⟩

example : near.affineOverlapCount = 1 ∧ far.affineOverlapCount = 0 := by decide

private theorem far_distance : far.distance = 1 := by
  rw [SDInstance.distance, far, outputDist_constCircuit, outputDist_constCircuit]
  exact dist_pure_const

example :
    far ∈ (StatisticalDifference (2 / 3) (1 / 3)).yes ∧
    far ∉ (StatisticalDifference (2 / 3) (1 / 3)).no ∧
    near ∈ (StatisticalDifference (2 / 3) (1 / 3)).no ∧
    near ∉ (StatisticalDifference (2 / 3) (1 / 3)).yes ∧
    encSDInstance far ≠ encSDInstance near := by
  have hnear : near.distance = 0 := dist_self _
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_⟩
  · rw [mem_yes_statisticalDifference, far_distance]; norm_num
  · rw [mem_no_statisticalDifference (by norm_num), far_distance]; norm_num
  · rw [mem_no_statisticalDifference (by norm_num), hnear]; norm_num
  · rw [mem_yes_statisticalDifference, hnear]; norm_num
  · have := congrArg SDInstance.distance (encSDInstance.injective h)
    rw [far_distance, hnear] at this; exact one_ne_zero this

/-! ### General-arity padding and boundary checks -/

private def emptySampler (n : ℕ) : BooleanSampler :=
  ⟨n, 0, Circuit.wiring signature Fin.elim0⟩

private def constSampler (n : ℕ) (b : Bool) : BooleanSampler :=
  ⟨n, 1, Circuit.oneGate (Op.const b) Fin.elim0⟩

private def idSampler : BooleanSampler :=
  ⟨1, 1, Circuit.id signature 1⟩

private def binOpSampler (op : Op) (h : signature.Arity op = 2) : BooleanSampler :=
  ⟨2, 1, Circuit.oneGate op (fun i => Fin.cast h i)⟩

private theorem dist_constFalse_of_card {n k : ℕ} (C : Circuit signature n 1)
    (hc : (Finset.univ.filter fun r : BitString n =>
      C.eval interpretation r = fun _ => false).card = k) :
    (GeneralSDInstance.mk ⟨0, 1, constCircuit false⟩ ⟨n, 1, C⟩).distance =
      1 - (k : ℝ) / 2 ^ n := by
  rw [GeneralSDInstance.distance_mk_same_outputs, outputDist_constCircuit,
    dist_pure_left, Circuit.outputDist, map_apply_eq_toOuterMeasure,
    toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq, hc, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]

-- Zero-input, zero-output pair and mismatched-input zero-output pair both have distance 0.
example :
    let z00 : GeneralSDInstance := ⟨emptySampler 0, emptySampler 0⟩
    let z02 : GeneralSDInstance := ⟨emptySampler 0, emptySampler 2⟩
    z00.distance = 0 ∧ z00.pad.inputs = 0 ∧ z00.pad.outputs = 1 ∧ z00.pad.distance = 0 ∧
      z02.distance = 0 ∧ z02.pad.inputs = 2 ∧ z02.pad.outputs = 1 ∧ z02.pad.distance = 0 ∧
      z00 ∈ (GeneralStatisticalDifference (2 / 3) (1 / 3)).no ∧
      z00 ∉ (GeneralStatisticalDifference (2 / 3) (1 / 3)).yes := by
  have hz (n : ℕ) : (GeneralSDInstance.mk (emptySampler 0) (emptySampler n)).distance = 0 := by
    rw [emptySampler, emptySampler, GeneralSDInstance.distance_mk_same_outputs]
    have hsub (p : PMF (BitString 0)) : p = PMF.pure Fin.elim0 := by
      ext x
      rw [Subsingleton.elim x Fin.elim0, PMF.pure_apply_self, ← p.tsum_coe, tsum_fintype,
        Fintype.sum_unique]
      rfl
    exact (congrArg₂ dist (hsub _) (hsub _)).trans (dist_self _)
  refine ⟨hz 0, by simp [emptySampler], by simp [emptySampler],
    (GeneralSDInstance.distance_pad _).trans (hz 0),
    hz 2, by simp [emptySampler], by simp [emptySampler],
    (GeneralSDInstance.distance_pad _).trans (hz 2), ?_, ?_⟩
  · rw [mem_no_generalStatisticalDifference (by norm_num), hz 0]
    norm_num
  · simp only [GeneralStatisticalDifference, PromiseProblem.mem_yes_gapMax, hz 0]
    norm_num

-- Sentinel-padding necessity: `[]` (0 outputs) vs `[false]` (1 output) stays at distance 1,
-- and padded evaluations explicitly emit `[true, false]` vs `[false, true]`.
example :
    let mm : GeneralSDInstance := ⟨emptySampler 0, ⟨0, 1, constCircuit false⟩⟩
    mm.distance = 1 ∧ mm.pad.distance = 1 ∧ mm.pad.inputs = 0 ∧ mm.pad.outputs = 2 ∧
      mm ∈ (GeneralStatisticalDifference (2 / 3) (1 / 3)).yes ∧
      List.ofFn (((emptySampler 0).pad (N := 0) (M := 1) (by decide) (by decide)).eval
        interpretation Fin.elim0) = [true, false] ∧
      List.ofFn (BooleanSampler.pad ⟨0, 1, constCircuit false⟩ (N := 0) (M := 1) (by decide)
        (by decide) |>.eval interpretation Fin.elim0) = [false, true] := by
  have h1 : (GeneralSDInstance.mk (emptySampler 0) ⟨0, 1, constCircuit false⟩).distance = 1 :=
    GeneralSDInstance.distance_eq_one_of_outputs_ne (by decide)
  refine ⟨h1, (GeneralSDInstance.distance_pad _).trans h1,
    by simp [emptySampler], by simp [emptySampler], ?_, ?_, ?_⟩
  · simp only [GeneralStatisticalDifference, PromiseProblem.mem_yes_gapMax, h1]
    norm_num
  · rw [BooleanSampler.eval_pad]
    decide
  · rw [BooleanSampler.eval_pad]
    decide

-- Equal vs disjoint constant circuits (`near`/`far`), plus mismatched-input `AND` (1/4, NO),
-- `id` (1/2, gap), and `OR` (3/4, YES).
example :
    let eqC : GeneralSDInstance := ⟨⟨0, 1, constCircuit false⟩, constSampler 2 false⟩
    let neC : GeneralSDInstance := GeneralSDInstance.ofSDInstance far
    let nearC : GeneralSDInstance := GeneralSDInstance.ofSDInstance near
    let andC : GeneralSDInstance := ⟨⟨0, 1, constCircuit false⟩, binOpSampler .and rfl⟩
    let idC : GeneralSDInstance := ⟨⟨0, 1, constCircuit false⟩, idSampler⟩
    let orC : GeneralSDInstance := ⟨⟨0, 1, constCircuit false⟩, binOpSampler .or rfl⟩
    eqC.distance = 0 ∧ neC.distance = 1 ∧ nearC.distance = 0 ∧
      andC.distance = 1 / 4 ∧ idC.distance = 1 / 2 ∧ orC.distance = 3 / 4 ∧
      andC ∈ (GeneralStatisticalDifference (2 / 3) (1 / 3)).no ∧
      idC ∉ (GeneralStatisticalDifference (2 / 3) (1 / 3)).yes ∧
      idC ∉ (GeneralStatisticalDifference (2 / 3) (1 / 3)).no ∧
      orC ∈ (GeneralStatisticalDifference (2 / 3) (1 / 3)).yes := by
  have heq : (GeneralSDInstance.mk ⟨0, 1, constCircuit false⟩ (constSampler 2 false)).distance =
      0 := by
    rw [constSampler, GeneralSDInstance.distance_mk_same_outputs, outputDist_constCircuit]
    have h2 : (Circuit.oneGate (σ := signature) (n := 2)
        (Op.const false) Fin.elim0).outputDist interpretation = PMF.pure (fun _ => false) := by
      rw [Circuit.outputDist, show (Circuit.oneGate (σ := signature) (n := 2)
        (Op.const false) Fin.elim0).eval interpretation =
        Function.const _ (fun _ : Fin 1 => false) from funext fun _ => funext fun _ => rfl,
        PMF.map_const]
    rw [h2, dist_self]
  have hne : (GeneralSDInstance.ofSDInstance far).distance = 1 :=
    (GeneralSDInstance.distance_ofSDInstance far).trans far_distance
  have hnear : (GeneralSDInstance.ofSDInstance near).distance = 0 :=
    (GeneralSDInstance.distance_ofSDInstance near).trans (dist_self _)
  have hand : (GeneralSDInstance.mk ⟨0, 1, constCircuit false⟩
      (binOpSampler .and rfl)).distance = 1 / 4 := by
    rw [binOpSampler, dist_constFalse_of_card _ (k := 3) (by decide)]
    norm_num
  have hid : (GeneralSDInstance.mk ⟨0, 1, constCircuit false⟩ idSampler).distance = 1 / 2 := by
    rw [idSampler, dist_constFalse_of_card _ (k := 1) (by decide)]
    norm_num
  have hor : (GeneralSDInstance.mk ⟨0, 1, constCircuit false⟩
      (binOpSampler .or rfl)).distance = 3 / 4 := by
    rw [binOpSampler, dist_constFalse_of_card _ (k := 1) (by decide)]
    norm_num
  refine ⟨heq, hne, hnear, hand, hid, hor, ?_, ?_, ?_, ?_⟩
  · rw [mem_no_generalStatisticalDifference (by norm_num), hand]
    norm_num
  · simp only [GeneralStatisticalDifference, PromiseProblem.mem_yes_gapMax, hid]
    norm_num
  · rw [mem_no_generalStatisticalDifference (by norm_num), hid]
    norm_num
  · simp only [GeneralStatisticalDifference, PromiseProblem.mem_yes_gapMax, hor]
    norm_num

end CslibFrontierTests.StatisticalDifference
