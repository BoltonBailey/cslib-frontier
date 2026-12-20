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
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Compiler.Internal.Defs
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.SinglePrime
public import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Compiler.Internal.Bundle
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Flatten
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Layer-by-layer compilation invariant for the Hofmeister compiler

Establishes `HofLayerInv` and proves `hofEmitLayers_inv` across layers `m = 0, 1, …, d` of the
executable DAG-shared Hofmeister compiler (`Hofmeister.Compiler`).
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold.Hofmeister.Internal

open Finset

/-! ### 1. Layer abbreviations and invariant definition -/

/-- Raw depth table for a single-output `IntThreshold` circuit `C`. -/
abbrev hofDT {n : ℕ} (C : Circuit IntThreshold.signature n 1) : List ℕ :=
  Circuit.rawDepthTable (σ := IntThreshold.signature) n C.code.1

/-- Raw maximum bit-width of `C`. -/
abbrev hofB {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  hofRawMaxBitWidth C.code.1

/-- Raw maximum fan-in of `C`. -/
abbrev hofK {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  hofRawMaxFanIn C.code.1

/-- Raw maximum collision bound of `C`. -/
abbrev hofE {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  hofRawMaxCollision (hofB C) C.code.1

/-- Layer-`m` compiler state for depth-`d` compilation of `C`. -/
abbrev hofSt (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : HofLayerState :=
  hofEmitLayers d n (hofK C) (hofB C) (hofE C) C.code.1 (hofDT C) m

/-- Evaluation trace of the accumulated `Threshold` gates at layer `m` on input `x`. -/
abbrev hofEv (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) (x : BitString n) :
    List Bool :=
  evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates

/-- Evaluation trace of the source `IntThreshold` circuit `C` on input `x`. -/
abbrev hofOrig {n : ℕ} (C : Circuit IntThreshold.signature n 1) (x : BitString n) : List Bool :=
  evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1

/-- Maximum bundle half-size across all layers of a depth-`d` compilation of `C`. -/
abbrev hofMaxOff (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  hofBundleOff (hofLayerPrecision (hofK C) (hofE C) d) (hofK C) (hofB C)

/-- Number of gates of `C` with raw depth in `[1, m]`. -/
abbrev hofSLe {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : ℕ :=
  (List.range C.code.1.length).countP fun g =>
    decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 ≤ m)

/-- Number of gates of `C` whose collapse pair has been emitted by layer `m` (depth `≤ m - 1`). -/
abbrev hofSCol {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : ℕ :=
  (List.range C.code.1.length).countP fun g =>
    decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 ≤ m)

/-- Per-gate fan-in upper bound across all emitted bundle gates in depth-`d` compilation of `C`. -/
abbrev hofMaxGateFanIn (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  let tMax := hofLayerPrecision (hofK C) (hofE C) d
  let pMax := Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + tMax)
  max 1 (2 * hofK C * pMax * hofMaxOff d C)

/-- Layer-by-layer invariant for `hofEmitLayers d` at layer `m ≤ d`. -/
structure HofLayerInv (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) (m : ℕ) : Prop where
  /-- Accumulated code is a valid `Threshold` program from `n` inputs. -/
  wf : Program.IsCodeFrom Threshold.signature n 0 (hofSt d C m).accGates
  /-- Every wire has `thresholdCost`-depth at most `m`. -/
  tdepth : ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) Threshold.thresholdCost) 0
      (List.replicate n 0) (hofSt d C m).accGates, v ≤ m
  /-- Every wire has raw depth at most `m + 1`. -/
  rdepth : ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) 1) 0
      (List.replicate n 0) (hofSt d C m).accGates, v ≤ m + 1
  /-- Exact literal table has one entry per input or source gate. -/
  exactLen : (hofSt d C m).exactTab.length = n + C.code.1.length
  /-- Bundle descriptor table has one entry per input or source gate. -/
  bundleLen : (hofSt d C m).bundleTab.length = n + C.code.1.length
  /-- Every input wire and every source gate of depth `≤ m - 1` has a valid exact literal pair. -/
  exactOk : ∀ u < n + C.code.1.length,
      ((hofDT C).getD u 0 = 0 ∨ (1 ≤ (hofDT C).getD u 0 ∧ (hofDT C).getD u 0 + 1 ≤ m)) →
      ((hofSt d C m).exactTab.getD u (0, 0)).fst < n + (hofSt d C m).accGates.length ∧
      ((hofSt d C m).exactTab.getD u (0, 0)).snd < n + (hofSt d C m).accGates.length ∧
      ∀ x : BitString n,
        HofExactEval (hofEv d C m x) ((hofSt d C m).exactTab.getD u (0, 0))
          ((hofOrig C x).getD u false)
  /-- Every source gate of depth `m ≥ 1` has a valid precision-`t_{d - m}` dual-pair bundle. -/
  bundleOk : ∀ g (hg : g < C.code.1.length), 1 ≤ m → (hofDT C).getD (n + g) 0 = m →
      let b := (hofSt d C m).bundleTab.getD (n + g) (0, 0)
      b.snd = hofBundleOff (hofLayerPrecision (hofK C) (hofE C) (d - m))
        C.code.1[g].1.arity (hofB C) ∧
      b.fst + 4 * b.snd ≤ n + (hofSt d C m).accGates.length ∧
      ∀ x : BitString n,
        HofBundleEval (hofEv d C m x) b.fst b.snd (hofLayerPrecision (hofK C) (hofE C) (d - m))
          (hofE C) ((hofOrig C x).getD (n + g) false)
  /-- Accumulated gate-count bound in terms of `hofSCol` and `hofSLe`. -/
  sizeOk : (hofSt d C m).accGates.length ≤ n + hofSCol C m * 2 + hofSLe C m * (4 * hofMaxOff d C)
  /-- Accumulated total-fan-in bound in terms of `hofSCol`, `hofSLe`, and `hofMaxGateFanIn`. -/
  wireOk : ((hofSt d C m).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
      n + hofSCol C m * (4 * hofMaxOff d C) +
        hofSLe C m * (4 * hofMaxOff d C * hofMaxGateFanIn d C)

private theorem hofDT_eq_zero_iff {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    {u : ℕ} (hu : u < n + C.code.1.length) : (hofDT C).getD u 0 = 0 ↔ u < n := by
  refine ⟨fun h0 => by_contra fun hge => ?_, Circuit.getD_rawDepthTable_input n C.code.1⟩
  have hpos := Circuit.one_le_getD_rawDepthTable_gate n C.code.1
    (by omega : u - n < C.code.1.length)
  rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hge)] at hpos
  dsimp only [hofDT] at h0; omega

/-- Convert a wire index `u < n + C.code.1.length` of positive depth `m` into the gate-indexed
bundle invariant `HofLayerInv.bundleOk` at `u - n`. -/
theorem hofLayerInv_bundleOk_of_wire {d n m u : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hinv : HofLayerInv d C m)
    (hu : u < n + C.code.1.length) (hm : 1 ≤ m) (hdu : (hofDT C).getD u 0 = m) :
    ∃ hg : u - n < C.code.1.length,
      let b := (hofSt d C m).bundleTab.getD u (0, 0)
      b.snd = hofBundleOff (hofLayerPrecision (hofK C) (hofE C) (d - m))
        C.code.1[u - n].1.arity (hofB C) ∧
      b.fst + 4 * b.snd ≤ n + (hofSt d C m).accGates.length ∧
      ∀ x : BitString n,
        HofBundleEval (hofEv d C m x) b.fst b.snd (hofLayerPrecision (hofK C) (hofE C) (d - m))
          (hofE C) ((hofOrig C x).getD u false) := by
  have hu_ge : n ≤ u := Nat.le_of_not_lt fun h => by
    have := (hofDT_eq_zero_iff C hu).mpr h; omega
  exact ⟨by omega, Nat.add_sub_cancel' hu_ge ▸
    hinv.bundleOk (u - n) (by omega) hm ((Nat.add_sub_cancel' hu_ge).symm ▸ hdu)⟩

/-! ### 2. Local list, block-indexing, and step-contract helpers -/

private theorem hofLayerPrecision_ge (K E r : ℕ) : E + 1 ≤ hofLayerPrecision K E r := by
  cases r <;> [exact le_rfl; exact le_max_left _ _]

private theorem hof_eval_collapsed_neg {bSnd E t raw posRaw : ℕ} {v : Bool}
    (hpair : raw + posRaw = 2 * bSnd)
    (h1 : bSnd + t * v.toNat ≤ posRaw) (h2 : posRaw ≤ bSnd + t * v.toNat + E)
    (ht : E + 1 ≤ t) :
    decide (bSnd - E ≤ raw) = !v := by
  cases v <;> simp at h1 h2 ⊢ <;> omega

private theorem sum_map_ite_eq_countP_mul (l : List ℕ) (p : ℕ → Bool) (c : ℕ) :
    (l.map fun g => if p g then c else 0).sum = l.countP p * c := by
  induction l with
  | nil => simp
  | cons a rest ih => cases hpa : p a <;> simp [hpa, ih, Nat.add_mul, Nat.add_comm]

private theorem getD_evalCode_input {σ : Signature} {n : ℕ}
    (interp : (op : σ.Op) → (Fin (σ.Arity op) → Bool) → Bool)
    (x : BitString n) (code : List (σ.Op × List ℕ)) {u : ℕ} (hu : u < n) :
    (evalCode interp false (List.ofFn x) code).getD u false = x ⟨u, hu⟩ := by
  rw [getD_evalCode_of_lt _ _ _ _ (by simp [hu]), List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hu]

section LayerStep

variable {d n m : ℕ} {C : Circuit IntThreshold.signature n 1}

private abbrev hofTCur (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : ℕ :=
  hofLayerPrecision (hofK C) (hofE C) (d - (m + 1))

private abbrev hofTPrev (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : ℕ :=
  if m + 1 = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)

private abbrev hofErrM (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : ℕ :=
  if m + 1 = 1 then 0 else hofLayerWeightCap (hofK C) (hofE C) (d - (m + 1)) * hofE C

private abbrev hofStepCol (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) :=
  hofCollapseBlocks n (hofE C) (m + 1) C.code.1.length (hofDT C) (hofSt d C m).bundleTab

private abbrev hofStepBun (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) :=
  hofBundleBlocks n (hofB C) (m + 1) (hofTCur d C m) (hofTPrev d C m) (hofErrM d C m)
    C.code.1 (hofDT C) (hofSt d C m).exactTab (hofSt d C m).bundleTab

private abbrev hofSColStep {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : ℕ :=
  (List.range C.code.1.length).countP fun g =>
    decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 = m + 1)

private abbrev hofSLeStep {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : ℕ :=
  (List.range C.code.1.length).countP fun g => decide ((hofDT C).getD (n + g) 0 = m + 1)

private theorem length_hofEv (d : ℕ) (C : Circuit IntThreshold.signature n 1) (m : ℕ)
    (x : BitString n) : (hofEv d C m x).length = n + (hofSt d C m).accGates.length := by
  rw [hofEv, length_evalCode, List.length_ofFn]

private theorem hofSt_accGates_succ (d : ℕ) (C : Circuit IntThreshold.signature n 1) (m : ℕ) :
    (hofSt d C (m + 1)).accGates =
      (hofSt d C m).accGates ++ ((hofStepCol d C m).flatten ++ (hofStepBun d C m).flatten) := by
  simp only [hofSt, hofEmitLayers, hofEmitLayer, hofStepCol, hofStepBun, hofTCur, hofTPrev, hofErrM,
    List.append_assoc]

private theorem hofGate_inputs_valid (C : Circuit IntThreshold.signature n 1) {g : ℕ}
    (hg : g < C.code.1.length) (hdep : (hofDT C).getD (n + g) 0 = m + 1) :
    C.code.1[g].2.length = C.code.1[g].1.arity ∧
    (∀ u ∈ C.code.1[g].2, u < n + C.code.1.length) ∧
    (∀ u ∈ C.code.1[g].2, (hofDT C).getD u 0 < m + 1) :=
  ⟨(C.isCodeFrom_code.getElem g hg).1,
   fun u hu => ((C.isCodeFrom_code.getElem g hg).2 u hu).trans_le (by omega),
   fun u hu => by
     have := Circuit.getD_rawDepthTable_wire_lt n C.code.1 hg hu
       ((C.isCodeFrom_code.getElem g hg).2 u hu)
     dsimp only [hofDT] at hdep ⊢; omega⟩

private theorem arity_le_hofK {g : IntThreshold.Op × List ℕ} (hg : g ∈ C.code.1) :
    g.1.arity ≤ hofK C :=
  le_foldl_max_zero (f := fun x : IntThreshold.Op × List ℕ => x.1.arity) hg

private theorem mem_code_of_mem_zipIdx {e : IntThreshold.Op × List ℕ} {g : ℕ}
    (h : (e, g) ∈ C.code.1.zipIdx) : ∃ hg : g < C.code.1.length, e = C.code.1[g] := by
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem h
  simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hjeq
  rcases hjeq with ⟨h1, rfl⟩
  exact ⟨by simpa using hj, h1.symm⟩

private theorem hofLayerInv_tableWf (hprev : HofLayerInv d C m) :
    HofTableWf n C.code.1.length (hofK C) (hofB C) (m + 1) (hofTPrev d C m)
      (hofSt d C m).accGates.length (hofDT C) (hofSt d C m).exactTab (hofSt d C m).bundleTab :=
  ⟨fun u hu hd => let h := hprev.exactOk u hu (by simpa using hd); ⟨h.1, h.2.1⟩,
   fun u hu hℓ2 hdu => by
     obtain ⟨hgu, hb⟩ := hofLayerInv_bundleOk_of_wire hprev hu (by omega) (by omega)
     refine ⟨hb.2.1, ?_⟩
     rw [hb.1, hofTPrev, ite_eq_right (by omega)]
     exact hofBundleOff_mono le_rfl (arity_le_hofK (List.getElem_mem hgu))⟩

private theorem hofLayerInv_tableEval (hprev : HofLayerInv d C m) (x : BitString n) :
    HofTableEval n C.code.1.length (hofE C) (m + 1) (hofTPrev d C m)
      (hofDT C) (hofSt d C m).exactTab (hofSt d C m).bundleTab (hofEv d C m x) (hofOrig C x) :=
  ⟨fun u hu hd => (hprev.exactOk u hu (by simpa using hd)).2.2 x,
   fun u hu hℓ2 hdu => by
     obtain ⟨_, hb⟩ := hofLayerInv_bundleOk_of_wire hprev hu (by omega) (by omega)
     simpa only [hofTPrev, ite_eq_right (by omega : m + 1 ≠ 1)] using hb.2.2 x⟩

private theorem hofEmitLayer_step_margin (hm1 : m + 1 ≤ d) :
    HofMarginOk (hofE C) (m + 1) (hofTPrev d C m) (hofErrM d C m)
      (hofK C * Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + hofTCur d C m)) := by
  by_cases h1 : m + 1 = 1
  · exact Or.inl ⟨h1, by simp [hofTPrev, h1], by simp [hofErrM, h1]⟩
  · exact Or.inr ⟨by omega, by simp only [hofErrM, h1, ↓reduceIte, hofLayerWeightCap, hofTCur], by
      simp only [hofTPrev, hofTCur, h1, ↓reduceIte, show d - m = d - (m + 1) + 1 by omega]
      exact le_max_right _ _⟩

private theorem hofBundleFanIn_le_hofMaxGateFanIn (d m : ℕ)
    (C : Circuit IntThreshold.signature n 1) :
    hofK C * Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + hofTCur d C m) *
        max (hofTPrev d C m) (2 * hofBundleOff (hofTPrev d C m) (hofK C) (hofB C)) ≤
      hofMaxGateFanIn d C := by
  set K := hofK C
  have h2 : 2 * hofBundleOff (hofTPrev d C m) K (hofB C) ≤ 2 * hofMaxOff d C :=
    Nat.mul_le_mul_left 2 <| hofBundleOff_mono (by
      dsimp only [hofTPrev]
      split_ifs
      · exact (by omega : 1 ≤ hofE C + 1).trans (hofLayerPrecision_ge K (hofE C) d)
      · exact hofLayerPrecision_mono (Nat.sub_le d m)) le_rfl
  exact ((Nat.mul_le_mul (Nat.mul_le_mul_left K <| Nat.chebyshevPrimeBound_mono <|
      Nat.add_le_add_left (hofLayerPrecision_mono (Nat.sub_le d (m + 1))) _) <|
    max_le (((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2)
      (by dsimp only [hofShiftCount]; omega : 0 < hofShiftCount K (hofB C)))
      (Nat.pow_pos (n := 2) (by omega : 0 < K + 1)))).trans_eq
        (by simp only [hofBundleOff]; ring)).trans h2) h2).trans_eq (by ring)).trans
    (le_max_right _ _)

private theorem hofEmitLayer_step_gate_props (hprev : HofLayerInv d C m) :
    (∀ g ∈ (hofStepCol d C m).flatten ++ (hofStepBun d C m).flatten,
      g.2.length = Threshold.signature.Arity g.1 ∧
      (∀ w ∈ g.2, w < n + (hofSt d C m).accGates.length) ∧ Threshold.thresholdCost g.1 = 1) ∧
    (∀ g ∈ (hofStepBun d C m).flatten, g.2.length ≤ hofMaxGateFanIn d C) := by
  have hbun : ∀ gate ∈ (hofStepBun d C m).flatten,
      gate.2.length = Threshold.signature.Arity gate.1 ∧
      (∀ w ∈ gate.2, w < n + (hofSt d C m).accGates.length) ∧
      Threshold.thresholdCost gate.1 = 1 ∧ gate.2.length ≤ hofMaxGateFanIn d C := by
    intro gate hgate
    simp only [hofStepBun, hofBundleBlocks, List.mem_flatten, List.mem_map] at hgate
    obtain ⟨_, ⟨⟨e, gidx⟩, hentry, rfl⟩, hmem⟩ := hgate
    obtain ⟨hj, rfl⟩ := mem_code_of_mem_zipIdx hentry
    split_ifs at hmem with hdep
    · obtain ⟨hlen, hwlt, hwd⟩ := hofGate_inputs_valid C hj hdep
      have h := hofEmitGateBundle_wf_and_fanIn (hofLayerInv_tableWf hprev) hlen
        (arity_le_hofK (List.getElem_mem hj)) hwlt hwd _ hmem
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (hofBundleFanIn_le_hofMaxGateFanIn d m C)⟩
    · cases hmem
  refine ⟨fun gate hgate => (List.mem_append.mp hgate).elim (fun hcol => ?_)
      (fun hb => ⟨(hbun gate hb).1, (hbun gate hb).2.1, (hbun gate hb).2.2.1⟩),
    fun g hg => (hbun g hg).2.2.2⟩
  simp only [hofStepCol, hofCollapseBlocks, List.mem_flatten, List.mem_map, List.mem_range] at hcol
  obtain ⟨_, ⟨idx, hidx, rfl⟩, hmem⟩ := hcol
  split_ifs at hmem with hcond
  · have hbd := (hprev.bundleOk idx hidx (by omega) (by omega)).2.1
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨length_hofPosLane .., fun _ => mem_hofPosLane_lt hbd, rfl⟩
    · exact List.mem_singleton.mp hmem ▸ ⟨length_hofNegLane .., fun _ => mem_hofNegLane_lt hbd, rfl⟩
  · cases hmem

private theorem evalCode_step_at_block (hprev : HofLayerInv d C m)
    {pre post : List (Threshold.Op × List ℕ)} {blocks : List (List (Threshold.Op × List ℕ))}
    (hsplit : (hofStepCol d C m).flatten ++ (hofStepBun d C m).flatten =
      pre ++ blocks.flatten ++ post)
    {g : ℕ} (hg : g < blocks.length) :
    let base := (hofPrefixSums (n + (hofSt d C m).accGates.length + pre.length)
      (blocks.map List.length)).getD g 0
    base + blocks[g].length ≤ n + (hofSt d C (m + 1)).accGates.length ∧
    ∀ (x : BitString n) {r : ℕ}, r < blocks[g].length →
      (hofEv d C (m + 1) x).getD (base + r) false =
        Threshold.interpretation (blocks[g].getD r (.not, [])).1
          (fun a => (blocks[g].getD r (.not, [])).2[a.val]?.elim false
            ((hofEv d C m x).getD · false)) := by
  have hbase : (hofPrefixSums (n + (hofSt d C m).accGates.length + pre.length)
      (blocks.map List.length)).getD g 0 =
      n + (hofSt d C m).accGates.length + pre.length + (blocks.take g).flatten.length := by
    rw [hofPrefixSums_eq_map_range, List.getD_eq_getElem _ _ (by simp [hg]),
      List.getElem_map, List.getElem_range, List.length_flatten, List.map_take]
  have htake_le : (blocks.take g).flatten.length + blocks[g].length ≤ blocks.flatten.length :=
    List.length_flatten_take_succ blocks hg ▸ ((List.take_prefix (g + 1) blocks).flatten).length_le
  refine ⟨by simp only [hbase, hofSt_accGates_succ, List.length_append, hsplit]; omega,
    fun x r hr => ?_⟩
  have hev_len := length_hofEv d C m x
  rw [hbase, Nat.add_assoc (n + (hofSt d C m).accGates.length),
    Nat.add_assoc (n + (hofSt d C m).accGates.length), hofEv, hofSt_accGates_succ, evalCode_append,
    evalCode_layer Threshold.interpretation false (hofEv d C m x) _ fun gate hgate w hw =>
      hev_len.symm ▸ ((hofEmitLayer_step_gate_props hprev).1 gate hgate).2.1 w hw,
    List.getD_append_right _ _ _ _ (hev_len.symm ▸ Nat.le_add_right ..), hev_len,
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_map, hsplit,
    List.append_assoc, Nat.add_assoc pre.length, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left (by omega), ← List.getElem?_drop,
    List.drop_flatten_take blocks hg, List.getElem?_append_left hr, List.getElem?_eq_getElem hr,
    List.getD_eq_getElem _ _ hr]
  rfl

/-! ### 3. Base layer `m = 0` and inductive step proofs -/

private theorem hofEmitLayers_inv_zero (d : ℕ) (C : Circuit IntThreshold.signature n 1) :
    HofLayerInv d C 0 := by
  let initNot : List (Threshold.Op × List ℕ) := (List.range n).map fun i => (.not, [i])
  have hnot_layer {α : Type} (l : List α) (hl : l.length = n) :
      ∀ g ∈ initNot, ∀ w ∈ g.2, w < l.length := fun _ hg _ hw =>
    (List.mem_map.mp hg).elim fun _ ⟨hi, heq⟩ =>
      hl.symm ▸ List.mem_singleton.mp (congrArg Prod.snd heq ▸ hw) ▸ List.mem_range.mp hi
  have hdep0 (c : ℕ) (cost : Threshold.Op → ℕ) (hc : cost .not ≤ c) :
      ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
        (List.replicate n 0) initNot, v ≤ 0 + c :=
    le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := 0) (c := c) cost _ initNot
      (hnot_layer _ List.length_replicate) (fun _ hv => (List.eq_of_mem_replicate hv).le)
      (fun _ hg => (List.mem_map.mp hg).elim fun _ ⟨_, heq⟩ => heq ▸ hc)
  refine ⟨Program.isCodeFrom_of_forall fun _ hg =>
      (List.mem_map.mp hg).elim fun _ ⟨hi, heq⟩ => heq ▸ ⟨rfl, fun _ hw =>
        List.mem_singleton.mp hw ▸ List.mem_range.mp hi⟩,
    hdep0 0 Threshold.thresholdCost le_rfl, hdep0 1 1 le_rfl,
    by simp [hofSt, hofEmitLayers], by simp [hofSt, hofEmitLayers], ?_, fun _ _ h => by omega,
    by simp [hofSt, hofEmitLayers]; omega,
    by simp [hofSt, hofEmitLayers, Function.comp_def, Threshold.Op.arity]; omega⟩
  intro u hu hdep
  have hu_in : u < n := (hofDT_eq_zero_iff C hu).mp (by omega)
  rw [show (hofSt d C 0).exactTab.getD u (0, 0) = (u, n + u) by
    rw [hofSt, hofEmitLayers, List.getD_append _ _ _ _ (by simp [hu_in]),
      List.getD_eq_getElem _ _ (by simp [hu_in])]
    simp]
  refine ⟨by simp [hofSt, hofEmitLayers]; omega, by simp [hofSt, hofEmitLayers]; omega, fun x =>
    ⟨(getD_evalCode_input Threshold.interpretation x initNot hu_in).trans
      (getD_evalCode_input IntThreshold.interpretation x C.code.1 hu_in).symm, ?_⟩⟩
  rw [hofEv, show (hofSt d C 0).accGates = initNot from rfl,
    evalCode_layer Threshold.interpretation false (List.ofFn x) initNot
      (hnot_layer _ List.length_ofFn),
    List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simp [initNot, hu_in]),
    getD_evalCode_input IntThreshold.interpretation x C.code.1 hu_in]
  simp [initNot, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hu_in]

private theorem hofLayerInv_exactOk_preserve (hprev : HofLayerInv d C m)
    {u : ℕ} (hu : u < n + C.code.1.length)
    (hdep' : (hofDT C).getD u 0 = 0 ∨ (1 ≤ (hofDT C).getD u 0 ∧ (hofDT C).getD u 0 + 1 ≤ m)) :
    ((hofSt d C m).exactTab.getD u (0, 0)).fst < n + (hofSt d C (m + 1)).accGates.length ∧
    ((hofSt d C m).exactTab.getD u (0, 0)).snd < n + (hofSt d C (m + 1)).accGates.length ∧
    ∀ x : BitString n,
      HofExactEval (hofEv d C (m + 1) x) ((hofSt d C m).exactTab.getD u (0, 0))
        ((hofOrig C x).getD u false) := by
  have hprevU := hprev.exactOk u hu hdep'
  refine ⟨hprevU.1.trans_le (Nat.add_le_add_left (by simp [hofSt_accGates_succ]) n),
    hprevU.2.1.trans_le (Nat.add_le_add_left (by simp [hofSt_accGates_succ]) n), fun x => ?_⟩
  rw [HofExactEval, hofEv, hofSt_accGates_succ, evalCode_append,
    getD_evalCode_of_lt (x := hofEv d C m x) _ _ _ ((length_hofEv d C m x).symm ▸ hprevU.1),
    getD_evalCode_of_lt (x := hofEv d C m x) _ _ _ ((length_hofEv d C m x).symm ▸ hprevU.2.1)]
  exact hprevU.2.2 x

private theorem hofEmitLayers_inv_step_exactOk (hprev : HofLayerInv d C m) :
    ∀ u < n + C.code.1.length,
      ((hofDT C).getD u 0 = 0 ∨ (1 ≤ (hofDT C).getD u 0 ∧ (hofDT C).getD u 0 + 1 ≤ m + 1)) →
      ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).fst < n + (hofSt d C (m + 1)).accGates.length ∧
      ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).snd < n + (hofSt d C (m + 1)).accGates.length ∧
      ∀ x : BitString n,
        HofExactEval (hofEv d C (m + 1) x) ((hofSt d C (m + 1)).exactTab.getD u (0, 0))
          ((hofOrig C x).getD u false) := by
  set st := hofSt d C m
  have hlen_pre : (st.exactTab.take n).length = n :=
    List.length_take_of_le (hprev.exactLen.symm ▸ Nat.le_add_right n _)
  intro u hu hdep
  by_cases hu_lt_n : u < n
  · rw [show (hofSt d C (m + 1)).exactTab.getD u (0, 0) = st.exactTab.getD u (0, 0) by
      change (st.exactTab.take n ++ _).getD u (0, 0) = _
      rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hu_lt_n, ← List.getD_eq_getElem?_getD]]
    exact hofLayerInv_exactOk_preserve hprev hu (Or.inl ((hofDT_eq_zero_iff C hu).mpr hu_lt_n))
  · set g := u - n
    have hg_lt : g < C.code.1.length := by omega
    have hu_eq : n + g = u := by omega
    set colBases := hofPrefixSums (n + st.accGates.length) ((hofStepCol d C m).map List.length)
    rw [show (hofSt d C (m + 1)).exactTab.getD u (0, 0) =
        if 2 ≤ m + 1 ∧ (hofDT C).getD u 0 = m + 1 - 1 then
          (colBases.getD g 0, colBases.getD g 0 + 1)
        else st.exactTab.getD u (0, 0) by
      change (st.exactTab.take n ++ _).getD u (0, 0) = _
      rw [List.getD_append_right _ _ _ _ (by omega), hlen_pre,
        List.getD_eq_getElem _ _ (by simpa using hg_lt)]
      simp [g, hu_eq, colBases, st]]
    split_ifs with hcol
    · have hg_col : g < (hofStepCol d C m).length := by simp [hofStepCol, hofCollapseBlocks, hg_lt]
      set b := st.bundleTab.getD (n + g) (0, 0)
      obtain ⟨hbound, hev⟩ := evalCode_step_at_block hprev (pre := [])
        (post := (hofStepBun d C m).flatten) (blocks := hofStepCol d C m) rfl hg_col
      rw [show (hofStepCol d C m)[g]'hg_col =
          [(.threshold (2 * b.snd) (b.snd + hofE C + 1), hofPosLane b.fst b.snd),
           (.threshold (2 * b.snd) (b.snd - hofE C), hofNegLane b.fst b.snd)] by
        simp only [hofStepCol, hofCollapseBlocks, List.getElem_map, List.getElem_range,
          hu_eq.symm ▸ hcol, and_self, ↓reduceIte, b, st]] at hbound hev
      simp only [List.length_nil, add_zero, List.length_cons] at hbound hev
      dsimp only [colBases, st]
      refine ⟨by omega, by omega, fun x => ?_⟩
      have hb := (hprev.bundleOk g hg_lt (by omega)
        (hu_eq.symm ▸ (by omega : (hofDT C).getD u 0 = m))).2.2 x
      have hneg_ev : Threshold.interpretation (.threshold (2 * b.snd) (b.snd - hofE C))
          (fun a => (hofNegLane b.fst b.snd)[a.val]?.elim false ((hofEv d C m x).getD · false)) =
          decide (b.snd - hofE C ≤ hofWireSum (hofEv d C m x) (hofNegLane b.fst b.snd)) :=
        length_hofNegLane b.fst b.snd ▸
          eval_threshold_rawGate (hofEv d C m x) (hofNegLane b.fst b.snd) _
      rw [HofExactEval, hev x (r := 1) (by decide), ← add_zero (colBases.getD g 0),
        hev x (r := 0) (by decide), List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero,
        eval_threshold_hofPosLane, hneg_ev, ← hu_eq]
      exact ⟨hof_eval_collapsed_pos hb.2.1 hb.2.2 (hofLayerPrecision_ge ..),
        hof_eval_collapsed_neg (hofWireSum_neg_add_pos (hofEv d C m x) _ _ hb.1) hb.2.1 hb.2.2
          (hofLayerPrecision_ge ..)⟩
    · exact hofLayerInv_exactOk_preserve hprev hu (by omega)

private theorem hofOrig_gate_eq (C : Circuit IntThreshold.signature n 1)
    (x : BitString n) {g : ℕ} (hg : g < C.code.1.length) :
    (hofOrig C x).getD (n + g) false =
      IntThreshold.interpretation C.code.1[g].1 fun a =>
        (hofOrig C x).getD (C.code.1[g].2.getD a.val 0) false := by
  have hg_ev := getD_evalCode IntThreshold.interpretation false (List.ofFn x)
    ((List.length_ofFn (f := x)).symm ▸ C.isCodeFrom_code) (List.getElem?_eq_getElem hg)
  rw [List.length_ofFn] at hg_ev
  rw [hofOrig, hg_ev]
  exact congrArg _ (funext fun a => by
    have ha : a.val < C.code.1[g].2.length := (C.isCodeFrom_code.getElem g hg).1.symm ▸ a.isLt
    simp [List.getElem?_eq_getElem ha, List.getD_eq_getElem?_getD])

private theorem hofEmitLayers_inv_step_bundleOk (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) :
    ∀ g (hg : g < C.code.1.length), 1 ≤ m + 1 → (hofDT C).getD (n + g) 0 = m + 1 →
      let b := (hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)
      b.snd = hofBundleOff (hofTCur d C m) C.code.1[g].1.arity (hofB C) ∧
      b.fst + 4 * b.snd ≤ n + (hofSt d C (m + 1)).accGates.length ∧
      ∀ x : BitString n,
        HofBundleEval (hofEv d C (m + 1) x) b.fst b.snd (hofTCur d C m) (hofE C)
          ((hofOrig C x).getD (n + g) false) := by
  set startBun := n + (hofSt d C m).accGates.length + (hofStepCol d C m).flatten.length
  set bunBases := hofPrefixSums startBun ((hofStepBun d C m).map List.length)
  intro g hg _ hdep
  set op := C.code.1[g].1
  set ws := C.code.1[g].2
  set off := hofBundleOff (hofTCur d C m) op.arity (hofB C)
  set blk := hofEmitGateBundle (m + 1) (hofB C) (hofTCur d C m) (hofTPrev d C m) (hofErrM d C m)
    (hofDT C) (hofSt d C m).exactTab (hofSt d C m).bundleTab op ws
  have hg_bun : g < (hofStepBun d C m).length := by simp [hofStepBun, hofBundleBlocks, hg]
  obtain ⟨hbound, hev⟩ := evalCode_step_at_block hprev (pre := (hofStepCol d C m).flatten)
    (post := []) (blocks := hofStepBun d C m) (by simp) hg_bun
  rw [show (hofStepBun d C m)[g]'hg_bun = blk by
    simp only [hofStepBun, hofBundleBlocks, List.getElem_map, List.getElem_zipIdx,
      Nat.zero_add, hdep, ↓reduceIte, blk, op, ws]] at hbound hev
  rw [length_hofEmitGateBundle] at hbound hev
  dsimp only
  rw [show (hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0) = (bunBases.getD g 0, off) by
    change (List.replicate n (0, 0) ++ _).getD (n + g) (0, 0) = _
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simp [hg])]
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hdep, ↓reduceIte, off, op]
    rfl]
  refine ⟨rfl, hbound, fun x => ?_⟩
  have hgm : (op, ws) ∈ C.code.1 := List.getElem_mem hg
  obtain ⟨hlen, hwlt, hwd⟩ := hofGate_inputs_valid C hg hdep
  have hprops := eval_hofEmitGateBundle (hofLayerInv_tableEval hprev x) hlen (arity_le_hofK hgm)
    (le_foldl_max_zero (f := fun e : IntThreshold.Op × List ℕ => intThresholdBitWidth e.1) hgm)
    (le_foldl_max_zero
      (f := fun e : IntThreshold.Op × List ℕ => hofCollisionBound e.1.arity (hofB C)) hgm)
    hwlt hwd (hofEmitLayer_step_margin hm1)
  refine ⟨fun idx hidx => ?_, ?_⟩
  · rw [Nat.add_assoc, hev x (by omega), hev x (by omega)]
    exact hprops.1 idx hidx
  · rw [hofWireSum, hofPosLane, List.map_map, Function.comp_def,
      List.map_congr_left fun idx hidx =>
        congrArg Bool.toNat (hev x (by have := List.mem_range.mp hidx; omega)),
      hofOrig_gate_eq C x hg]
    exact hprops.2

private theorem countP_split_range (len : ℕ) {p q p₁ p₂ : ℕ → Prop}
    [DecidablePred p] [DecidablePred p₁] [DecidablePred p₂]
    (h₁ : ∀ g, (¬ q g ∧ p g) ↔ p₁ g) (h₂ : ∀ g, (p g ∧ q g) ↔ p₂ g) :
    (List.range len).countP (fun g => decide (p g)) =
      (List.range len).countP (fun g => decide (p₁ g)) +
        (List.range len).countP (fun g => decide (p₂ g)) := by
  classical
  rw [← List.countP_and_not_add_countP_and p q]
  congr 1 <;> exact List.countP_congr fun g _ => by simp only [decide_eq_true_eq, h₁, h₂]

private theorem hofSCol_succ (C : Circuit IntThreshold.signature n 1) (m : ℕ) :
    hofSCol C (m + 1) = hofSCol C m + hofSColStep C m :=
  countP_split_range C.code.1.length (q := fun g => (hofDT C).getD (n + g) 0 + 1 = m + 1)
    (fun _ => ⟨fun _ => by omega, fun _ => by omega⟩)
    (fun _ => ⟨fun _ => by omega, fun _ => by omega⟩)

private theorem hofSLe_succ (C : Circuit IntThreshold.signature n 1) (m : ℕ) :
    hofSLe C (m + 1) = hofSLe C m + hofSLeStep C m :=
  countP_split_range C.code.1.length (q := fun g => (hofDT C).getD (n + g) 0 = m + 1)
    (fun _ => ⟨fun _ => by omega, fun _ => by omega⟩)
    (fun _ => ⟨fun _ => by omega, fun _ => by omega⟩)

private theorem hofStepCol_sum_le {c : ℕ}
    (C : Circuit IntThreshold.signature n 1) (f : List (Threshold.Op × List ℕ) → ℕ)
    (hf0 : f [] = 0)
    (hf : ∀ g < C.code.1.length, 2 ≤ m + 1 → (hofDT C).getD (n + g) 0 = m + 1 - 1 →
      let b := (hofSt d C m).bundleTab.getD (n + g) (0, 0)
      f [(.threshold (2 * b.snd) (b.snd + hofE C + 1), hofPosLane b.fst b.snd),
         (.threshold (2 * b.snd) (b.snd - hofE C), hofNegLane b.fst b.snd)] ≤ c) :
    ((hofStepCol d C m).map f).sum ≤ hofSColStep C m * c := by
  rw [hofSColStep, ← sum_map_ite_eq_countP_mul, hofStepCol, hofCollapseBlocks, List.map_map]
  refine List.sum_le_sum fun g hg => ?_
  dsimp only [Function.comp_apply]
  by_cases h : 2 ≤ m + 1 ∧ (hofDT C).getD (n + g) 0 = m + 1 - 1
  · rw [ite_eq_left h, decide_eq_true (by omega), ite_eq_left rfl]
    exact hf g (List.mem_range.mp hg) h.1 h.2
  · simpa only [h, ↓reduceIte, hf0] using Nat.zero_le _

private theorem length_hofStepBun_flatten_le (C : Circuit IntThreshold.signature n 1) :
    (hofStepBun d C m).flatten.length ≤ hofSLeStep C m * (4 * hofMaxOff d C) := by
  rw [List.length_flatten, hofSLeStep, ← sum_map_ite_eq_countP_mul,
    show (List.range C.code.1.length).map (fun g =>
        if decide ((hofDT C).getD (n + g) 0 = m + 1) then 4 * hofMaxOff d C else 0) =
      C.code.1.zipIdx.map (fun e =>
        if decide ((hofDT C).getD (n + e.2) 0 = m + 1) then 4 * hofMaxOff d C else 0) from
      List.ext_getElem (by simp) fun _ _ _ => by simp [List.getElem_zipIdx],
    hofStepBun, hofBundleBlocks, List.map_map]
  refine List.sum_le_sum fun ⟨e, g⟩ hg => ?_
  dsimp only [Function.comp_apply]
  by_cases hdep : (hofDT C).getD (n + g) 0 = m + 1
  · obtain ⟨hj, rfl⟩ := mem_code_of_mem_zipIdx hg
    rw [ite_eq_left hdep, length_hofEmitGateBundle, decide_eq_true hdep, ite_eq_left rfl]
    exact Nat.mul_le_mul_left 4 (hofBundleOff_mono (hofLayerPrecision_mono (Nat.sub_le d (m + 1)))
      (arity_le_hofK (List.getElem_mem hj)))
  · simpa only [ite_eq_right hdep, List.length_nil] using Nat.zero_le _

private theorem hofEmitLayers_inv_step_size_and_wire (hprev : HofLayerInv d C m) :
    (hofSt d C (m + 1)).accGates.length ≤
      n + hofSCol C (m + 1) * 2 + hofSLe C (m + 1) * (4 * hofMaxOff d C) ∧
    ((hofSt d C (m + 1)).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
      n + hofSCol C (m + 1) * (4 * hofMaxOff d C) +
        hofSLe C (m + 1) * (4 * hofMaxOff d C * hofMaxGateFanIn d C) := by
  have hbun_len := length_hofStepBun_flatten_le (d := d) (m := m) C
  have hcol_len : (hofStepCol d C m).flatten.length ≤ hofSColStep C m * 2 :=
    List.length_flatten ▸ hofStepCol_sum_le C List.length rfl fun _ _ _ _ => le_rfl
  have hcol_wire : ((hofStepCol d C m).flatten.map fun g => Threshold.signature.Arity g.1).sum ≤
      hofSColStep C m * (4 * hofMaxOff d C) := by
    rw [List.map_flatten, List.sum_flatten, List.map_map]
    refine hofStepCol_sum_le C (fun blk => (blk.map fun g => Threshold.signature.Arity g.1).sum) rfl
      fun g hg' _ _ => ?_
    have hoff_le : ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd ≤ hofMaxOff d C :=
      (hprev.bundleOk g hg' (by omega) (by omega)).1 ▸ hofBundleOff_mono
        (hofLayerPrecision_mono (Nat.sub_le d m)) (arity_le_hofK (List.getElem_mem hg'))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Threshold.Op.arity]
    omega
  have hbun_wire : ((hofStepBun d C m).flatten.map fun g => Threshold.signature.Arity g.1).sum ≤
      hofSLeStep C m * (4 * hofMaxOff d C * hofMaxGateFanIn d C) :=
    (List.sum_le_sum (g := fun _ => hofMaxGateFanIn d C) fun g hg =>
      ((hofEmitLayer_step_gate_props hprev).1 g (List.mem_append_right _ hg)).1 ▸
        (hofEmitLayer_step_gate_props hprev).2 g hg).trans <| by
      simpa only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_assoc] using
        Nat.mul_le_mul_right (hofMaxGateFanIn d C) hbun_len
  refine ⟨by have := hprev.sizeOk
             simp only [hofSt_accGates_succ, List.length_append, hofSCol_succ, hofSLe_succ,
               Nat.add_mul]
             omega, ?_⟩
  have := hprev.wireOk
  rw [hofSt_accGates_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
    hofSCol_succ, hofSLe_succ, Nat.add_mul, Nat.add_mul]
  omega

/-- Full layer-by-layer compilation invariant across all layers `m ≤ d`. -/
theorem hofEmitLayers_inv (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    ∀ m ≤ d, HofLayerInv d C m
  | 0, _ => hofEmitLayers_inv_zero d C
  | m + 1, hm1 => by
    have hprev := hofEmitLayers_inv d C m (by omega)
    have hgp := (hofEmitLayer_step_gate_props hprev).1
    have hsw := hofEmitLayers_inv_step_size_and_wire hprev
    have hdep {D : ℕ} (cost : Threshold.Op → ℕ)
        (hacc : ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
          (List.replicate n 0) (hofSt d C m).accGates, v ≤ D)
        (hc : ∀ g ∈ (hofStepCol d C m).flatten ++ (hofStepBun d C m).flatten, cost g.1 ≤ 1) :
        ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
          (List.replicate n 0) (hofSt d C (m + 1)).accGates, v ≤ D + 1 := by
      rw [hofSt_accGates_succ, evalCode_append]
      exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := D) (c := 1) cost _ _
        (fun g hg w hw =>
          (length_evalCode ..).symm ▸ List.length_replicate.symm ▸ (hgp g hg).2.1 w hw)
        hacc hc
    exact ⟨hofSt_accGates_succ d C m ▸ (Program.isCodeFrom_append 0 _ _).mpr
        ⟨hprev.wf, Program.isCodeFrom_of_forall fun g hg =>
          ⟨(hgp g hg).1, fun w hw => by simpa only [zero_add] using (hgp g hg).2.1 w hw⟩⟩,
      hdep Threshold.thresholdCost hprev.tdepth fun g hg => (hgp g hg).2.2.le,
      hdep 1 hprev.rdepth fun _ _ => le_rfl,
      by simp [hofSt, hofEmitLayers, hofEmitLayer, hprev.exactLen],
      by simp [hofSt, hofEmitLayers, hofEmitLayer],
      hofEmitLayers_inv_step_exactOk hprev, hofEmitLayers_inv_step_bundleOk hprev hm1, hsw.1, hsw.2⟩

end LayerStep

end Cslib.Circuits.Boolean.WeightedThreshold.Hofmeister.Internal
