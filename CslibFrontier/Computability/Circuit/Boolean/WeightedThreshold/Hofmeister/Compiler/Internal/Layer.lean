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
import Mathlib.Tactic.GCongr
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
  have hu_ge : n ≤ u := by
    by_contra hlt
    have := Circuit.getD_rawDepthTable_input n C.code.1 (Nat.lt_of_not_ge hlt)
    dsimp only [hofDT] at hdu
    omega
  have hg : u - n < C.code.1.length := by omega
  have heq : n + (u - n) = u := by omega
  have hb := hinv.bundleOk (u - n) hg hm (by rw [heq]; exact hdu)
  rw [heq] at hb
  exact ⟨hg, hb⟩

/-! ### 2. Local list, block-indexing, and step-contract helpers -/

private theorem hofLayerPrecision_ge (K E r : ℕ) : E + 1 ≤ hofLayerPrecision K E r := by
  cases r <;> [exact le_rfl; exact le_max_left _ _]

private theorem eval_threshold_hofNegLane (ev : List Bool) (base off cutoff : ℕ) :
    Threshold.interpretation (.threshold (2 * off) cutoff)
      (fun a => (hofNegLane base off)[a.val]?.elim false (ev.getD · false)) =
      decide (cutoff ≤ hofWireSum ev (hofNegLane base off)) := by
  have h := eval_threshold_rawGate ev (hofNegLane base off) cutoff
  rw [length_hofNegLane] at h
  exact h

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
   fun u hu => by have := (C.isCodeFrom_code.getElem g hg).2 u hu; omega,
   fun u hu => by
     have := Circuit.getD_rawDepthTable_wire_lt n C.code.1 hg hu
       ((C.isCodeFrom_code.getElem g hg).2 u hu)
     dsimp only [hofDT] at hdep ⊢
     omega⟩

private theorem arity_le_hofK {g : IntThreshold.Op × List ℕ} (hg : g ∈ C.code.1) :
    g.1.arity ≤ hofK C :=
  le_foldl_max_zero (f := fun x : IntThreshold.Op × List ℕ => x.1.arity) hg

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
     dsimp only
     rw [hofTPrev, ite_eq_right (by omega)]
     exact hb.2.2 x⟩

private theorem hofEmitLayer_step_margin (hm1 : m + 1 ≤ d) :
    HofMarginOk (hofE C) (m + 1) (hofTPrev d C m) (hofErrM d C m)
      (hofK C * Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + hofTCur d C m)) := by
  by_cases h1 : m + 1 = 1
  · exact Or.inl ⟨h1, by simp [hofTPrev, h1], by simp [hofErrM, h1]⟩
  · refine Or.inr ⟨by omega, by simp only [hofErrM, h1, ↓reduceIte, hofLayerWeightCap, hofTCur], ?_⟩
    simp only [hofTPrev, hofTCur, h1, ↓reduceIte, show d - m = d - (m + 1) + 1 by omega]
    exact le_max_right _ _

private theorem hofBundleFanIn_le_hofMaxGateFanIn (d m : ℕ)
    (C : Circuit IntThreshold.signature n 1) :
    hofK C * Nat.chebyshevPrimeBound (hofPrimeFloor (hofK C) + hofTCur d C m) *
        max (hofTPrev d C m) (2 * hofBundleOff (hofTPrev d C m) (hofK C) (hofB C)) ≤
      hofMaxGateFanIn d C := by
  set K := hofK C
  set tMax := hofLayerPrecision K (hofE C) d
  have htCur_le : hofTCur d C m ≤ tMax := hofLayerPrecision_mono (Nat.sub_le d (m + 1))
  have htPrev_le : hofTPrev d C m ≤ tMax := by
    dsimp only [hofTPrev]
    split_ifs
    · exact (by omega : 1 ≤ hofE C + 1).trans (hofLayerPrecision_ge K (hofE C) d)
    · exact hofLayerPrecision_mono (Nat.sub_le d m)
  have hp_le := Nat.chebyshevPrimeBound_mono (Nat.add_le_add_left htCur_le (hofPrimeFloor K))
  have hmax_le :
      max (hofTPrev d C m) (2 * hofBundleOff (hofTPrev d C m) K (hofB C)) ≤ 2 * hofMaxOff d C := by
    have h2 : 2 * hofBundleOff (hofTPrev d C m) K (hofB C) ≤ 2 * hofMaxOff d C :=
      Nat.mul_le_mul_left 2 (hofBundleOff_mono htPrev_le le_rfl)
    have h1 : 1 ≤ 2 * hofShiftCount K (hofB C) * (K + 1) ^ 2 := by
      have hJ : 1 ≤ hofShiftCount K (hofB C) := by unfold hofShiftCount; omega
      exact Nat.mul_pos (Nat.mul_pos (by omega) hJ) (Nat.pow_pos (Nat.succ_pos K))
    exact max_le (((Nat.le_mul_of_pos_right (hofTPrev d C m) h1).trans_eq
      (by unfold hofBundleOff; ring)).trans h2) h2
  calc K * Nat.chebyshevPrimeBound (hofPrimeFloor K + hofTCur d C m) *
        max (hofTPrev d C m) (2 * hofBundleOff (hofTPrev d C m) K (hofB C))
      ≤ K * Nat.chebyshevPrimeBound (hofPrimeFloor K + tMax) * (2 * hofMaxOff d C) := by gcongr
    _ = 2 * K * Nat.chebyshevPrimeBound (hofPrimeFloor K + tMax) * hofMaxOff d C := by ring
    _ ≤ hofMaxGateFanIn d C := le_max_right _ _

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
    obtain ⟨blk, ⟨⟨⟨op, ws⟩, gidx⟩, hentry, rfl⟩, hmem⟩ := hgate
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hentry
    have hj' : j < C.code.1.length := by simpa using hj
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hjeq
    rcases hjeq with ⟨hge, rfl⟩
    by_cases hdep : (hofDT C).getD (n + j) 0 = m + 1
    · simp only [hdep, ↓reduceIte] at hmem
      obtain ⟨hlen, hwlt, hwd⟩ := hofGate_inputs_valid C hj' hdep
      rw [hge] at hlen hwlt hwd
      obtain ⟨har, hw, htc, hfan⟩ := hofEmitGateBundle_wf_and_fanIn
        (hofLayerInv_tableWf hprev) hlen (arity_le_hofK (hge ▸ List.getElem_mem hj'))
        hwlt hwd gate hmem
      exact ⟨har, hw, htc, hfan.trans (hofBundleFanIn_le_hofMaxGateFanIn d m C)⟩
    · simp only [hdep, ↓reduceIte] at hmem
      cases hmem
  refine ⟨fun gate hgate => ?_, fun g hg => (hbun g hg).2.2.2⟩
  rcases List.mem_append.mp hgate with hcol | hb
  · simp only [hofStepCol, hofCollapseBlocks, List.mem_flatten, List.mem_map,
      List.mem_range] at hcol
    obtain ⟨blk, ⟨idx, hidx, rfl⟩, hmem⟩ := hcol
    by_cases hcond : 2 ≤ m + 1 ∧ (hofDT C).getD (n + idx) 0 = m + 1 - 1
    · simp only [hcond, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hbd := (hprev.bundleOk idx hidx (by omega) (by omega)).2.1
      rcases hmem with rfl | rfl
      · exact ⟨length_hofPosLane .., fun _ hw => mem_hofPosLane_lt hbd hw, rfl⟩
      · exact ⟨length_hofNegLane .., fun _ hw => mem_hofNegLane_lt hbd hw, rfl⟩
    · simp only [hcond, ↓reduceIte] at hmem
      cases hmem
  · have h' := hbun gate hb
    exact ⟨h'.1, h'.2.1, h'.2.2.1⟩

private theorem evalCode_step_at_block (hprev : HofLayerInv d C m)
    {pre post : List (Threshold.Op × List ℕ)} {blocks : List (List (Threshold.Op × List ℕ))}
    (hsplit : (hofStepCol d C m).flatten ++ (hofStepBun d C m).flatten =
      pre ++ blocks.flatten ++ post)
    {g : ℕ} (hg : g < blocks.length) :
    let base := (hofPrefixSums (n + (hofSt d C m).accGates.length + pre.length)
      (blocks.map List.length)).getD g 0
    base + blocks[g].length ≤ n + (hofSt d C (m + 1)).accGates.length ∧
    ∀ (x : BitString n) {r : ℕ} {gate : Threshold.Op × List ℕ},
      blocks[g][r]? = some gate →
      (hofEv d C (m + 1) x).getD (base + r) false =
        Threshold.interpretation gate.1
          (fun a => gate.2[a.val]?.elim false ((hofEv d C m x).getD · false)) := by
  intro base
  have hbase : base = n + (hofSt d C m).accGates.length + pre.length +
      (blocks.take g).flatten.length := by
    simp only [base, hofPrefixSums_eq_map_range, List.getD_eq_getElem?_getD,
      List.length_map, List.length_range, hg, List.getElem?_eq_getElem, List.getElem_map,
      List.getElem_range, Option.getD_some, List.length_flatten, List.map_take]
  have htake_le : (blocks.take g).flatten.length + blocks[g].length ≤ blocks.flatten.length := by
    rw [← List.length_flatten_take_succ blocks hg]
    exact ((List.take_prefix (g + 1) blocks).flatten).length_le
  refine ⟨?_, fun x r gate hr => ?_⟩
  · rw [hbase, hofSt_accGates_succ, List.length_append, hsplit,
      List.length_append, List.length_append]
    omega
  · have hr_lt : r < blocks[g].length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hr
      cases hr
    have hget : ((hofStepCol d C m).flatten ++ (hofStepBun d C m).flatten)[pre.length +
        ((blocks.take g).flatten.length + r)]? = some gate := by
      rw [hsplit, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left (by omega), ← List.getElem?_drop,
        List.drop_flatten_take blocks hg, List.getElem?_append_left hr_lt, hr]
    have hev_len : (hofEv d C m x).length = n + (hofSt d C m).accGates.length := by
      rw [hofEv, length_evalCode, List.length_ofFn]
    rw [hbase, show n + (hofSt d C m).accGates.length + pre.length + (blocks.take g).flatten.length
        + r = n + (hofSt d C m).accGates.length +
          (pre.length + ((blocks.take g).flatten.length + r)) by omega,
      hofEv, hofSt_accGates_succ, evalCode_append,
      evalCode_layer Threshold.interpretation false (hofEv d C m x) _ fun gate hgate w hw =>
        hev_len.symm ▸ ((hofEmitLayer_step_gate_props hprev).1 gate hgate).2.1 w hw,
      List.getD_append_right _ _ _ _ (by rw [hev_len]; omega), hev_len, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_map, hget]
    rfl

/-! ### 3. Base layer `m = 0` and inductive step proofs -/

private theorem hofEmitLayers_inv_zero (d : ℕ) (C : Circuit IntThreshold.signature n 1) :
    HofLayerInv d C 0 := by
  let initNot : List (Threshold.Op × List ℕ) := (List.range n).map fun i => (.not, [i])
  have hnot_layer {α : Type} (l : List α) (hl : l.length = n) :
      ∀ g ∈ initNot, ∀ w ∈ g.2, w < l.length := fun g hg w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    rw [hl, List.mem_singleton.mp hw]
    exact List.mem_range.mp hi
  have hnot_wf : Program.IsCodeFrom Threshold.signature n 0 initNot :=
    Program.isCodeFrom_of_forall fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      exact ⟨rfl, fun w hw => by rw [List.mem_singleton.mp hw]; exact List.mem_range.mp hi⟩
  refine ⟨hnot_wf, ?_, ?_, by simp [hofSt, hofEmitLayers], by simp [hofSt, hofEmitLayers],
    ?_, fun _ _ h => by omega, by simp [hofSt, hofEmitLayers]; omega,
    by simp [hofSt, hofEmitLayers, Function.comp_def, Threshold.Op.arity]; omega⟩
  · exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := 0) (c := 0)
      Threshold.thresholdCost (List.replicate n 0) initNot (hnot_layer _ List.length_replicate)
      (fun v hv => by rw [List.eq_of_mem_replicate hv])
      (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact le_rfl)
  · exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := 0) (c := 1)
      (1 : Threshold.Op → ℕ) (List.replicate n 0) initNot (hnot_layer _ List.length_replicate)
      (fun v hv => by rw [List.eq_of_mem_replicate hv]) (fun _ _ => le_rfl)
  · intro u hu hdep
    have hu_in : u < n := by
      by_contra hge
      have hpos := Circuit.one_le_getD_rawDepthTable_gate n C.code.1
        (by omega : u - n < C.code.1.length)
      rw [show n + (u - n) = u by omega] at hpos
      dsimp only [hofDT] at hdep
      omega
    have hex_eq : (hofSt d C 0).exactTab.getD u (0, 0) = (u, n + u) := by
      dsimp only [hofSt, hofEmitLayers]
      rw [List.getD_append _ _ _ _ (by simp [hu_in]), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hu_in])]
      simp
    rw [hex_eq]
    refine ⟨by simp [hofSt, hofEmitLayers]; omega,
      by simp [hofSt, hofEmitLayers]; omega, fun x => ?_⟩
    rw [HofExactEval, getD_evalCode_input IntThreshold.interpretation x C.code.1 hu_in]
    refine ⟨getD_evalCode_input Threshold.interpretation x initNot hu_in, ?_⟩
    change (evalCode Threshold.interpretation false (List.ofFn x) initNot).getD (n + u) false = _
    rw [evalCode_layer Threshold.interpretation false (List.ofFn x) initNot
        (hnot_layer _ List.length_ofFn),
      List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [initNot, hu_in])]
    simp [initNot, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hu_in]

private theorem hofLayerInv_exactOk_preserve (hprev : HofLayerInv d C m)
    {u : ℕ} (hu : u < n + C.code.1.length)
    (hdep' : (hofDT C).getD u 0 = 0 ∨ (1 ≤ (hofDT C).getD u 0 ∧ (hofDT C).getD u 0 + 1 ≤ m)) :
    ((hofSt d C m).exactTab.getD u (0, 0)).fst < n + (hofSt d C (m + 1)).accGates.length ∧
    ((hofSt d C m).exactTab.getD u (0, 0)).snd < n + (hofSt d C (m + 1)).accGates.length ∧
    ∀ x : BitString n,
      HofExactEval (hofEv d C (m + 1) x) ((hofSt d C m).exactTab.getD u (0, 0))
        ((hofOrig C x).getD u false) := by
  have hle_acc : (hofSt d C m).accGates.length ≤ (hofSt d C (m + 1)).accGates.length := by
    rw [hofSt_accGates_succ, List.length_append]
    exact Nat.le_add_right _ _
  have hprevU := hprev.exactOk u hu hdep'
  refine ⟨lt_of_lt_of_le hprevU.1 (Nat.add_le_add_left hle_acc n),
    lt_of_lt_of_le hprevU.2.1 (Nat.add_le_add_left hle_acc n), fun x => ?_⟩
  have hlen_ev : (hofEv d C m x).length = n + (hofSt d C m).accGates.length := by
    rw [hofEv, length_evalCode, List.length_ofFn]
  rw [HofExactEval, hofEv, hofSt_accGates_succ, evalCode_append,
    getD_evalCode_of_lt (x := hofEv d C m x) _ _ _ (hlen_ev.symm ▸ hprevU.1),
    getD_evalCode_of_lt (x := hofEv d C m x) _ _ _ (hlen_ev.symm ▸ hprevU.2.1)]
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
  have hlen_pre : (st.exactTab.take n).length = n := by
    rw [List.length_take, hprev.exactLen, Nat.min_eq_left (Nat.le_add_right _ _)]
  intro u hu hdep
  by_cases hu_lt_n : u < n
  · rw [show (hofSt d C (m + 1)).exactTab.getD u (0, 0) = st.exactTab.getD u (0, 0) by
      change (st.exactTab.take n ++ _).getD u (0, 0) = _
      rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hu_lt_n, ← List.getD_eq_getElem?_getD]]
    exact hofLayerInv_exactOk_preserve hprev hu
      (Or.inl (Circuit.getD_rawDepthTable_input n C.code.1 hu_lt_n))
  · set g := u - n
    have hg_lt : g < C.code.1.length := by omega
    have hu_eq : n + g = u := by omega
    set colBases := hofPrefixSums (n + st.accGates.length) ((hofStepCol d C m).map List.length)
    rw [show (hofSt d C (m + 1)).exactTab.getD u (0, 0) =
        if 2 ≤ m + 1 ∧ (hofDT C).getD u 0 = m + 1 - 1 then
          (colBases.getD g 0, colBases.getD g 0 + 1)
        else st.exactTab.getD u (0, 0) by
      change (st.exactTab.take n ++ _).getD u (0, 0) = _
      rw [List.getD_append_right _ _ _ _ (by omega), hlen_pre, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using hg_lt), Option.getD_some]
      simp [g, hu_eq, colBases, st]]
    by_cases hcol : 2 ≤ m + 1 ∧ (hofDT C).getD u 0 = m + 1 - 1
    · rw [ite_eq_left hcol]
      have hcol_g : 2 ≤ m + 1 ∧ (hofDT C).getD (n + g) 0 = m + 1 - 1 := hu_eq.symm ▸ hcol
      have hg_col : g < (hofStepCol d C m).length := by simp [hofStepCol, hofCollapseBlocks, hg_lt]
      have hblk_g : (hofStepCol d C m)[g]'hg_col =
          let b := st.bundleTab.getD (n + g) (0, 0)
          [(.threshold (2 * b.snd) (b.snd + hofE C + 1), hofPosLane b.fst b.snd),
           (.threshold (2 * b.snd) (b.snd - hofE C), hofNegLane b.fst b.snd)] := by
        simp only [hofStepCol, hofCollapseBlocks, List.getElem_map, List.getElem_range,
          hcol_g, and_self, ↓reduceIte, st]
      obtain ⟨hbound, hev⟩ := evalCode_step_at_block hprev (pre := [])
        (post := (hofStepBun d C m).flatten) (blocks := hofStepCol d C m) rfl hg_col
      simp only [List.length_nil, add_zero] at hbound hev
      rw [hblk_g, List.length_cons, List.length_singleton] at hbound
      dsimp only [colBases, st]
      refine ⟨by omega, by omega, fun x => ?_⟩
      have hb := (hprev.bundleOk g hg_lt (by omega) (by omega)).2.2 x
      have htM := hofLayerPrecision_ge (hofK C) (hofE C) (d - m)
      have hev0 := hev x (r := 0) (by rw [hblk_g]; rfl)
      have hev1 := hev x (r := 1) (by rw [hblk_g]; rfl)
      simp only [add_zero] at hev0
      rw [HofExactEval, hev0, hev1, eval_threshold_hofPosLane, eval_threshold_hofNegLane, ← hu_eq]
      exact ⟨hof_eval_collapsed_pos hb.2.1 hb.2.2 htM,
        hof_eval_collapsed_neg (hofWireSum_neg_add_pos (hofEv d C m x) _ _ hb.1) hb.2.1 hb.2.2 htM⟩
    · rw [ite_eq_right hcol]
      exact hofLayerInv_exactOk_preserve hprev hu (by omega)

private theorem hofOrig_gate_eq (C : Circuit IntThreshold.signature n 1)
    (x : BitString n) {g : ℕ} (hg : g < C.code.1.length) :
    (hofOrig C x).getD (n + g) false =
      IntThreshold.interpretation C.code.1[g].1 fun a =>
        (hofOrig C x).getD (C.code.1[g].2.getD a.val 0) false := by
  have hg_ev := getD_evalCode IntThreshold.interpretation false (List.ofFn x)
    ((List.length_ofFn (f := x)).symm ▸ C.isCodeFrom_code) (List.getElem?_eq_getElem hg)
  rw [List.length_ofFn] at hg_ev
  rw [hofOrig, hg_ev]
  congr 1
  funext a
  have ha : a.val < C.code.1[g].2.length := (C.isCodeFrom_code.getElem g hg).1.symm ▸ a.isLt
  simp [List.getElem?_eq_getElem ha, List.getD_eq_getElem?_getD]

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
  have hg_bun : g < (hofStepBun d C m).length := by simp [hofStepBun, hofBundleBlocks, hg]
  have hblk_g : (hofStepBun d C m)[g]'hg_bun =
      hofEmitGateBundle (m + 1) (hofB C) (hofTCur d C m) (hofTPrev d C m) (hofErrM d C m)
        (hofDT C) (hofSt d C m).exactTab (hofSt d C m).bundleTab op ws := by
    simp only [hofStepBun, hofBundleBlocks, List.getElem_map, List.getElem_zipIdx,
      Nat.zero_add, hdep, ↓reduceIte, op, ws]
  have hblk_len : ((hofStepBun d C m)[g]'hg_bun).length = 4 * off :=
    hblk_g ▸ length_hofEmitGateBundle ..
  obtain ⟨hbound, hev⟩ := evalCode_step_at_block hprev (pre := (hofStepCol d C m).flatten)
    (post := []) (blocks := hofStepBun d C m) (by simp) hg_bun
  have hbun_entry :
      (hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0) = (bunBases.getD g 0, off) := by
    change (List.replicate n (0, 0) ++ _).getD (n + g) (0, 0) = _
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hg]), Option.getD_some]
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hdep, ↓reduceIte, off, op]
    rfl
  dsimp only
  rw [hbun_entry]
  refine ⟨rfl, hblk_len ▸ hbound, fun x => ?_⟩
  have hgm : (op, ws) ∈ C.code.1 := List.getElem_mem hg
  obtain ⟨hlen, hwlt, hwd⟩ := hofGate_inputs_valid C hg hdep
  have hprops := eval_hofEmitGateBundle (hofLayerInv_tableEval hprev x) hlen
    (arity_le_hofK hgm)
    (le_foldl_max_zero (f := fun e : IntThreshold.Op × List ℕ => intThresholdBitWidth e.1) hgm)
    (le_foldl_max_zero (f := fun e : IntThreshold.Op × List ℕ =>
      hofCollisionBound e.1.arity (hofB C)) hgm)
    hwlt hwd (hofEmitLayer_step_margin hm1)
  have hlookup (r : ℕ) (hr : r < 4 * off) :
      (hofEv d C (m + 1) x).getD (bunBases.getD g 0 + r) false =
        let gate := ((hofStepBun d C m)[g]'hg_bun).getD r (.not, [])
        Threshold.interpretation gate.1
          (fun a => gate.2[a.val]?.elim false ((hofEv d C m x).getD · false)) := by
    have hr' : r < ((hofStepBun d C m)[g]'hg_bun).length := hblk_len.symm ▸ hr
    have hgate : ((hofStepBun d C m)[g]'hg_bun).getD r (.not, []) =
        (hofStepBun d C m)[g][r]'hr' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
    dsimp only
    rw [hgate]
    exact hev x (List.getElem?_eq_getElem hr')
  refine ⟨fun idx hidx => ?_, ?_⟩
  · rw [show bunBases.getD g 0 + 2 * idx + 1 = bunBases.getD g 0 + (2 * idx + 1) by omega,
      hlookup (2 * idx + 1) (by omega), hlookup (2 * idx) (by omega), hblk_g]
    exact hprops.1 idx hidx
  · rw [hofWireSum, hofPosLane, List.map_map, Function.comp_def,
      List.map_congr_left fun idx hidx => by
        rw [hlookup (2 * idx) (by have := List.mem_range.mp hidx; omega), hblk_g],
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
  congr 1
  · exact List.countP_congr fun g _ => by simp only [decide_eq_true_eq, h₁]
  · exact List.countP_congr fun g _ => by simp only [decide_eq_true_eq, h₂]

private theorem hofSCol_succ (C : Circuit IntThreshold.signature n 1) (m : ℕ) :
    hofSCol C (m + 1) = hofSCol C m + hofSColStep C m :=
  countP_split_range C.code.1.length
    (q := fun g => (hofDT C).getD (n + g) 0 + 1 = m + 1)
    (fun _ => ⟨fun _ => by omega, fun _ => by omega⟩)
    (fun _ => ⟨fun _ => by omega, fun _ => by omega⟩)

private theorem hofSLe_succ (C : Circuit IntThreshold.signature n 1) (m : ℕ) :
    hofSLe C (m + 1) = hofSLe C m + hofSLeStep C m :=
  countP_split_range C.code.1.length
    (q := fun g => (hofDT C).getD (n + g) 0 = m + 1)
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
  rw [hofSColStep, ← sum_map_ite_eq_countP_mul]
  simp only [hofStepCol, hofCollapseBlocks, List.map_map]
  refine List.sum_le_sum fun g hg => ?_
  dsimp only [Function.comp_apply]
  by_cases h : 2 ≤ m + 1 ∧ (hofDT C).getD (n + g) 0 = m + 1 - 1
  · rw [ite_eq_left h, decide_eq_true (by omega), ite_eq_left rfl]
    exact hf g (List.mem_range.mp hg) h.1 h.2
  · rw [ite_eq_right h, hf0]
    exact Nat.zero_le _

private theorem length_hofStepBun_flatten_le (C : Circuit IntThreshold.signature n 1) :
    (hofStepBun d C m).flatten.length ≤ hofSLeStep C m * (4 * hofMaxOff d C) := by
  rw [List.length_flatten, hofSLeStep, ← sum_map_ite_eq_countP_mul,
    show (hofStepBun d C m).map List.length =
      (List.range C.code.1.length).map fun g =>
        if h : g < C.code.1.length then
          if (hofDT C).getD (n + g) 0 = m + 1 then
            4 * hofBundleOff (hofTCur d C m) C.code.1[g].1.arity (hofB C)
          else 0
        else 0
      from List.ext_getElem (by simp [hofStepBun, hofBundleBlocks]) fun i _ hi₂ => by
        have hi : i < C.code.1.length := by simpa using hi₂
        simp only [hofStepBun, hofBundleBlocks, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
          List.getElem_range, hi, ↓reduceDIte]
        by_cases hd : (hofDT C).getD (n + i) 0 = m + 1
        · rw [ite_eq_left hd, ite_eq_left hd]
          exact length_hofEmitGateBundle ..
        · rw [ite_eq_right hd, ite_eq_right hd]
          rfl]
  refine List.sum_le_sum fun g hg => ?_
  have hg' := List.mem_range.mp hg
  simp only [hg', ↓reduceDIte]
  by_cases hdep : (hofDT C).getD (n + g) 0 = m + 1
  · rw [ite_eq_left hdep, decide_eq_true hdep, ite_eq_left rfl]
    exact Nat.mul_le_mul_left 4 (hofBundleOff_mono
      (hofLayerPrecision_mono (Nat.sub_le d (m + 1))) (arity_le_hofK (List.getElem_mem hg')))
  · rw [ite_eq_right hdep]
    exact Nat.zero_le _

private theorem hofEmitLayers_inv_step_size_and_wire (hprev : HofLayerInv d C m) :
    (hofSt d C (m + 1)).accGates.length ≤
      n + hofSCol C (m + 1) * 2 + hofSLe C (m + 1) * (4 * hofMaxOff d C) ∧
    ((hofSt d C (m + 1)).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
      n + hofSCol C (m + 1) * (4 * hofMaxOff d C) +
        hofSLe C (m + 1) * (4 * hofMaxOff d C * hofMaxGateFanIn d C) := by
  have hgp := hofEmitLayer_step_gate_props hprev
  have hcol_len : (hofStepCol d C m).flatten.length ≤ hofSColStep C m * 2 := by
    rw [List.length_flatten]
    exact hofStepCol_sum_le C List.length rfl fun _ _ _ _ => le_rfl
  have hbun_len := length_hofStepBun_flatten_le (d := d) (m := m) C
  have hcol_wire : ((hofStepCol d C m).flatten.map fun g => Threshold.signature.Arity g.1).sum ≤
      hofSColStep C m * (4 * hofMaxOff d C) := by
    rw [List.map_flatten, List.sum_flatten, List.map_map]
    refine hofStepCol_sum_le C (fun blk => (blk.map fun g =>
        Threshold.signature.Arity g.1).sum) rfl fun g hg' hℓ hdep => ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Threshold.Op.arity]
    have hb := hprev.bundleOk g hg' (by omega) (by omega)
    have hoff_le : ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd ≤ hofMaxOff d C :=
      hb.1 ▸ hofBundleOff_mono (hofLayerPrecision_mono (Nat.sub_le d m))
        (arity_le_hofK (List.getElem_mem hg'))
    omega
  have hbun_wire : ((hofStepBun d C m).flatten.map fun g => Threshold.signature.Arity g.1).sum ≤
      hofSLeStep C m * (4 * hofMaxOff d C * hofMaxGateFanIn d C) :=
    (List.sum_le_sum (f := fun g => Threshold.signature.Arity g.1)
        (g := fun _ => hofMaxGateFanIn d C)
        fun g hg => (hgp.1 g (List.mem_append_right _ hg)).1 ▸ hgp.2 g hg).trans <|
      (by simp only [List.map_const', List.sum_replicate, smul_eq_mul] :
          ((hofStepBun d C m).flatten.map fun _ => hofMaxGateFanIn d C).sum =
            (hofStepBun d C m).flatten.length * hofMaxGateFanIn d C).trans_le
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hbun_len)
  have hsCol_add := hofSCol_succ C m
  have hsLe_add := hofSLe_succ C m
  have hprevSz := hprev.sizeOk
  have hprevWr := hprev.wireOk
  constructor
  · rw [hofSt_accGates_succ, List.length_append, List.length_append, hsCol_add, hsLe_add,
      Nat.add_mul, Nat.add_mul]
    omega
  · rw [hofSt_accGates_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
      hsCol_add, hsLe_add, Nat.add_mul, Nat.add_mul]
    omega

/-- Full layer-by-layer compilation invariant across all layers `m ≤ d`. -/
theorem hofEmitLayers_inv (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    ∀ m ≤ d, HofLayerInv d C m := by
  intro m
  induction m with
  | zero => intro _; exact hofEmitLayers_inv_zero d C
  | succ m ih =>
    intro hm1
    have hprev := ih (by omega)
    have hgp := (hofEmitLayer_step_gate_props hprev).1
    have hsw := hofEmitLayers_inv_step_size_and_wire hprev
    have hlayer_in (cost : Threshold.Op → ℕ) :
        ∀ g ∈ (hofStepCol d C m).flatten ++ (hofStepBun d C m).flatten, ∀ w ∈ g.2,
          w < (evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
            (List.replicate n 0) (hofSt d C m).accGates).length := fun g hg w hw => by
      rw [length_evalCode, List.length_replicate]
      exact (hgp g hg).2.1 w hw
    refine ⟨?_, ?_, ?_, ?_, ?_, hofEmitLayers_inv_step_exactOk hprev,
      hofEmitLayers_inv_step_bundleOk hprev hm1, hsw.1, hsw.2⟩
    · rw [hofSt_accGates_succ, Program.isCodeFrom_append]
      exact ⟨hprev.wf, Program.isCodeFrom_of_forall fun g hg =>
        ⟨(hgp g hg).1, fun w hw => by simpa only [zero_add] using (hgp g hg).2.1 w hw⟩⟩
    · rw [hofSt_accGates_succ, evalCode_append]
      exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := m) (c := 1)
        Threshold.thresholdCost _ _ (hlayer_in _) hprev.tdepth fun g hg => (hgp g hg).2.2.le
    · rw [hofSt_accGates_succ, evalCode_append]
      exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := m + 1) (c := 1)
        (1 : Threshold.Op → ℕ) _ _ (hlayer_in _) hprev.rdepth fun _ _ => le_rfl
    · change ((hofSt d C m).exactTab.take n ++ _).length = n + C.code.1.length
      rw [List.length_append, List.length_take, hprev.exactLen,
        Nat.min_eq_left (Nat.le_add_right _ _), List.length_map, List.length_range]
    · change (List.replicate n (0, 0) ++ _).length = n + C.code.1.length
      rw [List.length_append, List.length_replicate, List.length_map, List.length_zipIdx]

end LayerStep

end Cslib.Circuits.Boolean.WeightedThreshold.Hofmeister.Internal
