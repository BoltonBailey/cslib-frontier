/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.Defs
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.Dfs
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Double-Counting OR-Gate Scan Correctness for `UniformScan`

Proves that the `.scanGate` loop of `scanMachine` implements Reinhardt–Allender's layer-by-layer
double-counting scan for any OR gate `targetOr` at layer `2 * m + 2`, assuming the current seed
weight `weightW` is min-isolating through layer `2 * m + 1`.

## Main definitions

* `Cslib.Complexity.LogCFL.UniformScan.scanOneCandTime`: step bound per scanned candidate gate.
* `Cslib.Complexity.LogCFL.UniformScan.scanTotalTime`: step bound for a full OR-gate scan across
  all `gatesW` candidate gates.

## Main results

* `Cslib.Complexity.LogCFL.UniformScan.scanOr_then_det`: starting from `.scanGate` with zeroed scan
  accumulators, runs the double-counting OR-gate scan to `.scanReturn` (recording exact `Eval`,
  `minWeight`, and `HasOrTie` for `targetOr`) and fires the deterministic `.scanReturn` dispatch.

## Implementation notes

The backward induction `scanGate_lift` packages the candidate-prefix accumulators (`seenCount`,
`seenSum`, and the folded `ScanOrResult`) into the private structure `ScanPrefixInv`, factoring the
shared prefix-extension update (`ScanPrefixInv.extend`) across both skip and DFS transitions.

## References

* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*, SIAM J. Comput. 29(4),
  Theorem 4.1][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Complexity.LogCFL.BalancedEncoding
open _root_.Turing _root_.Turing.AuxPDA

section OrScanProofs

attribute [local instance low] Classical.propDecidable

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]
variable (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool) (w : List Bool)

/-- Step bound for scanning a single candidate gate during `.scanGate`. -/
noncomputable abbrev scanOneCandTime : ℕ :=
  dfsTime (cfgW M cSpace At Dt w).gateBits (2 * roundsW At Dt w + 3) + 6

/-- Step bound for a complete OR-gate scan across all `gatesW` gates. -/
noncomputable abbrev scanTotalTime : ℕ :=
  gatesW M cSpace At Dt w * scanOneCandTime M cSpace At Dt w + 2

/-! ### Prefix-accumulator invariant and transcript extension helpers -/

section PrivateOrScan

variable {M : AuxPDA k Bool StackSym State} {cSpace At Dt : ℕ} {targetAccept : Bool} {w : List Bool}

/-- OR-gate scan fold result produced by scanning all candidates under a layer-`m` transcript. -/
private noncomputable abbrev transcriptOrResult
    {seed m : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (targetOr : Fin (gatesW M cSpace At Dt w))
    (τ : ScanLayerTranscript (circuitW M cSpace At Dt w) m) : ScanOrResult :=
  scanOrFold ((List.finRange (gatesW M cSpace At Dt w)).map fun u =>
    if (circuitW M cSpace At Dt w).orChild targetOr u then
      (τ.choice u).map (ProofTree.weight (weightW M cSpace At Dt w seed hseed))
    else none)

/-- Extend a partial transcript `pre` at candidate index `uJ` with `val`. -/
private abbrev extPre {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)}
    (pre : (u : Fin N) → Option (ProofTree C u)) (uJ : Fin N)
    (val : Option (ProofTree C uJ)) (u : Fin N) : Option (ProofTree C u) :=
  if h : u = uJ then h ▸ val else pre u

private lemma map_take_succ_extPre {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)}
    {j : ℕ} (hjLt : j < N) (pre : (u : Fin N) → Option (ProofTree C u)) {β : Type}
    (f : (u : Fin N) → Option (ProofTree C u) → β)
    (val : Option (ProofTree C ⟨j, hjLt⟩)) :
    ((List.finRange N).take (j + 1)).map (fun u => f u (extPre pre ⟨j, hjLt⟩ val u)) =
      ((List.finRange N).take j).map (fun u => f u (pre u)) ++ [f ⟨j, hjLt⟩ val] := by
  rw [List.take_succ_finRange hjLt, List.map_append, List.map_singleton]
  congr 1
  · refine List.map_congr_left fun u hu => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    simp only [List.length_take, List.length_finRange] at hi
    simp [extPre, Fin.ext_iff, show i ≠ j by omega]
  · simp [extPre]

private lemma forall_lt_succ_extPre_iff {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)}
    {j : ℕ} (hjLt : j < N) (pre f : (u : Fin N) → Option (ProofTree C u))
    (val : Option (ProofTree C ⟨j, hjLt⟩)) :
    (∀ u : Fin N, u.val < j + 1 → extPre pre ⟨j, hjLt⟩ val u = f u) ↔
      (∀ u : Fin N, u.val < j → pre u = f u) ∧ val = f ⟨j, hjLt⟩ := by
  refine ⟨fun h => ⟨fun u hu => ?_, by simpa [extPre] using h ⟨j, hjLt⟩ (Nat.lt_succ_self j)⟩,
    fun ⟨hpre, hval⟩ u hu => ?_⟩
  · simpa [extPre, Fin.ext_iff, show u.val ≠ j by omega] using h u (Nat.lt_succ_of_lt hu)
  · dsimp only [extPre]
    split_ifs with h1
    · exact h1 ▸ hval
    · exact hpre u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) (Fin.val_ne_of_ne h1))

private lemma map_weight_eq_some_iff {N m : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)}
    {wt : Fin N → ℕ} {u : Fin N} {τStar : ScanLayerTranscript C m}
    (hiso : C.IsMinIsolatingUpTo wt (2 * m + 1)) (hτStar : τStar.summary C wt = C.layerSummary wt m)
    (hlay : C.layer u = 2 * m + 1) (t : ProofTree C u) :
    (τStar.choice u).map (ProofTree.weight wt) = some (t.weight wt) ↔ some t = τStar.choice u := by
  refine ⟨fun h => ?_, fun h => by simp [← h]⟩
  cases hτ : τStar.choice u with
  | none => simp [hτ] at h
  | some tStar =>
    simp only [hτ, Option.map_some, Option.some.injEq] at h
    have heval : C.Eval u := (C.eval_iff_nonempty_proofTree u).mpr ⟨t⟩
    obtain ⟨tStar', htStar', htStarW⟩ := (C.layerTranscript_choice_spec wt m hiso hτStar u).1
      ⟨hlay, heval⟩
    obtain rfl : tStar = tStar' := Option.some.inj (hτ.symm.trans htStar')
    obtain ⟨_, _, huniq0⟩ := hiso u hlay.le heval
    exact congrArg some
      ((huniq0 t ((C.isMinOn_iff_weight_eq_minWeight wt heval t).mpr (h.symm.trans htStarW))).trans
        (huniq0 tStar ((C.isMinOn_iff_weight_eq_minWeight wt heval tStar).mpr htStarW)).symm)

/-- Accumulator invariant at candidate index `j` of an OR-gate scan under partial transcript
`pre`. -/
private structure ScanPrefixInv {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w) (m : ℕ)
    (targetOr : Fin (gatesW M cSpace At Dt w)) (j : ℕ) (st : ScanState)
    (pre : (u : Fin (gatesW M cSpace At Dt w)) → Option (ProofTree (circuitW M cSpace At Dt w) u)) :
    Prop where
  none_of_ne : ∀ u : Fin (gatesW M cSpace At Dt w), u.val < j →
    (circuitW M cSpace At Dt w).layer u ≠ 2 * m + 1 → pre u = none
  layerCtx : LayerCtx M cSpace At Dt w hseed m st
  phase_eq : st.phase = .scanGate
  targetOr_eq : st.scan.targetOr = targetOr.val
  candU_eq : st.scan.candU = j
  seenCount_eq : st.scan.seenCount =
    (((List.finRange (gatesW M cSpace At Dt w)).take j).map fun u =>
      if (pre u).isSome then 1 else 0).sum
  seenSum_eq : st.scan.seenSum =
    (((List.finRange (gatesW M cSpace At Dt w)).take j).map fun u =>
      (pre u).elim 0 (ProofTree.weight (weightW M cSpace At Dt w seed hseed))).sum
  res_eq : (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult) =
    scanOrFold (((List.finRange (gatesW M cSpace At Dt w)).take j).map fun u =>
      if (circuitW M cSpace At Dt w).orChild targetOr u then
        (pre u).map (ProofTree.weight (weightW M cSpace At Dt w seed hseed))
      else none)

private lemma ScanPrefixInv.extend {seed m j : ℕ}
    {hseed : seed < 2 ^ seedLenW M cSpace At Dt w} {targetOr : Fin (gatesW M cSpace At Dt w)}
    {st stNext : ScanState}
    {pre : (u : Fin (gatesW M cSpace At Dt w)) → Option (ProofTree (circuitW M cSpace At Dt w) u)}
    (hinv : ScanPrefixInv hseed m targetOr j st pre) (hjLt : j < gatesW M cSpace At Dt w)
    (val : Option (ProofTree (circuitW M cSpace At Dt w) ⟨j, hjLt⟩))
    (hval : (circuitW M cSpace At Dt w).layer ⟨j, hjLt⟩ ≠ 2 * m + 1 → val = none)
    (hSC : stNext.scan.seenCount = st.scan.seenCount + if val.isSome then 1 else 0)
    (hSS : stNext.scan.seenSum =
      st.scan.seenSum + val.elim 0 (ProofTree.weight (weightW M cSpace At Dt w seed hseed)))
    (hRes : (⟨stNext.scan.gFound, stNext.scan.gMinW, stNext.scan.gTie⟩ : ScanOrResult) =
      val.elim ⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ fun t =>
        if (circuitW M cSpace At Dt w).orChild targetOr ⟨j, hjLt⟩ then
          (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult).update
            (t.weight (weightW M cSpace At Dt w seed hseed))
        else ⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩)
    (hU : stNext.scan.candU = j + 1 := by rfl)
    (hctx : LayerCtx M cSpace At Dt w hseed m stNext := by exact hinv.layerCtx.of_eq)
    (hph : stNext.phase = .scanGate := by rfl)
    (htgt : stNext.scan.targetOr = targetOr.val := by exact hinv.targetOr_eq) :
    ScanPrefixInv hseed m targetOr (j + 1) stNext (extPre pre ⟨j, hjLt⟩ val) where
  none_of_ne u hu hne := by
    dsimp only [extPre]
    split_ifs with h1
    · exact h1 ▸ hval (h1 ▸ hne)
    · exact hinv.none_of_ne u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) (Fin.val_ne_of_ne h1)) hne
  layerCtx := hctx
  phase_eq := hph
  targetOr_eq := htgt
  candU_eq := hU
  seenCount_eq := by
    simpa [map_take_succ_extPre hjLt pre (fun _ o => if o.isSome then 1 else 0), hinv.seenCount_eq]
      using hSC
  seenSum_eq := by
    simpa [map_take_succ_extPre hjLt pre
      (fun _ o => o.elim 0 (ProofTree.weight (weightW M cSpace At Dt w seed hseed))),
      hinv.seenSum_eq] using hSS
  res_eq := by
    rw [map_take_succ_extPre hjLt pre (fun u o =>
      if (circuitW M cSpace At Dt w).orChild targetOr u then
        o.map (ProofTree.weight (weightW M cSpace At Dt w seed hseed)) else none),
      scanOrFold, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases val <;> by_cases hc : (circuitW M cSpace At Dt w).orChild targetOr ⟨j, hjLt⟩ <;>
      simpa only [hc, ↓reduceIte, Option.map_none, Option.map_some, Option.elim_none,
        Option.elim_some, hinv.res_eq, scanOrFold] using hRes

/-! ### Backward induction for `.scanGate` and complete OR-gate scan -/

/-- Core backward loop for `.scanGate`: starting at `candU = 0` with empty prefix, halts in
`gatesW * scanOneCandTime + (2 + T_ret)` steps and returns `K_ret` via the unique `τStar`. -/
private theorem scanGate_lift {seed m : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (hm : m ≤ roundsW At Dt w + 1)
    (hiso : (circuitW M cSpace At Dt w).IsMinIsolatingUpTo (weightW M cSpace At Dt w seed hseed)
      (2 * m + 1))
    (targetOr : Fin (gatesW M cSpace At Dt w))
    (τStar : ScanLayerTranscript (circuitW M cSpace At Dt w) m)
    (hτStar : τStar.summary (circuitW M cSpace At Dt w) (weightW M cSpace At Dt w seed hseed) =
      (circuitW M cSpace At Dt w).layerSummary (weightW M cSpace At Dt w seed hseed) m)
    (hτUniq : ∀ τ : ScanLayerTranscript (circuitW M cSpace At Dt w) m,
      τ.summary (circuitW M cSpace At Dt w) (weightW M cSpace At Dt w seed hseed) =
        (circuitW M cSpace At Dt w).layerSummary (weightW M cSpace At Dt w seed hseed) m →
        τ = τStar)
    {T_ret K_ret : ℕ} (st0 : ScanState)
    (hinv0 : ScanPrefixInv hseed m targetOr 0 st0 (fun _ => none))
    (hRet0 : ∀ (dFin : DfsState),
      RunsTo (scanMachine M cSpace targetAccept) w T_ret
        (mkScanRet (gatesW M cSpace At Dt w) st0 (transcriptOrResult hseed targetOr τStar) dFin)
        [] K_ret) :
    RunsTo (scanMachine M cSpace targetAccept) w
      (gatesW M cSpace At Dt w * scanOneCandTime M cSpace At Dt w + (2 + T_ret)) st0 [] K_ret := by
  let N := gatesW M cSpace At Dt w
  let C := circuitW M cSpace At Dt w
  let wt := weightW M cSpace At Dt w seed hseed
  let P (j : ℕ) : ScanState × ((u : Fin N) → Option (ProofTree C u)) → Prop
    | (st, pre) => ScanPrefixInv hseed m targetOr j st pre ∧
        ∀ dFin, RunsTo (scanMachine M cSpace targetAccept) w T_ret
          (mkScanRet N st (transcriptOrResult hseed targetOr τStar) dFin) [] K_ret
  let K (j : ℕ) (x : ScanState × ((u : Fin N) → Option (ProofTree C u))) :=
    if ∀ u : Fin N, u.val < j → x.2 u = τStar.choice u then K_ret else 0
  have hstepEq : scanOneCandTime M cSpace At Dt w =
      dfsTime (cfgW M cSpace At Dt w).gateBits (2 * roundsW At Dt w + 3) + 6 := rfl
  simpa [K] using RunsTo.countdown (N := N) (state := Prod.fst) (P := P) (K := K)
    (stepT := scanOneCandTime M cSpace At Dt w) (baseT := 2 + T_ret) (x := (st0, fun _ => none))
    ⟨hinv0, hRet0⟩
    (fun ⟨st, pre⟩ ⟨hinv, hRet⟩ => by
      have hph := hinv.phase_eq
      let τ : ScanLayerTranscript C m := ⟨pre, fun u hne => hinv.none_of_ne u u.isLt hne⟩
      have hfin : (∀ u : Fin N, u.val < N → pre u = τStar.choice u) ↔ τ = τStar :=
        ⟨fun h => ScanLayerTranscript.ext fun u => h u u.isLt, fun h u _ => congrArg (·.choice u) h⟩
      have hmatchIff : (st.scan.seenCount = st.outer.curCount ∧
          st.scan.seenSum = st.outer.curSum) ↔ τ = τStar := by
        rw [← LayerSummary.mk.injEq, hinv.layerCtx.curCount_eq, hinv.layerCtx.curSum_eq,
          show (⟨st.scan.seenCount, st.scan.seenSum⟩ : LayerSummary) = τ.summary C wt from by
            rw [LayerSummary.mk.injEq, hinv.seenCount_eq, hinv.seenSum_eq,
              List.take_of_length_le (by simp [N]), ← Fin.sum_univ_def, ← Fin.sum_univ_def]
            exact ⟨by simp only [ScanLayerTranscript.summary, Finset.card_filter, τ],
              Finset.sum_congr rfl fun u _ => by cases h : pre u <;> simp [h, τ, wt]⟩]
        exact ⟨hτUniq τ, fun h => h ▸ hτStar⟩
      simp only [K, hfin]
      split_ifs with hgood
      · have hcond := hmatchIff.mpr hgood
        have hres : (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult) =
            transcriptOrResult hseed targetOr τStar := by
          simpa [N, List.take_of_length_le, transcriptOrResult,
            show pre = τStar.choice from congrArg (·.choice) hgood] using hinv.res_eq
        exact RunsTo.scanStep (st' := { st with phase := .scanReturn })
          (by simp [scanNextPhase, hinv.layerCtx.cfg_eq, hph, hinv.candU_eq, hcond, N])
          (by simpa only [mkScanRet, ← hres, ← hcond.1, ← hcond.2, ← hinv.candU_eq] using hRet _)
      · exact RunsTo.scanStep (st' := { st with phase := .haltReject })
          (by simp [scanNextPhase, hinv.layerCtx.cfg_eq, hph, hinv.candU_eq,
            mt hmatchIff.mp hgood, N])
          (haltReject_run M cSpace targetAccept w (T_ret + 1) _ [] rfl))
    fun j hjLt ⟨st, pre⟩ ⟨hinv, hRet⟩ ih => by
      have ⟨hctx, hph⟩ := And.intro hinv.layerCtx hinv.phase_eq
      have hjG : j < gatesW M cSpace At Dt w := hjLt
      let uJ : Fin N := ⟨j, hjLt⟩
      have hlayEq : gateLayer (surfW M cSpace w) (roundsW At Dt w) j = C.layer uJ := gateLayer_eq uJ
      let stSkip := { st with phase := .scanGate, scan := { st.scan with candU := j + 1 } }
      have hRunSkip := ih (stSkip, extPre pre uJ none)
        ⟨hinv.extend hjLt none (fun _ => rfl) rfl rfl rfl, hRet⟩
      by_cases hlay : C.layer uJ = 2 * m + 1
      · let stDfs := { st with phase := .dfsStep, dfs := { st.dfs with dfsCur := j, dfsW := 0 } }
        let K_dfs wAcc :=
          if (∀ u : Fin N, u.val < j → pre u = τStar.choice u) ∧
             (τStar.choice uJ).map (ProofTree.weight wt) = some wAcc then K_ret else 0
        let _ : Fintype (ProofTree C uJ) := Fintype.ofFinite _
        have hdfs := dfs_lift M cSpace At Dt targetAccept w hseed (2 * m + 1) uJ hlay stDfs []
          (((N - (j + 1)) * scanOneCandTime M cSpace At Dt w + (2 + T_ret)) + 3) K_dfs
          hctx.cfg_eq hctx.seed_eq rfl rfl fun t d0 hd0 hw0 => by
            have hwEq : d0.dfsW = t.weight wt := hw0.trans (Nat.zero_add _)
            let r0 : ScanOrResult := ⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩
            let resNext := if C.orChild targetOr uJ then r0.update (t.weight wt) else r0
            let sc1 := { st.scan with
              seenCount := st.scan.seenCount + 1, seenSum := st.scan.seenSum + d0.dfsW }
            let stOC1 := { stDfs with phase := .orCheck1, dfs := d0, scan := sc1 }
            let stOC2 := (scanMachine M cSpace targetAccept).stepState w stOC1 [] false
            let sc2 := { sc1 with
              candU := j + 1, gFound := resNext.found, gMinW := resNext.minW, gTie := resNext.tie }
            let stNext := { stOC2 with phase := .scanGate, scan := sc2 }
            refine RunsTo.scanStep (st' := stOC1)
              (by simp [scanNextPhase, hd0, gateKindTag, stDfs, stOC1, sc1]) <|
              RunsTo.scanStep (st' := stOC2) rfl <|
              RunsTo.scanStep (st' := stNext) (by
                simp [scanNextPhase, stOC2, stOC1, stDfs, stNext, sc2, sc1, resNext, r0, hwEq,
                  hctx.cfg_eq, hinv.targetOr_eq, hinv.candU_eq,
                  orChildBool_query_eq M cSpace At Dt w targetOr uJ, uJ, C, wt]) <|
              (ih (stNext, extPre pre uJ (some t))
                ⟨hinv.extend hjLt (some t) (fun hne => (hne hlay).elim) rfl
                  (congrArg (st.scan.seenSum + ·) hwEq) rfl, hRet⟩).mono_eq le_rfl (by
                simp only [K, K_dfs, forall_lt_succ_extPre_iff hjLt, hwEq, wt, uJ,
                  map_weight_eq_some_iff hiso hτStar hlay])
        refine (RunsTo.scanStep (st' := { st with phase := .scanBranch })
          (by simp [scanNextPhase, hctx.cfg_eq, hph, hinv.candU_eq, hjG, hctx.layerM_eq,
            hlayEq, hlay])
          (RunsTo.branch rfl rfl (by simp [scanNextPhase, stSkip, hinv.candU_eq]) rfl
            (hRunSkip.mono (by omega)) (by simp [scanNextPhase, stDfs, hinv.candU_eq]) rfl
            (hdfs.mono (Nat.add_le_add_right
              (dfsTime_mono _ (b := 2 * roundsW At Dt w + 3) (by omega)) _)))).mono_eq le_rfl ?_
        simp only [K, K_dfs, stDfs, wt, zero_add, uJ, forall_lt_succ_extPre_iff hjLt,
          map_weight_eq_some_iff hiso hτStar hlay]
        cases τStar.choice ⟨j, hjLt⟩ with
        | none => simp
        | some tStar =>
          rw [Finset.sum_eq_single_of_mem tStar (Finset.mem_univ _) fun _ _ hne => by simp [hne]]
          simp
      · refine (RunsTo.scanStep (st' := stSkip)
          (by simp [scanNextPhase, hctx.cfg_eq, hph, hinv.candU_eq, hjG, hctx.layerM_eq, hlayEq,
            hlay, stSkip]) hRunSkip).mono_eq le_rfl (by
          simp only [K, uJ, forall_lt_succ_extPre_iff hjLt, τStar.none_of_ne uJ hlay, and_true])

end PrivateOrScan

/-- Execute the double-counting OR-gate scan on `targetOr` and immediately fire the deterministic
`.scanReturn` transition on `[]`, handing the resulting next state to `hcont`. -/
theorem scanOr_then_det {seed m : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (hiso : (circuitW M cSpace At Dt w).IsMinIsolatingUpTo (weightW M cSpace At Dt w seed hseed)
      (2 * m + 1))
    (targetOr : Fin (gatesW M cSpace At Dt w))
    (htgtL : (circuitW M cSpace At Dt w).layer targetOr = 2 * m + 2)
    (st : ScanState) (slot T_after K_ret : ℕ)
    (hctx : LayerCtx M cSpace At Dt w hseed m st)
    (hph : st.phase = .scanGate)
    (hscan : st.scan = ⟨targetOr.val, slot, 0, 0, 0, false, 0, false⟩)
    (hcont : ∀ (res : ScanOrResult),
      (res.found = true ↔ (circuitW M cSpace At Dt w).Eval targetOr) →
      (∀ hg : (circuitW M cSpace At Dt w).Eval targetOr,
        res.minW = (circuitW M cSpace At Dt w).minWeight (weightW M cSpace At Dt w seed hseed) hg) →
      (res.tie = true ↔
        (circuitW M cSpace At Dt w).HasOrTie (weightW M cSpace At Dt w seed hseed) targetOr) →
      ∀ (dFin : DfsState),
        RunsTo (scanMachine M cSpace targetAccept) w T_after
          ((scanMachine M cSpace targetAccept).stepState w
            (mkScanRet (gatesW M cSpace At Dt w) st res dFin) [] false) [] K_ret) :
    RunsTo (scanMachine M cSpace targetAccept) w (scanTotalTime M cSpace At Dt w + (T_after + 1))
      st [] K_ret := by
  classical
  let C := circuitW M cSpace At Dt w
  let wt := weightW M cSpace At Dt w seed hseed
  have hm : m ≤ roundsW At Dt w + 1 := by
    have : (circuitW M cSpace At Dt w).layer targetOr / 2 ≤ roundsW At Dt w + 2 :=
      balancedCircuitFin_andLevel_le _ _ _ _ _ targetOr
    omega
  obtain ⟨τStar, hτStar, hτUniq⟩ := C.existsUnique_layerTranscript_of_summary wt m hiso
  obtain ⟨hF, hMW, hT⟩ := C.scanOrFold_eq_of_summary wt (circuitW_inNormalForm M cSpace At Dt w) m
    hiso hτStar htgtL (wt_or_zero M cSpace At Dt w hseed targetOr
      ((circuitW_inNormalForm M cSpace At Dt w).or_of_pos_even (by omega) ⟨m + 1, by omega⟩))
  exact (scanGate_lift (targetAccept := targetAccept) hseed hm hiso targetOr τStar hτStar hτUniq
    st ⟨fun _ h0 _ => absurd h0 (Nat.not_lt_zero _), hctx, hph, hscan ▸ rfl, hscan ▸ rfl,
      hscan ▸ rfl, hscan ▸ rfl, hscan ▸ rfl⟩
    fun dFin => RunsTo.det rfl rfl rfl (by
      simp only [scanMachine_stackOp, scanMachine_stepState, scanNextPhase, mkScanRet]
      split_ifs <;> rfl)
      (hcont _ hF hMW hT dFin)).mono (by
        simp only [scanTotalTime]
        omega)

end OrScanProofs

end Cslib.Complexity.LogCFL.UniformScan
