/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.Defs
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.OrScan
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Outer Layer Sweeps, Seed Loop, and End-to-End Exact Count for `UniformScan`

Proves correctness and halting-time bounds for the outer control loops of `scanMachine`:

1. `outerMode = 0` (`tieSweep_lift`): scans all OR gates at layer `2 * m + 2` for ties, advancing
   the Justesen seed on any tie and halting with the final verdict once `m = R + 1` succeeds.
2. `outerMode = 1` (`buildNextSweep_lift`): computes the exact `(count, sum)` summary for layer
   `2 * (m + 1) + 1` using OR-gate scans on each unary or binary AND gate's children.
3. Layer loop (`layerLoop_lift`) and top-level seed search (`scanMachine_haltsIn_and_countAccept`):
   iterates through all `R + 2` layers per seed and searches up to the guaranteed min-isolating
   Justesen seed via `RunsTo.countdown_zero`.

## Main definitions

* `Cslib.Complexity.LogCFL.UniformScan.sweepStepTime`,
  `Cslib.Complexity.LogCFL.UniformScan.oneLayerTime`,
  `Cslib.Complexity.LogCFL.UniformScan.oneSeedTime`,
  `Cslib.Complexity.LogCFL.UniformScan.totalAbsTime`: hierarchical abstract clock bounds.

## Main results

* `Cslib.Complexity.LogCFL.UniformScan.scanMachine_haltsIn_and_countAccept`: from `initScanState`
  with empty stack, `scanMachine` halts within `totalAbsTime` steps on every branch and has exact
  accepting branch count `1` iff `(M.Accepts w ↔ targetAccept = true)` and `0` otherwise.

## Implementation notes

The next-layer summary accumulators `(nextCount, nextSum)` in `buildNextSweep_lift` are packaged
in the private structure `NextLayerAccInv` so prefix-extension updates and final `layerSummary`
identification share a single clean interface.

## References

* [W. M. Hoza, *NL = UL*, ECCC TR26-323][Hoza2026NLUL]
* [A. Pavan, N. V. Vinodchandran, *LogCFL = UAux(O(log n), poly(n))*, ECCC
  TR26-340][PavanVinodchandran2026]
* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*, SIAM J. Comput. 29(4),
  Theorem 4.1][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Complexity.LogCFL.BalancedEncoding
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix

section OuterLoopProofs

attribute [local instance low] Classical.propDecidable

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]
variable (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool) (w : List Bool)

/-- Step bound for processing a single gate in either outer sweep (`outerMode = 0` or `1`). -/
noncomputable abbrev sweepStepTime : ℕ :=
  2 * scanTotalTime M cSpace At Dt w + 6

/-- Step bound for one full AND-layer iteration (tie-check sweep plus next-layer summary sweep). -/
noncomputable abbrev oneLayerTime : ℕ :=
  2 * (gatesW M cSpace At Dt w * sweepStepTime M cSpace At Dt w + 4)

/-- Step bound for testing a single Justesen seed across all `roundsW + 2` layers. -/
noncomputable abbrev oneSeedTime : ℕ :=
  (roundsW At Dt w + 2) * oneLayerTime M cSpace At Dt w + 4

/-- Total abstract step bound across all `2 ^ seedLenW` Justesen seeds. -/
noncomputable abbrev totalAbsTime : ℕ :=
  (2 ^ seedLenW M cSpace At Dt w) * oneSeedTime M cSpace At Dt w + 4

/-! ### Tie-check sweep (`outerMode = 0`) -/

section PrivateOuter

variable {M : AuxPDA k Bool StackSym State} {cSpace At Dt : ℕ} {targetAccept : Bool} {w : List Bool}

/-- Existence of a tied OR gate at layer `2 * m + 2` with gate index `≥ g0`. -/
private abbrev HasLayerTieFrom {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (m g0 : ℕ) : Prop :=
  ∃ g : Fin (gatesW M cSpace At Dt w),
    g0 ≤ g.val ∧ (circuitW M cSpace At Dt w).layer g = 2 * m + 2 ∧
    (circuitW M cSpace At Dt w).HasOrTie (weightW M cSpace At Dt w seed hseed) g

private lemma hasLayerTieFrom_succ_iff {seed m g0 : ℕ}
    (hseed : seed < 2 ^ seedLenW M cSpace At Dt w) (hgLt : g0 < gatesW M cSpace At Dt w)
    (hno : ¬((circuitW M cSpace At Dt w).layer ⟨g0, hgLt⟩ = 2 * m + 2 ∧
      (circuitW M cSpace At Dt w).HasOrTie (weightW M cSpace At Dt w seed hseed) ⟨g0, hgLt⟩)) :
    HasLayerTieFrom hseed m (g0 + 1) ↔ HasLayerTieFrom hseed m g0 := by
  refine ⟨fun ⟨g, hge, h1, h2⟩ => ⟨g, by omega, h1, h2⟩, fun ⟨g, hge, h1, h2⟩ => ?_⟩
  by_cases heq : g.val = g0
  · exact absurd ⟨(Fin.ext heq : g = ⟨g0, hgLt⟩) ▸ h1, (Fin.ext heq : g = ⟨g0, hgLt⟩) ▸ h2⟩ hno
  · exact ⟨g, by omega, h1, h2⟩

private lemma not_isMinIsolating_of_hasLayerTieFrom {seed m g0 : ℕ}
    {hseed : seed < 2 ^ seedLenW M cSpace At Dt w} (htie : HasLayerTieFrom hseed m g0) :
    ¬(circuitW M cSpace At Dt w).IsMinIsolating (weightW M cSpace At Dt w seed hseed) := by
  intro hIso
  obtain ⟨g, _, hlay, ht⟩ := htie
  exact (circuitW M cSpace At Dt w).not_hasOrTie_of_isMinIsolating _ hIso
    ((circuitW_inNormalForm M cSpace At Dt w).or_of_pos_even (by omega) ⟨m + 1, by omega⟩) ht

/-- `outerMode = 0` tie-check sweep across `outerGate = 0 .. N`. -/
private theorem tieSweep_lift {seed m : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (hm : m ≤ roundsW At Dt w + 1)
    (hiso : (circuitW M cSpace At Dt w).IsMinIsolatingUpTo (weightW M cSpace At Dt w seed hseed)
      (2 * m + 1))
    {T_tie T_next K_tie K_next : ℕ} (st0 : ScanState)
    (hctx0 : LayerCtx M cSpace At Dt w hseed m st0) (hmode0 : st0.outer.outerMode = 0)
    (hOG0 : st0.outer.outerGate = 0) (hph0 : st0.phase = .outerLoop)
    (hTieCont : HasLayerTieFrom hseed m 0 → seed + 1 < 2 ^ seedLenW M cSpace At Dt w →
      ∀ stSeed : ScanState, stSeed.cfg = cfgW M cSpace At Dt w → stSeed.phase = .initSeed →
        stSeed.outer.seed = seed + 1 →
        RunsTo (scanMachine M cSpace targetAccept) w T_tie stSeed [] K_tie)
    (hBuildCont : ¬HasLayerTieFrom hseed m 0 → m < roundsW At Dt w + 1 →
      ∀ stBuild : ScanState, LayerCtx M cSpace At Dt w hseed m stBuild →
        stBuild.phase = .outerLoop → stBuild.outer.outerMode = 1 → stBuild.outer.outerGate = 0 →
        stBuild.outer.nextCount = 0 → stBuild.outer.nextSum = 0 →
        RunsTo (scanMachine M cSpace targetAccept) w T_next stBuild [] K_next)
    (hSeedLt : HasLayerTieFrom hseed m 0 → seed + 1 < 2 ^ seedLenW M cSpace At Dt w) :
    RunsTo (scanMachine M cSpace targetAccept) w
      (gatesW M cSpace At Dt w * sweepStepTime M cSpace At Dt w + (4 + max T_tie T_next)) st0 []
      (if HasLayerTieFrom hseed m 0 then K_tie
       else if m = roundsW At Dt w + 1 then
         if ((circuitW M cSpace At Dt w).Eval
             (balancedOutputGate (surfW M cSpace w) (roundsW At Dt w)) ↔
             targetAccept = true) then 1 else 0
       else K_next) := by
  classical
  let C := circuitW M cSpace At Dt w
  let wt := weightW M cSpace At Dt w seed hseed
  let K_goal := if HasLayerTieFrom hseed m 0 then K_tie
    else if m = roundsW At Dt w + 1 then
      if (C.Eval (balancedOutputGate (surfW M cSpace w) (roundsW At Dt w)) ↔ targetAccept = true)
      then 1 else 0
    else K_next
  let P (g0 : ℕ) (st : ScanState) : Prop :=
    LayerCtx M cSpace At Dt w hseed m st ∧ st.outer.outerMode = 0 ∧ st.outer.outerGate = g0 ∧
    st.phase = .outerLoop ∧
    (m = roundsW At Dt w + 1 → g0 ≤ bOffOutput (surfW M cSpace w) (roundsW At Dt w)) ∧
    (HasLayerTieFrom hseed m g0 ↔ HasLayerTieFrom hseed m 0)
  exact RunsTo.countdown (state := id) (P := P) (K := fun _ _ => K_goal)
    (stepT := sweepStepTime M cSpace At Dt w) (baseT := 4 + max T_tie T_next) (x := st0)
    ⟨hctx0, hmode0, hOG0, hph0, fun _ => Nat.zero_le _, Iff.rfl⟩
    (fun st ⟨hctx, hmode, hOG, hph, hTopLe, hiff⟩ => by
      have hmLt : m < roundsW At Dt w + 1 := Nat.lt_of_le_of_ne hm fun h => by
        have : balancedGateCount (surfW M cSpace w) (roundsW At Dt w) ≤
            bOffOutput (surfW M cSpace w) (roundsW At Dt w) := hTopLe h
        have := balancedGateCount_eq_bOffOutput_succ (surfW M cSpace w) (roundsW At Dt w)
        omega
      have hnoTie : ¬HasLayerTieFrom hseed m 0 :=
        mt hiff.mpr fun ⟨g, hge, _, _⟩ => absurd (hge.trans_lt g.isLt) (Nat.lt_irrefl _)
      simp only [K_goal, hnoTie, hmLt.ne, ↓reduceIte]
      exact RunsTo.scanStep (st' := { st with
          phase := .outerLoop
          outer := { st.outer with
            outerMode := 1, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } })
        (by simp [scanNextPhase, hph, hctx.cfg_eq, hctx.layerM_eq, hmode, hOG,
          Nat.lt_succ_iff.mp hmLt])
        (hBuildCont hnoTie hmLt _ hctx.of_eq rfl rfl rfl rfl rfl))
    fun g0 hgLt st ⟨hctx, hmode, hOG, hph, hTopLe, hiff⟩ ih => by
      let gFin : Fin (gatesW M cSpace At Dt w) := ⟨g0, hgLt⟩
      have hlayEq : gateLayer (surfW M cSpace w) (roundsW At Dt w) g0 = C.layer gFin :=
        gateLayer_circuitW M cSpace At Dt w gFin
      let T_rest := (gatesW M cSpace At Dt w - (g0 + 1)) * sweepStepTime M cSpace At Dt w +
        (4 + max T_tie T_next)
      have hstepDef :
          sweepStepTime M cSpace At Dt w = 2 * scanTotalTime M cSpace At Dt w + 6 := rfl
      let mkAdv (sc' : ScanAcc) (d' : DfsState) : ScanState := { st with
        phase := .outerLoop, outer := { st.outer with outerGate := g0 + 1 },
        scan := sc', dfs := d' }
      have hAdvStep sc' d' hno hTop' :
          RunsTo (scanMachine M cSpace targetAccept) w T_rest (mkAdv sc' d') [] K_goal :=
        ih (mkAdv sc' d')
          ⟨hctx.of_eq, hmode, rfl, rfl, hTop', (hasLayerTieFrom_succ_iff hseed hgLt hno).trans hiff⟩
      by_cases hlay : C.layer gFin = 2 * m + 2
      · let stScan : ScanState := { st with
          phase := .scanGate, scan := ⟨g0, 0, 0, 0, 0, false, 0, false⟩ }
        refine RunsTo.scanStep (st' := stScan)
          (by simp [scanNextPhase, hph, hctx.cfg_eq, hctx.layerM_eq, hmode, hOG, hgLt, hlayEq,
            hlay, stScan])
          (scanOr_then_det M cSpace At Dt targetAccept w hseed hiso gFin hlay stScan 0 T_rest
            K_goal hctx.of_eq rfl rfl fun res hF _ hT dFin => ?_)
        set stRet := mkScanRet (gatesW M cSpace At Dt w) stScan res dFin
        by_cases htieG : C.HasOrTie wt gFin
        · have hhasTie : HasLayerTieFrom hseed m 0 := hiff.mp ⟨gFin, le_rfl, hlay, htieG⟩
          simpa [scanNextPhase, stRet, mkScanRet, stScan, hctx.cfg_eq, hctx.seed_eq, hT.mpr htieG,
            Nat.size_le.mpr (hSeedLt hhasTie), K_goal, hhasTie] using
            (hTieCont hhasTie (hSeedLt hhasTie)
              { stRet with phase := .initSeed, outer := { stRet.outer with seed := seed + 1 } }
              hctx.cfg_eq rfl rfl).mono ((le_max_left T_tie T_next).trans (by omega))
        · have hresF : res.tie = false := Bool.eq_false_iff.mpr (mt hT.mp htieG)
          by_cases htop : m = roundsW At Dt w + 1
          · subst htop
            have hgOut : gFin = balancedOutputGate (surfW M cSpace w) (roundsW At Dt w) :=
              (layer_eq_top_iff gFin).mp (show (circuitW M cSpace At Dt w).layer gFin =
                2 * roundsW At Dt w + 4 by
                dsimp only [C] at hlay
                omega)
            have hnoTie : ¬HasLayerTieFrom hseed (roundsW At Dt w + 1) 0 :=
              mt hiff.mpr fun ⟨g, _, hlg, htg⟩ => htieG ((((layer_eq_top_iff g).mp
                (show (circuitW M cSpace At Dt w).layer g = 2 * roundsW At Dt w + 4 by omega)).trans
                hgOut.symm) ▸ htg)
            have hg0Out : g0 = bOffOutput (surfW M cSpace w) (roundsW At Dt w) := by
              simpa [gFin, balancedOutputGate_val] using congrArg Fin.val hgOut
            simpa [scanNextPhase, stRet, mkScanRet, stScan, hctx.cfg_eq, hctx.layerM_eq, hOG,
              hresF, hg0Out] using
              (RunsTo.halt (M := scanMachine M cSpace targetAccept) (w := w) (t := 0) (stk := [])
                (s := { stRet with
                  phase := .haltDone, resultAccept := (res.found == targetAccept) })
                (by simp [scanHalted])).mono_eq (Nat.zero_le _) (by
                simp only [scanMachine_accept, scanAccept, decide_true, Bool.true_and, K_goal,
                  hnoTie, ↓reduceIte, ← hgOut]
                cases targetAccept <;> cases hrf : res.found <;> simp [hrf] at hF ⊢ <;>
                  simp [C, hF])
          · simpa [scanNextPhase, stRet, mkScanRet, stScan, hctx.cfg_eq, hctx.layerM_eq, hOG, htop,
              hresF, mkAdv] using
              hAdvStep stRet.scan stRet.dfs (fun h => htieG h.2) (fun h => absurd h htop)
      · exact RunsTo.scanStep (st' := mkAdv st.scan st.dfs)
          (by simp [scanNextPhase, hph, hctx.cfg_eq, hctx.layerM_eq, hmode, hOG, hgLt, hlayEq,
            hlay, mkAdv])
          (hAdvStep st.scan st.dfs (fun h => hlay h.1) fun htop =>
            Nat.lt_of_le_of_ne (hTopLe htop) fun heq => hlay <| by
              have : (circuitW M cSpace At Dt w).layer gFin = 2 * roundsW At Dt w + 4 :=
                (layer_eq_top_iff gFin).mpr (Fin.ext (heq.trans (balancedOutputGate_val _ _).symm))
              dsimp only [C]
              omega)

/-! ### Next-layer summary sweep (`outerMode = 1`) -/

/-- Prefix accumulator invariant for `(nextCount, nextSum)` during `outerMode = 1`. -/
private structure NextLayerAccInv {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (m g0 nextCount nextSum : ℕ) : Prop where
  nextCount_eq : nextCount =
    (((List.finRange (gatesW M cSpace At Dt w)).take g0).map fun u =>
      if (circuitW M cSpace At Dt w).layer u = 2 * m + 3 ∧
        (circuitW M cSpace At Dt w).Eval u then 1 else 0).sum
  nextSum_eq : nextSum =
    (((List.finRange (gatesW M cSpace At Dt w)).take g0).map fun u =>
      if h : (circuitW M cSpace At Dt w).layer u = 2 * m + 3 ∧
        (circuitW M cSpace At Dt w).Eval u then
        (circuitW M cSpace At Dt w).minWeight (weightW M cSpace At Dt w seed hseed) h.2
      else 0).sum

private lemma NextLayerAccInv.step {seed m g0 nc ns nc' ns' : ℕ}
    {hseed : seed < 2 ^ seedLenW M cSpace At Dt w}
    (hacc : NextLayerAccInv hseed m g0 nc ns) (hgLt : g0 < gatesW M cSpace At Dt w)
    (hnc : nc' = nc +
      if (circuitW M cSpace At Dt w).layer ⟨g0, hgLt⟩ = 2 * m + 3 ∧
        (circuitW M cSpace At Dt w).Eval ⟨g0, hgLt⟩ then 1 else 0)
    (hns : ns' = ns +
      if h : (circuitW M cSpace At Dt w).layer ⟨g0, hgLt⟩ = 2 * m + 3 ∧
        (circuitW M cSpace At Dt w).Eval ⟨g0, hgLt⟩ then
        (circuitW M cSpace At Dt w).minWeight (weightW M cSpace At Dt w seed hseed) h.2
      else 0) :
    NextLayerAccInv hseed m (g0 + 1) nc' ns' where
  nextCount_eq := by
    rw [List.take_succ_finRange hgLt, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ← hacc.nextCount_eq]
    exact hnc
  nextSum_eq := by
    rw [List.take_succ_finRange hgLt, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ← hacc.nextSum_eq]
    exact hns

private lemma NextLayerAccInv.skip {seed m g0 nc ns : ℕ}
    {hseed : seed < 2 ^ seedLenW M cSpace At Dt w}
    (hacc : NextLayerAccInv hseed m g0 nc ns) (hgLt : g0 < gatesW M cSpace At Dt w)
    (hno : ¬((circuitW M cSpace At Dt w).layer ⟨g0, hgLt⟩ = 2 * m + 3 ∧
      (circuitW M cSpace At Dt w).Eval ⟨g0, hgLt⟩)) :
    NextLayerAccInv hseed m (g0 + 1) nc ns :=
  hacc.step hgLt (by simp [hno]) (by simp [hno])

/-- Loop invariant for `outerMode = 1` next-layer summary sweep at gate cursor `g0`. -/
private abbrev BuildInv {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w) (m g0 : ℕ)
    (st : ScanState) : Prop :=
  LayerCtx M cSpace At Dt w hseed m st ∧ st.outer.outerMode = 1 ∧ st.outer.outerGate = g0 ∧
  st.phase = .outerLoop ∧ NextLayerAccInv hseed m g0 st.outer.nextCount st.outer.nextSum

/-- Shared OR-child scan-and-accumulate step for final AND-gate children (`scanSlot = 1` unary
and `scanSlot = 3` binary right child). -/
private theorem scanOr_andChild_step {seed m g0 slot T_rest K_next : ℕ}
    (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (hiso : (circuitW M cSpace At Dt w).IsMinIsolatingUpTo (weightW M cSpace At Dt w seed hseed)
      (2 * m + 1))
    (hgLt : g0 < gatesW M cSpace At Dt w) {u : Fin (gatesW M cSpace At Dt w)}
    (hgL : (circuitW M cSpace At Dt w).layer ⟨g0, hgLt⟩ = 2 * m + 3)
    (huL : (circuitW M cSpace At Dt w).layer u = 2 * m + 2)
    (hslot : slot = 1 ∨ slot = 3) (stScan : ScanState)
    (hctx : LayerCtx M cSpace At Dt w hseed m stScan) (hph : stScan.phase = .scanGate)
    (hOG : stScan.outer.outerGate = g0) (hmode : stScan.outer.outerMode = 1)
    (hscan : stScan.scan = ⟨u.val, slot, 0, 0, 0, false, 0, false⟩)
    (hacc : NextLayerAccInv hseed m g0 stScan.outer.nextCount stScan.outer.nextSum)
    (hEvalIff : (circuitW M cSpace At Dt w).Eval ⟨g0, hgLt⟩ ↔ (circuitW M cSpace At Dt w).Eval u)
    (hMinEq : ∀ hu : (circuitW M cSpace At Dt w).Eval u,
      (if slot = 1 then
          weightW M cSpace At Dt w seed hseed ⟨g0, hgLt⟩ +
            (circuitW M cSpace At Dt w).minWeight (weightW M cSpace At Dt w seed hseed) hu
        else
          weightW M cSpace At Dt w seed hseed ⟨g0, hgLt⟩ + stScan.outer.andLeftW +
            (circuitW M cSpace At Dt w).minWeight (weightW M cSpace At Dt w seed hseed) hu) =
        (circuitW M cSpace At Dt w).minWeight (weightW M cSpace At Dt w seed hseed)
          (hEvalIff.mpr hu))
    (hNext : ∀ stNext, BuildInv hseed m (g0 + 1) stNext →
      RunsTo (scanMachine M cSpace targetAccept) w T_rest stNext [] K_next) :
    RunsTo (scanMachine M cSpace targetAccept) w
      (scanTotalTime M cSpace At Dt w + (T_rest + 1)) stScan [] K_next := by
  refine scanOr_then_det M cSpace At Dt targetAccept w hseed hiso u huL stScan slot T_rest K_next
    hctx hph hscan fun res hF hMW _ dFin => ?_
  set stRet := mkScanRet (gatesW M cSpace At Dt w) stScan res dFin
  have hwtEq : evalGateWeight stScan.cfg stScan.outer.seed g0 =
      weightW M cSpace At Dt w seed hseed ⟨g0, hgLt⟩ :=
    hctx.cfg_eq ▸ hctx.seed_eq ▸ evalGateWeight_eq_wt M cSpace At Dt w hseed ⟨g0, hgLt⟩
  by_cases huEval : (circuitW M cSpace At Dt w).Eval u
  · have hgEval := hEvalIff.mpr huEval
    rcases hslot with rfl | rfl <;>
      simpa [scanNextPhase, stRet, mkScanRet, hscan, hOG, hF.mpr huEval, hwtEq, hMW huEval,
        ← hMinEq huEval] using
        hNext { stRet with
          phase := .outerLoop
          outer := { stRet.outer with
            outerGate := g0 + 1, nextCount := stScan.outer.nextCount + 1
            nextSum := stScan.outer.nextSum +
              (circuitW M cSpace At Dt w).minWeight (weightW M cSpace At Dt w seed hseed) hgEval } }
          ⟨hctx.of_eq, hmode, rfl, rfl, hacc.step hgLt
            (by simp only [hgL, hgEval, and_self, ↓reduceIte])
            (by simp only [hgL, hgEval, and_self, ↓reduceDIte])⟩
  · rcases hslot with rfl | rfl <;>
      simpa [scanNextPhase, stRet, mkScanRet, hscan, hOG,
        Bool.eq_false_iff.mpr (mt hF.mp huEval)] using
        hNext { stRet with phase := .outerLoop, outer := { stRet.outer with outerGate := g0 + 1 } }
          ⟨hctx.of_eq, hmode, rfl, rfl, hacc.skip hgLt fun h => huEval (hEvalIff.mp h.2)⟩

/-- `outerMode = 1` next-layer summary sweep across `outerGate = 0 .. N`. -/
private theorem buildNextSweep_lift {seed m : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (hiso : (circuitW M cSpace At Dt w).IsMinIsolatingUpTo (weightW M cSpace At Dt w seed hseed)
      (2 * m + 1))
    {T_next K_next : ℕ} (st0 : ScanState)
    (hctx0 : LayerCtx M cSpace At Dt w hseed m st0) (hph0 : st0.phase = .outerLoop)
    (hmode0 : st0.outer.outerMode = 1) (hOG0 : st0.outer.outerGate = 0)
    (hnc0 : st0.outer.nextCount = 0) (hns0 : st0.outer.nextSum = 0)
    (hAdv : ∀ stAdv : ScanState, LayerCtx M cSpace At Dt w hseed (m + 1) stAdv →
      stAdv.phase = .outerLoop → stAdv.outer.outerMode = 0 → stAdv.outer.outerGate = 0 →
      RunsTo (scanMachine M cSpace targetAccept) w T_next stAdv [] K_next) :
    RunsTo (scanMachine M cSpace targetAccept) w
      (gatesW M cSpace At Dt w * sweepStepTime M cSpace At Dt w + (4 + T_next)) st0 [] K_next := by
  classical
  let C := circuitW M cSpace At Dt w
  let wt := weightW M cSpace At Dt w seed hseed
  exact RunsTo.countdown (state := id) (P := BuildInv hseed m) (K := fun _ _ => K_next)
    (stepT := sweepStepTime M cSpace At Dt w) (baseT := 4 + T_next) (x := st0)
    ⟨hctx0, hmode0, hOG0, hph0, ⟨hnc0, hns0⟩⟩
    (fun st ⟨hctx, hmode, hOG, hph, hacc⟩ => by
      have h2m : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      let stAdv : ScanState := { st with
        phase := .outerLoop, outer := { st.outer with
          layerM := m + 1, curCount := st.outer.nextCount, curSum := st.outer.nextSum,
          outerMode := 0, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } }
      exact RunsTo.scanStep (st' := stAdv)
        (by simp [scanNextPhase, hph, hctx.cfg_eq, hctx.layerM_eq, hmode, hOG, stAdv])
        (hAdv stAdv ⟨hctx.cfg_eq, hctx.seed_eq, rfl, by
          dsimp only [stAdv]
          rw [hacc.nextCount_eq, List.take_of_length_le (by simp), ← Fin.sum_univ_def]
          simp only [layerSummary, trueAndGatesAt, Finset.card_filter, h2m], by
          dsimp only [stAdv]
          rw [hacc.nextSum_eq, List.take_of_length_le (by simp), ← Fin.sum_univ_def]
          simp only [layerSummary, h2m]⟩ rfl rfl rfl))
    fun g0 hgLt st ⟨hctx, hmode, hOG, hph, hacc⟩ ih => by
      let gFin : Fin (gatesW M cSpace At Dt w) := ⟨g0, hgLt⟩
      have hlayEq : gateLayer (surfW M cSpace w) (roundsW At Dt w) g0 = C.layer gFin :=
        gateLayer_circuitW M cSpace At Dt w gFin
      let T_rest := (gatesW M cSpace At Dt w - (g0 + 1)) * sweepStepTime M cSpace At Dt w +
        (4 + T_next)
      have hstepDef :
          sweepStepTime M cSpace At Dt w = 2 * scanTotalTime M cSpace At Dt w + 6 := rfl
      by_cases hlay : C.layer gFin = 2 * m + 3
      · obtain ⟨inp, hk⟩ := (circuitW_inNormalForm M cSpace At Dt w).and_of_odd ⟨m + 1, by omega⟩
        have hgk := gateKind_circuitW M cSpace At Dt w gFin
        change match C.kind gFin with | _ => _ at hgk
        rw [hk] at hgk
        dsimp only [gFin] at hgk
        cases inp with
        | unary c =>
          let stScan : ScanState := { st with
            phase := .scanGate, scan := ⟨c.val, 1, 0, 0, 0, false, 0, false⟩ }
          exact RunsTo.scanStep (st' := stScan)
            (by simp [scanNextPhase, hph, hctx.cfg_eq, hctx.layerM_eq, hmode, hOG, hgLt, hlayEq,
              hlay, hgk.1, hgk.2, stScan])
            (scanOr_andChild_step hseed hiso hgLt hlay
              (by
                have := C.layer_andUnary hk
                dsimp only [C] at this hlay
                omega) (Or.inl rfl)
              stScan hctx.of_eq rfl hOG hmode rfl hacc (C.eval_andUnary hk)
              (fun hcEval => by simpa using (C.minWeight_andUnary wt hk _ hcEval).symm) ih)
        | binary l r =>
          have hlr := C.layer_andBinary hk
          dsimp only [C] at hlayEq hlr hlay
          let stScan1 : ScanState := { st with
            phase := .scanGate, scan := ⟨l.val, 2, 0, 0, 0, false, 0, false⟩ }
          refine RunsTo.scanStep (st' := stScan1)
            (by simp [scanNextPhase, hph, hctx.cfg_eq, hctx.layerM_eq, hmode, hOG, hgLt, hlayEq,
              hlay, hgk.1, hgk.2.1, stScan1])
            (scanOr_then_det M cSpace At Dt targetAccept w hseed hiso l (by omega) stScan1 2
              (scanTotalTime M cSpace At Dt w + (T_rest + 1)) K_next hctx.of_eq rfl rfl
              fun resL hFL hMWL _ dFinL => ?_)
          set stRet1 := mkScanRet (gatesW M cSpace At Dt w) stScan1 resL dFinL
          by_cases hlEval : C.Eval l
          · let stScan2 : ScanState := { stRet1 with
              phase := .scanGate, outer := { stRet1.outer with andLeftW := resL.minW },
              scan := ⟨r.val, 3, 0, 0, 0, false, 0, false⟩ }
            simpa [scanNextPhase, stRet1, mkScanRet, stScan1, stScan2, hctx.cfg_eq, hOG,
              hFL.mpr hlEval, hgk.2.2] using
              scanOr_andChild_step hseed hiso hgLt hlay (by omega) (Or.inr rfl) stScan2
                hctx.of_eq rfl hOG hmode rfl hacc
                ((C.eval_andBinary hk).trans (and_iff_right hlEval))
                (fun hrEval => by simpa [stScan2, hMWL hlEval] using
                  (C.minWeight_andBinary wt hk _ hlEval hrEval).symm) ih
          · simpa [scanNextPhase, stRet1, mkScanRet, stScan1, hOG,
              Bool.eq_false_iff.mpr (mt hFL.mp hlEval)] using
              (ih { stRet1 with
                  phase := .outerLoop, outer := { stRet1.outer with outerGate := g0 + 1 } }
                ⟨hctx.of_eq, hmode, rfl, rfl,
                  hacc.skip hgLt fun h => hlEval ((C.eval_andBinary hk).mp h.2).1⟩).mono (by omega)
      · exact RunsTo.scanStep (st' := { st with
            phase := .outerLoop, outer := { st.outer with outerGate := g0 + 1 } })
          (by simp [scanNextPhase, hph, hctx.cfg_eq, hctx.layerM_eq, hmode, hOG, hgLt, hlayEq,
            hlay])
          (ih _ ⟨hctx.of_eq, hmode, rfl, rfl, hacc.skip hgLt fun h => hlay h.1⟩)

/-! ### Layer loop and end-to-end exact count -/

/-- Complete single-seed execution from `.initSeed` across all `R + 2` AND layers. -/
private theorem layerLoop_lift {seed T_tie K_tie : ℕ}
    (hseed : seed < 2 ^ seedLenW M cSpace At Dt w) (st0 : ScanState)
    (hcfg0 : st0.cfg = cfgW M cSpace At Dt w) (hph0 : st0.phase = .initSeed)
    (hsd0 : st0.outer.seed = seed)
    (hNotIsoLt : ¬(circuitW M cSpace At Dt w).IsMinIsolating
      (weightW M cSpace At Dt w seed hseed) → seed + 1 < 2 ^ seedLenW M cSpace At Dt w)
    (hTieCont : ¬(circuitW M cSpace At Dt w).IsMinIsolating
      (weightW M cSpace At Dt w seed hseed) → seed + 1 < 2 ^ seedLenW M cSpace At Dt w →
      ∀ stSeed : ScanState, stSeed.cfg = cfgW M cSpace At Dt w → stSeed.phase = .initSeed →
        stSeed.outer.seed = seed + 1 →
        RunsTo (scanMachine M cSpace targetAccept) w T_tie stSeed [] K_tie) :
    RunsTo (scanMachine M cSpace targetAccept) w (oneSeedTime M cSpace At Dt w + T_tie) st0 []
      (if (circuitW M cSpace At Dt w).IsMinIsolating (weightW M cSpace At Dt w seed hseed) then
         if ((circuitW M cSpace At Dt w).Eval
             (balancedOutputGate (surfW M cSpace w) (roundsW At Dt w)) ↔
             targetAccept = true) then 1 else 0
       else K_tie) := by
  classical
  let C := circuitW M cSpace At Dt w
  let wt := weightW M cSpace At Dt w seed hseed
  let K_ans := if C.IsMinIsolating wt then
    if (C.Eval (balancedOutputGate (surfW M cSpace w) (roundsW At Dt w)) ↔ targetAccept = true)
    then 1 else 0 else K_tie
  let g1 : Fin (gatesW M cSpace At Dt w) :=
    balancedGateEquivFin (surfW M cSpace w) (roundsW At Dt w) .andTrue
  have hsum0 : C.layerSummary wt 0 = ⟨1, wt g1⟩ :=
    balancedCircuitFin_layerSummary_zero _ (wt_leaf_zero M cSpace At Dt w hseed)
  let P (m : ℕ) (st : ScanState) : Prop :=
    C.IsMinIsolatingUpTo wt (2 * m + 1) ∧ LayerCtx M cSpace At Dt w hseed m st ∧
    st.phase = .outerLoop ∧ st.outer.outerMode = 0 ∧ st.outer.outerGate = 0
  refine RunsTo.scanStep (st' := { st0 with
      phase := .outerLoop
      outer := { st0.outer with
        layerM := 0, curCount := 1, curSum := evalGateWeight st0.cfg st0.outer.seed 1,
        outerMode := 0, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } })
    (by simp [scanNextPhase, hph0])
    (RunsTo.countdown (state := id) (P := P) (K := fun _ _ => K_ans)
      (N := roundsW At Dt w + 1) (stepT := oneLayerTime M cSpace At Dt w)
      (baseT := oneLayerTime M cSpace At Dt w + T_tie)
      ⟨C.isMinIsolatingUpTo_one wt (circuitW_inNormalForm M cSpace At Dt w),
        ⟨hcfg0, hsd0, rfl, congrArg LayerSummary.count hsum0.symm, by
          simpa [g1, hcfg0, hsd0,
            ← balancedGateEquivFin_andTrue (surfW M cSpace w) (roundsW At Dt w),
            evalGateWeight_eq_wt M cSpace At Dt w hseed g1] using
            congrArg LayerSummary.sum hsum0.symm⟩,
        rfl, rfl, rfl⟩
      (fun st ⟨hiso, hctx, hph, hmode, hOG⟩ => by
        have hisoIff : C.IsMinIsolating wt ↔ ¬HasLayerTieFrom hseed (roundsW At Dt w + 1) 0 :=
          ⟨fun hIso htie => not_isMinIsolating_of_hasLayerTieFrom htie hIso,
            fun hno g hg => C.isMinIsolatingUpTo_succ_of_not_hasOrTie wt
              (circuitW_inNormalForm M cSpace At Dt w) hiso
              (fun x hx ht => hno ⟨x, Nat.zero_le _, hx, ht⟩) g
              ((balancedCircuitFin_layer_le g).trans (by omega)) hg⟩
        refine (tieSweep_lift hseed le_rfl hiso (T_tie := T_tie) (T_next := 0) (K_tie := K_tie)
          (K_next := 0) st hctx hmode hOG hph
          (fun h => hTieCont (mt hisoIff.mp (not_not.mpr h))) (fun _ h => by omega)
          (fun h => hNotIsoLt (mt hisoIff.mp (not_not.mpr h)))).mono_eq
          (by dsimp only [oneLayerTime]
              omega) ?_
        dsimp only [K_ans, C, wt] at hisoIff ⊢
        simp only [hisoIff, ↓reduceIte]
        split_ifs <;> simp_all)
      fun m hmLt st ⟨hiso, hctx, hph, hmode, hOG⟩ ih => by
        refine (tieSweep_lift hseed hmLt.le hiso (T_tie := T_tie)
          (T_next := gatesW M cSpace At Dt w * sweepStepTime M cSpace At Dt w +
            (4 + ((roundsW At Dt w + 1 - (m + 1)) * oneLayerTime M cSpace At Dt w +
              (oneLayerTime M cSpace At Dt w + T_tie))))
          (K_tie := K_tie) (K_next := K_ans) st hctx hmode hOG hph
          (fun h => hTieCont (not_isMinIsolating_of_hasLayerTieFrom h))
          (fun hno _ stBuild h1 h2 h3 h4 h5 h6 =>
            buildNextSweep_lift hseed hiso stBuild h1 h2 h3 h4 h5 h6 fun stAdv ha1 ha2 ha3 ha4 =>
              ih stAdv ⟨C.isMinIsolatingUpTo_succ_of_not_hasOrTie wt
                (circuitW_inNormalForm M cSpace At Dt w) hiso
                fun g hgl ht => hno ⟨g, Nat.zero_le _, hgl, ht⟩, ha1, ha2, ha3, ha4⟩)
          (fun h => hNotIsoLt (not_isMinIsolating_of_hasLayerTieFrom h))).mono_eq
          (by dsimp only [oneLayerTime]
              omega) (by
            by_cases htieM : HasLayerTieFrom hseed m 0
            · dsimp only [K_ans, C, wt]
              simp only [htieM, not_isMinIsolating_of_hasLayerTieFrom htieM, ↓reduceIte]
            · simp only [htieM, hmLt.ne, ↓reduceIte, K_ans]))
    (hle := by
      simp only [oneSeedTime, Nat.succ_mul]
      omega)

end PrivateOuter

/-- End-to-end halting and exact accepting-branch count on any input `w` for which `M` runs in
space `sN cSpace w` and time `At * (w.length + 1) ^ Dt`. -/
theorem scanMachine_haltsIn_and_countAccept
    (hs : M.RunsInSpace w (sN cSpace w))
    (ht : M.RunsInTime w (At * (w.length + 1) ^ Dt)) :
    RunsTo (scanMachine M cSpace targetAccept) w (totalAbsTime M cSpace At Dt w)
      (initScanState M cSpace At Dt w) []
      (if (M.Accepts w ↔ targetAccept = true) then 1 else 0) := by
  obtain ⟨seedFn, hisoFn⟩ :=
    (circuitW M cSpace At Dt w).exists_generatedGateWeight_isMinIsolating
      (circuitW_inNormalForm M cSpace At Dt w)
  let sFin := BitString.equivFin (seedLenW M cSpace At Dt w) seedFn
  have hsStarIso : (circuitW M cSpace At Dt w).IsMinIsolating
      (weightW M cSpace At Dt w sFin.val sFin.isLt) := by
    simpa only [weightW, Fin.eta, sFin, Equiv.symm_apply_apply] using hisoFn
  let K_fin := if ((circuitW M cSpace At Dt w).Eval
      (balancedOutputGate (surfW M cSpace w) (roundsW At Dt w)) ↔ targetAccept = true)
    then 1 else 0
  let P (seed : ℕ) (st : ScanState) : Prop :=
    st.cfg = cfgW M cSpace At Dt w ∧ st.phase = .initSeed ∧ st.outer.seed = seed
  exact (RunsTo.countdown (state := id) (P := P) (K := fun _ _ => K_fin)
    (N := sFin.val) (stepT := oneSeedTime M cSpace At Dt w)
    (baseT := oneSeedTime M cSpace At Dt w) (x := initScanState M cSpace At Dt w)
    ⟨rfl, rfl, rfl⟩
    (fun st ⟨hcfg, hph, hsd⟩ =>
      (layerLoop_lift (targetAccept := targetAccept) sFin.isLt st hcfg hph hsd (T_tie := 0)
        (K_tie := 0) (fun h => absurd hsStarIso h) (fun h => absurd hsStarIso h)).mono_eq
        (by omega) (by simp only [hsStarIso, ↓reduceIte, K_fin]))
    fun seed hlt st ⟨hcfg, hph, hsd⟩ ih =>
      (layerLoop_lift (targetAccept := targetAccept) (hlt.trans sFin.isLt) st hcfg hph hsd
        (K_tie := K_fin) (fun _ => by omega)
        (fun _ _ stNext h1 h2 h3 => ih stNext ⟨h1, h2, h3⟩)).mono_eq
        (by omega)
        (by
          dsimp only [K_fin]
          split_ifs <;> rfl)).mono_eq
    (by
      have := Nat.mul_le_mul_right (oneSeedTime M cSpace At Dt w) sFin.isLt
      simp only [totalAbsTime, Nat.succ_mul] at this ⊢
      omega)
    (by simp only [K_fin, auxPDA_balancedCircuitFin_iff M w hs ht])

end OuterLoopProofs

end Cslib.Complexity.LogCFL.UniformScan
