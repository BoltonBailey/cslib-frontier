/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSReach
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSTour

/-!
# Macro-step reachability for KMPS on-the-fly matrix entry oracle (`modes 18..24`)

Formalizes the KMPS on-the-fly matrix-entry oracle (`kmpsStepQuery` / `kmpsStepQueryTail`,
`modes 18..24`) via `reaches_findRank_gen`, bounded backward unwind (`reaches_unwindBounded_gen`),
and `reaches_tourWalkN_gen`, returning to `mode = 27` while restoring the entire catalytic tape
`cat` bit-for-bit, for any `IsKMPSCoreMachine` and arbitrary `(s, c)` satisfying
`KMPSCoreParamsOk`.

## Main results

* `Cslib.Complexity.CatalyticStep.reaches_queryEntry_gen`,
  `Cslib.Complexity.CatalyticStep.reaches_queryEntry`: on any small tree `|treeFinset σ| < K`,
  computes `query.val = ptmTreeMatrix M eS w s c σ K u v` and restores `cat` bit-for-bit.
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Query-phase aligned-step helpers (`modes 18..24`) -/

private theorem kmpsStepQuery_eq_queryTail {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (x : StepInput KMPSState) (h1 : 21 ≤ x.state.head.mode) :
    kmpsStepQuery M eS x = kmpsStepQueryTail M eS x := by
  unfold kmpsStepQuery
  have h18 : ¬ x.state.head.mode = 18 := by omega
  have h19 : ¬ x.state.head.mode = 19 := by omega
  have h20 : ¬ x.state.head.mode = 20 := by omega
  simp only [h18, h19, h20, ↓reduceIte]

private theorem reaches_align_query_noflip {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {B cTot : ℕ} {st st' : KMPSState}
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (cat : List Bool) (h1 : 18 ≤ st.head.mode) (h2 : st.head.mode ≤ 24) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepQuery M eS
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hin' : st'.head.inPos = st.head.tgtIn := by rfl)
    (hcat' : st'.head.catPos = st.head.tgtCat := by rfl) :
    KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ htgtIn) cat) :=
  reaches_align_noflip_gen hcore (by omega) hB hcat htgtCat
    ((hcore.query_eq _ h1 h2 rfl rfl).trans hstep) hin' hcat'

private theorem kmpsSingle_query_noflip {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {B cTot : ℕ} {st st' : KMPSState}
    (hin : st.head.inPos < w.length + 2) (cat : List Bool)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hstep : kmpsStepQuery M eS
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hmode : st.head.mode = 19 := by rfl)
    (hi : st.head.inPos = st.head.tgtIn := by rfl)
    (hc : st.head.catPos = st.head.tgtCat := by rfl)
    (hin' : st'.head.inPos = st.head.inPos := by rfl)
    (hcat' : st'.head.catPos = st.head.catPos := by rfl) :
    KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ hin) cat) :=
  kmpsSingle_noflip_gen mach
    ((hcore.query_eq _ (by dsimp; omega) (by dsimp; omega) hi hc).trans hstep) hB hcat hin' hcat'

private theorem kmpsSingle_queryTail {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {B cTot : ℕ} {st st' : KMPSState}
    {hin : st.head.inPos < w.length + 2} {cat : List Bool} {fl : Bool}
    (h1 : 21 ≤ st.head.mode) (h2 : st.head.mode ≤ 24)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepQueryTail M eS
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay fl .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w st' (hin' ▸ hin) (if fl then flipBitList cat st.head.catPos else cat)) :=
  kmpsSingle_aligned_gen mach
    (((hcore.query_eq _ (by dsimp; omega) h2 hi hc).trans
      (kmpsStepQuery_eq_queryTail M eS _ h1)).trans hstep) hB hcat hin' hcat'

private theorem kmpsSingle_queryTail_noflip {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {B cTot : ℕ} {st st' : KMPSState}
    {hin : st.head.inPos < w.length + 2} {cat : List Bool}
    (h1 : 21 ≤ st.head.mode) (h2 : st.head.mode ≤ 24)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepQueryTail M eS
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ hin) cat) :=
  kmpsSingle_queryTail hcore h1 h2 hi hc hstep hB hcat hin' hcat'

/-! ### Phase 4: On-the-fly bounded-unwind matrix entry oracle (`modes 18..24`) -/

/-- Tour state configured to walk backwards `goal` steps from `node` to mode 27. -/
private abbrev walkBackTour (tr : KMPSTour) (node goal : ℕ) : KMPSTour :=
  { tr with fwd := false, node := node, dir := true, goal := goal, steps := 0, loopRet := 27 }

/-- Update head (`mode`, aligned `inPos`/`catPos`), `query`, and `tour` on a `KMPSState`. -/
private abbrev queryStage (st : KMPSState) (mode inP catP : ℕ) (q : KMPSQuery)
    (tr : KMPSTour) : KMPSState :=
  { st with
    head := { st.head with
      mode := mode, inPos := inP, tgtIn := inP, catPos := catP, tgtCat := catP },
    query := q, tour := tr }

/-- Shared post-coin-query transition state (`mode 20` on coin `0`, `mode 9` unwind on coin `1`). -/
private def queryCoinNextState (st : KMPSState) (coin : Bool) (savedNode savedSteps : ℕ) :
    KMPSState :=
  if !coin then
    { st with head := { st.head with mode := 20 }, query := { st.query with coin := true } }
  else
    { st with
      head := { st.head with mode := 9 },
      tour := { st.tour with
        fwd := false, node := savedNode, dir := true,
        goal := savedSteps, steps := 0, loopRet := 27 } }

@[local simp] private theorem queryCoinNextState_false (st : KMPSState) (n k : ℕ) :
    queryCoinNextState st false n k =
      { st with
        head := { st.head with mode := 20 },
        query := { st.query with coin := true } } := rfl

@[local simp] private theorem queryCoinNextState_true (st : KMPSState) (n k : ℕ) :
    queryCoinNextState st true n k =
      { st with
        head := { st.head with mode := 9 },
        tour := { st.tour with
          fwd := false, node := n, dir := true, goal := k, steps := 0, loopRet := 27 } } := rfl

private theorem queryCoinNextState_inPos (st : KMPSState) (coin : Bool)
    (savedNode savedSteps : ℕ) :
    (queryCoinNextState st coin savedNode savedSteps).head.inPos = st.head.inPos := by
  unfold queryCoinNextState
  cases coin <;> rfl

private theorem queryCoinNextState_catPos (st : KMPSState) (coin : Bool)
    (savedNode savedSteps : ℕ) :
    (queryCoinNextState st coin savedNode savedSteps).head.catPos = st.head.catPos := by
  unfold queryCoinNextState
  cases coin <;> rfl

private theorem queryCoinNextState_bounded {B : ℕ} {st : KMPSState} {coin : Bool}
    {savedNode savedSteps : ℕ} (hB : st.Bounded B) (h64 : 64 ≤ B)
    (hsn : savedNode ≤ B) (hss : savedSteps ≤ B) :
    (queryCoinNextState st coin savedNode savedSteps).Bounded B := by
  unfold queryCoinNextState
  cases coin
  · exact hB.with_head_mode ((by decide : 20 ≤ 64).trans h64)
  · obtain ⟨_, htsi, htr, _, htc, _, _⟩ := hB.tour_le
    exact (hB.with_head_mode ((by decide : 9 ≤ 64).trans h64)).with_tour hsn htsi htr
      (Nat.zero_le _) htc hss ((by decide : 27 ≤ 64).trans h64)

/-- Shared forward/backward tour walk (`mode 9`) that restores `catOrig` bit-for-bit whenever
`steps` iterations of `tourNext`/`tourPrev` return from `xStart` to a tour state whose tape slice
equals `catSlice catOrig st.comp.actOff c`. Reused by `reaches_queryCoin_hit` (returning to
`mode 23`) and both walk-back branches of `reaches_queryEntry_gen` (returning to `mode 27`). -/
private theorem reaches_tourRestore_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot steps : ℕ}
    (st9 : KMPSState) (catOrig catStart : List Bool)
    (hlenOrig : catOrig.length = cTot) (hlenStart : catStart.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st9.params B)
    (hmode : st9.head.mode = 9) (hsteps0 : st9.tour.steps = 0) (hgoal : st9.tour.goal = steps)
    (hoffB : st9.comp.actOff + c ≤ B) (hoffC : st9.comp.actOff + c ≤ cTot)
    (xStart xEnd : LocalCatForest.Vertex (ptmWCard k (Fintype.card State) w.length s c) c × Bool)
    (hnd : st9.tour.node = valOf (LocalCatForest.tourCode xStart))
    (hdir : st9.tour.dir = xStart.2)
    (hslice : catSlice catStart st9.comp.actOff c = LocalCatForest.tourTape xStart)
    (hout : ∀ j < cTot, (j < st9.comp.actOff ∨ st9.comp.actOff + c ≤ j) →
      catStart.getD j false = catOrig.getD j false)
    (hback : (if st9.tour.fwd then (ptmForest M eS w s c).tourNext
      else (ptmForest M eS w s c).tourPrev)^[steps] xStart = xEnd)
    (hsliceEnd : LocalCatForest.tourTape xEnd = catSlice catOrig st9.comp.actOff c)
    (hB9 : st9.Bounded B)
    (hin : st9.head.inPos < w.length + 2) (hieq : st9.head.inPos = st9.head.tgtIn)
    (hcat : st9.head.catPos ≤ cTot) (hceq : st9.head.catPos = st9.head.tgtCat) :
    ∃ (inP' catP' scanI' ret' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧
      let st' : KMPSState :=
        { st9 with
          head := { st9.head with
            mode := st9.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st9.tour with
            node := valOf (LocalCatForest.tourCode xEnd), dir := xEnd.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := steps } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st9 hin catStart) (kmpsCfg w st' hin' catOrig) ∧
        st'.Bounded B := by
  have hnode : st9.tour.node ≤ st9.params.wCard := hp.wCard_eq.symm ▸ hnd ▸ valOf_le _
  obtain ⟨cat2, in2, cat2Pos, scanI2, ret2, scanU2, hin2, hlen2, hcat2, hslice2, hout2,
    hreach9, hB2⟩ := reaches_tourWalkN_gen hcore st9 catStart hlenStart hp hmode hnode
      (by omega) hoffB hoffC hB9 hin (hieq ▸ hin) hcat (hceq ▸ hcat)
  have hsub : st9.tour.goal - st9.tour.steps = steps := by omega
  have hxEq : ((nodeOf (ptmWCard k (Fintype.card State) w.length s c) st9.tour.node
      (le_of_le_of_eq hnode hp.wCard_eq), catSlice catStart st9.comp.actOff c),
      st9.tour.dir) = xStart :=
    tourState_eta (le_of_le_of_eq hnode hp.wCard_eq) hnd hslice hdir
  have hcat2_eq : cat2 = catOrig := list_eq_of_slice_and_outside hlenOrig hlen2
    (by
      rw [hsub, hxEq, hback, hsliceEnd] at hslice2
      exact hslice2)
    (fun j hj ho => (hout2 j hj ho).trans (hout j hj ho))
  rw [hsub, hxEq, hback, hcat2_eq, hgoal] at hreach9
  rw [hsub, hxEq, hback, hgoal] at hB2
  exact ⟨in2, cat2Pos, scanI2, ret2, scanU2, hin2, hcat2, hreach9, hB2⟩

private theorem reaches_queryCoin_miss {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {B cTot : ℕ} (h64 : 64 ≤ B)
    (st21b : KMPSState) (cat : List Bool)
    (hmode : st21b.head.mode = 21) (hinEq : st21b.head.inPos = st21b.head.tgtIn)
    (hcatEq : st21b.head.catPos = st21b.head.tgtCat) (hB21b : st21b.Bounded B)
    (hip : st21b.head.inPos < w.length + 2) (hcellC : st21b.head.catPos ≤ cTot)
    (hcondFalse :
      let p := st21b.params
      let w0 := st21b.query.savedNode - 1
      let cp := wCatPos (Fintype.card State) p.n p.c w0
      let onCell := decide (wState (Fintype.card State) w0 ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
      let simCat := if onCell then catalyticTape cat (st21b.head.catPos : ℤ) else none
      let res := ptmStepFlat M eS p.n p.s p.c p.pow3 false st21b.query.coin w0
        (inputSymAt w ⟨st21b.head.inPos, hip⟩) simCat
      (res.ok && decide (0 < res.nextNode) && decide (res.nextNode ≤ p.wCard)) = false) :
    let st' := queryCoinNextState st21b st21b.query.coin st21b.query.savedNode
      st21b.query.savedSteps
    let hip' : st'.head.inPos < w.length + 2 :=
      (queryCoinNextState_inPos st21b _ _ _).symm ▸ hip
    KMPSGenReaches mach w B cTot (kmpsCfg w st21b hip cat) (kmpsCfg w st' hip' cat) ∧
      st'.Bounded B := by
  intro st' hip'
  obtain ⟨_, _, _, hqsnB, hqssB, _⟩ := hB21b.query_le
  refine ⟨kmpsSingle_queryTail_noflip hcore (st' := st') (by omega) (by omega) hinEq hcatEq
    (by
      dsimp only [st'] at hcondFalse ⊢
      unfold kmpsStepQueryTail queryCoinNextState
      cases hc : st21b.query.coin <;>
        (rw [hc] at hcondFalse
         simp only [hmode, hc, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true]
         rw [hcondFalse]
         simp))
    hB21b hcellC (queryCoinNextState_inPos st21b _ _ _) (queryCoinNextState_catPos st21b _ _ _),
    queryCoinNextState_bounded hB21b h64 hqsnB hqssB⟩

/-- Aligned `mode = 21` query state positioned at `(ip, cell)` with `savedCell = cell`. -/
private abbrev queryCoinAligned (st : KMPSState) (ip cell : ℕ) : KMPSState :=
  { st with
    head := { st.head with mode := 21, inPos := ip, tgtIn := ip, catPos := cell, tgtCat := cell },
    query := { st.query with savedCell := cell } }

private theorem reaches_queryCoin_hit {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st st21b : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (hpos : 0 < st.query.savedNode) (hnode : st.query.savedNode ≤ st.params.wCard)
    (hval_le : st.query.val ≤ 1)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB21b : st21b.Bounded B)
    (hip : wInPos (Fintype.card State) w.length (st.query.savedNode - 1) < w.length + 2)
    (hcellB : tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat
      (st.query.savedNode - 1) ≤ B)
    (hcellC : tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat
      (st.query.savedNode - 1) ≤ cTot)
    (hsimCat :
      let cell := tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat
        (st.query.savedNode - 1)
      (if tourOnCell (Fintype.card State) w.length c (st.query.savedNode - 1) then
        catalyticTape cat (cell : ℤ) else none) =
      ((ptmForest M eS w s c).catCell
        ⟨st.query.savedNode - 1, Nat.sub_one_lt_of_le hpos (le_of_le_of_eq hnode hp.wCard_eq)⟩).map
        (catSlice cat st.comp.actOff c))
    (hst21b : st21b = queryCoinAligned st
      (wInPos (Fintype.card State) w.length (st.query.savedNode - 1))
      (tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat
        (st.query.savedNode - 1)))
    {nx : ℕ} {fl : Bool}
    (hlt : nx < ptmWCard k (Fintype.card State) w.length s c)
    (hsc : ptmStepCode M eS w.length s c (pow3Window s) false st.query.coin
      (st.query.savedNode - 1)
      (Turing.inputAt w (wInPos (Fintype.card State) w.length (st.query.savedNode - 1)))
      (((ptmForest M eS w s c).catCell
        ⟨st.query.savedNode - 1, Nat.sub_one_lt_of_le hpos (le_of_le_of_eq hnode hp.wCard_eq)⟩).map
        (catSlice cat st.comp.actOff c)) = some (some nx, fl)) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    let wCode : Fin W :=
      ⟨st.query.savedNode - 1, Nat.sub_one_lt_of_le hpos (le_of_le_of_eq hnode hp.wCard_eq)⟩
    let x : LocalCatForest.Vertex W c := (some wCode, catSlice cat st.comp.actOff c)
    let hit := ptmStepHitsRank M eS w s c st.params.kThr st.query.coin x st.query.v
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧
      q'.u = st.query.u ∧ q'.v = st.query.v ∧ q'.val = st.query.val + hit.toNat ∧
      q'.savedNode = st.query.savedNode ∧ q'.savedSteps = st.query.savedSteps ∧
      let stBase : KMPSState :=
        { st with
          head := { st.head with
            inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          query := q', tour := tr' }
      let st' := queryCoinNextState stBase st.query.coin st.query.savedNode st.query.savedSteps
      let hin'' : st'.head.inPos < w.length + 2 :=
        (queryCoinNextState_inPos stBase _ _ _).symm ▸ hin'
      KMPSGenReaches mach w B cTot (kmpsCfg w st21b (hst21b.symm ▸ hip) cat)
        (kmpsCfg w st' hin'' cat) ∧ st'.Bounded B := by
  intro W wCode x hit
  subst hst21b
  have h64 : 64 ≤ B := hp.sixtyfour_le_B
  obtain ⟨hquB, hqvB, _, hqsnB, hqssB, _⟩ := hB21b.query_le
  obtain ⟨_, htsiB, htrB, _, _, _, _⟩ := hB21b.tour_le
  set ip := wInPos (Fintype.card State) w.length wCode.val
  set cell := tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat wCode.val
  let st21b := queryCoinAligned st ip cell
  let F := ptmForest M eS w s c
  let cat1 := if fl then flipBitList cat cell else cat
  let st13 : KMPSState :=
    { st21b with
      head := { st21b.head with mode := 13 },
      query := { st21b.query with savedFlip := fl },
      tour := { st.tour with
        fwd := false, node := nx + 1, dir := true, steps := 0, cnt := 0,
        goal := 2 * st.params.kThr, loopRet := 22 } }
  have hres : ptmStepFlat M eS w.length s c (pow3Window s) false st.query.coin wCode.val
      (inputSymAt w ⟨ip, hip⟩) ((F.catCell wCode).map x.2) = ⟨true, nx + 1, fl⟩ := by
    have hinEq : inputSymAt w ⟨ip, hip⟩ = Turing.inputAt w ip :=
      inputSymAt_eq_inputSymbolAt w ⟨ip, hip⟩
    rw [hinEq]
    dsimp only [ptmStepFlat, F, x, wCode]
    rw [hsc]
  have hr21 := kmpsSingle_queryTail hcore (w := w) (st := st21b) (st' := st13)
    (hin := hip) (cat := cat) (fl := fl) (show 21 ≤ 21 by decide) (show 21 ≤ 24 by decide) rfl rfl
    (by
      unfold kmpsStepQueryTail
      simp only [st21b, st13, ↓reduceIte, hp.n_eq, hp.s_eq, hp.c_eq, hp.pow3_eq, hp.wCard_eq]
      dsimp only [wCode, ip, cell, tourCellAddr, tourOnCell, F, x] at hsimCat hres ⊢
      rw [hsimCat, hres]
      simp [Nat.succ_le_of_lt hlt]) hB21b hcellC rfl rfl
  have hB13 : st13.Bounded B :=
    (hB21b.with_head_mode ((by decide : 13 ≤ 64).trans h64)).with_tour
      ((Nat.succ_le_of_lt hlt).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
        (by rw [← hp.wCard_eq]; exact hp.two_wCard_le_B)))
      htsiB htrB (Nat.zero_le _) (Nat.zero_le _) hp.two_kThr_le_B ((by decide : 22 ≤ 64).trans h64)
  have hfl_on : fl = true →
      decide (wState (Fintype.card State) wCode.val ≠ 0 ∧
        1 ≤ wCatPos (Fintype.card State) w.length c wCode.val ∧
        wCatPos (Fintype.card State) w.length c wCode.val ≤ c) = true := fun hfl =>
    (ptmCatCell_isSome_eq _ _ _ _).symm.trans (ptmStepCode_flip_valid M eS (hfl ▸ hsc))
  obtain ⟨hslice1, _⟩ := flipBitList_active_slice M eS w s c st.comp.actOff cTot cat
    hlenCat hoffC wCode st.head.tgtCat fl hfl_on
  obtain ⟨sp, cnt', cat2, in2, cat2Pos, scanI2, ret2, fwd2, scanU2, hin2, hs_le, hlen2,
    hcat2, hslice2, hout2, hbr2, hreach13, hB2⟩ :=
    reaches_unwindBounded_gen hcore st13 cat1 (by rw [length_ite_flipBitList, hlenCat]) hp rfl
      (hp.wCard_eq.symm ▸ Nat.succ_le_of_lt hlt) (Nat.zero_le _)
      (by simpa only [st13, Nat.zero_add, Nat.sub_zero] using hp.two_kThr_le_B)
      hoffB hoffC hB13 hip hip hcellC hcellC
  set x1 : LocalCatForest.Vertex W c × Bool :=
    ((some ⟨nx, hlt⟩, catSlice cat1 st.comp.actOff c), true)
  set x2 := F.tourPrev^[sp] x1
  have hnode13 : nodeOf (ptmWCard k (Fintype.card State) w.length s c) (nx + 1)
      (Nat.succ_le_of_lt hlt) = some ⟨nx, hlt⟩ := by simp [nodeOf]
  have hhit_eq : (decide (valOf (LocalCatForest.tourCode x2) = 0) && x2.2 &&
      decide (cnt' = st.query.v)) = hit := by
    have hbr_eq : boundedRank F st.params.kThr x1.1 =
        if (LocalCatForest.tourCode x2).isNone && x2.2 then some cnt' else none := by
      simpa only [boundedRank, st13, st21b, queryCoinAligned, Nat.sub_zero, hnode13, x2, x1, F]
        using hbr2.symm
    have hhit_def : hit = decide (boundedRank F st.params.kThr x1.1 = some st.query.v) := by
      dsimp only [hit, ptmStepHitsRank, x, F]
      rw [hsc]; dsimp only; rw [dite_eq_left hlt, ← hslice1]
    rw [hhit_def, hbr_eq]
    cases LocalCatForest.tourCode x2 <;> cases x2.2 <;> simp [valOf]
  let st22 : KMPSState :=
    { st13 with
      head := { st13.head with
        mode := 22, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
      tour := { st13.tour with
        fwd := fwd2, node := valOf (LocalCatForest.tourCode x2), dir := x2.2, scanUp := scanU2,
        scanIdx := scanI2, ret := ret2, steps := sp, cnt := cnt' } }
  let st9 : KMPSState :=
    { st22 with
      head := { st22.head with mode := 9 },
      query := { st22.query with val := st.query.val + hit.toNat },
      tour := { st22.tour with fwd := true, goal := sp, steps := 0, loopRet := 23 } }
  have hB22 : st22.Bounded B := by
    simpa only [st22, st13, st21b, queryCoinAligned, Nat.zero_add, hnode13, x2, x1, F] using hB2
  have hr22 := kmpsSingle_queryTail_noflip hcore (w := w) (st := st22) (st' := st9)
    (hin := hin2) (cat := cat2) (show 21 ≤ 22 by decide) (show 22 ≤ 24 by decide)
    rfl rfl (by simp [kmpsStepQueryTail, st22, st9, st13, st21b, hhit_eq]) hB22 hcat2 rfl rfl
  obtain ⟨htn22, htsi22, htr22, _, htc22, _, _⟩ := hB22.tour_le
  have hB9 : st9.Bounded B :=
    ((hB22.with_head_mode ((by decide : 9 ≤ 64).trans h64)).with_query hquB hqvB
      (by cases hit <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega))
      hqsnB hqssB hcellB).with_tour htn22 htsi22 htr22 (Nat.zero_le _) htc22
      (hs_le.trans (by simpa only [st13, Nat.sub_zero] using hp.two_kThr_le_B))
      ((by decide : 23 ≤ 64).trans h64)
  obtain ⟨in3, cat3Pos, scanI3, ret3, scanU3, hin3, hcat3, hreach9, hB3⟩ :=
    reaches_tourRestore_gen hcore st9 cat1 cat2 (by rw [length_ite_flipBitList, hlenCat]) hlen2 hp
      rfl rfl rfl hoffB hoffC x2 x1 rfl rfl
      (by simpa only [st9, st22, st13, st21b, queryCoinAligned, hnode13, x2, x1, F] using hslice2)
      hout2 (F.tourNext_iterate_tourPrev sp x1) rfl hB9 hin2 rfl hcat2 rfl
  let st23 : KMPSState :=
    { st9 with
      head := { st9.head with
        mode := 23, inPos := in3, tgtIn := in3, catPos := cat3Pos, tgtCat := cat3Pos },
      tour := { st9.tour with
        node := nx + 1, dir := true, scanUp := scanU3, scanIdx := scanI3, ret := ret3,
        steps := sp } }
  have hB23 : st23.Bounded B := by
    simpa only [st23, st9, st22, st13, st21b, x1, LocalCatForest.tourCode_mk, valOf] using hB3
  obtain ⟨_, hi23, hti23, _, _⟩ := hB23.head_le
  let st24b : KMPSState :=
    { st23 with head := { st23.head with mode := 24, catPos := cell, tgtCat := cell } }
  have hB24b : st24b.Bounded B :=
    hB23.with_head ((by decide : 24 ≤ 64).trans h64) hi23 hti23 hcellB hcellB
  have hcat_unflip : (if fl then flipBitList cat1 cell else cat1) = cat := by
    cases hfl : fl
    · simp [cat1, hfl]
    · simpa only [cat1, hfl, ↓reduceIte] using flipBitList_flipBitList cat cell
  let stOut := queryCoinNextState st24b st.query.coin st.query.savedNode st.query.savedSteps
  have hr23_24 : KMPSGenReaches mach w B cTot (kmpsCfg w st23 hin3 cat1)
      (kmpsCfg w stOut ((queryCoinNextState_inPos st24b _ _ _).symm ▸ hin3) cat) := by
    simpa only [hcat_unflip] using
      reaches_seekCat_step_gen hcore (w := w) (m2 := 24) (addr := cell)
        (st := st23) (st' := stOut) (hin := hin3) (htgtIn := hin3) (cat := cat1) (fl := fl)
        (by dsimp only [st23]; decide) (by decide) ((by decide : 24 ≤ 64).trans h64)
        hB23 hcat3 hcat3 hcellC hcellB
        (((hcore.query_eq _ (show 18 ≤ 23 by decide) (show 23 ≤ 24 by decide) rfl rfl).trans
          (kmpsStepQuery_eq_queryTail M eS _ (show 21 ≤ 23 by decide))).trans
          (by simp [kmpsStepQueryTail, st23, st9, st22, st13, st21b]))
        (((hcore.query_eq _ (show 18 ≤ 24 by decide) (show 24 ≤ 24 by decide) rfl rfl).trans
          (kmpsStepQuery_eq_queryTail M eS _ (show 21 ≤ 24 by decide))).trans (by
            dsimp only [stOut]; unfold kmpsStepQueryTail queryCoinNextState
            cases hc : st.query.coin <;> simp [st24b, st23, st9, st22, st13, st21b, hc]))
        (queryCoinNextState_inPos st24b _ _ _) (queryCoinNextState_catPos st24b _ _ _)
  have hBOut : stOut.Bounded B := queryCoinNextState_bounded hB24b h64 hqsnB hqssB
  have htot :=
    (((hr21.trans
      (by simpa only [st22, st13, st21b, queryCoinAligned, Nat.zero_add, hnode13, x2, x1, F] using
        hreach13)).trans
      hr22).trans
      (by simpa only [st23, st9, st22, st13, st21b, x1, LocalCatForest.tourCode_mk, valOf] using
        hreach9)).trans hr23_24
  refine ⟨in3, cell, st24b.query, st24b.tour, hin3, hcellC, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases hc : st.query.coin <;>
    (simp only [stOut, queryCoinNextState, st24b, st23, st9, st22, st13, st21b, hc, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htot hBOut ⊢
     exact ⟨htot, hBOut⟩)

private theorem reaches_queryCoin {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (hmode : st.head.mode = 20) (hpos : 0 < st.query.savedNode)
    (hnode : st.query.savedNode ≤ st.params.wCard) (hval_le : st.query.val ≤ 1)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    let wCode : Fin W :=
      ⟨st.query.savedNode - 1, Nat.sub_one_lt_of_le hpos (le_of_le_of_eq hnode hp.wCard_eq)⟩
    let x : LocalCatForest.Vertex W c := (some wCode, catSlice cat st.comp.actOff c)
    let hit := ptmStepHitsRank M eS w s c st.params.kThr st.query.coin x st.query.v
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧
      q'.u = st.query.u ∧ q'.v = st.query.v ∧ q'.val = st.query.val + hit.toNat ∧
      q'.savedNode = st.query.savedNode ∧ q'.savedSteps = st.query.savedSteps ∧
      let st' := queryCoinNextState
        { st with
          head := { st.head with
            inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          query := q', tour := tr' }
        st.query.coin st.query.savedNode st.query.savedSteps
      let hin'' : st'.head.inPos < w.length + 2 :=
        (queryCoinNextState_inPos _ _ _ _).symm ▸ hin'
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin'' cat) ∧
        st'.Bounded B := by
  intro W wCode x hit
  have h64 : 64 ≤ B := hp.sixtyfour_le_B
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  obtain ⟨hquB, hqvB, _, hqsnB, hqssB, _⟩ := hB.query_le
  obtain ⟨hip, hipB, hcellB, hcellC, hsimCat⟩ :=
    tourCell_info_gen st cat hlenCat hp hoffB hoffC hB htgtCat wCode
  let F := ptmForest M eS w s c
  let ip := wInPos (Fintype.card State) w.length wCode.val
  let cell := tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat wCode.val
  let st21a : KMPSState :=
    { st with
      head := { st.head with
        mode := 21, inPos := st.head.tgtIn, tgtIn := ip, catPos := st.head.tgtCat, tgtCat := cell },
      query := { st.query with savedCell := cell } }
  have hB21a : st21a.Bounded B :=
    (hB.with_head ((by decide : 21 ≤ 64).trans h64) htiB hipB htcB hcellB).with_query hquB hqvB
      (by omega) hqsnB hqssB hcellB
  let st21b : KMPSState := { st21a with head := { st21a.head with inPos := ip, catPos := cell } }
  have hB21b : st21b.Bounded B := hB21a.with_head_align
  have hr_to_21b :=
    (reaches_align_query_noflip hcore hin htgtIn cat (by omega) (by omega) hB hcat htgtCat
      (by simp [kmpsStepQuery, st21a, hmode, hp.n_eq, hp.c_eq, wCode, ip, cell, tourCellAddr,
        tourOnCell])).trans
      (reaches_align_gen hcore st21a cat (by dsimp only [st21a]; decide) hB21a htgtIn hip
        htgtCat hcellC)
  by_cases hvalid : ∃ (nx : ℕ) (fl : Bool),
      nx < W ∧
      ptmStepCode M eS w.length s c (pow3Window s) false st.query.coin wCode.val
        (Turing.inputAt w ip) ((F.catCell wCode).map x.2) = some (some nx, fl)
  · rcases hvalid with ⟨nx, fl, hlt, hsc⟩
    obtain ⟨inP', catP', q', tr', hin', hcatP', hqu', hqv', hqval', hqsn', hqss', hreach', hB'⟩ :=
      reaches_queryCoin_hit hcore st st21b cat hlenCat hp hpos hnode hval_le hoffB hoffC
        hB21b hip hcellB hcellC hsimCat rfl hlt hsc
    exact ⟨inP', catP', q', tr', hin', hcatP', hqu', hqv', hqval', hqsn', hqss',
      hr_to_21b.trans hreach', hB'⟩
  · have hhit0 : hit = false := by
      dsimp only [hit, ptmStepHitsRank, x, F]
      cases hsc : ptmStepCode M eS w.length s c (pow3Window s) false st.query.coin wCode.val
          (Turing.inputAt w ip) ((F.catCell wCode).map x.2) with
      | none => rfl
      | some q0 =>
        rcases q0 with ⟨_ | nx, fl⟩
        · rfl
        · have hge : ¬ nx < W := fun hlt => hvalid ⟨nx, fl, hlt, hsc⟩
          dsimp only [W] at hge
          simp [hge]
    have hcondF :
        let p0 := st21b.params
        let w0 := st21b.query.savedNode - 1
        let cp0 := wCatPos (Fintype.card State) p0.n p0.c w0
        let onCell0 := decide (wState (Fintype.card State) w0 ≠ 0 ∧ 1 ≤ cp0 ∧ cp0 ≤ p0.c)
        let simCat0 := if onCell0 then catalyticTape cat (st21b.head.catPos : ℤ) else none
        let res0 := ptmStepFlat M eS p0.n p0.s p0.c p0.pow3 false st21b.query.coin w0
          (inputSymAt w ⟨st21b.head.inPos, hip⟩) simCat0
        (res0.ok && decide (0 < res0.nextNode) && decide (res0.nextNode ≤ p0.wCard)) = false := by
      dsimp only [st21b, st21a]
      have hinEq : inputSymAt w ⟨ip, hip⟩ = Turing.inputAt w ip :=
        inputSymAt_eq_inputSymbolAt w ⟨ip, hip⟩
      rw [hinEq, hp.n_eq, hp.s_eq, hp.c_eq, hp.pow3_eq, hp.wCard_eq]
      dsimp only [wCode, cell, tourCellAddr, tourOnCell] at hsimCat ⊢
      rw [hsimCat]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le]
      unfold ptmStepFlat
      cases hsc : ptmStepCode M eS w.length s c (pow3Window s) false st.query.coin wCode.val
          (Turing.inputAt w ip) ((F.catCell wCode).map x.2) with
      | none => simp
      | some q0 =>
        rcases q0 with ⟨_ | nx, fl⟩
        · simp
        · have hge : ¬ nx < W := fun hlt => hvalid ⟨nx, fl, hlt, hsc⟩
          right
          dsimp only [W] at hge ⊢
          omega
    obtain ⟨hmiss, hBmiss⟩ := reaches_queryCoin_miss hcore h64 st21b cat rfl rfl rfl hB21b
      hip hcellC hcondF
    have htot := hr_to_21b.trans hmiss
    refine ⟨ip, cell, st21b.query, st.tour, hip, hcellC, rfl, rfl,
      by dsimp only [st21b, st21a]; rw [hhit0]; rfl, rfl, rfl, ?_⟩
    cases hc : st.query.coin <;>
      (simp only [queryCoinNextState, st21b, st21a, hc, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] at htot hBmiss ⊢
       exact ⟨htot, hBmiss⟩)

private theorem ptmTreeMatrix_eq_zero_of_none_or_root {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w : List Bool} {s c K : ℕ} {σ : Fin c → Bool} {u v : Fin (K + 1)}
    (hrv : rankVertex (ptmForest M eS w s c) σ u.val = none ∨
      ∃ τ, rankVertex (ptmForest M eS w s c) σ u.val = some (none, τ)) :
    ptmTreeMatrix M eS w s c σ K u v = 0 := by
  simp only [ptmTreeMatrix, Matrix.of_apply]
  split_ifs with hu hv
  · rcases hrv with h | ⟨τ, h⟩ <;> simp [h, ptmStepHitsRank]
  · rcases hrv with h | ⟨τ, h⟩ <;> simp [h]
  · rfl

private theorem findRank_zero_case {W c cTot off u T cnt1 : ℕ}
    {F : LocalCatForest W c} {cat cat1 : List Bool}
    (hlenCat : cat.length = cTot) (hlen1 : cat1.length = cTot)
    (hslice1 : catSlice cat1 off c = LocalCatForest.tourTape (F.tourNext^[T]
      ((none, catSlice cat off c), true)))
    (hout1 : ∀ j < cTot, (j < off ∨ off + c ≤ j) → cat1.getD j false = cat.getD j false)
    (hltSpec : u < (F.treeFinset (catSlice cat off c)).card →
      T < 2 * (F.treeFinset (catSlice cat off c)).card ∧
        (F.tourNext^[T] ((none, catSlice cat off c), true)).2 = true ∧
        F.enterCount ((none, catSlice cat off c), true) T = u ∧ cnt1 = u)
    (hgeSpec : (F.treeFinset (catSlice cat off c)).card ≤ u →
      F.tourNext^[T] ((none, catSlice cat off c), true) = ((none, catSlice cat off c), true) ∧
        cat1 = cat)
    (hinv : ¬ (u < (F.treeFinset (catSlice cat off c)).card ∧
      (LocalCatForest.tourCode (F.tourNext^[T] ((none, catSlice cat off c), true))).isSome)) :
    let x1 := F.tourNext^[T] ((none, catSlice cat off c), true)
    LocalCatForest.tourCode x1 = none ∧ cat1 = cat ∧
      (rankVertex F (catSlice cat off c) u = none ∨
        ∃ τ, rankVertex F (catSlice cat off c) u = some (none, τ)) := by
  by_cases huIn : u < (F.treeFinset (catSlice cat off c)).card
  · obtain ⟨hTlt, hd1, hcnt1, _⟩ := hltSpec huIn
    have hxCode : LocalCatForest.tourCode (F.tourNext^[T] ((none, catSlice cat off c), true)) =
        none := Option.eq_none_iff_forall_ne_some.mpr fun a ha => hinv ⟨huIn, by simp [ha]⟩
    have hT0 : T = 0 := by
      by_contra hne
      exact F.tourNext_ne_root_true (by omega) hTlt ⟨hxCode, hd1⟩
    exact ⟨hxCode, list_eq_of_slice_and_outside hlenCat hlen1
      (by simpa only [hT0, Function.iterate_zero_apply, LocalCatForest.tourTape_mk] using hslice1)
      hout1, Or.inr ⟨_, (rankVertex_eq_some_of_tourStep F hTlt hd1 hcnt1).trans
        (congrArg some (Prod.ext hxCode rfl))⟩⟩
  · obtain ⟨hx1_eq, hcat1_eq⟩ := hgeSpec (by omega)
    exact ⟨by simp [hx1_eq], hcat1_eq, Or.inl (by simp [rankVertex, huIn])⟩

private theorem ptmTreeMatrix_eq_two_coins {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w : List Bool} {s c K u v sn1 sn2 : ℕ} {σ σ₁ : Fin c → Bool}
    {wCode : Fin (ptmWCard k (Fintype.card State) w.length s c)}
    (hu : u < K) (hv : v < K)
    (h1 : sn1 = wCode.val + 1) (h2 : sn2 = wCode.val + 1)
    (hl1 : sn1 - 1 < ptmWCard k (Fintype.card State) w.length s c)
    (hl2 : sn2 - 1 < ptmWCard k (Fintype.card State) w.length s c)
    (hrv : rankVertex (ptmForest M eS w s c) σ u = some (some wCode, σ₁)) :
    (ptmStepHitsRank M eS w s c K false (some ⟨sn1 - 1, hl1⟩, σ₁) v).toNat +
      (ptmStepHitsRank M eS w s c K true (some ⟨sn2 - 1, hl2⟩, σ₁) v).toNat =
      ptmTreeMatrix M eS w s c σ K ⟨u, Nat.lt_succ_of_lt hu⟩ ⟨v, Nat.lt_succ_of_lt hv⟩ := by
  have he1 : (⟨sn1 - 1, hl1⟩ : Fin _) = wCode := Fin.ext (by simp [h1])
  have he2 : (⟨sn2 - 1, hl2⟩ : Fin _) = wCode := Fin.ext (by simp [h2])
  simp [ptmTreeMatrix, Matrix.of_apply, hu, hv, hrv, he1, he2]

/-- **On-the-fly matrix entry oracle (`modes 18..24`) for any `IsKMPSCoreMachine`**: on any small
tree `|treeFinset σ| < K`, computes `query.val = ptmTreeMatrix M eS w s c σ K u v`, returns to
`mode = 27`, and restores the entire catalytic tape `cat` bit-for-bit. -/
theorem reaches_queryEntry_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (hmode : st.head.mode = 18)
    (hu : st.query.u ≤ st.params.kThr) (hv : st.query.v ≤ st.params.kThr)
    (hsmall : ((ptmForest M eS w s c).treeFinset (catSlice cat st.comp.actOff c)).card <
      st.params.kThr)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let σ := catSlice cat st.comp.actOff c
    let entry := ptmTreeMatrix M eS w s c σ st.params.kThr
      ⟨st.query.u, Nat.lt_succ_of_le hu⟩ ⟨st.query.v, Nat.lt_succ_of_le hv⟩
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧ q'.val = entry ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 27, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          query := q', tour := tr' }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat) ∧
        st'.Bounded B := by
  intro σ entry
  have h64 : 64 ≤ B := hp.sixtyfour_le_B
  obtain ⟨hquB, hqvB, _, hqsnB, hqssB, hqscB⟩ := hB.query_le
  obtain ⟨_, htsiB, htrB, _, _, _, _⟩ := hB.tour_le
  let F := ptmForest M eS w s c
  let q0 : KMPSQuery := { st.query with val := 0, coin := false }
  by_cases huK : st.query.u = st.params.kThr
  · exact ⟨st.head.tgtIn, st.head.tgtCat, q0, st.tour, htgtIn, htgtCat,
      by simp [q0, entry, ptmTreeMatrix, Matrix.of_apply, huK],
      reaches_align_query_noflip hcore hin htgtIn cat (by omega) (by omega) hB hcat htgtCat
        (by simp [kmpsStepQuery, q0, hmode, huK]),
      (hB.with_head_align.with_head_mode (by omega)).with_query hquB hqvB (Nat.zero_le _) hqsnB
        hqssB hqscB⟩
  have huLt : st.query.u < st.params.kThr := Nat.lt_of_le_of_ne hu huK
  let tr0 : KMPSTour := { st.tour with
    fwd := true, node := 0, dir := true, steps := 0, cnt := 0, goal := st.query.u, loopRet := 19 }
  let st11 := queryStage st 11 st.head.tgtIn st.head.tgtCat q0 tr0
  have hr18 := reaches_align_query_noflip hcore (st' := st11) hin htgtIn cat (by omega) (by omega)
    hB hcat htgtCat (by simp [kmpsStepQuery, st11, q0, tr0, hmode, huK])
  obtain ⟨T, cnt1, cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, _, hlen1, hcat1,
    hslice1, hout1, hltSpec, hgeSpec, hreach11, hB1⟩ :=
    reaches_findRank_gen hcore st11 cat hlenCat hp rfl rfl rfl rfl rfl rfl hu (Or.inr hsmall)
      hoffB hoffC (((hB.with_head_align.with_head_mode (by omega)).with_query hquB hqvB
        (Nat.zero_le _) hqsnB hqssB hqscB).with_tour (Nat.zero_le _) htsiB htrB (Nat.zero_le _)
        (Nat.zero_le _) hquB (by omega)) htgtIn htgtIn htgtCat htgtCat
  set x1 := F.tourNext^[T] ((none, σ), true)
  let tr1 : KMPSTour := { tr0 with
    node := valOf (LocalCatForest.tourCode x1), dir := x1.2, scanUp := scanU1, scanIdx := scanI1,
    ret := ret1, steps := T, cnt := cnt1 }
  let st19 := queryStage st 19 in1 cat1Pos q0 tr1
  have hr_to_19 := hr18.trans hreach11
  by_cases hvalid : st.query.u < (F.treeFinset σ).card ∧ (LocalCatForest.tourCode x1).isSome
  · obtain ⟨wCode, hxCode⟩ := Option.isSome_iff_exists.mp hvalid.2
    obtain ⟨hTlt, hd1, hcnt1, hcntEq⟩ := hltSpec hvalid.1
    have hrv : rankVertex (ptmForest M eS w s c) σ st.query.u = some x1.1 :=
      rankVertex_eq_some_of_tourStep F hTlt hd1 hcnt1
    obtain ⟨htn1, htsi1, htr1, hts1, htc1, _, _⟩ := hB1.tour_le
    have htnW : wCode.val + 1 ≤ B := by simpa only [st19, tr1, hxCode, valOf] using htn1
    let wb (tr : KMPSTour) := walkBackTour tr (wCode.val + 1) T
    suffices hto9 : ∃ (inW catW : ℕ) (qW : KMPSQuery) (trW : KMPSTour) (hinW : inW < w.length + 2),
        catW ≤ cTot ∧ qW.val = entry ∧
        let st9 := queryStage st 9 inW catW qW (wb trW)
        KMPSGenReaches mach w B cTot (kmpsCfg w st19 hin1 cat1) (kmpsCfg w st9 hinW cat1) ∧
          st9.Bounded B by
      obtain ⟨inW, catW, qW, trW, hinW, hcatW, hqval, hrW, hB9⟩ := hto9
      obtain ⟨in4, cat4Pos, _, _, _, hin4, hcat4, hreach9, hB4⟩ :=
        reaches_tourRestore_gen hcore (queryStage st 9 inW catW qW (wb trW)) cat cat1 hlenCat hlen1
          hp rfl rfl rfl hoffB hoffC x1 ((none, σ), true) (by simp [wb, hxCode, valOf]) hd1.symm
          hslice1 hout1 (F.tourPrev_iterate_tourNext T _) rfl hB9 hinW rfl hcatW rfl
      exact ⟨in4, cat4Pos, qW, _, hin4, hcat4, hqval, (hr_to_19.trans hrW).trans hreach9, hB4⟩
    by_cases hvK : st.query.v = st.params.kThr
    · let accVal := if wState (Fintype.card State) wCode.val = 0 ∧
          wOut (Fintype.card State) wCode.val = 1 then 1 else 0
      exact ⟨in1, cat1Pos, { q0 with val := accVal }, tr1, hin1, hcat1,
        by simp [entry, ptmTreeMatrix, Matrix.of_apply, huLt, hrv,
          show x1.1 = (some wCode, LocalCatForest.tourTape x1) from Prod.ext hxCode rfl, hvK,
          accVal],
        kmpsSingle_query_noflip hcore (st := st19)
          (st' := queryStage st 9 in1 cat1Pos { q0 with val := accVal } (wb tr1)) hin1 cat1 hB1
          hcat1 (by simp [kmpsStepQuery, st19, st11, q0, tr1, tr0, wb, hcntEq, hxCode, hd1, valOf,
            hvK, accVal]),
        ((hB1.with_head_mode (by omega)).with_query hquB hqvB (by grind) hqsnB hqssB
          hqscB).with_tour htnW htsi1 htr1 (Nat.zero_le _) htc1 hts1 (by omega)⟩
    · have hvLt : st.query.v < st.params.kThr := Nat.lt_of_le_of_ne hv hvK
      let q20 : KMPSQuery := { q0 with savedNode := wCode.val + 1, savedSteps := T }
      let st20 := queryStage st 20 in1 cat1Pos q20 tr1
      have hr19 := kmpsSingle_query_noflip hcore (st := st19) (st' := st20) hin1 cat1 hB1 hcat1
        (by simp [kmpsStepQuery, st19, st11, st20, q20, q0, tr1, tr0, hcntEq, hxCode, valOf, hvK])
      obtain ⟨in2, cat2Pos, q2, tr2, hin2, hcat2, _, hqv2, hqval2, hqsn2, hqss2, hrC0, hBC0⟩ :=
        reaches_queryCoin hcore st20 cat1 hlen1 hp rfl (Nat.succ_pos _)
          (hp.wCard_eq.symm ▸ wCode.isLt) (Nat.zero_le _) hoffB hoffC
          ((hB1.with_head_mode (by omega)).with_query hquB hqvB (Nat.zero_le _) htnW hts1 hqscB)
          hin1 hin1 hcat1 hcat1
      let st20b := queryStage st 20 in2 cat2Pos { q2 with coin := true } tr2
      obtain ⟨in3, cat3Pos, q3, tr3, hin3, hcat3, _, _, hqval3, _, _, hrC1, hBC1⟩ :=
        reaches_queryCoin hcore st20b cat1 hlen1 hp rfl (hqsn2.symm ▸ Nat.succ_pos _)
          (by simpa only [st20b, st20, q20, hqsn2, hp.wCard_eq] using Nat.succ_le_of_lt wCode.isLt)
          (by
            rw [hqval2]
            cases ptmStepHitsRank M eS w s c st.params.kThr false _ _ <;> simp [st20, q20, q0])
          hoffB hoffC (by simpa only [st20, q20, q0, queryCoinNextState_false] using hBC0)
          hin2 hin2 hcat2 hcat2
      exact ⟨in3, cat3Pos, q3, tr3, hin3, hcat3,
        by
          rw [hqval3, show st20b.query.v = q2.v from rfl, hqv2, hqval2,
            show st20.query.val = 0 from rfl, Nat.zero_add]
          exact ptmTreeMatrix_eq_two_coins huLt hvLt rfl hqsn2 _ _
            (hrv.trans (congrArg some (Prod.ext hxCode hslice1.symm))),
        (hr19.trans (by simpa only [st20, q20, q0, queryCoinNextState_false] using hrC0)).trans
          (by simpa only [st20b, st20, q20, queryCoinNextState_true, hqsn2, hqss2] using hrC1),
        by simpa only [st20b, st20, q20, queryCoinNextState_true, hqsn2, hqss2] using hBC1⟩
  · obtain ⟨(hn : LocalCatForest.tourCode x1 = none), hcat1_eq, hrv0⟩ :=
      findRank_zero_case hlenCat hlen1 hslice1 hout1 hltSpec hgeSpec hvalid
    exact ⟨in1, cat1Pos, q0, tr1, hin1, hcat1, (ptmTreeMatrix_eq_zero_of_none_or_root hrv0).symm,
      by simpa only [hcat1_eq] using hr_to_19.trans (kmpsSingle_query_noflip hcore (st := st19)
        (st' := queryStage st 27 in1 cat1Pos q0 tr1) hin1 cat1 hB1 hcat1
        (by by_cases hne : cnt1 ≠ st.query.u <;>
          simp [kmpsStepQuery, st19, q0, tr1, tr0, hne, hn, valOf])),
      hB1.with_head_mode (by omega)⟩

/-- **On-the-fly matrix entry oracle (`modes 18..24`)**: on any small tree `|treeFinset σ| < K`,
computes `query.val = ptmTreeMatrix M eS w s c σ K u v`, returns to `mode = 27`, and restores
the entire catalytic tape `cat` bit-for-bit. -/
theorem reaches_queryEntry {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 18)
    (hu : st.query.u ≤ st.params.kThr) (hv : st.query.v ≤ st.params.kThr)
    (hsmall : ((ptmForest M eS w st.params.s st.params.c).treeFinset
      (catSlice cat st.comp.actOff st.params.c)).card < st.params.kThr)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let entry := ptmTreeMatrix M eS w p.s p.c σ p.kThr
      ⟨st.query.u, Nat.lt_succ_of_le (le_of_le_of_eq hu (congrArg KMPSParams.kThr hp))⟩
      ⟨st.query.v, Nat.lt_succ_of_le (le_of_le_of_eq hv (congrArg KMPSParams.kThr hp))⟩
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧ q'.val = entry ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 27, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          query := q', tour := tr' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat) ∧
        st'.Bounded B := by
  obtain ⟨_, _, _, hcNeedB, _⟩ := kmpsParams_bounds M eS dM pM w
  have hoff' : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤
      kmpsCNeed k (Fintype.card State) dM pM w.length := congrArg KMPSParams.c hp ▸ hoff
  have hkEq : st.params.kThr = (kmpsParams M eS dM pM w).kThr := congrArg KMPSParams.kThr hp
  have hsm' : ((ptmForest M eS w (kmpsParams M eS dM pM w).s
      (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card < st.params.kThr := by
    have h0 : ((ptmForest M eS w (kmpsParams M eS dM pM w).s
        (kmpsParams M eS dM pM w).c).treeFinset
        (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
        (kmpsParams M eS dM pM w).kThr := by
      rw [hp] at hsmall
      exact hsmall
    rwa [hkEq]
  have hpOk : KMPSCoreParamsOk M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c
      st.params (kmpsRegBound k (Fintype.card State) dM pM w.length) := by
    rw [hp]
    exact kmpsCoreParamsOk_kmpsParams M eS dM pM w
  obtain ⟨inP', catP', q', tr', hin', hcat', hqval, hreach, hB'⟩ :=
    reaches_queryEntry_gen (isKMPSCoreMachine_kmpsStepMachine M eS dM pM) st cat hlenCat
      hpOk hmode hu hv hsm'
      (hoff'.trans hcNeedB) (hoff'.trans hcTot) hB hin htgtIn hcat htgtCat
  refine ⟨inP', catP', q', tr', hin', hcat', ?_, hreach, hB'⟩
  have hmatCongr : ∀ (K₁ K₂ : ℕ) (hK : K₁ = K₂) (hu₁ : st.query.u ≤ K₁) (hv₁ : st.query.v ≤ K₁)
      (hu₂ : st.query.u ≤ K₂) (hv₂ : st.query.v ≤ K₂),
      ptmTreeMatrix M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c
        (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c) K₁
        ⟨st.query.u, Nat.lt_succ_of_le hu₁⟩ ⟨st.query.v, Nat.lt_succ_of_le hv₁⟩ =
      ptmTreeMatrix M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c
        (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c) K₂
        ⟨st.query.u, Nat.lt_succ_of_le hu₂⟩ ⟨st.query.v, Nat.lt_succ_of_le hv₂⟩ := by
    rintro _ _ rfl _ _ _ _; rfl
  exact hqval.trans (hmatCongr _ _ hkEq hu hv (le_of_le_of_eq hu hkEq) (le_of_le_of_eq hv hkEq))

end Cslib.Complexity.CatalyticStep
