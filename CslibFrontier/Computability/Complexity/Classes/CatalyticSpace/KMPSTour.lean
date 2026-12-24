/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSReach

/-!
# Macro-step reachability for the KMPS reversible Euler-tour phase (`modes 5..13`)

Establishes compositional `KMPSGenReaches` (and `KMPSReaches`) theorems for the global reversible
Euler tour and its four bounded-loop drivers (`kmpsStepTour`, `kmpsStepTourLoops`, modes `5..13`)
for any machine satisfying `IsKMPSCoreMachine` and arbitrary `(s, c)` satisfying
`KMPSCoreParamsOk`:

- Single reversible Euler-tour step (`modes 5..8`) unifying upward/downward child scans and
  parent-and-sibling transitions.
- Fixed-length walk (`reaches_tourWalkN_gen` / `reaches_tourWalkN`, mode `9`).
- Tree-size test (`reaches_sizeTest_gen` / `reaches_sizeTest`, mode `10`).
- Pre-order discovery-rank finder (`reaches_findRank_gen` / `reaches_findRank`, modes `11..12`).
- Bounded backward unwind (`reaches_unwindBounded_gen` / `reaches_unwindBounded`, mode `13`).

Also provides the shared forest-cell helpers (`tourCell_info_gen`, `tourCell_info`,
`flipBitList_active_slice`, `tourState_eta`) reused by `KMPSQuery.lean`.

## Main results

* `Cslib.Complexity.CatalyticStep.reaches_tourWalkN_gen`,
  `Cslib.Complexity.CatalyticStep.reaches_tourWalkN`: exact `goal - steps`-step tour walk.
* `Cslib.Complexity.CatalyticStep.reaches_sizeTest_gen`,
  `Cslib.Complexity.CatalyticStep.reaches_sizeTest`: bounded tree-size test restoring `cat` on
  small trees.
* `Cslib.Complexity.CatalyticStep.reaches_findRank_gen`,
  `Cslib.Complexity.CatalyticStep.reaches_findRank`: discovery-rank locator (`modes 11..12`).
* `Cslib.Complexity.CatalyticStep.reaches_unwindBounded_gen`,
  `Cslib.Complexity.CatalyticStep.reaches_unwindBounded`: exact tracking of `boundedRankAux`.
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Shared forest-cell, tour-state eta, and aligned-step helpers -/

/-- Reconstruct a `LocalCatForest` tour state `x` from its encoded `node`, `catSlice`, and `dir`. -/
theorem tourState_eta {W c : ℕ} {x : LocalCatForest.Vertex W c × Bool} {n : ℕ}
    (hn : n ≤ W) (hnd : n = valOf (LocalCatForest.tourCode x))
    {cat : List Bool} {off : ℕ} (hslice : catSlice cat off c = LocalCatForest.tourTape x)
    {d : Bool} (hd : d = x.2) :
    ((nodeOf W n hn, catSlice cat off c), d) = x := by
  rcases x with ⟨⟨c0, τ0⟩, d0⟩
  obtain ⟨rfl, rfl, rfl⟩ : n = valOf c0 ∧ catSlice cat off c = τ0 ∧ d = d0 := ⟨hnd, hslice, hd⟩
  exact Prod.ext (Prod.ext (nodeOf_valOf c0) rfl) rfl

private theorem catSlice_flipBitList_inside {cat : List Bool} {off c : ℕ} {j : Fin c}
    (hbound : off + c ≤ cat.length) :
    catSlice (flipBitList cat (off + j.val)) off c =
      flipBitAt (catSlice cat off c) (some j) := by
  funext i
  simp only [catSlice, flipBitAt, getD_flipBitList (show off + j.val < cat.length by omega)]
  by_cases hi : i = j
  · simp [hi]
  · rw [ite_eq_right (show ¬(off + i.val = off + j.val) from fun h => hi (Fin.ext (by omega))),
      Function.update_of_ne hi]
    rfl

private theorem ptmForest_catCell_onCell {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ)
    (v : Fin (ptmWCard k (Fintype.card State) w.length s c)) (σ : Fin c → Bool) :
    ((ptmForest M eS w s c).catCell v).isSome =
      decide (wState (Fintype.card State) v.val ≠ 0 ∧
        1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
        wCatPos (Fintype.card State) w.length c v.val ≤ c) ∧
    (((ptmForest M eS w s c).catCell v).map σ =
      if h : decide (wState (Fintype.card State) v.val ≠ 0 ∧
          1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
          wCatPos (Fintype.card State) w.length c v.val ≤ c) = true then
        some (σ ⟨wCatPos (Fintype.card State) w.length c v.val - 1, by
          simp only [decide_eq_true_eq] at h
          omega⟩)
      else none) := by
  dsimp only [ptmForest, ptmCatCell]
  by_cases hst : wState (Fintype.card State) v.val = 0
  · simp [hst]
  · by_cases hrg : 1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
        wCatPos (Fintype.card State) w.length c v.val ≤ c <;> simp [hst, hrg]

private theorem simCat_eq_catCell_map {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c actOff cTot : ℕ) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hoff : actOff + c ≤ cTot)
    (v : Fin (ptmWCard k (Fintype.card State) w.length s c)) (tcFallback : ℕ) :
    let F := ptmForest M eS w s c
    let cp := wCatPos (Fintype.card State) w.length c v.val
    let onCell := decide (wState (Fintype.card State) v.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ c)
    let tc := if onCell then actOff + (cp - 1) else tcFallback
    (if onCell then catalyticTape cat (tc : ℤ) else none) =
      (F.catCell v).map (catSlice cat actOff c) := by
  intro F cp onCell tc
  rw [(ptmForest_catCell_onCell M eS w s c v (catSlice cat actOff c)).2]
  dsimp only [tc, onCell, cp]
  split_ifs with hon
  · simp only [decide_eq_true_eq] at hon
    exact catalyticTape_at_nat (by omega)
  · rfl

/-- Flipping the simulated catalytic cell of `v` updates `catSlice cat actOff c` via `flipBitAt`
and leaves all bits outside `[actOff, actOff + c)` unchanged. -/
theorem flipBitList_active_slice {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c actOff cTot : ℕ) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hoff : actOff + c ≤ cTot)
    (v : Fin (ptmWCard k (Fintype.card State) w.length s c)) (tcFallback : ℕ) (fl : Bool)
    (hfl_on : fl = true →
      decide (wState (Fintype.card State) v.val ≠ 0 ∧
        1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
        wCatPos (Fintype.card State) w.length c v.val ≤ c) = true) :
    let F := ptmForest M eS w s c
    let cp := wCatPos (Fintype.card State) w.length c v.val
    let onCell := decide (wState (Fintype.card State) v.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ c)
    let tc := if onCell then actOff + (cp - 1) else tcFallback
    let cat' := if fl then flipBitList cat tc else cat
    catSlice cat' actOff c =
      (if fl then flipBitAt (catSlice cat actOff c) (F.catCell v) else catSlice cat actOff c) ∧
    (∀ j < cTot, (j < actOff ∨ actOff + c ≤ j) → cat'.getD j false = cat.getD j false) := by
  intro F cp onCell tc cat'
  cases hfl : fl
  · simp [cat', hfl]
  · have hon : wState (Fintype.card State) v.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ c :=
      of_decide_eq_true (hfl_on hfl)
    have hcc : F.catCell v = some ⟨cp - 1, by omega⟩ := by
      simp [F, ptmForest, ptmCatCell, cp, hon.1, hon.2.1, hon.2.2]
    simp only [cat', tc, onCell, cp, hfl, hfl_on hfl, ↓reduceIte, hcc]
    exact ⟨catSlice_flipBitList_inside (j := ⟨cp - 1, by omega⟩) (by omega), fun j hj hout => by
      rw [getD_flipBitList (by omega)]
      exact ite_eq_right (by omega)⟩

private theorem tourCell_bounds {cardS n c actOff cTot B wVal fallback : ℕ}
    (hn2B : n + 2 ≤ B) (hoffB : actOff + c ≤ B) (hoffC : actOff + c ≤ cTot)
    (hfbB : fallback ≤ B) (hfbC : fallback ≤ cTot) :
    let ip := wInPos cardS n wVal
    let cp := wCatPos cardS n c wVal
    let onCell := decide (wState cardS wVal ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ c)
    let tc := if onCell then actOff + (cp - 1) else fallback
    ip < n + 2 ∧ ip ≤ B ∧ tc ≤ B ∧ tc ≤ cTot := by
  intro ip cp onCell tc
  refine ⟨Nat.mod_lt _ (by omega), le_trans (Nat.le_of_lt (Nat.mod_lt _ (by omega))) hn2B, ?_⟩
  dsimp only [tc]
  split_ifs with h
  · have := of_decide_eq_true h
    exact ⟨by omega, by omega⟩
  · exact ⟨hfbB, hfbC⟩

/-- Whether vertex code `wVal` has its catalytic head on a live catalytic cell. -/
abbrev tourOnCell (cardState n c wVal : ℕ) : Bool :=
  decide (wState cardState wVal ≠ 0 ∧ 1 ≤ wCatPos cardState n c wVal ∧
    wCatPos cardState n c wVal ≤ c)

/-- Catalytic target cell for vertex code `wVal`, falling back to `fallback` off-tape. -/
abbrev tourCellAddr (cardState n c actOff fallback wVal : ℕ) : ℕ :=
  if tourOnCell cardState n c wVal then actOff + (wCatPos cardState n c wVal - 1) else fallback

/-- Bundled forest-cell target bounds and simulated catalytic symbol equation for a vertex
`wCode : Fin W` under arbitrary `KMPSCoreParamsOk M eS w s c st.params B`. -/
theorem tourCell_info_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB : st.Bounded B) (htgtCat : st.head.tgtCat ≤ cTot)
    (wCode : Fin (ptmWCard k (Fintype.card State) w.length s c)) :
    let ip := wInPos (Fintype.card State) w.length wCode.val
    let cp := wCatPos (Fintype.card State) w.length c wCode.val
    let onCell := decide (wState (Fintype.card State) wCode.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ c)
    let tc := if onCell then st.comp.actOff + (cp - 1) else st.head.tgtCat
    ip < w.length + 2 ∧ ip ≤ B ∧ tc ≤ B ∧ tc ≤ cTot ∧
    (if onCell then catalyticTape cat (tc : ℤ) else none) =
      ((ptmForest M eS w s c).catCell wCode).map (catSlice cat st.comp.actOff c) := by
  intro ip cp onCell tc
  obtain ⟨hip, hipB, htcB, htcC⟩ :=
    tourCell_bounds (cardS := Fintype.card State) (n := w.length) (c := c)
      (actOff := st.comp.actOff) (cTot := cTot) (B := B) (wVal := wCode.val)
      (fallback := st.head.tgtCat) hp.n_add_two_le_B hoffB hoffC hB.head_le.2.2.2.2 htgtCat
  exact ⟨hip, hipB, htcB, htcC,
    simCat_eq_catCell_map M eS w s c st.comp.actOff cTot cat hlenCat hoffC wCode st.head.tgtCat⟩

/-- Bundle `KMPSCoreParamsOk` and active-offset bounds for `st.params = kmpsParams ...`. -/
private theorem kmpsParams_core_off {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    {st : KMPSState} (hp : st.params = kmpsParams M eS dM pM w)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    KMPSCoreParamsOk M eS w p.s p.c st.params B ∧
      st.comp.actOff + p.c ≤ B ∧ st.comp.actOff + p.c ≤ cTot := by
  obtain ⟨_, _, _, hcNeedB, _⟩ := kmpsParams_bounds M eS dM pM w
  have hoff' : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤
      kmpsCNeed k (Fintype.card State) dM pM w.length := congrArg KMPSParams.c hp ▸ hoff
  exact ⟨hp ▸ kmpsCoreParamsOk_kmpsParams M eS dM pM w, hoff'.trans hcNeedB, hoff'.trans hcTot⟩

/-- Bundled forest-cell target bounds and simulated catalytic symbol equation for a vertex
`wCode : Fin W` under `st.params = kmpsParams M eS dM pM w`. -/
theorem tourCell_info {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (htgtCat : st.head.tgtCat ≤ cTot)
    (wCode : Fin (ptmWCard k (Fintype.card State) w.length
      (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c)) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let ip := wInPos (Fintype.card State) p.n wCode.val
    let cp := wCatPos (Fintype.card State) p.n p.c wCode.val
    let onCell := decide (wState (Fintype.card State) wCode.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
    let tc := if onCell then st.comp.actOff + (cp - 1) else st.head.tgtCat
    ip < w.length + 2 ∧ ip ≤ B ∧ tc ≤ B ∧ tc ≤ cTot ∧
    (if onCell then catalyticTape cat (tc : ℤ) else none) =
      ((ptmForest M eS w p.s p.c).catCell wCode).map (catSlice cat st.comp.actOff p.c) := by
  obtain ⟨hpOk, hoffB, hoffC⟩ := kmpsParams_core_off M eS dM pM hcTot hp hoff
  simpa only [kmpsParams_n_eq] using
    tourCell_info_gen st cat hlenCat hpOk hoffB hoffC hB htgtCat wCode

private theorem kmpsStepTour_eq_tourLoops {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (x : StepInput KMPSState) (h1 : 9 ≤ x.state.head.mode) :
    kmpsStepTour M eS x = kmpsStepTourLoops x := by
  unfold kmpsStepTour
  simp only [show x.state.head.mode ≠ 5 by omega, show x.state.head.mode ≠ 6 by omega,
    show x.state.head.mode ≠ 7 by omega, show x.state.head.mode ≠ 8 by omega, ↓reduceIte]

private theorem reaches_align_tour {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {B cTot : ℕ} {st st' : KMPSState}
    {hin : st.head.inPos < w.length + 2} {htgtIn : st.head.tgtIn < w.length + 2}
    {cat : List Bool} {fl : Bool}
    (h1 : 5 ≤ st.head.mode) (h2 : st.head.mode ≤ 13) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepTour M eS
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay fl .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w st' (hin' ▸ htgtIn) (if fl then flipBitList cat st.head.tgtCat else cat)) :=
  reaches_align_step_gen hcore (by omega) hB hcat htgtCat
    ((hcore.tour_eq _ h1 h2 rfl rfl).trans hstep) hin' hcat'

private theorem reaches_align_tour_noflip {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {B cTot : ℕ} {st st' : KMPSState}
    {hin : st.head.inPos < w.length + 2} {htgtIn : st.head.tgtIn < w.length + 2}
    {cat : List Bool}
    (h1 : 5 ≤ st.head.mode) (h2 : st.head.mode ≤ 13) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepTour M eS
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ htgtIn) cat) :=
  reaches_align_tour hcore h1 h2 hB hcat htgtCat hstep hin' hcat'

private theorem reaches_align_tourLoops {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {B cTot : ℕ} {st st' : KMPSState}
    {hin : st.head.inPos < w.length + 2} {htgtIn : st.head.tgtIn < w.length + 2}
    {cat : List Bool}
    (h1 : 9 ≤ st.head.mode) (h2 : st.head.mode ≤ 13) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepTourLoops
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ htgtIn) cat) :=
  reaches_align_noflip_gen hcore (by omega) hB hcat htgtCat
    (((hcore.tour_eq _ (le_trans (by decide) h1) h2 rfl rfl).trans
      (kmpsStepTour_eq_tourLoops M eS _ h1)).trans hstep) hin' hcat'

private theorem kmpsSingle_tourLoops {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {B cTot : ℕ} {st st' : KMPSState}
    {hin : st.head.inPos < w.length + 2} {cat : List Bool}
    (h1 : 9 ≤ st.head.mode) (h2 : st.head.mode ≤ 13)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepTourLoops
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ hin) cat) :=
  kmpsSingle_noflip_gen mach
    (((hcore.tour_eq _ (le_trans (by decide) h1) h2 hi hc).trans
      (kmpsStepTour_eq_tourLoops M eS _ h1)).trans hstep) hB hcat hin' hcat'

private theorem ptmStepFlat_forest_spec {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ)
    (v : Fin (ptmWCard k (Fintype.card State) w.length s c))
    (hip : wInPos (Fintype.card State) w.length v.val < w.length + 2) (sym : Option Bool) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    match (ptmForest M eS w s c).step v sym with
    | none =>
      ((ptmStepFlat M eS w.length s c (pow3Window s) true false v.val
          (inputSymAt w ⟨wInPos (Fintype.card State) w.length v.val, hip⟩) sym).ok &&
        decide ((ptmStepFlat M eS w.length s c (pow3Window s) true false v.val
          (inputSymAt w ⟨wInPos (Fintype.card State) w.length v.val, hip⟩) sym).nextNode ≤ W)) =
        false
    | some (nx, fl) =>
      ptmStepFlat M eS w.length s c (pow3Window s) true false v.val
          (inputSymAt w ⟨wInPos (Fintype.card State) w.length v.val, hip⟩) sym =
        ⟨true, valOf nx, fl⟩ ∧
      (ptmStepFlat M eS w.length s c (pow3Window s) true false v.val
          (inputSymAt w ⟨wInPos (Fintype.card State) w.length v.val, hip⟩) sym).nextNode ≤ W := by
  intro W
  have hinEq : inputSymAt w ⟨wInPos (Fintype.card State) w.length v.val, hip⟩ =
      Turing.inputAt w (wInPos (Fintype.card State) w.length v.val) :=
    inputSymAt_eq_inputSymbolAt w _
  rw [hinEq]
  unfold ptmForest ptmStepFlat
  dsimp only
  rcases ptmStepCode M eS w.length s c (pow3Window s) true false v.val
      (Turing.inputAt w (wInPos (Fintype.card State) w.length v.val)) sym with _ | ⟨_ | nx, fl⟩
  · rfl
  · simp [valOf]
  · by_cases hlt : nx < ptmWCard k (Fintype.card State) w.length s c <;> simp [hlt, valOf, W]

/-! ### Unified child-scan loop (`modes 7..8`) and single Euler-tour step (`modes 5..8`) -/

/-- Pure combinatorial bridge between the flattened step test in `kmpsStepTour` (`mode 8`) and
`ptmForest.isChild`. -/
private theorem isChild_eq_ptmStepFlat {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ) (σ : Fin c → Bool)
    {node : ℕ} (hnode : node ≤ ptmWCard k (Fintype.card State) w.length s c)
    (curIdx : Fin (2 * ptmWCard k (Fintype.card State) w.length s c))
    (hip : wInPos (Fintype.card State) w.length (curIdx.val / 2) < w.length + 2) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    let F := ptmForest M eS w s c
    let wCode : Fin W := ⟨curIdx.val / 2, Nat.div_lt_of_lt_mul curIdx.isLt⟩
    let fl := decide (curIdx.val % 2 = 1)
    let onCell := tourOnCell (Fintype.card State) w.length c wCode.val
    let r := ptmStepFlat M eS w.length s c (pow3Window s) true false wCode.val
      (inputSymAt w ⟨wInPos (Fintype.card State) w.length wCode.val, hip⟩)
      (((F.catCell wCode).map σ).map fun b => b ^^ fl)
    (!(fl && !onCell) && r.ok && decide (r.nextNode = node) && decide (r.flip = fl)) =
      F.isChild (nodeOf W node hnode, σ) curIdx := by
  intro W F wCode fl onCell r
  have hresSpec := ptmStepFlat_forest_spec M eS w s c wCode hip
    (((F.catCell wCode).map σ).map fun b => b ^^ fl)
  dsimp only [LocalCatForest.isChild]
  rw [show (⟨curIdx.val / 2, Nat.div_lt_of_lt_mul curIdx.isLt⟩ : Fin W) = wCode from rfl,
    (ptmForest_catCell_onCell M eS w s c wCode σ).1,
    show decide (curIdx.val % 2 = 1) = fl from rfl]
  change (!(fl && !onCell) && r.ok && decide (r.nextNode = node) && decide (r.flip = fl)) =
    if (fl && !onCell) = true then false else _
  by_cases hbad : (fl && !onCell) = true
  · simp [hbad]
  · simp only [Bool.not_eq_true] at hbad
    simp only [hbad, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    rcases hst : F.step wCode (((F.catCell wCode).map σ).map fun b => b ^^ fl) with _ | ⟨nx, fl'⟩
    · rw [hst] at hresSpec
      change (r.ok && decide (r.nextNode ≤ W)) = false at hresSpec
      rcases Bool.and_eq_false_iff.mp hresSpec with hf | hgt
      · simp [hf]
      · simp only [decide_eq_false_iff_not] at hgt
        simp [show r.nextNode ≠ node by omega]
    · rw [hst] at hresSpec
      simp [show r = ⟨true, valOf nx, fl'⟩ from hresSpec.1, fl,
        show (valOf nx = node) ↔ (nx = nodeOf W node hnode) from
          ⟨fun heq => heq ▸ (nodeOf_valOf nx).symm, fun heq => heq ▸ valOf_nodeOf hnode⟩]

/-- Active-guard equivalence for `kmpsStepTour` mode 7 (`scanUp`/`scanIdx` vs remaining count). -/
private theorem tourScan_active_eq (scanUp : Bool) (scanIdx W : ℕ) :
    ((scanUp && decide (scanIdx < 2 * W)) || (!scanUp && decide (0 < scanIdx))) =
      decide (0 < if scanUp then 2 * W - scanIdx else scanIdx) := by
  cases scanUp <;> simp

/-- Update head (`mode`, aligned `inPos`/`catPos`) and `tour` on a `KMPSState`. -/
private abbrev tourStage (st : KMPSState) (mode inP catP : ℕ) (tr : KMPSTour) : KMPSState :=
  { st with
    head := { st.head with
      mode := mode, inPos := inP, tgtIn := inP, catPos := catP, tgtCat := catP },
    tour := tr }

/-- Shared two-stage cell seek-and-execute step (`st → mode mSeek → st'`) used by both
`reaches_tourScan_step` (`mode 7 → 8`) and `reaches_tourStep_parent` (`mode 5 → 6`). -/
private theorem reaches_tourSeekCell {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot mSeek : ℕ}
    (st st' : KMPSState) (cat : List Bool) (fl : Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (wCode : Fin (ptmWCard k (Fintype.card State) w.length s c))
    (hm1 : 5 ≤ st.head.mode ∧ st.head.mode ≤ 8) (hm2 : 5 ≤ mSeek ∧ mSeek ≤ 8)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB : st.Bounded B) (hin : st.head.inPos < w.length + 2)
    (htgtIn : st.head.tgtIn < w.length + 2) (hcat : st.head.catPos ≤ cTot)
    (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep1 :
      let ip := wInPos (Fintype.card State) w.length wCode.val
      let tc := tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat wCode.val
      kmpsStepTour M eS
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont { st with head := { st.head with
        mode := mSeek, inPos := st.head.tgtIn, tgtIn := ip, catPos := st.head.tgtCat,
        tgtCat := tc } } .stay false .stay)
    (hstep2 :
      let ip := wInPos (Fintype.card State) w.length wCode.val
      let tc := tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat wCode.val
      ∀ (hip : ip < w.length + 2),
        ((if tourOnCell (Fintype.card State) w.length c wCode.val then
            catalyticTape cat (tc : ℤ) else none) =
          ((ptmForest M eS w s c).catCell wCode).map (catSlice cat st.comp.actOff c)) →
        kmpsStepTour M eS
          ⟨tourStage st mSeek ip tc st.tour, inputSymAt w ⟨ip, hip⟩, catalyticTape cat (tc : ℤ)⟩ =
        .cont st' .stay fl .stay)
    (hin' : st'.head.inPos = wInPos (Fintype.card State) w.length wCode.val)
    (hcat' : st'.head.catPos =
      tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat wCode.val) :
    let ip := wInPos (Fintype.card State) w.length wCode.val
    let tc := tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat wCode.val
    ∃ (hip : ip < w.length + 2), ip ≤ B ∧ tc ≤ B ∧ tc ≤ cTot ∧
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat)
        (kmpsCfg w st' (hin'.symm ▸ hip) (if fl then flipBitList cat tc else cat)) := by
  intro ip tc
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  obtain ⟨hip, hipB, htcB', htcC, hsimCat⟩ :=
    tourCell_info_gen st cat hlenCat hp hoffB hoffC hB htgtCat wCode
  exact ⟨hip, hipB, htcB', htcC,
    (reaches_align_tour_noflip hcore (w := w) (st := st) (hin := hin) (htgtIn := htgtIn)
      (cat := cat) hm1.1 (hm1.2.trans (by decide)) hB hcat htgtCat hstep1 rfl rfl).trans
    (reaches_align_tour hcore (w := w) (st' := st') (hin := htgtIn) (htgtIn := hip)
      (cat := cat) (fl := fl) hm2.1 (hm2.2.trans (by decide))
      (hB.with_head ((hm2.2.trans (by decide : 8 ≤ 64)).trans hp.sixtyfour_le_B)
        htiB hipB htcB htcB') htgtCat htcC (hstep2 hip hsimCat) hin' hcat')⟩

private theorem reaches_tourScan_step {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (hmode : st.head.mode = 7) (hnode : st.tour.node ≤ st.params.wCard)
    (hactive : ((st.tour.scanUp && decide (st.tour.scanIdx < 2 * st.params.wCard)) ||
      (!st.tour.scanUp && decide (0 < st.tour.scanIdx))) = true)
    (hidx_le : st.tour.scanIdx ≤ 2 * st.params.wCard)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    let F := ptmForest M eS w s c
    let v : LocalCatForest.Vertex W c :=
      (nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq), catSlice cat st.comp.actOff c)
    let curN := if st.tour.scanUp then st.tour.scanIdx else st.tour.scanIdx - 1
    let curIdx : Fin (2 * W) := ⟨curN, by
      dsimp only [curN]
      rw [hp.wCard_eq] at hactive hidx_le
      rw [tourScan_active_eq, decide_eq_true_eq] at hactive
      cases hsu : st.tour.scanUp <;>
        simp only [hsu, ↓reduceIte, Bool.false_eq_true] at hactive ⊢ <;> omega⟩
    let wVal := curN / 2
    let ip := wInPos (Fintype.card State) w.length wVal
    let tc := tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat wVal
    ∃ (hip : ip < w.length + 2), tc ≤ cTot ∧ tc ≤ B ∧
      if F.isChild v curIdx then
        let fl := decide (curN % 2 = 1)
        let cat' := if fl then flipBitList cat tc else cat
        let stOut : KMPSState :=
          { st with
            head := { st.head with
              mode := st.tour.ret, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
            tour := { st.tour with node := wVal + 1, dir := st.tour.scanUp } }
        cat'.length = cTot ∧
        catSlice cat' st.comp.actOff c = (F.childVertex v curIdx).2 ∧
        (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
          cat'.getD j false = cat.getD j false) ∧
        KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stOut hip cat') ∧
        stOut.Bounded B
      else
        let stOut : KMPSState :=
          { st with
            head := { st.head with
              mode := 7, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
            tour := { st.tour with
              scanIdx := if st.tour.scanUp then st.tour.scanIdx + 1 else st.tour.scanIdx - 1 } }
        KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stOut hip cat) ∧
        stOut.Bounded B := by
  intro W F v curN curIdx wVal ip tc
  have h2WB : 2 * W ≤ B := by simpa only [W, ← hp.wCard_eq] using hp.two_wCard_le_B
  obtain ⟨htnB, htsiB, htrB, htsB, htc2B, htgB, htlrB⟩ := hB.tour_le
  let wCode : Fin W := ⟨wVal, Nat.div_lt_of_lt_mul curIdx.isLt⟩
  obtain ⟨hip, hipB, htcB', htcC, hr78⟩ :=
    reaches_tourSeekCell (mSeek := 8) hcore st
      (if F.isChild v curIdx then tourStage st st.tour.ret ip tc
          { st.tour with node := wVal + 1, dir := st.tour.scanUp }
        else tourStage st 7 ip tc { st.tour with
          scanIdx := if st.tour.scanUp then st.tour.scanIdx + 1 else st.tour.scanIdx - 1 })
      cat (F.isChild v curIdx && decide (curN % 2 = 1)) hlenCat hp wCode ⟨by omega, by omega⟩
      ⟨by decide, by decide⟩ hoffB hoffC hB hin htgtIn hcat htgtCat
      (by simp only [kmpsStepTour, hmode, Nat.reduceEqDiff, ↓reduceIte, hactive, hp.n_eq, hp.c_eq,
        wCode, curN, wVal, tourCellAddr, tourOnCell])
      (fun hip hsimCat => by
        have hhitEq := isChild_eq_ptmStepFlat M eS w s c (catSlice cat st.comp.actOff c)
          (hp.wCard_eq ▸ hnode) curIdx hip
        simp only [kmpsStepTour, tourStage, Nat.reduceEqDiff, ↓reduceIte, hp.n_eq, hp.s_eq, hp.c_eq,
          hp.pow3_eq]
        dsimp only [curN, wCode, ip, tc, tourCellAddr, tourOnCell, F, v] at hsimCat hhitEq ⊢
        rw [hsimCat, hhitEq]
        cases F.isChild v curIdx <;> rfl)
      (by cases F.isChild v curIdx <;> rfl) (by cases F.isChild v curIdx <;> rfl)
  refine ⟨hip, htcC, htcB', ?_⟩
  by_cases hchild : F.isChild v curIdx = true
  · simp only [hchild, ↓reduceIte, Bool.true_and] at hr78 ⊢
    obtain ⟨hslice, hout⟩ := flipBitList_active_slice M eS w s c st.comp.actOff cTot cat hlenCat
      hoffC wCode st.head.tgtCat (decide (curN % 2 = 1)) fun hfl => by
        have hcc := (ptmForest_catCell_onCell M eS w s c wCode v.2).1
        dsimp only [LocalCatForest.isChild] at hchild
        rw [show (⟨curIdx.val / 2, Nat.div_lt_of_lt_mul curIdx.isLt⟩ : Fin W) = wCode from rfl,
          hcc, show decide (curIdx.val % 2 = 1) = decide (curN % 2 = 1) from rfl, hfl] at hchild
        by_contra hne
        simp [Bool.eq_false_iff.mpr hne] at hchild
    exact ⟨by rw [length_ite_flipBitList, hlenCat], hslice, hout, hr78,
      (hB.with_head htrB hipB hipB htcB' htcB').with_tour
        ((Nat.succ_le_of_lt wCode.isLt).trans ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans h2WB))
        htsiB htrB htsB htc2B htgB htlrB⟩
  · simp only [hchild, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hr78 ⊢
    rw [hp.wCard_eq, tourScan_active_eq, decide_eq_true_eq] at hactive
    have hidx' : st.tour.scanIdx ≤ 2 * W := by simpa only [W, ← hp.wCard_eq] using hidx_le
    exact ⟨hr78, (hB.with_head ((by decide : 7 ≤ 64).trans hp.sixtyfour_le_B) hipB hipB htcB'
      htcB').with_tour htnB
        (by cases hsu : st.tour.scanUp <;>
          simp only [hsu, ↓reduceIte, Bool.false_eq_true, W] at hactive hidx' ⊢ <;> omega)
        htrB htsB htc2B htgB htlrB⟩

private def scanResult {W c : ℕ} (F : LocalCatForest W c) (v : LocalCatForest.Vertex W c)
    (scanUp : Bool) (scanIdx : ℕ) : LocalCatForest.Vertex W c × Bool :=
  if scanUp then
    match F.firstChildFrom v scanIdx with
    | some ch => (F.childVertex v ch, true)
    | none => (v, false)
  else
    match F.lastChildBelow v scanIdx with
    | some ch => (F.childVertex v ch, false)
    | none => (v, true)

private theorem scanResult_done {W c : ℕ} (F : LocalCatForest W c) (v : LocalCatForest.Vertex W c)
    {scanUp : Bool} {scanIdx : ℕ}
    (hdone : (if scanUp then 2 * W - scanIdx else scanIdx) = 0) :
    scanResult F v scanUp scanIdx = (v, !scanUp) := by
  cases scanUp
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdone
    subst hdone
    simp [scanResult, (F.lastChildBelow_eq_none_iff (hi := 0)).mpr fun _ hj => by omega]
  · simp only [↓reduceIte] at hdone
    simp [scanResult, (F.firstChildFrom_eq_none_iff (lo := scanIdx)).mpr fun j hj =>
      absurd (lt_of_le_of_lt hj j.isLt) (by omega)]

private theorem scanResult_hit {W c : ℕ} (F : LocalCatForest W c) (v : LocalCatForest.Vertex W c)
    {scanUp : Bool} {scanIdx : ℕ} {hcur : (if scanUp then scanIdx else scanIdx - 1) < 2 * W}
    (hpos : scanUp = false → 0 < scanIdx)
    (hch : F.isChild v ⟨if scanUp then scanIdx else scanIdx - 1, hcur⟩ = true) :
    scanResult F v scanUp scanIdx =
      (F.childVertex v ⟨if scanUp then scanIdx else scanIdx - 1, hcur⟩, scanUp) := by
  cases scanUp
  · have hp := hpos rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hcur hch ⊢
    simp [scanResult, F.lastChildBelow_eq_some_iff.mpr ⟨Nat.sub_lt hp Nat.one_pos, hch,
      fun j hj1 hj2 => absurd hj1 (not_lt_of_ge (Nat.le_sub_one_of_lt hj2))⟩]
  · simp only [↓reduceIte] at hcur hch ⊢
    simp [scanResult, F.firstChildFrom_eq_some_iff.mpr ⟨le_rfl, hch,
      fun j hj1 hj2 => absurd hj1 (not_le_of_gt hj2)⟩]

private theorem scanResult_miss {W c : ℕ} (F : LocalCatForest W c) (v : LocalCatForest.Vertex W c)
    {scanUp : Bool} {scanIdx : ℕ} {hcur : (if scanUp then scanIdx else scanIdx - 1) < 2 * W}
    (hpos : scanUp = false → 0 < scanIdx)
    (hch : ¬ F.isChild v ⟨if scanUp then scanIdx else scanIdx - 1, hcur⟩ = true) :
    scanResult F v scanUp scanIdx =
      scanResult F v scanUp (if scanUp then scanIdx + 1 else scanIdx - 1) := by
  have hcurF (j : Fin (2 * W)) (heq : j.val = if scanUp then scanIdx else scanIdx - 1) :
      F.isChild v j = false :=
    Bool.eq_false_iff.mpr (by rwa [show j = ⟨_, hcur⟩ from Fin.ext heq])
  cases scanUp
  · have hp := hpos rfl
    have hstep : F.lastChildBelow v scanIdx = F.lastChildBelow v (scanIdx - 1) := by
      cases h1 : F.lastChildBelow v (scanIdx - 1) with
      | none => exact F.lastChildBelow_eq_none_iff.mpr fun j hj =>
          if he : j.val = scanIdx - 1 then hcurF j he
          else (F.lastChildBelow_eq_none_iff.mp h1) j (by omega)
      | some ch =>
        obtain ⟨h1a, h1b, h1c⟩ := F.lastChildBelow_eq_some_iff.mp h1
        exact F.lastChildBelow_eq_some_iff.mpr ⟨by omega, h1b, fun j hj1 hj2 =>
          if he : j.val = scanIdx - 1 then hcurF j he else h1c j hj1 (by omega)⟩
    simp [scanResult, hstep]
  · have hstep : F.firstChildFrom v scanIdx = F.firstChildFrom v (scanIdx + 1) := by
      cases h1 : F.firstChildFrom v (scanIdx + 1) with
      | none => exact F.firstChildFrom_eq_none_iff.mpr fun j hj =>
          if he : j.val = scanIdx then hcurF j he
          else (F.firstChildFrom_eq_none_iff.mp h1) j (by omega)
      | some ch =>
        obtain ⟨h1a, h1b, h1c⟩ := F.firstChildFrom_eq_some_iff.mp h1
        exact F.firstChildFrom_eq_some_iff.mpr ⟨by omega, h1b, fun j hj1 hj2 =>
          if he : j.val = scanIdx then hcurF j he else h1c j (by omega) hj2⟩
    simp [scanResult, hstep]

/-- Unified upward/downward child-scan loop (`modes 7..8`), computing `scanResult`. -/
private theorem reaches_tourScan {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (hmode : st.head.mode = 7)
    (hnode : st.tour.node ≤ st.params.wCard) (hidx : st.tour.scanIdx ≤ 2 * st.params.wCard)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    let F := ptmForest M eS w s c
    let v : LocalCatForest.Vertex W c :=
      (nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq), catSlice cat st.comp.actOff c)
    let res := scanResult F v st.tour.scanUp st.tour.scanIdx
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff c = LocalCatForest.tourTape res ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode res), dir := res.2, scanIdx := scanI' } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro W F
  generalize hrem : (if st.tour.scanUp then 2 * W - st.tour.scanIdx else st.tour.scanIdx) = rem
  induction rem generalizing st hin htgtIn hcat htgtCat with
  | zero =>
    have hdone : ((st.tour.scanUp && decide (st.tour.scanIdx < 2 * st.params.wCard)) ||
        (!st.tour.scanUp && decide (0 < st.tour.scanIdx))) = false := by
      dsimp only [W] at hrem
      simp [hp.wCard_eq, tourScan_active_eq, hrem]
    have hnw : st.tour.node ≤ W := le_of_le_of_eq hnode hp.wCard_eq
    have hres := scanResult_done F (nodeOf W st.tour.node hnw, catSlice cat st.comp.actOff c) hrem
    obtain ⟨htnB, htsiB, htrB, htsB, htc2B, htgB, htlrB⟩ := hB.tour_le
    have hr := reaches_align_tour_noflip hcore (w := w) (st := st)
      (st' := tourStage st st.tour.ret st.head.tgtIn st.head.tgtCat
        { st.tour with dir := !st.tour.scanUp })
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by simp only [kmpsStepTour, tourStage, hmode, Nat.reduceEqDiff, ↓reduceIte, hdone,
        Bool.false_eq_true]) rfl rfl
    exact ⟨cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, htgtIn, hlenCat, htgtCat,
      by simp [hres], fun _ _ _ => rfl,
      by simpa only [tourStage, hres, LocalCatForest.tourCode_mk, valOf_nodeOf hnw] using hr,
      by simpa only [hres, LocalCatForest.tourCode_mk, valOf_nodeOf hnw] using
        ((hB.with_head_align.with_head_mode htrB).with_tour
          (dr := !st.tour.scanUp) htnB htsiB htrB htsB htc2B htgB htlrB)⟩
  | succ r ih =>
    have hact : ((st.tour.scanUp && decide (st.tour.scanIdx < 2 * st.params.wCard)) ||
        (!st.tour.scanUp && decide (0 < st.tour.scanIdx))) = true := by
      dsimp only [W] at hrem
      simp [hp.wCard_eq, tourScan_active_eq, hrem]
    let cur := if st.tour.scanUp then st.tour.scanIdx else st.tour.scanIdx - 1
    let nxt := if st.tour.scanUp then st.tour.scanIdx + 1 else st.tour.scanIdx - 1
    have ⟨hcurLt, hpos, hidxNext, hremNext⟩ :
        cur < 2 * W ∧ (st.tour.scanUp = false → 0 < st.tour.scanIdx) ∧
        nxt ≤ 2 * st.params.wCard ∧ (if st.tour.scanUp then 2 * W - nxt else nxt) = r := by
      have hidxW : st.tour.scanIdx ≤ 2 * W := by simpa only [W, ← hp.wCard_eq] using hidx
      dsimp only [cur, nxt, W] at hrem hidxW ⊢
      cases hsu : st.tour.scanUp <;>
        simp [hsu, hp.wCard_eq] at hrem hidxW ⊢ <;> omega
    obtain ⟨hip, htcC, _, hstep⟩ := reaches_tourScan_step hcore st cat hlenCat hp hmode hnode
      hact hidx hoffB hoffC hB hin htgtIn hcat htgtCat
    by_cases hch : F.isChild (nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq),
        catSlice cat st.comp.actOff c) ⟨cur, hcurLt⟩ = true
    · rw [ite_eq_left hch] at hstep
      have hres := scanResult_hit F _ hpos hch
      obtain ⟨hlen', hslice', hout', hreach', hB'⟩ := hstep
      exact ⟨_, _, _, st.tour.scanIdx, hip, hlen', htcC,
        by simpa only [hres, LocalCatForest.tourTape_mk] using hslice', hout',
        by simpa only [hres, LocalCatForest.tourCode_mk, LocalCatForest.childVertex, valOf] using
          hreach',
        by simpa only [hres, LocalCatForest.tourCode_mk, LocalCatForest.childVertex, valOf] using
          hB'⟩
    · rw [ite_eq_right hch] at hstep
      have hres := scanResult_miss F _ hpos hch
      obtain ⟨cat', inP', catP', scanI', hin', hlen', hcatP', hslice', hout', hreach2, hB2⟩ :=
        ih (tourStage st 7 (wInPos (Fintype.card State) w.length (cur / 2))
          (tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat (cur / 2))
          { st.tour with scanIdx := nxt }) hp rfl hnode hidxNext hoffB hoffC hstep.2 hip hip htcC
          htcC hremNext
      exact ⟨cat', inP', catP', scanI', hin', hlen', hcatP', by simpa only [hres] using hslice',
        hout', by simpa only [hres] using hstep.1.trans hreach2, by simpa only [hres] using hB2⟩

/-- Shared direction-flip exit packager for `reaches_tourStep_parent` when the current vertex
has no parent (either the virtual super-root or a halted/out-of-window vertex). -/
private theorem tourStep_parent_flipExit {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} {w : List Bool} {s c B cTot inP' catP' : ℕ}
    {st : KMPSState} {cat : List Bool} (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B) (hnode : st.tour.node ≤ st.params.wCard)
    {hin : st.head.inPos < w.length + 2} (hin' : inP' < w.length + 2) (hcatP' : catP' ≤ cTot)
    (hx' :
      let W := ptmWCard k (Fintype.card State) w.length s c
      let F := ptmForest M eS w s c
      let x : LocalCatForest.Vertex W c × Bool :=
        ((nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq),
          catSlice cat st.comp.actOff c), st.tour.dir)
      (if st.tour.fwd then F.tourNext x else F.tourPrev x) = (x.1, !st.tour.dir))
    (hreach : KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w { st with
        head := { st.head with
          mode := st.tour.ret, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
        tour := { st.tour with dir := !st.tour.dir } } hin' cat))
    (hBOut : ({ st with
        head := { st.head with
          mode := st.tour.ret, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
        tour := { st.tour with dir := !st.tour.dir } } : KMPSState).Bounded B) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    let F := ptmForest M eS w s c
    let x : LocalCatForest.Vertex W c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq),
          catSlice cat st.comp.actOff c), st.tour.dir)
    let x' := if st.tour.fwd then F.tourNext x else F.tourPrev x
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI' } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro W F x x'
  have hx'Eq : x' = (x.1, !st.tour.dir) := hx'
  have hnd : valOf (LocalCatForest.tourCode (x.1, !st.tour.dir)) = st.tour.node := by
    simp [x, LocalCatForest.tourCode_mk, valOf_nodeOf (W := W) (le_of_le_of_eq hnode hp.wCard_eq)]
  exact ⟨cat, inP', catP', st.tour.scanIdx, st.tour.scanUp, hin', hlenCat, hcatP',
    by simp [hx'Eq, x], fun _ _ _ => rfl,
    by simpa only [kmpsCfg, hx'Eq, hnd] using hreach,
    by simpa only [hx'Eq, hnd] using hBOut⟩

/-- Unfold `kmpsStepTour` at aligned `mode = 6` in terms of `ptmStepFlat` on the simulated catalytic
cell. -/
private theorem kmpsStepTour_mode6_eq {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w : List Bool} {s c B : ℕ} (st : KMPSState) (cat : List Bool)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (wCode : Fin (ptmWCard k (Fintype.card State) w.length s c))
    (hwVal : wCode.val = st.tour.node - 1)
    (hip : wInPos (Fintype.card State) w.length wCode.val < w.length + 2)
    (hsimCat :
      let tc := tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat
        wCode.val
      (if tourOnCell (Fintype.card State) w.length c wCode.val then
        catalyticTape cat (tc : ℤ) else none) =
      ((ptmForest M eS w s c).catCell wCode).map (catSlice cat st.comp.actOff c)) :
    let ip := wInPos (Fintype.card State) w.length wCode.val
    let tc := tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat wCode.val
    let r0 := ptmStepFlat M eS w.length s c (pow3Window s) true false wCode.val
      (inputSymAt w ⟨ip, hip⟩)
      (((ptmForest M eS w s c).catCell wCode).map (catSlice cat st.comp.actOff c))
    kmpsStepTour M eS
        ⟨{ st with
          head := { st.head with
            mode := 6, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc } },
          inputSymAt w ⟨ip, hip⟩, catalyticTape cat (tc : ℤ)⟩ =
      if r0.ok && decide (r0.nextNode ≤ ptmWCard k (Fintype.card State) w.length s c) then
        let idx := 2 * wCode.val + r0.flip.toNat
        .cont { st with
          head := { st.head with mode := 7, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
          tour := { st.tour with
            node := r0.nextNode, scanUp := st.tour.fwd,
            scanIdx := if st.tour.fwd then idx + 1 else idx } } .stay r0.flip .stay
      else
        .cont { st with
          head := { st.head with
            mode := st.tour.ret, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
          tour := { st.tour with dir := !st.tour.dir } } .stay false .stay := by
  intro ip tc r0
  unfold kmpsStepTour
  simp only [show ¬(6 = 5) by decide, ↓reduceIte, hp.n_eq, hp.s_eq, hp.c_eq, hp.pow3_eq,
    hp.wCard_eq, ← hwVal]
  dsimp only [ip, tc, tourCellAddr, tourOnCell, r0] at hsimCat ⊢
  rw [hsimCat]

private theorem reaches_tourStep_scanTail {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot ip tc scan0 : ℕ}
    (st : KMPSState) (cat cat1 : List Bool) (hlen1 : cat1.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B) (hnode : st.tour.node ≤ st.params.wCard)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot) (hB : st.Bounded B)
    {hin : st.head.inPos < w.length + 2} (hip : ip < w.length + 2) (hipB : ip ≤ B)
    (htcC : tc ≤ cTot) (htcB : tc ≤ B)
    (nx : Option (Fin (ptmWCard k (Fintype.card State) w.length s c)))
    (hscan0 : scan0 ≤ 2 * ptmWCard k (Fintype.card State) w.length s c)
    (hout1 : ∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
      cat1.getD j false = cat.getD j false)
    (hpre : KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w (tourStage st 7 ip tc
        { st.tour with node := valOf nx, scanUp := st.tour.fwd, scanIdx := scan0 }) hip cat1))
    (hx' :
      let W := ptmWCard k (Fintype.card State) w.length s c
      let F := ptmForest M eS w s c
      let x : LocalCatForest.Vertex W c × Bool :=
        ((nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq),
            catSlice cat st.comp.actOff c), st.tour.dir)
      (if st.tour.fwd then F.tourNext x else F.tourPrev x) =
        scanResult F (nx, catSlice cat1 st.comp.actOff c) st.tour.fwd scan0) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    let F := ptmForest M eS w s c
    let x : LocalCatForest.Vertex W c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq),
          catSlice cat st.comp.actOff c), st.tour.dir)
    let x' := if st.tour.fwd then F.tourNext x else F.tourPrev x
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState := tourStage st st.tour.ret inP' catP'
        { st.tour with
          node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
          scanUp := scanU', scanIdx := scanI' }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro W F x x'
  obtain ⟨_, _, htrB, htsB, htc2B, htgB, htlrB⟩ := hB.tour_le
  have h2WB : 2 * W ≤ B := by simpa only [W, ← hp.wCard_eq] using hp.two_wCard_le_B
  let st7 := tourStage st 7 ip tc
    { st.tour with node := valOf nx, scanUp := st.tour.fwd, scanIdx := scan0 }
  have hB7 : st7.Bounded B :=
    (hB.with_head ((by decide : 7 ≤ 64).trans hp.sixtyfour_le_B) hipB hipB htcB htcB).with_tour
      ((valOf_le nx).trans (le_trans (Nat.le_mul_of_pos_left _ Nat.two_pos) h2WB))
      (hscan0.trans h2WB) htrB htsB htc2B htgB htlrB
  obtain ⟨cat', inP', catP', scanI', hin', hlen', hcatP', hslice', hout', hreach7, hB'⟩ :=
    reaches_tourScan hcore st7 cat1 hlen1 hp rfl
      (hp.wCard_eq.symm ▸ valOf_le nx) (hp.wCard_eq.symm ▸ hscan0)
      hoffB hoffC hB7 hip hip htcC htcC
  have hx'Eq : x' = scanResult F (nx, catSlice cat1 st.comp.actOff c) st.tour.fwd scan0 := hx'
  exact ⟨cat', inP', catP', scanI', st.tour.fwd, hin', hlen', hcatP',
    by simpa only [hx'Eq, st7, tourStage, F, nodeOf_valOf] using hslice',
    fun j hj hout => (hout' j hj hout).trans (hout1 j hj hout),
    by simpa only [hx'Eq, st7, tourStage, F, nodeOf_valOf] using hpre.trans hreach7,
    by simpa only [hx'Eq, st7, tourStage, F, nodeOf_valOf] using hB'⟩

private theorem scanResult_cond_eq {W c : ℕ} (F : LocalCatForest W c)
    (v : LocalCatForest.Vertex W c) (fwd : Bool) (upIdx dnIdx : ℕ) :
    scanResult F v fwd (if fwd then upIdx else dnIdx) =
      if fwd then
        match F.firstChildFrom v upIdx with
        | some u => (F.childVertex v u, true)
        | none => (v, false)
      else
        match F.lastChildBelow v dnIdx with
        | some u => (F.childVertex v u, false)
        | none => (v, true) := by
  cases fwd <;> simp [scanResult]

private theorem reaches_tourStep_parent {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (hmode : st.head.mode = 5) (hdiff : st.tour.dir = !st.tour.fwd)
    (hnode : st.tour.node ≤ st.params.wCard)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    let F := ptmForest M eS w s c
    let x : LocalCatForest.Vertex W c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq),
          catSlice cat st.comp.actOff c), st.tour.dir)
    let x' := if st.tour.fwd then F.tourNext x else F.tourPrev x
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI' } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro W F x x'
  have htrB := hB.tour_le.2.2.1
  have hnw : st.tour.node ≤ W := le_of_le_of_eq hnode hp.wCard_eq
  have hbr : (st.tour.fwd && st.tour.dir) = false ∧ (!st.tour.fwd && !st.tour.dir) = false := by
    cases h : st.tour.fwd <;> simp [hdiff, h]
  by_cases hn0 : st.tour.node = 0
  · refine tourStep_parent_flipExit hlenCat hp hnode htgtIn htgtCat ?_
      (reaches_align_tour_noflip hcore (w := w) (st := st) (hin := hin) (htgtIn := htgtIn)
        (cat := cat) (by omega) (by omega) hB hcat htgtCat
        (by simp only [kmpsStepTour, hmode, ↓reduceIte, hbr.1, hbr.2, hn0, Bool.false_eq_true])
        rfl rfl) (hB.with_head_align.with_head_mode htrB)
    cases h : st.tour.fwd <;> simp [nodeOf, hn0, h, hdiff, LocalCatForest.tourNext,
      LocalCatForest.tourPrev, LocalCatForest.parentWithIdx]
  · let wCode : Fin W := ⟨st.tour.node - 1, by omega⟩
    have hv_eq : nodeOf W st.tour.node hnw = some wCode := by simp [nodeOf, hn0, wCode]
    have hsp (hip) := ptmStepFlat_forest_spec M eS w s c wCode hip
      ((F.catCell wCode).map (LocalCatForest.tourTape x))
    have hseek (m) (tr) (fl) (h2) := reaches_tourSeekCell (mSeek := 6) hcore st
      (tourStage st m (wInPos (Fintype.card State) w.length wCode.val)
        (tourCellAddr (Fintype.card State) w.length c st.comp.actOff st.head.tgtCat wCode.val) tr)
      cat fl hlenCat hp wCode ⟨by omega, by omega⟩ ⟨by decide, by decide⟩ hoffB hoffC hB hin
      htgtIn hcat htgtCat (by simp only [kmpsStepTour, hmode, ↓reduceIte, hbr.1, hbr.2, hn0,
        Bool.false_eq_true, hp.n_eq, hp.c_eq, wCode, tourCellAddr, tourOnCell]) h2 rfl rfl
    rcases hst : F.step wCode ((F.catCell wCode).map (LocalCatForest.tourTape x)) with _ | ⟨nx, fl⟩
    · obtain ⟨hip, hipB, htcB, htcC, hr⟩ := hseek st.tour.ret { st.tour with dir := !st.tour.dir }
        false fun hip hsimCat => by
          have h1 := hsp hip
          dsimp only [F, x, LocalCatForest.tourTape] at hst h1
          rw [hst] at h1
          exact (kmpsStepTour_mode6_eq st cat hp wCode rfl hip hsimCat).trans
            (ite_eq_right (Bool.eq_false_iff.mp h1))
      refine tourStep_parent_flipExit hlenCat hp hnode hip htcC ?_ hr
        (by simpa [KMPSState.Bounded] using hB.with_head htrB hipB hipB htcB htcB)
      dsimp only [F, W, LocalCatForest.tourTape, x] at hv_eq hst ⊢
      cases h : st.tour.fwd <;> simp [hv_eq, h, hdiff, LocalCatForest.tourNext,
        LocalCatForest.tourPrev, LocalCatForest.parentWithIdx, hst]
    · obtain ⟨hip, hipB, htcB, htcC, hr⟩ := hseek 7
        { st.tour with
          node := valOf nx, scanUp := st.tour.fwd,
          scanIdx := if st.tour.fwd then 2 * wCode.val + fl.toNat + 1
            else 2 * wCode.val + fl.toNat } fl fun hip hsimCat => by
          have h1 := hsp hip
          dsimp only [F, x, LocalCatForest.tourTape] at hst h1
          rw [hst] at h1
          rw [kmpsStepTour_mode6_eq st cat hp wCode rfl hip hsimCat, (h1 : _ ∧ _).1]
          simp [tourStage, valOf_le nx]
      obtain ⟨hslice1, hout1⟩ := flipBitList_active_slice M eS w s c st.comp.actOff cTot cat
        hlenCat hoffC wCode st.head.tgtCat fl fun hfl =>
          (ptmForest_catCell_onCell M eS w s c wCode (LocalCatForest.tourTape x)).1.symm.trans
            (F.flip_valid wCode _ nx (hfl ▸ hst))
      refine reaches_tourStep_scanTail hcore st cat _ (by rw [length_ite_flipBitList, hlenCat])
        hp hnode hoffB hoffC hB hip hipB htcC htcB nx
        (by cases st.tour.fwd <;> cases fl <;> simp <;> linarith [Nat.succ_le_of_lt wCode.isLt])
        hout1 hr ?_
      dsimp only [LocalCatForest.tourTape, x, F, W, hnw] at hv_eq hst ⊢
      rw [hv_eq, hdiff, scanResult_cond_eq]
      cases st.tour.fwd <;> simp [LocalCatForest.tourPrev, LocalCatForest.tourNext,
        LocalCatForest.parentWithIdx, hst, ← hslice1] <;> rfl

/-- Complete single reversible Euler-tour step (`modes 5..8`): from `mode = 5`, computes exact
`F.tourNext` (when `fwd = true`) or `F.tourPrev` (when `fwd = false`) on slice `[actOff..+c)`,
leaving all bits outside `[actOff..+c)` unchanged and returning to `mode = tour.ret`. -/
private theorem reaches_tourStep {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (hmode : st.head.mode = 5) (hnode : st.tour.node ≤ st.params.wCard)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    let F := ptmForest M eS w s c
    let x : LocalCatForest.Vertex W c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq),
          catSlice cat st.comp.actOff c), st.tour.dir)
    let x' := if st.tour.fwd then F.tourNext x else F.tourPrev x
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI' } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro W F x x'
  by_cases hsame : st.tour.dir = st.tour.fwd
  · have hnw : st.tour.node ≤ W := le_of_le_of_eq hnode hp.wCard_eq
    let scan0 := if st.tour.fwd then 0 else 2 * W
    refine reaches_tourStep_scanTail (scan0 := scan0) hcore st cat cat hlenCat hp hnode hoffB
      hoffC hB htgtIn hB.head_le.2.2.1 htgtCat hB.head_le.2.2.2.2 (nodeOf W st.tour.node hnw)
      (by
        dsimp only [scan0, W]
        split_ifs <;> omega)
      (fun _ _ _ => rfl)
      (reaches_align_tour_noflip hcore (w := w) (st := st) (hin := hin) (htgtIn := htgtIn)
        (cat := cat) (by omega) (by omega) hB hcat htgtCat
        (by
          dsimp only [kmpsStepTour, tourStage, scan0, W]
          cases hfwd : st.tour.fwd <;>
            simp [hmode, hsame, hfwd, hp.wCard_eq, W, valOf_nodeOf hnw]) rfl rfl)
      (by
        dsimp only [scan0, W, F, x]
        rw [scanResult_cond_eq]
        cases hfwd : st.tour.fwd <;>
          simp [hsame, hfwd, LocalCatForest.tourPrev, LocalCatForest.tourNext] <;> rfl)
  · exact reaches_tourStep_parent hcore st cat hlenCat hp hmode
      (by cases h1 : st.tour.dir <;> cases h2 : st.tour.fwd <;> simp [h1, h2] at hsame ⊢)
      hnode hoffB hoffC hB hin htgtIn hcat htgtCat

/-! ### Bounded Euler-tour loops (`modes 9..13`) -/

/-- Shared mode-5 wrapper for loop drivers: given a mode-5 state representing tour state `x`,
executes one exact `tourNext`/`tourPrev` step and packages the resulting tour state. -/
private theorem reaches_tourStep_of_state {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st5 : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st5.params B) (hmode : st5.head.mode = 5)
    (x : LocalCatForest.Vertex (ptmWCard k (Fintype.card State) w.length s c) c × Bool)
    (hnd : st5.tour.node = valOf (LocalCatForest.tourCode x))
    (hdir : st5.tour.dir = x.2)
    (hslice : catSlice cat st5.comp.actOff c = LocalCatForest.tourTape x)
    (hoffB : st5.comp.actOff + c ≤ B) (hoffC : st5.comp.actOff + c ≤ cTot)
    (hB : st5.Bounded B)
    (hin : st5.head.inPos < w.length + 2) (htgtIn : st5.head.tgtIn < w.length + 2)
    (hcat : st5.head.catPos ≤ cTot) (htgtCat : st5.head.tgtCat ≤ cTot) :
    let F := ptmForest M eS w s c
    let x' := if st5.tour.fwd then F.tourNext x else F.tourPrev x
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st5.comp.actOff c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st5.comp.actOff ∨ st5.comp.actOff + c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st5 with
          head := { st5.head with
            mode := st5.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st5.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI' } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st5 hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  have hnode : st5.tour.node ≤ st5.params.wCard := hp.wCard_eq.symm ▸ hnd.symm ▸ valOf_le _
  have hxEq := tourState_eta (hp.wCard_eq ▸ hnode) hnd hslice hdir
  simpa only [hxEq] using
    reaches_tourStep hcore st5 cat hlenCat hp hmode hnode hoffB hoffC hB hin htgtIn hcat htgtCat

/-- Aligned exit state when a tour-loop driver (`modes 9..13`) returns to `tour.loopRet`. -/
private def tourLoopExitState (st : KMPSState) : KMPSState :=
  { st with head := { st.head with
    mode := st.tour.loopRet, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
    catPos := st.head.tgtCat, tgtCat := st.head.tgtCat } }

private theorem tourLoopExitState_bounded {st : KMPSState} {B : ℕ} (hB : st.Bounded B) :
    (tourLoopExitState st).Bounded B :=
  hB.with_head_align.with_head_mode hB.tour_le.2.2.2.2.2.2

/-- Shared loop-to-mode-5 tour step (`mode mLoop → 5 → mLoop`) reused by `reaches_tourWalkN_gen`
and `reaches_unwindBounded_gen`. -/
private theorem reaches_tourLoop_enter5 {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot mLoop cnt1 : ℕ} {fwd1 : Bool}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B) (hmode : st.head.mode = mLoop)
    (hmLoop : 9 ≤ mLoop ∧ mLoop ≤ 13) (hnode : st.tour.node ≤ st.params.wCard)
    (hstepsB : st.tour.steps + 1 ≤ B) (hcntB : cnt1 ≤ B)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot) (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepTourLoops
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont (tourStage st 5 st.head.tgtIn st.head.tgtCat
        { st.tour with fwd := fwd1, cnt := cnt1, steps := st.tour.steps + 1, ret := mLoop })
        .stay false .stay) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    let F := ptmForest M eS w s c
    let x0 : LocalCatForest.Vertex W c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq),
          catSlice cat st.comp.actOff c), st.tour.dir)
    let x1 := if fwd1 then F.tourNext x0 else F.tourPrev x0
    ∃ (cat1 : List Bool) (in1 cat1Pos scanI1 : ℕ) (scanU1 : Bool) (hin1 : in1 < w.length + 2),
      cat1.length = cTot ∧ cat1Pos ≤ cTot ∧
      catSlice cat1 st.comp.actOff c = LocalCatForest.tourTape x1 ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
        cat1.getD j false = cat.getD j false) ∧
      valOf (LocalCatForest.tourCode x1) ≤ st.params.wCard ∧
      ((nodeOf W (valOf (LocalCatForest.tourCode x1)) (valOf_le _),
          catSlice cat1 st.comp.actOff c), x1.2) = x1 ∧
      let stNext := tourStage st mLoop in1 cat1Pos
        { st.tour with
          fwd := fwd1, node := valOf (LocalCatForest.tourCode x1), dir := x1.2,
          scanUp := scanU1, scanIdx := scanI1, ret := mLoop,
          steps := st.tour.steps + 1, cnt := cnt1 }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stNext hin1 cat1) ∧
        stNext.Bounded B := by
  intro W F x0 x1
  obtain ⟨htnB, htsiB, _, _, _, htgB, htlrB⟩ := hB.tour_le
  have hnw : st.tour.node ≤ W := le_of_le_of_eq hnode hp.wCard_eq
  let st5 := tourStage st 5 st.head.tgtIn st.head.tgtCat
    { st.tour with fwd := fwd1, cnt := cnt1, steps := st.tour.steps + 1, ret := mLoop }
  have hr0 := reaches_align_tourLoops hcore (w := w) (st := st) (st' := st5)
    (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat hstep rfl rfl
  have hB5 : st5.Bounded B := (hB.with_head_align.with_head_mode
    ((by decide : 5 ≤ 64).trans hp.sixtyfour_le_B)).with_tour
    htnB htsiB ((hmLoop.2.trans (by decide : 13 ≤ 64)).trans hp.sixtyfour_le_B)
    hstepsB hcntB htgB htlrB
  obtain ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, hslice1, hout1, hreach5, hB1⟩ :=
    reaches_tourStep_of_state hcore st5 cat hlenCat hp rfl x0
      (by simp [st5, x0, valOf_nodeOf hnw]) rfl rfl hoffB hoffC hB5 htgtIn htgtIn htgtCat htgtCat
  exact ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
    hp.wCard_eq.symm ▸ valOf_le (LocalCatForest.tourCode x1),
    tourState_eta (valOf_le _) rfl hslice1 rfl, hr0.trans hreach5, hB1⟩

/-- Fixed-length Euler-tour walk (`mode 9`) for any `IsKMPSCoreMachine`: performs `goal - steps`
forward or backward tour steps and returns to `mode = tour.loopRet`. -/
theorem reaches_tourWalkN_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (hmode : st.head.mode = 9) (hnode : st.tour.node ≤ st.params.wCard)
    (hsteps : st.tour.steps ≤ st.tour.goal)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    let F := ptmForest M eS w s c
    let x : LocalCatForest.Vertex W c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq),
          catSlice cat st.comp.actOff c), st.tour.dir)
    let x' := (if st.tour.fwd then F.tourNext else F.tourPrev)^[st.tour.goal - st.tour.steps] x
    ∃ (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := st.tour.goal } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro W F
  generalize hrem : st.tour.goal - st.tour.steps = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have hnw : st.tour.node ≤ W := le_of_le_of_eq hnode hp.wCard_eq
    have hr9 := reaches_align_tourLoops hcore (w := w) (st := st) (st' := tourLoopExitState st)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by simp [kmpsStepTourLoops, hmode, show ¬ st.tour.steps < st.tour.goal by omega,
        tourLoopExitState]) rfl rfl
    have hstEq : tourLoopExitState st = tourStage st st.tour.loopRet st.head.tgtIn st.head.tgtCat
        { st.tour with node := valOf (nodeOf W st.tour.node hnw), steps := st.tour.goal } := by
      rw [← show st.tour.steps = st.tour.goal by omega]
      simp [tourLoopExitState, tourStage, valOf_nodeOf hnw]
    exact ⟨cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, st.tour.ret, st.tour.scanUp,
      htgtIn, hlenCat, htgtCat, rfl, fun _ _ _ => rfl,
      by simpa only [Function.iterate_zero_apply, LocalCatForest.tourCode_mk, ← hstEq] using hr9,
      by simpa only [Function.iterate_zero_apply, LocalCatForest.tourCode_mk, ← hstEq] using
        tourLoopExitState_bounded hB⟩
  | succ r ih =>
    have hlt : st.tour.steps < st.tour.goal := by omega
    obtain ⟨cat1, inP1, catP1, scanI1, scanU1, hin1, hlen1, hcatP1, _, hout1,
      hnode_next, hx1_eta, hreach1, hB1⟩ :=
      reaches_tourLoop_enter5 (fwd1 := st.tour.fwd) (cnt1 := st.tour.cnt) hcore st cat hlenCat hp
        hmode ⟨by decide, by decide⟩ hnode (lt_of_lt_of_le hlt hB.tour_le.2.2.2.2.2.1)
        hB.tour_le.2.2.2.2.1 hoffB hoffC hB hin htgtIn hcat htgtCat
        (by simp [kmpsStepTourLoops, hmode, hlt])
    let x0 : LocalCatForest.Vertex W c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq),
          catSlice cat st.comp.actOff c), st.tour.dir)
    let x1 := if st.tour.fwd then F.tourNext x0 else F.tourPrev x0
    have hite : (if st.tour.fwd then F.tourNext else F.tourPrev) x0 = x1 := by
      cases h : st.tour.fwd <;> simp [x1, h]
    obtain ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', hslice', hout',
      hreach2, hB2⟩ := ih (tourStage st 9 inP1 catP1
        { st.tour with
          node := valOf (LocalCatForest.tourCode x1), dir := x1.2, scanUp := scanU1,
          scanIdx := scanI1, ret := 9, steps := st.tour.steps + 1 }) cat1 hlen1 hp rfl hnode_next
        (show st.tour.steps + 1 ≤ st.tour.goal by omega) hoffB hoffC hB1 hin1 hin1 hcatP1 hcatP1
        (show st.tour.goal - (st.tour.steps + 1) = r by omega)
    dsimp only [tourStage, x1, x0, F, W] at hite hx1_eta hslice' hreach2 hB2 ⊢
    exact ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP',
      by simpa only [Function.iterate_succ_apply, hite, hx1_eta] using hslice',
      fun j hj hout => (hout' j hj hout).trans (hout1 j hj hout),
      by simpa only [Function.iterate_succ_apply, hite, hx1_eta] using hreach1.trans hreach2,
      by simpa only [Function.iterate_succ_apply, hite, hx1_eta] using hB2⟩

/-- Fixed-length Euler-tour walk (`mode 9`): performs `goal - steps` forward or backward tour steps
and returns to `mode = tour.loopRet`. -/
theorem reaches_tourWalkN {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 9) (hnode : st.tour.node ≤ st.params.wCard)
    (hsteps : st.tour.steps ≤ st.tour.goal)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let x : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode
          ((congrArg KMPSParams.wCard hp).trans (kmpsParams_wCard_eq M eS dM pM w))),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
    let x' := (if st.tour.fwd then F.tourNext else F.tourPrev)^[st.tour.goal - st.tour.steps] x
    ∃ (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := st.tour.goal } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  obtain ⟨hpOk, hoffB, hoffC⟩ := kmpsParams_core_off M eS dM pM hcTot hp hoff
  exact reaches_tourWalkN_gen (isKMPSCoreMachine_kmpsStepMachine M eS dM pM) st cat hlenCat
    hpOk hmode hnode hsteps hoffB hoffC hB hin htgtIn hcat htgtCat

private lemma kmpsState_align_tour_zero (st : KMPSState) (m c : ℕ)
    (hm : st.head.mode = m) (hn : st.tour.node = 0)
    (hd : st.tour.dir = true) (hs : st.tour.steps = 0) (hc : st.tour.cnt = c) :
    { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } } =
      { st with
        head := { st.head with
          mode := m, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        tour := { st.tour with
          node := 0, dir := true, scanUp := st.tour.scanUp, scanIdx := st.tour.scanIdx,
          ret := st.tour.ret, steps := 0, cnt := c } } := by
  rcases st with ⟨⟨_, _, _, _, _⟩, _, _, ⟨_, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _⟩
  simp_all

private theorem reaches_tourLoop_step {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (stR : KMPSState) (catR : List Bool) (hlenR : catR.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c stR.params B)
    (hlo : 9 ≤ stR.head.mode) (hhi : stR.head.mode ≤ 13)
    (hieq : stR.head.inPos = stR.head.tgtIn) (hceq : stR.head.catPos = stR.head.tgtCat)
    (hfwd : stR.tour.fwd = true) (retM : ℕ) (hret64 : retM ≤ 64)
    (hstepB : stR.tour.steps + 1 ≤ B)
    (hinR : stR.head.inPos < w.length + 2) (hcatR : stR.head.catPos ≤ cTot)
    (hstep : kmpsStepTourLoops
        ⟨stR, inputSymAt w ⟨stR.head.inPos, hinR⟩, catalyticTape catR (stR.head.catPos : ℤ)⟩ =
      .cont
        { stR with
          head := { stR.head with mode := 5 },
          tour := { stR.tour with steps := stR.tour.steps + 1, ret := retM } }
        .stay false .stay)
    (xR : LocalCatForest.Vertex (ptmWCard k (Fintype.card State) w.length s c) c × Bool)
    (hn : stR.tour.node = valOf (LocalCatForest.tourCode xR)) (hd : stR.tour.dir = xR.2)
    (hsliceR : catSlice catR stR.comp.actOff c = LocalCatForest.tourTape xR)
    (hoffB : stR.comp.actOff + c ≤ B) (hoffC : stR.comp.actOff + c ≤ cTot)
    (hBR : stR.Bounded B) :
    let F := ptmForest M eS w s c
    let xNext := F.tourNext xR
    ∃ (cat1 : List Bool) (in1 cat1Pos scanI1 : ℕ) (scanU1 : Bool) (hin1 : in1 < w.length + 2),
      cat1.length = cTot ∧ cat1Pos ≤ cTot ∧
      catSlice cat1 stR.comp.actOff c = LocalCatForest.tourTape xNext ∧
      (∀ j < cTot, (j < stR.comp.actOff ∨ stR.comp.actOff + c ≤ j) →
        cat1.getD j false = catR.getD j false) ∧
      let stNext : KMPSState :=
        { stR with
          head := { stR.head with
            mode := retM, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
          tour := { stR.tour with
            node := valOf (LocalCatForest.tourCode xNext), dir := xNext.2, scanUp := scanU1,
            scanIdx := scanI1, ret := retM, steps := stR.tour.steps + 1 } }
      KMPSGenReaches mach w B cTot (kmpsCfg w stR hinR catR) (kmpsCfg w stNext hin1 cat1) ∧
        stNext.Bounded B := by
  intro F xNext
  let st5 : KMPSState :=
    { stR with
      head := { stR.head with mode := 5 },
      tour := { stR.tour with steps := stR.tour.steps + 1, ret := retM } }
  have hrIn := kmpsSingle_tourLoops hcore (w := w) (st := stR) (st' := st5)
    (hin := hinR) (cat := catR) hlo hhi hieq hceq hstep hBR hcatR rfl rfl
  obtain ⟨htnB, htsiB, _, _, htc2B, htgB, htlrB⟩ := hBR.tour_le
  have hB5 : st5.Bounded B :=
    (hBR.with_head_mode ((by decide : 5 ≤ 64).trans hp.sixtyfour_le_B)).with_tour htnB htsiB
      (hret64.trans hp.sixtyfour_le_B) hstepB htc2B htgB htlrB
  obtain ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
    hreach5, hB1⟩ := reaches_tourStep_of_state hcore st5 catR hlenR hp rfl xR
      hn hd hsliceR hoffB hoffC hB5 hinR (hieq ▸ hinR) hcatR (hceq ▸ hcatR)
  exact ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1,
    by simpa only [st5, hfwd, ↓reduceIte] using hslice1, hout1,
    by simpa only [st5, hfwd, ↓reduceIte] using hrIn.trans hreach5,
    by simpa only [st5, hfwd, ↓reduceIte] using hB1⟩

/-- Shared forward Euler-tour prefix induction used by both `reaches_sizeTest_gen` (`mode 10`) and
`reaches_findRank_gen` (`mode 11`). -/
private theorem reaches_fwdTour_prefix {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (mode : ℕ) (hmode : st.head.mode = mode) (hmode0 : mode ≠ 0)
    (hn0 : st.tour.node = 0) (hd0 : st.tour.dir = true) (hs0 : st.tour.steps = 0)
    (cntFn : ℕ → ℕ) (hc0 : st.tour.cnt = cntFn 0)
    (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) (T : ℕ)
    (hstep : ∀ r < T,
      let F := ptmForest M eS w s c
      let σ := catSlice cat st.comp.actOff c
      let xR := F.tourNext^[r] ((none, σ), true)
      let xNext := F.tourNext^[r + 1] ((none, σ), true)
      ∀ (catR : List Bool) (inR catRPos scanI retR : ℕ) (scanU : Bool) (hinR : inR < w.length + 2),
        catR.length = cTot → catRPos ≤ cTot →
        catSlice catR st.comp.actOff c = LocalCatForest.tourTape xR →
        let stR : KMPSState :=
          { st with
            head := { st.head with
              mode := mode, inPos := inR, tgtIn := inR, catPos := catRPos, tgtCat := catRPos },
            tour := { st.tour with
              node := valOf (LocalCatForest.tourCode xR), dir := xR.2, scanUp := scanU,
              scanIdx := scanI, ret := retR, steps := r, cnt := cntFn r } }
        stR.Bounded B →
        ∃ (cat1 : List Bool) (in1 cat1Pos scanI1 ret1 : ℕ) (scanU1 : Bool)
          (hin1 : in1 < w.length + 2),
          cat1.length = cTot ∧ cat1Pos ≤ cTot ∧
          catSlice cat1 st.comp.actOff c = LocalCatForest.tourTape xNext ∧
          (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
            cat1.getD j false = catR.getD j false) ∧
          let stNext : KMPSState :=
            { st with
              head := { st.head with
                mode := mode, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
              tour := { st.tour with
                node := valOf (LocalCatForest.tourCode xNext), dir := xNext.2, scanUp := scanU1,
                scanIdx := scanI1, ret := ret1, steps := r + 1, cnt := cntFn (r + 1) } }
          KMPSGenReaches mach w B cTot (kmpsCfg w stR hinR catR) (kmpsCfg w stNext hin1 cat1) ∧
            stNext.Bounded B) :
    let F := ptmForest M eS w s c
    let σ := catSlice cat st.comp.actOff c
    let xT := F.tourNext^[T] ((none, σ), true)
    ∃ (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff c = LocalCatForest.tourTape xT ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let stT : KMPSState :=
        { st with
          head := { st.head with
            mode := mode, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode xT), dir := xT.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := T, cnt := cntFn T } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stT hin' cat') ∧
        stT.Bounded B := by
  induction T with
  | zero =>
    have hal := reaches_align_gen hcore st cat (by omega) hB hin htgtIn hcat htgtCat
    have hstEq := kmpsState_align_tour_zero st mode (cntFn 0) hmode hn0 hd0 hs0 hc0
    refine ⟨cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, st.tour.ret, st.tour.scanUp,
      htgtIn, hlenCat, htgtCat, rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · simpa only [Function.iterate_zero_apply, LocalCatForest.tourCode_mk, valOf, ← hstEq] using hal
    · simpa only [Function.iterate_zero_apply, LocalCatForest.tourCode_mk, valOf, ← hstEq] using
        hB.with_head_align
  | succ r ih =>
    obtain ⟨catR, inR, catRPos, scanI, retR, scanU, hinR, hlenR, hcatR, hsliceR, houtR,
      hreachR, hBR⟩ := ih fun j hj => hstep j (by omega)
    obtain ⟨cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
      hreachS, hB1⟩ := hstep r (Nat.lt_succ_self r) catR inR catRPos scanI retR scanU hinR
      hlenR hcatR hsliceR hBR
    exact ⟨cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, hlen1, hcat1, hslice1,
      fun j hj hout => (hout1 j hj hout).trans (houtR j hj hout), hreachR.trans hreachS, hB1⟩

private theorem not_return_root_bool {W c : ℕ} {F : LocalCatForest W c} {σ : Fin c → Bool}
    {r : ℕ} (hr : r < 2 * (F.treeFinset σ).card) :
    (decide (0 < r) && decide (valOf (LocalCatForest.tourCode
      (F.tourNext^[r] ((none, σ), true))) = 0) &&
      (F.tourNext^[r] ((none, σ), true)).2) = false :=
  Bool.eq_false_iff.mpr fun h => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases hc : LocalCatForest.tourCode (F.tourNext^[r] ((none, σ), true)) with
    | none => exact F.tourNext_ne_root_true h.1.1 hr ⟨hc, h.2⟩
    | some _ => simp [hc, valOf] at h

/-- Tree-size test (`mode 10`) for any `IsKMPSCoreMachine`: walks forward from `((none, σ), true)`
up to `2 * K` steps; if `|treeFinset σ| < K`, stops at `steps = 2 * |treeFinset σ| < 2 * K`
restoring `cat` bit-for-bit; otherwise stops at `steps = 2 * K`. -/
theorem reaches_sizeTest_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (hmode : st.head.mode = 10) (hfwd : st.tour.fwd = true)
    (hn0 : st.tour.node = 0) (hd0 : st.tour.dir = true)
    (hs0 : st.tour.steps = 0) (hgoal : st.tour.goal = 2 * st.params.kThr)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let F := ptmForest M eS w s c
    let σ := catSlice cat st.comp.actOff c
    let T := min (2 * (F.treeFinset σ).card) (2 * st.params.kThr)
    let x' := F.tourNext^[T] ((none, σ), true)
    ∃ (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      ((F.treeFinset σ).card < st.params.kThr → cat' = cat) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := T } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro F σ T x'
  have hNpos : 0 < (F.treeFinset σ).card :=
    Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree σ)⟩
  obtain ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', hslice', hout',
    hreachT, hBT⟩ := reaches_fwdTour_prefix hcore (s := s) (c := c) st cat hlenCat 10 hmode
    (by decide) hn0 hd0 hs0 (fun _ => st.tour.cnt) rfl hB hin htgtIn hcat htgtCat T fun r hr => by
    intro F' σ' xR xNext catR inR catRPos scanI retR scanU hinR hlenR hcatR hsliceR stR hBR
    have hltGoal := (lt_of_lt_of_le hr (Nat.min_le_right _ _)).trans_eq hgoal.symm
    obtain ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
      hreachS, hB1⟩ := reaches_tourLoop_step hcore stR catR hlenR hp
        (by simp [stR]) (by simp [stR]) rfl rfl hfwd 10 (by decide)
        (le_trans hltGoal hBR.tour_le.2.2.2.2.2.1) hinR hcatR
        (by simp [kmpsStepTourLoops, stR, xR, F', σ', F, σ, hltGoal,
          not_return_root_bool (lt_of_lt_of_le hr (Nat.min_le_left _ _))])
        xR rfl rfl hsliceR hoffB hoffC hBR
    have hnext : F.tourNext xR = xNext := (Function.iterate_succ_apply' F.tourNext r _).symm
    exact ⟨cat1, in1, cat1Pos, scanI1, 10, scanU1, hin1, hlen1, hcat1,
      by simpa only [stR, hnext, F] using hslice1, hout1,
      by simpa only [stR, hnext, F] using hreachS, by simpa only [stR, hnext, F] using hB1⟩
  have hsmall_spec (hsm : (F.treeFinset σ).card < st.params.kThr) :
      T = 2 * (F.treeFinset σ).card ∧ x' = ((none, σ), true) :=
    let hTeq : T = 2 * (F.treeFinset σ).card := Nat.min_eq_left (by omega)
    ⟨hTeq, by simpa only [x', hTeq] using (F.tourNext_tree_spec σ).1⟩
  let stT := tourStage st 10 inP' catP'
    { st.tour with
      node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
      scanIdx := scanI', ret := ret', steps := T }
  have hrEnd := kmpsSingle_tourLoops hcore (w := w) (st := stT)
    (st' := { stT with head := { stT.head with mode := st.tour.loopRet } }) (hin := hin')
    (cat := cat') (by simp [stT]) (by simp [stT]) rfl rfl
    (if hsm : (F.treeFinset σ).card < st.params.kThr then by
        simp [kmpsStepTourLoops, stT, (hsmall_spec hsm).2, valOf, (hsmall_spec hsm).1, hNpos]
      else by simp [kmpsStepTourLoops, stT,
        show ¬ T < st.tour.goal from hgoal ▸ not_lt_of_ge (le_min (by omega) le_rfl)])
    hBT hcatP' rfl rfl
  exact ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', hslice', hout',
    fun hsm => list_eq_of_slice_and_outside hlenCat hlen'
      (hslice'.trans (congrArg LocalCatForest.tourTape (hsmall_spec hsm).2)) hout',
    hreachT.trans hrEnd, hBT.with_head_mode hB.tour_le.2.2.2.2.2.2⟩

/-- Tree-size test (`mode 10`): walks forward from `((none, σ), true)` up to `2 * K` steps;
if `|treeFinset σ| < K`, stops at `steps = 2 * |treeFinset σ| < 2 * K` restoring `cat` bit-for-bit;
otherwise stops at `steps = 2 * K` at `F.tourNext^[2 * K] ((none, σ), true)`. -/
theorem reaches_sizeTest {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 10) (hfwd : st.tour.fwd = true)
    (hn0 : st.tour.node = 0) (hd0 : st.tour.dir = true)
    (hs0 : st.tour.steps = 0) (hgoal : st.tour.goal = 2 * st.params.kThr)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let F := ptmForest M eS w p.s p.c
    let σ := catSlice cat st.comp.actOff p.c
    let T := min (2 * (F.treeFinset σ).card) (2 * p.kThr)
    let x' := F.tourNext^[T] ((none, σ), true)
    ∃ (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      ((F.treeFinset σ).card < p.kThr → cat' = cat) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := T } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  obtain ⟨hpOk, hoffB, hoffC⟩ := kmpsParams_core_off M eS dM pM hcTot hp hoff
  have hres := reaches_sizeTest_gen (isKMPSCoreMachine_kmpsStepMachine M eS dM pM) st cat hlenCat
    hpOk hmode hfwd hn0 hd0 hs0 hgoal hoffB hoffC hB hin htgtIn hcat htgtCat
  rwa [congrArg KMPSParams.kThr hp] at hres

private theorem findRank_stop_exists {W c : ℕ} (F : LocalCatForest W c) (σ : Fin c → Bool)
    {goal K : ℕ} (hgoal : goal ≤ K)
    (hsmallOrLt : goal < (F.treeFinset σ).card ∨ (F.treeFinset σ).card < K) :
    ∃ T ≤ 2 * K,
      T ≤ 2 * (F.treeFinset σ).card ∧
      (∀ r < T, ¬((F.tourNext^[r] ((none, σ), true)).2 = true ∧
          F.enterCount ((none, σ), true) r = goal)) ∧
      ((goal < (F.treeFinset σ).card ∧ T < 2 * (F.treeFinset σ).card ∧
          (F.tourNext^[T] ((none, σ), true)).2 = true ∧
          F.enterCount ((none, σ), true) T = goal) ∨
       ((F.treeFinset σ).card ≤ goal ∧ T = 2 * (F.treeFinset σ).card)) := by
  have hNpos : 0 < (F.treeFinset σ).card :=
    Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree σ)⟩
  by_cases hlt : goal < (F.treeFinset σ).card
  · obtain ⟨t, ⟨ht, hdir, hcnt⟩, huniq⟩ := F.existsUnique_tourStep_of_rank σ hlt
    exact ⟨t, (F.step_le_two_mul_enterCount hdir).trans
      (Nat.mul_le_mul_left 2 (hcnt.le.trans hgoal)), ht.le,
      fun r hr ⟨hd', hc'⟩ => ne_of_lt hr (huniq r ⟨lt_of_lt_of_le hr ht.le, hd', hc'⟩),
      Or.inl ⟨hlt, ht, hdir, hcnt⟩⟩
  · have hsm := hsmallOrLt.resolve_left hlt
    refine ⟨2 * (F.treeFinset σ).card, by omega, le_rfl, fun r hr ⟨_, hc'⟩ => ?_,
      Or.inr ⟨by omega, rfl⟩⟩
    have hle := F.enterCount_mono ((none, σ), true) (by omega : r ≤ 2 * (F.treeFinset σ).card - 1)
    rw [F.enterCount_full_tree] at hle
    omega

/-- Pre-order rank finder (`modes 11..12`) for any `IsKMPSCoreMachine`: walks forward from
`((none, σ), true)` looking for discovery rank `goal ≤ K`. -/
theorem reaches_findRank_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (hmode : st.head.mode = 11) (hfwd : st.tour.fwd = true)
    (hn0 : st.tour.node = 0) (hd0 : st.tour.dir = true)
    (hs0 : st.tour.steps = 0) (hc0 : st.tour.cnt = 0)
    (hgoal : st.tour.goal ≤ st.params.kThr)
    (hsmallOrLt : st.tour.goal < ((ptmForest M eS w s c).treeFinset
      (catSlice cat st.comp.actOff c)).card ∨
      ((ptmForest M eS w s c).treeFinset (catSlice cat st.comp.actOff c)).card < st.params.kThr)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let F := ptmForest M eS w s c
    let σ := catSlice cat st.comp.actOff c
    ∃ (T cnt' : ℕ) (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool)
      (hin' : inP' < w.length + 2),
      let x' := F.tourNext^[T] ((none, σ), true)
      T ≤ 2 * st.params.kThr ∧ cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      (st.tour.goal < (F.treeFinset σ).card →
        T < 2 * (F.treeFinset σ).card ∧ x'.2 = true ∧
        F.enterCount ((none, σ), true) T = st.tour.goal ∧ cnt' = st.tour.goal) ∧
      ((F.treeFinset σ).card ≤ st.tour.goal →
        x' = ((none, σ), true) ∧ cat' = cat) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := T, cnt := cnt' } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro F σ
  obtain ⟨T, hT2K, hT2N, hnotStop, hstopSpec⟩ := findRank_stop_exists F σ hgoal hsmallOrLt
  obtain ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', hslice', hout',
    hreachT, hBT⟩ := reaches_fwdTour_prefix hcore (s := s) (c := c) st cat hlenCat 11 hmode
    (by decide) hn0 hd0 hs0 (fun r => F.enterCount ((none, σ), true) r) hc0 hB hin htgtIn hcat
    htgtCat T fun r hr => by
      intro F' σ' xR xNext catR inR catRPos scanI retR scanU hinR hlenR hcatR hsliceR stR hBR
      have hc1 : (xR.2 && decide (F.enterCount ((none, σ), true) r = st.tour.goal)) = false :=
        Bool.eq_false_iff.mpr fun h =>
          hnotStop r hr (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h)
      have hTB := le_trans hr (hT2K.trans hp.two_kThr_le_B)
      obtain ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
        hreachS, hB1⟩ := reaches_tourLoop_step hcore stR catR hlenR hp (by simp [stR])
          (by simp [stR]) rfl rfl hfwd 12 (by decide) hTB hinR hcatR
          (by simp [kmpsStepTourLoops, stR, xR, F', σ', F, σ, hc1,
            not_return_root_bool (lt_of_lt_of_le hr hT2N)])
          xR rfl rfl hsliceR hoffB hoffC hBR
      have hnext : F.tourNext xR = xNext := (Function.iterate_succ_apply' F.tourNext r _).symm
      let st12 := tourStage st 12 in1 cat1Pos
        { st.tour with
          node := valOf (LocalCatForest.tourCode xNext), dir := xNext.2,
          scanUp := scanU1, scanIdx := scanI1, ret := 12, steps := r + 1,
          cnt := F.enterCount ((none, σ), true) r }
      have hB12 : st12.Bounded B := by simpa only [st12, stR, hnext, F] using hB1
      have hr12 := kmpsSingle_tourLoops hcore (w := w) (st := st12)
        (st' := tourStage st 11 in1 cat1Pos
          { st12.tour with cnt := F.enterCount ((none, σ), true) (r + 1) })
        (hin := hin1) (cat := cat1) (by simp [st12]) (by simp [st12]) rfl rfl
        (by simp [st12, tourStage, xNext, F', σ', F, σ, kmpsStepTourLoops,
          LocalCatForest.enterCount])
        hB12 hcat1 rfl rfl
      obtain ⟨htn12, htsi12, htr12, hts12, _, htg12, htlr12⟩ := hB12.tour_le
      exact ⟨cat1, in1, cat1Pos, scanI1, 12, scanU1, hin1, hlen1, hcat1,
        by simpa only [stR, hnext, F] using hslice1, hout1,
        (by simpa only [st12, stR, hnext, F] using hreachS :
          KMPSGenReaches mach w B cTot _ (kmpsCfg w st12 hin1 cat1)).trans hr12,
        (hB12.with_head_mode ((by decide : 11 ≤ 64).trans hp.sixtyfour_le_B)).with_tour htn12
          htsi12 htr12 hts12 ((F.enterCount_le_step ((none, σ), true) (r + 1)).trans hTB)
          htg12 htlr12⟩
  let x' := F.tourNext^[T] ((none, σ), true)
  have hfull (hTeq : T = 2 * (F.treeFinset σ).card) : x' = ((none, σ), true) := by
    simpa only [x', hTeq] using (F.tourNext_tree_spec σ).1
  let stT := tourStage st 11 inP' catP'
    { st.tour with
      node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
      scanIdx := scanI', ret := ret', steps := T, cnt := F.enterCount ((none, σ), true) T }
  have hrEnd := kmpsSingle_tourLoops hcore (w := w) (st := stT)
    (st' := { stT with head := { stT.head with mode := st.tour.loopRet } })
    (hin := hin') (cat := cat') (by simp [stT]) (by simp [stT]) rfl rfl
    (hstopSpec.elim (fun ⟨_, _, hdT, hcT⟩ => by simp [kmpsStepTourLoops, stT, x', hdT, hcT])
      fun ⟨_, hTeq⟩ => by simp [kmpsStepTourLoops, stT, hfull hTeq, valOf, hTeq,
        Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree σ)⟩]) hBT hcatP' rfl rfl
  exact ⟨T, F.enterCount ((none, σ), true) T, cat', inP', catP', scanI', ret', scanU', hin',
    hT2K, hlen', hcatP', hslice', hout',
    fun _ => hstopSpec.elim (fun ⟨_, ht, hdT, hcT⟩ => ⟨ht, hdT, hcT, hcT⟩) fun _ => by omega,
    fun _ => hstopSpec.elim (fun _ => by omega) fun ⟨_, hTeq⟩ => ⟨hfull hTeq,
      list_eq_of_slice_and_outside hlenCat hlen'
        (hslice'.trans (congrArg LocalCatForest.tourTape (hfull hTeq))) hout'⟩,
    hreachT.trans hrEnd, hBT.with_head_mode hB.tour_le.2.2.2.2.2.2⟩

/-- Pre-order rank finder (`modes 11..12`): walks forward from `((none, σ), true)` looking for
discovery rank `goal ≤ K`. -/
theorem reaches_findRank {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 11) (hfwd : st.tour.fwd = true)
    (hn0 : st.tour.node = 0) (hd0 : st.tour.dir = true)
    (hs0 : st.tour.steps = 0) (hc0 : st.tour.cnt = 0)
    (hgoal : st.tour.goal ≤ st.params.kThr)
    (hsmallOrLt : st.tour.goal < ((ptmForest M eS w st.params.s st.params.c).treeFinset
      (catSlice cat st.comp.actOff st.params.c)).card ∨
      ((ptmForest M eS w st.params.s st.params.c).treeFinset
        (catSlice cat st.comp.actOff st.params.c)).card < st.params.kThr)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let F := ptmForest M eS w p.s p.c
    let σ := catSlice cat st.comp.actOff p.c
    ∃ (T cnt' : ℕ) (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool)
      (hin' : inP' < w.length + 2),
      let x' := F.tourNext^[T] ((none, σ), true)
      T ≤ 2 * p.kThr ∧ cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      (st.tour.goal < (F.treeFinset σ).card →
        T < 2 * (F.treeFinset σ).card ∧ x'.2 = true ∧
        F.enterCount ((none, σ), true) T = st.tour.goal ∧ cnt' = st.tour.goal) ∧
      ((F.treeFinset σ).card ≤ st.tour.goal →
        x' = ((none, σ), true) ∧ cat' = cat) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := T, cnt := cnt' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  obtain ⟨hpOk, hoffB, hoffC⟩ := kmpsParams_core_off M eS dM pM hcTot hp hoff
  rw [congrArg KMPSParams.s hp, congrArg KMPSParams.c hp] at hsmallOrLt
  have hres := reaches_findRank_gen (isKMPSCoreMachine_kmpsStepMachine M eS dM pM) st cat hlenCat
    hpOk hmode hfwd hn0 hd0 hs0 hc0 hgoal hsmallOrLt hoffB hoffC hB hin htgtIn hcat htgtCat
  rwa [congrArg KMPSParams.kThr hp] at hres

/-- Base/early-exit case of `reaches_unwindBounded_gen`: when `mode = 13` terminates immediately. -/
private theorem reaches_unwindBounded_exit {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (rem : ℕ) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B) (hmode : st.head.mode = 13)
    (hnode : st.tour.node ≤ st.params.wCard) (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstop : (st.tour.node = 0 ∧ st.tour.dir = true) ∨ st.tour.steps = st.tour.goal)
    (hbr :
      let W := ptmWCard k (Fintype.card State) w.length s c
      let F := ptmForest M eS w s c
      let x : LocalCatForest.Vertex W c × Bool :=
        ((nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq),
          catSlice cat st.comp.actOff c), st.tour.dir)
      (if (LocalCatForest.tourCode x).isNone && x.2 then some st.tour.cnt else none) =
        boundedRankAux F rem x st.tour.cnt) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    let F := ptmForest M eS w s c
    let x : LocalCatForest.Vertex W c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq),
          catSlice cat st.comp.actOff c), st.tour.dir)
    ∃ (sp cnt' : ℕ) (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (fwd' scanU' : Bool)
      (hin' : inP' < w.length + 2),
      let x' := F.tourPrev^[sp] x
      sp ≤ rem ∧ cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      ((if (LocalCatForest.tourCode x').isNone && x'.2 then some cnt' else none) =
        boundedRankAux F rem x st.tour.cnt) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            fwd := fwd', node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI', ret := ret', steps := st.tour.steps + sp,
            cnt := cnt' } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro W F x
  have hnw : st.tour.node ≤ W := le_of_le_of_eq hnode hp.wCard_eq
  have hr13 := reaches_align_tourLoops hcore (w := w) (st := st) (st' := tourLoopExitState st)
    (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
    (by rcases hstop with ⟨h1, h2⟩ | h3 <;> simp [kmpsStepTourLoops, tourLoopExitState, *])
    rfl rfl
  have hstEq : tourLoopExitState st = tourStage st st.tour.loopRet st.head.tgtIn st.head.tgtCat
      { st.tour with node := valOf (nodeOf W st.tour.node hnw), steps := st.tour.steps + 0 } := by
    simp [tourLoopExitState, tourStage, valOf_nodeOf hnw]
  exact ⟨0, st.tour.cnt, cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, st.tour.ret,
    st.tour.fwd, st.tour.scanUp, htgtIn, Nat.zero_le _, hlenCat, htgtCat, rfl, fun _ _ _ => rfl,
    hbr,
    by simpa only [Function.iterate_zero_apply, x, LocalCatForest.tourCode_mk, ← hstEq] using hr13,
    by simpa only [Function.iterate_zero_apply, x, LocalCatForest.tourCode_mk, ← hstEq] using
      tourLoopExitState_bounded hB⟩

/-- Bounded backward unwind (`mode 13`) for any `IsKMPSCoreMachine`: tracks
`boundedRankAux F (goal - steps) x cnt` step-by-step using `tourPrev`, returning to `mode = loopRet`
with exact `steps ≤ goal` and `cnt`. -/
theorem reaches_unwindBounded_gen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState} (hcore : IsKMPSCoreMachine M eS mach)
    {w : List Bool} {s c B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s c st.params B)
    (hmode : st.head.mode = 13) (hnode : st.tour.node ≤ st.params.wCard)
    (hsteps : st.tour.steps ≤ st.tour.goal)
    (hgoalB : st.tour.cnt + (st.tour.goal - st.tour.steps) ≤ B)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let W := ptmWCard k (Fintype.card State) w.length s c
    let F := ptmForest M eS w s c
    let x : LocalCatForest.Vertex W c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode hp.wCard_eq),
          catSlice cat st.comp.actOff c), st.tour.dir)
    ∃ (sp cnt' : ℕ) (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (fwd' scanU' : Bool)
      (hin' : inP' < w.length + 2),
      let x' := F.tourPrev^[sp] x
      sp ≤ st.tour.goal - st.tour.steps ∧ cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      ((if (LocalCatForest.tourCode x').isNone && x'.2 then some cnt' else none) =
        boundedRankAux F (st.tour.goal - st.tour.steps) x st.tour.cnt) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            fwd := fwd', node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI', ret := ret', steps := st.tour.steps + sp,
            cnt := cnt' } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro W F
  generalize hrem : st.tour.goal - st.tour.steps = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    refine reaches_unwindBounded_exit hcore st cat 0 hlenCat hp hmode hnode hB
      hin htgtIn hcat htgtCat (Or.inr (by omega)) ?_
    simp only [boundedRankAux]
    cases nodeOf W st.tour.node _ <;> cases st.tour.dir <;> simp
  | succ r ih =>
    have hnw : st.tour.node ≤ W := le_of_le_of_eq hnode hp.wCard_eq
    by_cases hrt : st.tour.node = 0 ∧ st.tour.dir = true
    · exact reaches_unwindBounded_exit hcore st cat (r + 1) hlenCat hp hmode hnode hB
        hin htgtIn hcat htgtCat (Or.inl hrt) (by simp [boundedRankAux, nodeOf, hrt.1, hrt.2])
    · have hcond : ((decide (st.tour.node = 0) && st.tour.dir) ||
          decide (st.tour.steps = st.tour.goal)) = false :=
        Bool.eq_false_iff.mpr (by simp [hrt, show st.tour.steps ≠ st.tour.goal by omega])
      let cnt1 := st.tour.cnt + if st.tour.dir then 1 else 0
      have hcnt1 : cnt1 ≤ st.tour.cnt + 1 := Nat.add_le_add_left (by cases st.tour.dir <;> decide) _
      obtain ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, _, hout1,
        hnode_next, hst13x, hreach1, hB1⟩ :=
        reaches_tourLoop_enter5 (fwd1 := false) (cnt1 := cnt1) hcore st cat hlenCat hp hmode
          ⟨by decide, by decide⟩ hnode
          (lt_of_lt_of_le (by omega : st.tour.steps < st.tour.goal) hB.tour_le.2.2.2.2.2.1)
          (by omega) hoffB hoffC hB hin htgtIn hcat htgtCat
          (by simp [kmpsStepTourLoops, hmode, hcond, cnt1])
      simp only [Bool.false_eq_true, ↓reduceIte] at hnode_next hst13x hreach1 hB1
      let x0 : LocalCatForest.Vertex W c × Bool :=
        ((nodeOf W st.tour.node hnw, catSlice cat st.comp.actOff c), st.tour.dir)
      let xPrev := F.tourPrev x0
      obtain ⟨sp, cnt', cat', inP', catP', scanI', ret', fwd', scanU', hin', hs_le, hlen', hcatP',
        hslice', hout', hbr', hreach2, hB2⟩ :=
        ih (tourStage st 13 in1 cat1Pos
          { st.tour with
            fwd := false, node := valOf (LocalCatForest.tourCode xPrev), dir := xPrev.2,
            scanUp := scanU1, scanIdx := scanI1, ret := 13, steps := st.tour.steps + 1,
            cnt := cnt1 }) cat1 hlen1 hp rfl hnode_next
          (show st.tour.steps + 1 ≤ st.tour.goal by omega)
          (show cnt1 + (st.tour.goal - (st.tour.steps + 1)) ≤ B by omega)
          hoffB hoffC hB1 hin1 hin1 hcat1 hcat1
          (show st.tour.goal - (st.tour.steps + 1) = r by omega)
      have hnr : ¬(nodeOf W st.tour.node hnw = none ∧ st.tour.dir = true) := fun ⟨hn, hd⟩ =>
        hrt ⟨(valOf_nodeOf hnw).symm.trans (congrArg valOf hn), hd⟩
      have hsteps_eq : st.tour.steps + 1 + sp = st.tour.steps + (sp + 1) := by omega
      dsimp only [tourStage, xPrev, x0, F, W] at hnr hst13x hslice' hbr' hreach2 hB2 ⊢
      exact ⟨sp + 1, cnt', cat', inP', catP', scanI', ret', fwd', scanU', hin', by omega,
        hlen', hcatP', by simpa only [Function.iterate_succ_apply, hst13x] using hslice',
        fun j hj hout => (hout' j hj hout).trans (hout1 j hj hout),
        by simpa only [Function.iterate_succ_apply, boundedRankAux, hnr, ↓reduceIte, cnt1,
          hst13x] using hbr',
        by simpa only [Function.iterate_succ_apply, hst13x, hsteps_eq] using
          hreach1.trans hreach2,
        by simpa only [Function.iterate_succ_apply, hst13x, hsteps_eq] using hB2⟩

/-- Bounded backward unwind (`mode 13`): tracks `boundedRankAux F (goal - steps) x cnt` step-by-step
using `tourPrev`, returning to `mode = loopRet` with exact `steps ≤ goal` and `cnt`. -/
theorem reaches_unwindBounded {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 13) (hnode : st.tour.node ≤ st.params.wCard)
    (hsteps : st.tour.steps ≤ st.tour.goal)
    (hgoalB : st.tour.cnt + (st.tour.goal - st.tour.steps) ≤
      kmpsRegBound k (Fintype.card State) dM pM w.length)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let x : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node (le_of_le_of_eq hnode
          ((congrArg KMPSParams.wCard hp).trans (kmpsParams_wCard_eq M eS dM pM w))),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
    ∃ (s cnt' : ℕ) (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (fwd' scanU' : Bool)
      (hin' : inP' < w.length + 2),
      let x' := F.tourPrev^[s] x
      s ≤ st.tour.goal - st.tour.steps ∧ cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      ((if (LocalCatForest.tourCode x').isNone && x'.2 then some cnt' else none) =
        boundedRankAux F (st.tour.goal - st.tour.steps) x st.tour.cnt) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            fwd := fwd', node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI', ret := ret', steps := st.tour.steps + s,
            cnt := cnt' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  obtain ⟨hpOk, hoffB, hoffC⟩ := kmpsParams_core_off M eS dM pM hcTot hp hoff
  exact reaches_unwindBounded_gen (isKMPSCoreMachine_kmpsStepMachine M eS dM pM) st cat hlenCat
    hpOk hmode hnode hsteps hgoalB hoffB hoffC hB hin htgtIn hcat htgtCat

end Cslib.Complexity.CatalyticStep
