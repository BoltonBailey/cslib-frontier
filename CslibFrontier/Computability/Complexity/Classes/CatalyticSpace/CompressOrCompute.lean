/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CPrL
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSTour
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSMatrix
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Tactic.Ring

/-!
# KMPS Compress-or-Compute Engine and Catalytic Class Collapses

Formalizes the Koucký–Mertz–Pyne–Sami (*Collapsing Catalytic Classes*, arXiv:2504.08444v1,
§1.3, Theorems 1–2) compress-or-compute simulation natively on `Cslib.Complexity`:

- Small-tree 1-clean-carry-bit streaming threshold evaluator (`modes 33..39`).
- Brute-force fallback search and cleanup (`modes 40..52`).
- Recursive Euler-tour compression and exact unwinding (`modes 53..56`).

## Main results

- `Cslib.Complexity.CL_eq_CPrL`: `CL = CPrL` (KMPS Theorem 2).
- `Cslib.Complexity.CL_eq_CNL`: `CL = CNL` (KMPS Theorem 1).
- `Cslib.Complexity.CL_eq_coCNL`: `CL = coCNL` (corollary of KMPS Theorem 1 and `coCL = CL`).
- `Cslib.Complexity.CNL_eq_coCNL`: `CNL = coCNL` (catalytic Immerman–Szelepcsényi).
- `Cslib.Complexity.CL_eq_CBPL`: `CL = CBPL`.

## References

- [KouckyMertzPyneSami2025] M. Koucký, I. Mertz, E. Pyne, and S. Sami,
  *Collapsing Catalytic Classes*, arXiv:2504.08444v1 (2025).
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Parameter equations and offset bounds -/

/-- Shared compression-stack offset and power-of-two bounds for `reaches_compPush` and
`reaches_compPop`. -/
private theorem compOffsets_bounds {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) {t : ℕ}
    (ht : t + 1 < (kmpsParams M eS dM pM w).mSteps) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    0 + p.c ≤ p.extraBase ∧
    (p.c + t * p.b) + 2 * p.b ≤ p.extraBase ∧
    (p.c + (t + 1) * p.b) + p.b ≤ p.extraBase ∧
    2 ^ (2 * p.b) ≤ B ∧ 2 ^ p.b ≤ B := by
  intro p B
  obtain ⟨_, _, _, _, _, _, hcNeed_B, _, _, _, _, _, h2kC, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  have hex := kmpsParams_extraBase_eq M eS dM pM w
  have hkEq := kmpsParams_kThr_eq M eS dM pM w
  have hmul : (t + 2) * p.b ≤ p.mSteps * p.b :=
    Nat.mul_le_mul_right p.b (by dsimp only [p]; omega)
  have h1 : (p.c + t * p.b) + 2 * p.b = p.c + (t + 2) * p.b := by ring
  have h2 : (p.c + (t + 1) * p.b) + p.b = (p.c + t * p.b) + 2 * p.b := by ring
  have h2b_le : 2 ^ p.b ≤ 2 ^ (2 * p.b) := Nat.pow_le_pow_right (by decide) (by omega)
  dsimp only [p, B] at hex hkEq hmul h1 h2 h2b_le ⊢
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ### Fast aligned-step dispatchers (`modes 33..56`) -/

private theorem kmpsStep_aligned_solve {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (x : StepInput KMPSState)
    (h1 : 33 ≤ x.state.head.mode) (h2 : x.state.head.mode ≤ 39)
    (hi : x.state.head.inPos = x.state.head.tgtIn)
    (hc : x.state.head.catPos = x.state.head.tgtCat) :
    kmpsStep M eS dM pM x = kmpsStepSolve x := by
  simp only [kmpsStep]
  have h0 : ¬ x.state.head.mode = 0 := by omega
  have h4 : ¬ x.state.head.mode ≤ 4 := by omega
  have h13 : ¬ x.state.head.mode ≤ 13 := by omega
  have h17 : ¬ x.state.head.mode ≤ 17 := by omega
  have h24 : ¬ x.state.head.mode ≤ 24 := by omega
  have h32 : ¬ x.state.head.mode ≤ 32 := by omega
  simp only [h0, hi, hc, lt_irrefl, h4, h13, h17, h24, h32, h2, ↓reduceIte]

private theorem kmpsStep_aligned_comp {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (x : StepInput KMPSState)
    (h1 : 40 ≤ x.state.head.mode)
    (hi : x.state.head.inPos = x.state.head.tgtIn)
    (hc : x.state.head.catPos = x.state.head.tgtCat) :
    kmpsStep M eS dM pM x = kmpsStepComp x := by
  simp only [kmpsStep]
  have h0 : ¬ x.state.head.mode = 0 := by omega
  have h4 : ¬ x.state.head.mode ≤ 4 := by omega
  have h13 : ¬ x.state.head.mode ≤ 13 := by omega
  have h17 : ¬ x.state.head.mode ≤ 17 := by omega
  have h24 : ¬ x.state.head.mode ≤ 24 := by omega
  have h32 : ¬ x.state.head.mode ≤ 32 := by omega
  have h39 : ¬ x.state.head.mode ≤ 39 := by omega
  simp only [h0, hi, hc, lt_irrefl, h4, h13, h17, h24, h32, h39, ↓reduceIte]

private theorem reaches_align_solve_noflip {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2}
    {htgtIn : st.head.tgtIn < w.length + 2} {cat : List Bool}
    (h1 : 33 ≤ st.head.mode) (h2 : st.head.mode ≤ 39) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepSolve
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ htgtIn) cat) :=
  reaches_align_noflip M eS dM pM (by omega) hB hcat htgtCat
    ((kmpsStep_aligned_solve M eS dM pM _ h1 h2 rfl rfl).trans hstep) hin' hcat'

private theorem kmpsSingle_solve_noflip {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2} {cat : List Bool}
    (h1 : 33 ≤ st.head.mode) (h2 : st.head.mode ≤ 39)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepSolve
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ hin) cat) :=
  kmpsSingle_noflip M eS dM pM
    ((kmpsStep_aligned_solve M eS dM pM _ h1 h2 hi hc).trans hstep) hB hcat hin' hcat'

private theorem reaches_align_comp_noflip {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2}
    {htgtIn : st.head.tgtIn < w.length + 2} {cat : List Bool}
    (h1 : 40 ≤ st.head.mode) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepComp
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ htgtIn) cat) :=
  reaches_align_noflip M eS dM pM (by omega) hB hcat htgtCat
    ((kmpsStep_aligned_comp M eS dM pM _ h1 rfl rfl).trans hstep) hin' hcat'

private theorem kmpsSingle_comp {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2} {cat : List Bool} {fl : Bool}
    (h1 : 40 ≤ st.head.mode)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepComp
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay fl .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w st' (hin' ▸ hin) (if fl then flipBitList cat st.head.catPos else cat)) :=
  kmpsSingle_aligned M eS dM pM
    ((kmpsStep_aligned_comp M eS dM pM _ h1 hi hc).trans hstep) hB hcat hin' hcat'

private theorem kmpsSingle_comp_noflip {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2} {cat : List Bool}
    (h1 : 40 ≤ st.head.mode)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepComp
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ hin) cat) :=
  kmpsSingle_comp M eS dM pM h1 hi hc hstep hB hcat hin' hcat'

private theorem kmpsStepSolve_mode33 (x : StepInput KMPSState) (h : x.state.head.mode = 33) :
    kmpsStepSolve x =
      .cont { x.state with
        head := { x.state.head with mode := 13 },
        tour := { x.state.tour with
          fwd := false, node := x.state.params.initCode + 1, dir := true,
          steps := 0, cnt := 0, goal := 2 * x.state.params.kThr, loopRet := 34 } }
        .stay false .stay := by
  unfold kmpsStepSolve
  simp only [h, ↓reduceIte]

private theorem kmpsStepSolve_mode34 (x : StepInput KMPSState) (h : x.state.head.mode = 34) :
    kmpsStepSolve x =
      .cont { x.state with
        head := { x.state.head with mode := 35 },
        stream := KMPSStream.mk x.state.tour.cnt 0 false false false false false true }
        .stay false .stay := by
  unfold kmpsStepSolve
  simp only [h, show ¬(34 = 33) by decide, ↓reduceIte]

private theorem kmpsStepSolve_mode35 (x : StepInput KMPSState) (h : x.state.head.mode = 35) :
    kmpsStepSolve x =
      if x.state.stream.jBit < x.state.params.bitW then
        let addr := flatMatAddr x.state.params.extraBase (x.state.params.kThr + 1)
          x.state.params.bitW 0 x.state.stream.iStart x.state.params.kThr x.state.stream.jBit
        .cont { x.state with head := { x.state.head with mode := 36, tgtCat := addr } }
          .stay false .stay
      else
        let verdict :=
          x.state.stream.seenHi || (x.state.stream.bitThr && x.state.stream.seenLo)
        .cont { x.state with
          head := { x.state.head with mode := 51 },
          comp := { x.state.comp with ans := verdict } } .stay false .stay := by
  unfold kmpsStepSolve
  simp only [h, show ¬(35 = 33) by decide, show ¬(35 = 34) by decide, ↓reduceIte]

private theorem kmpsStepSolve_mode36 (x : StepInput KMPSState) (h : x.state.head.mode = 36) :
    kmpsStepSolve x =
      .cont { x.state with
        head := { x.state.head with mode := 32 },
        stream := { x.state.stream with tBit := x.catSym.getD false, passSign := true },
        pow := { x.state.pow with stk := 10, stkLen := 1 } } .stay false .stay := by
  unfold kmpsStepSolve
  simp only [h, show ¬(36 = 33) by decide, show ¬(36 = 34) by decide, show ¬(36 = 35) by decide,
    ↓reduceIte]

private theorem kmpsStepSolve_mode37 (x : StepInput KMPSState) (h : x.state.head.mode = 37) :
    kmpsStepSolve x =
      let addr := flatMatAddr x.state.params.extraBase (x.state.params.kThr + 1)
        x.state.params.bitW 0 x.state.stream.iStart x.state.params.kThr x.state.stream.jBit
      .cont { x.state with head := { x.state.head with mode := 38, tgtCat := addr } }
        .stay false .stay := by
  unfold kmpsStepSolve
  simp only [h, show ¬(37 = 33) by decide, show ¬(37 = 34) by decide, show ¬(37 = 35) by decide,
    show ¬(37 = 36) by decide, ↓reduceIte]

private theorem kmpsStepSolve_mode38 (x : StepInput KMPSState) (h : x.state.head.mode = 38) :
    kmpsStepSolve x =
      let sBit := x.catSym.getD false
      let sr := x.state.stream
      let xBit := sBit ^^ sr.tBit ^^ sr.carry
      let carry' := (sr.tBit && xBit) || (sr.tBit && sr.carry) || (xBit && sr.carry)
      let thr := x.state.params.lPow - 2
      .cont { x.state with
        head := { x.state.head with mode := 32 },
        stream := { sr with
          carry := carry',
          seenLo := sr.seenLo || (decide (sr.jBit < thr) && xBit),
          bitThr := sr.bitThr || (decide (sr.jBit = thr) && xBit),
          seenHi := sr.seenHi || (decide (thr < sr.jBit) && xBit),
          passSign := false },
        pow := { x.state.pow with stk := 1, stkLen := 1 } } .stay false .stay := by
  unfold kmpsStepSolve
  simp only [h, show ¬(38 = 33) by decide, show ¬(38 = 34) by decide, show ¬(38 = 35) by decide,
    show ¬(38 = 36) by decide, show ¬(38 = 37) by decide, ↓reduceIte]

private theorem kmpsStepSolve_mode39 (x : StepInput KMPSState) (h : x.state.head.mode = 39) :
    kmpsStepSolve x =
      .cont { x.state with
        head := { x.state.head with mode := 35 },
        stream := { x.state.stream with jBit := x.state.stream.jBit + 1 } }
        .stay false .stay := by
  unfold kmpsStepSolve
  simp only [h, show ¬(39 = 33) by decide, show ¬(39 = 34) by decide, show ¬(39 = 35) by decide,
    show ¬(39 = 36) by decide, show ¬(39 = 37) by decide, show ¬(39 = 38) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode40 (x : StepInput KMPSState) (h : x.state.head.mode = 40) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 10 },
        tour := { x.state.tour with
          fwd := true, node := 0, dir := true, steps := 0, goal := 2 * x.state.params.kThr,
          loopRet := 41 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, ↓reduceIte]

private theorem kmpsStepComp_mode41 (x : StepInput KMPSState) (h : x.state.head.mode = 41) :
    kmpsStepComp x =
      if x.state.tour.steps < 2 * x.state.params.kThr then
        .cont { x.state with head := { x.state.head with mode := 33 } } .stay false .stay
      else
        .cont { x.state with
          head := { x.state.head with mode := 9 },
          tour := { x.state.tour with
            fwd := false, goal := 2 * x.state.params.kThr, steps := 0, loopRet := 42 } }
          .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(41 = 40) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode42 (x : StepInput KMPSState) (h : x.state.head.mode = 42) :
    kmpsStepComp x =
      if x.state.comp.compT + 1 < x.state.params.mSteps then
        .cont { x.state with
          head := { x.state.head with mode := 14 },
          bits := KMPSBits.mk (x.state.params.c + x.state.comp.compT * x.state.params.b)
            (2 * x.state.params.b) 0 0 1 true 43 } .stay false .stay
      else
        .cont { x.state with
          head := { x.state.head with mode := 46 },
          comp := { x.state.comp with actOff := x.state.params.c, inBrute := true } }
          .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(42 = 40) by decide, show ¬(42 = 41) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode43 (x : StepInput KMPSState) (h : x.state.head.mode = 43) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 11 },
        tour := { x.state.tour with
          fwd := true, node := 0, dir := true, steps := 0, cnt := 0,
          goal := x.state.bits.acc, loopRet := 44 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(43 = 40) by decide, show ¬(43 = 41) by decide, show ¬(43 = 42) by decide,
    ↓reduceIte]

private theorem kmpsStepComp_mode44 (x : StepInput KMPSState) (h : x.state.head.mode = 44) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 16 },
        bits := KMPSBits.mk (x.state.params.c + (x.state.comp.compT + 1) * x.state.params.b)
          x.state.params.b 0 x.state.tour.node 1 false 45 } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(44 = 40) by decide, show ¬(44 = 41) by decide, show ¬(44 = 42) by decide,
    show ¬(44 = 43) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode45 (x : StepInput KMPSState) (h : x.state.head.mode = 45) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 40 },
        comp := { x.state.comp with compT := x.state.comp.compT + 1 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(45 = 40) by decide, show ¬(45 = 41) by decide, show ¬(45 = 42) by decide,
    show ¬(45 = 43) by decide, show ¬(45 = 44) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode46 (x : StepInput KMPSState) (h : x.state.head.mode = 46) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 10 },
        tour := { x.state.tour with
          fwd := true, node := 0, dir := true, steps := 0, goal := 2 * x.state.params.kThr,
          loopRet := 47 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(46 = 40) by decide, show ¬(46 = 41) by decide, show ¬(46 = 42) by decide,
    show ¬(46 = 43) by decide, show ¬(46 = 44) by decide, show ¬(46 = 45) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode47 (x : StepInput KMPSState) (h : x.state.head.mode = 47) :
    kmpsStepComp x =
      if x.state.tour.steps < 2 * x.state.params.kThr then
        .cont { x.state with head := { x.state.head with mode := 33 } } .stay false .stay
      else
        .cont { x.state with
          head := { x.state.head with mode := 9 },
          tour := { x.state.tour with
            fwd := false, goal := 2 * x.state.params.kThr, steps := 0, loopRet := 48 } }
          .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(47 = 40) by decide, show ¬(47 = 41) by decide, show ¬(47 = 42) by decide,
    show ¬(47 = 43) by decide, show ¬(47 = 44) by decide, show ¬(47 = 45) by decide,
    show ¬(47 = 46) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode48 (x : StepInput KMPSState) (h : x.state.head.mode = 48) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 49 },
        comp := { x.state.comp with brIdx := 0 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(48 = 40) by decide, show ¬(48 = 41) by decide, show ¬(48 = 42) by decide,
    show ¬(48 = 43) by decide, show ¬(48 = 44) by decide, show ¬(48 = 45) by decide,
    show ¬(48 = 46) by decide, show ¬(48 = 47) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode49 (x : StepInput KMPSState) (h : x.state.head.mode = 49) :
    kmpsStepComp x =
      if x.state.comp.brIdx < x.state.params.c then
        .cont { x.state with head := { x.state.head with
          mode := 50, tgtCat := x.state.params.c + x.state.comp.brIdx } } .stay false .stay
      else .halt false := by
  unfold kmpsStepComp
  simp only [h, show ¬(49 = 40) by decide, show ¬(49 = 41) by decide, show ¬(49 = 42) by decide,
    show ¬(49 = 43) by decide, show ¬(49 = 44) by decide, show ¬(49 = 45) by decide,
    show ¬(49 = 46) by decide, show ¬(49 = 47) by decide, show ¬(49 = 48) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode50 (x : StepInput KMPSState) (h : x.state.head.mode = 50) :
    kmpsStepComp x =
      if x.catSym.getD false then
        .cont { x.state with
          head := { x.state.head with mode := 49 },
          comp := { x.state.comp with brIdx := x.state.comp.brIdx + 1 } } .stay true .stay
      else .cont { x.state with head := { x.state.head with mode := 46 } } .stay true .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(50 = 40) by decide, show ¬(50 = 41) by decide, show ¬(50 = 42) by decide,
    show ¬(50 = 43) by decide, show ¬(50 = 44) by decide, show ¬(50 = 45) by decide,
    show ¬(50 = 46) by decide, show ¬(50 = 47) by decide, show ¬(50 = 48) by decide,
    show ¬(50 = 49) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode51 (x : StepInput KMPSState) (h : x.state.head.mode = 51) :
    kmpsStepComp x =
      if x.state.comp.inBrute then
        .cont { x.state with
          head := { x.state.head with mode := 52 },
          comp := { x.state.comp with brIdx := 0 } } .stay false .stay
      else .cont { x.state with head := { x.state.head with mode := 54 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(51 = 40) by decide, show ¬(51 = 41) by decide, show ¬(51 = 42) by decide,
    show ¬(51 = 43) by decide, show ¬(51 = 44) by decide, show ¬(51 = 45) by decide,
    show ¬(51 = 46) by decide, show ¬(51 = 47) by decide, show ¬(51 = 48) by decide,
    show ¬(51 = 49) by decide, show ¬(51 = 50) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode52 (x : StepInput KMPSState) (h : x.state.head.mode = 52) :
    kmpsStepComp x =
      if x.state.comp.brIdx < x.state.params.c then
        .cont { x.state with head := { x.state.head with
          mode := 53, tgtCat := x.state.params.c + x.state.comp.brIdx } } .stay false .stay
      else
        .cont { x.state with
          head := { x.state.head with mode := 54 },
          comp := { x.state.comp with actOff := 0, inBrute := false } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(52 = 40) by decide, show ¬(52 = 41) by decide, show ¬(52 = 42) by decide,
    show ¬(52 = 43) by decide, show ¬(52 = 44) by decide, show ¬(52 = 45) by decide,
    show ¬(52 = 46) by decide, show ¬(52 = 47) by decide, show ¬(52 = 48) by decide,
    show ¬(52 = 49) by decide, show ¬(52 = 50) by decide, show ¬(52 = 51) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode53 (x : StepInput KMPSState) (h : x.state.head.mode = 53) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 52 },
        comp := { x.state.comp with brIdx := x.state.comp.brIdx + 1 } }
        .stay (x.catSym.getD false) .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(53 = 40) by decide, show ¬(53 = 41) by decide, show ¬(53 = 42) by decide,
    show ¬(53 = 43) by decide, show ¬(53 = 44) by decide, show ¬(53 = 45) by decide,
    show ¬(53 = 46) by decide, show ¬(53 = 47) by decide, show ¬(53 = 48) by decide,
    show ¬(53 = 49) by decide, show ¬(53 = 50) by decide, show ¬(53 = 51) by decide,
    show ¬(53 = 52) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode54 (x : StepInput KMPSState) (h : x.state.head.mode = 54) :
    kmpsStepComp x =
      if x.state.comp.compT = 0 then .halt x.state.comp.ans
      else
        let t' := x.state.comp.compT - 1
        .cont { x.state with
          head := { x.state.head with mode := 14 },
          comp := { x.state.comp with compT := t' },
          bits := KMPSBits.mk (x.state.params.c + (t' + 1) * x.state.params.b)
            x.state.params.b 0 0 1 true 55 } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(54 = 40) by decide, show ¬(54 = 41) by decide, show ¬(54 = 42) by decide,
    show ¬(54 = 43) by decide, show ¬(54 = 44) by decide, show ¬(54 = 45) by decide,
    show ¬(54 = 46) by decide, show ¬(54 = 47) by decide, show ¬(54 = 48) by decide,
    show ¬(54 = 49) by decide, show ¬(54 = 50) by decide, show ¬(54 = 51) by decide,
    show ¬(54 = 52) by decide, show ¬(54 = 53) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode55 (x : StepInput KMPSState) (h : x.state.head.mode = 55) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 13 },
        tour := { x.state.tour with
          fwd := false, node := x.state.bits.acc, dir := true, steps := 0, cnt := 0,
          goal := 2 * x.state.params.kThr, loopRet := 56 } } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(55 = 40) by decide, show ¬(55 = 41) by decide, show ¬(55 = 42) by decide,
    show ¬(55 = 43) by decide, show ¬(55 = 44) by decide, show ¬(55 = 45) by decide,
    show ¬(55 = 46) by decide, show ¬(55 = 47) by decide, show ¬(55 = 48) by decide,
    show ¬(55 = 49) by decide, show ¬(55 = 50) by decide, show ¬(55 = 51) by decide,
    show ¬(55 = 52) by decide, show ¬(55 = 53) by decide, show ¬(55 = 54) by decide, ↓reduceIte]

private theorem kmpsStepComp_mode56 (x : StepInput KMPSState) (h : x.state.head.mode = 56) :
    kmpsStepComp x =
      .cont { x.state with
        head := { x.state.head with mode := 16 },
        bits := KMPSBits.mk (x.state.params.c + x.state.comp.compT * x.state.params.b)
          (2 * x.state.params.b) 0 x.state.tour.cnt 1 false 54 } .stay false .stay := by
  unfold kmpsStepComp
  simp only [h, show ¬(56 = 40) by decide, show ¬(56 = 41) by decide, show ¬(56 = 42) by decide,
    show ¬(56 = 43) by decide, show ¬(56 = 44) by decide, show ¬(56 = 45) by decide,
    show ¬(56 = 46) by decide, show ¬(56 = 47) by decide, show ¬(56 = 48) by decide,
    show ¬(56 = 49) by decide, show ¬(56 = 50) by decide, show ¬(56 = 51) by decide,
    show ¬(56 = 52) by decide, show ¬(56 = 53) by decide, show ¬(56 = 54) by decide,
    show ¬(56 = 55) by decide, ↓reduceIte]

/-! ### Euler-tour unwinding and bit-encoding lemmas -/

private theorem tourPrev_eq_root_of_isNone_and_dir {W c : ℕ} (F : LocalCatForest W c)
    {σ : Fin c → Bool} {t s : ℕ}
    (hnone : LocalCatForest.tourCode (F.tourPrev^[s] (F.tourNext^[t] ((none, σ), true))) = none)
    (hdir : (F.tourPrev^[s] (F.tourNext^[t] ((none, σ), true))).2 = true) :
    F.tourPrev^[s] (F.tourNext^[t] ((none, σ), true)) = ((none, σ), true) := by
  let x₀ : LocalCatForest.Vertex W c × Bool := ((none, σ), true)
  let N := 2 * (F.treeFinset σ).card
  have hNpos : 0 < N := by
    have := Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree σ)⟩
    omega
  have hper : ∀ q r : ℕ, F.tourNext^[q * N + r] x₀ = F.tourNext^[r] x₀ := by
    intro q
    induction q with
    | zero =>
      intro r
      simp
    | succ q ih =>
      intro r
      rw [show (q + 1) * N + r = (q * N + r) + N by ring, Function.iterate_add_apply,
        (F.tourNext_tree_spec σ).1, ih r]
  have hmod : ∀ m : ℕ, F.tourNext^[m] x₀ = F.tourNext^[m % N] x₀ := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m N, mul_comm N (m / N)]
    exact hper (m / N) (m % N)
  have hle : s ≤ s * N + t := (Nat.le_mul_of_pos_right s hNpos).trans (Nat.le_add_right _ _)
  have hshift : F.tourPrev^[s] (F.tourNext^[t] x₀) = F.tourNext^[s * N + t - s] x₀ := by
    conv_lhs =>
      rw [← hper s t, show s * N + t = s + (s * N + t - s) by omega,
        Function.iterate_add_apply, F.tourPrev_iterate_tourNext]
  rw [hshift, hmod] at hnone hdir ⊢
  have hrem0 : (s * N + t - s) % N = 0 := by
    by_contra hne
    exact F.tourNext_ne_root_true (Nat.pos_of_ne_zero hne) (Nat.mod_lt _ hNpos) ⟨hnone, hdir⟩
  rw [hrem0, Function.iterate_zero_apply]

private theorem encodeCatTape_catalyticTape_ofFn {c : ℕ} (σ : Fin c → Bool) :
    encodeCatTape c (catalyticTape (List.ofFn σ)) = σ := by
  funext i
  simp [encodeCatTape, catalyticTape, i.isLt]

private theorem readBitsVal_of_bits_eq {cat : List Bool} {off len x : ℕ} (hx : x < 2 ^ len)
    (hget : ∀ i < len, cat.getD (off + i) false = x.testBit i) :
    readBitsVal cat off len = x := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_readBitsVal]
  by_cases hi : i < len
  · simp only [hi, ↓reduceIte]
    exact hget i hi
  · simp only [hi, ↓reduceIte]
    exact (Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Extract root return and rank match from `reaches_unwindBounded` output and `boundedRank`. -/
private theorem unwindBounded_of_rank {W c : ℕ} (F : LocalCatForest W c) {σ : Fin c → Bool}
    {K T s cnt r : ℕ} {x : LocalCatForest.Vertex W c × Bool}
    (hT : F.tourNext^[T] ((none, σ), true) = x) (hd : x.2 = true)
    (hbr : boundedRank F K x.1 = some r)
    (hbrU : (if (LocalCatForest.tourCode (F.tourPrev^[s] x)).isNone && (F.tourPrev^[s] x).2
      then some cnt else none) = boundedRankAux F (2 * K) x 0) :
    LocalCatForest.tourCode (F.tourPrev^[s] x) = none ∧ (F.tourPrev^[s] x).2 = true ∧
      cnt = r ∧ F.tourPrev^[s] x = ((none, σ), true) := by
  have hbr' : (if (LocalCatForest.tourCode (F.tourPrev^[s] x)).isNone && (F.tourPrev^[s] x).2
      then some cnt else none) = some r := by
    rw [← hbr]; unfold boundedRank; rw [show (x.1, true) = x from Prod.ext rfl hd.symm]; exact hbrU
  have hnone : LocalCatForest.tourCode (F.tourPrev^[s] x) = none := by
    cases h : LocalCatForest.tourCode (F.tourPrev^[s] x) <;> simp [h] at hbr' ⊢
  have hdir : (F.tourPrev^[s] x).2 = true := by
    cases h : (F.tourPrev^[s] x).2 <;> simp [h] at hbr' ⊢
  have hcnt : cnt = r := by simpa [hnone, hdir] using hbr'
  have heq : F.tourPrev^[s] x = ((none, σ), true) := by
    rw [← hT] at hnone hdir ⊢
    exact tourPrev_eq_root_of_isNone_and_dir F hnone hdir
  exact ⟨hnone, hdir, hcnt, heq⟩

/-- A bit-slice update starting at `off ≥ c` leaves the prefix slice `catSlice _ 0 c` unchanged. -/
private theorem catSlice_eq_of_disjoint_getD {cat cat' : List Bool} {c off len cTot : ℕ}
    {f : ℕ → Bool} (hc : c ≤ cTot) (hdisj : c ≤ off)
    (hget : ∀ j < cTot, cat'.getD j false =
      if off ≤ j ∧ j < off + len then f j else cat.getD j false) :
    catSlice cat' 0 c = catSlice cat 0 c := by
  funext i
  dsimp only [catSlice]
  rw [zero_add, hget i.val (lt_of_lt_of_le i.isLt hc),
    ite_eq_right (by have := i.isLt; omega)]

/-! ### Small-tree streaming solver (`modes 33..39`) -/

private theorem reaches_solveStreamStep_fwd {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 35)
    (hiStart : st.stream.iStart < (kmpsParams M eS dM pM w).kThr)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hjLt : st.stream.jBit < (kmpsParams M eS dM pM w).bitW)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    let addr := flatMatAddr p.extraBase (p.kThr + 1) p.bitW 0 st.stream.iStart p.kThr st.stream.jBit
    ∃ (cat1 : List Bool) (in1 cat1Pos : ℕ) (q1 : KMPSQuery) (tr1 : KMPSTour) (pw1 : KMPSPow)
      (rp1 : KMPSRip) (hin1 : in1 < w.length + 2),
      cat1.length = cTot ∧ cat1Pos ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat1 cat ∧
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat1 =
        Function.update S 0 (S 0 + signedOne true * A ^ p.lPow) ∧
      let st37 : KMPSState :=
        { st with
          head := { st.head with
            mode := 37, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
          tour := tr1, query := q1,
          stream := { st.stream with tBit := cat.getD addr false, passSign := true },
          pow := pw1, rip := rp1 }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st37 hin1 cat1) ∧
        st37.Bounded B := by
  intro p cNeed B σ A S addr
  obtain ⟨_, _, _, _, _, hcNeed_eq, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  obtain ⟨_, _, htiB, _, _⟩ := hB.head_le
  obtain ⟨hiSB, hjBB⟩ := hB.stream_le
  obtain ⟨_, _, hpw3, hpw4, hpw5, hpw6, hpw7, hpw8, hpw9, hpw10⟩ := hB.pow_le
  have haddr_lt : addr < cNeed := by
    dsimp only [addr, p, cNeed]
    rw [← hcNeed_eq]
    exact flatMatAddr_lt_cNeed (Nat.succ_pos _) (by omega) (Nat.lt_succ_self _) hjLt
  have hpe : st.params.extraBase = p.extraBase := by rw [hp]
  have hpk : st.params.kThr = p.kThr := by rw [hp]
  have hpb : st.params.bitW = p.bitW := by rw [hp]
  let st32p : KMPSState :=
    { st with
      head := { st.head with
        mode := 32, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
      stream := { st.stream with tBit := cat.getD addr false, passSign := true },
      pow := { st.pow with stk := 10, stkLen := 1 } }
  have hr35_36 := reaches_seekCat_step M eS dM pM (m2 := 36) (addr := addr) (st := st)
    (st' := st32p) (hin := hin) (htgtIn := htgtIn) (cat := cat) (fl := false)
    (by omega) (by decide) ((by decide : 36 ≤ 64).trans h64) hB hcat htgtCat
    (haddr_lt.le.trans hcTot) (haddr_lt.le.trans hcNeed_B)
    (by
      rw [kmpsStep_aligned_solve M eS dM pM _ (by dsimp only; omega) (by dsimp only; omega) rfl rfl,
        kmpsStepSolve_mode35 _ hmode]
      simp only [hpe, hpk, hpb, p, hjLt, addr, ↓reduceIte])
    (by
      rw [kmpsStep_aligned_solve M eS dM pM _ (show 33 ≤ 36 by decide) (show 36 ≤ 39 by decide)
        rfl rfl, kmpsStepSolve_mode36 _ rfl]
      have haddr_cat : addr < cat.length := hlenCat.symm ▸ (haddr_lt.trans_le hcTot)
      simp only [st32p, catalyticTape_at_nat haddr_cat, Option.getD_some]) rfl rfl
  have hB32p : st32p.Bounded B :=
    ((hB.with_head ((by decide : 32 ≤ 64).trans h64) htiB htiB
      (haddr_lt.le.trans hcNeed_B) (haddr_lt.le.trans hcNeed_B)).with_stream hiSB hjBB).with_pow
      ((by decide : 10 ≤ 64).trans h64) ((by decide : 1 ≤ 64).trans h64)
      hpw3 hpw4 hpw5 hpw6 hpw7 hpw8 hpw9 hpw10
  obtain ⟨cat1, in1, cat1Pos, q1, tr1, pw1, rp1, hin1, hlen1, hcat1, hout1, hmat1,
    hreachP, hB1⟩ :=
    reaches_matPowPass M eS dM pM hcTot st32p cat hlenCat hp rfl rfl rfl hoff hsmall hB32p
      htgtIn htgtIn (haddr_lt.le.trans hcTot) (haddr_lt.le.trans hcTot)
  refine ⟨cat1, in1, cat1Pos, q1, tr1, pw1, rp1, hin1, hlen1, hcat1, hout1, hmat1,
    hr35_36.trans (by simpa only [st32p, Bool.false_eq_true, ↓reduceIte] using hreachP),
    by simpa only [st32p, ↓reduceIte] using hB1⟩

private theorem reaches_solveStreamStep_bwd {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st37 : KMPSState) (cat cat1 : List Bool)
    (hlenCat : cat.length = cTot) (hlen1 : cat1.length = cTot)
    (hp : st37.params = kmpsParams M eS dM pM w) (hmode : st37.head.mode = 37)
    (hiStart : st37.stream.iStart < (kmpsParams M eS dM pM w).kThr)
    (hoff : st37.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s
      (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st37.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hjLt : st37.stream.jBit < (kmpsParams M eS dM pM w).bitW)
    (hout1 : SameOutsideRegionC (kmpsParams M eS dM pM w).extraBase
      (kmpsCNeed k (Fintype.card State) dM pM w.length) cTot cat1 cat)
    (hmat1 : decodeMatRegFile (kmpsParams M eS dM pM w).extraBase
        ((kmpsParams M eS dM pM w).kThr + 1) (kmpsParams M eS dM pM w).dPow
        (kmpsParams M eS dM pM w).bitW cat1 =
      Function.update (decodeMatRegFile (kmpsParams M eS dM pM w).extraBase
        ((kmpsParams M eS dM pM w).kThr + 1) (kmpsParams M eS dM pM w).dPow
        (kmpsParams M eS dM pM w).bitW cat) 0
        (decodeMatRegFile (kmpsParams M eS dM pM w).extraBase
          ((kmpsParams M eS dM pM w).kThr + 1) (kmpsParams M eS dM pM w).dPow
          (kmpsParams M eS dM pM w).bitW cat 0 +
          signedOne true *
            ((ptmTreeMatrix M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c
              (catSlice cat st37.comp.actOff (kmpsParams M eS dM pM w).c)
              (kmpsParams M eS dM pM w).kThr).map Nat.cast :
                Matrix (Fin ((kmpsParams M eS dM pM w).kThr + 1))
                  (Fin ((kmpsParams M eS dM pM w).kThr + 1))
                  (ZMod (2 ^ (kmpsParams M eS dM pM w).bitW))) ^ (kmpsParams M eS dM pM w).lPow))
    (hB1 : st37.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin1 : st37.head.inPos < w.length + 2) (hieq : st37.head.inPos = st37.head.tgtIn)
    (hcat1 : st37.head.catPos ≤ cTot) (hceq : st37.head.catPos = st37.head.tgtCat) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let addr := flatMatAddr p.extraBase (p.kThr + 1) p.bitW 0 st37.stream.iStart p.kThr
      st37.stream.jBit
    let sBit := cat1.getD addr false
    let xBit := sBit ^^ st37.stream.tBit ^^ st37.stream.carry
    let carry' := (st37.stream.tBit && xBit) || (st37.stream.tBit && st37.stream.carry) ||
      (xBit && st37.stream.carry)
    let thr := p.lPow - 2
    ∃ (in2 cat2Pos : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour) (pw2 : KMPSPow) (rp2 : KMPSRip)
      (hin2 : in2 < w.length + 2),
      cat2Pos ≤ cTot ∧
      let stNext : KMPSState :=
        { st37 with
          head := { st37.head with
            mode := 35, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
          tour := tr2, query := q2,
          stream := { st37.stream with
            jBit := st37.stream.jBit + 1, carry := carry',
            seenLo := st37.stream.seenLo || (decide (st37.stream.jBit < thr) && xBit),
            bitThr := st37.stream.bitThr || (decide (st37.stream.jBit = thr) && xBit),
            seenHi := st37.stream.seenHi || (decide (thr < st37.stream.jBit) && xBit),
            passSign := false },
          pow := pw2, rip := rp2 }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st37 hin1 cat1) (kmpsCfg w stNext hin2 cat) ∧
        stNext.Bounded B := by
  intro p B addr sBit xBit carry' thr
  obtain ⟨_, _, _, _, _, hcNeed_eq, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  obtain ⟨_, _, hbwB, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨_, _, hti1, _, _⟩ := hB1.head_le
  obtain ⟨hiSB, _⟩ := hB1.stream_le
  obtain ⟨_, _, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10⟩ := hB1.pow_le
  have haddr_lt : addr < kmpsCNeed k (Fintype.card State) dM pM w.length := by
    dsimp only [addr, p]
    rw [← hcNeed_eq]
    exact flatMatAddr_lt_cNeed (Nat.succ_pos _) (by omega) (Nat.lt_succ_self _) hjLt
  have hpe : st37.params.extraBase = p.extraBase := by rw [hp]
  have hpk : st37.params.kThr = p.kThr := by rw [hp]
  have hpb : st37.params.bitW = p.bitW := by rw [hp]
  have hpl : st37.params.lPow = p.lPow := by rw [hp]
  have hinTgt : st37.head.tgtIn < w.length + 2 := hieq ▸ hin1
  let st32m : KMPSState :=
    { st37 with
      head := { st37.head with
        mode := 32, inPos := st37.head.tgtIn, catPos := addr, tgtCat := addr },
      stream := { st37.stream with
        carry := carry',
        seenLo := st37.stream.seenLo || (decide (st37.stream.jBit < thr) && xBit),
        bitThr := st37.stream.bitThr || (decide (st37.stream.jBit = thr) && xBit),
        seenHi := st37.stream.seenHi || (decide (thr < st37.stream.jBit) && xBit),
        passSign := false },
      pow := { st37.pow with stk := 1, stkLen := 1 } }
  have hr37_38 := reaches_seekCat_step M eS dM pM (m2 := 38) (addr := addr) (st := st37)
    (st' := st32m) (hin := hin1) (htgtIn := hinTgt) (cat := cat1) (fl := false)
    (by omega) (by decide) ((by decide : 38 ≤ 64).trans h64) hB1 hcat1 (hceq ▸ hcat1)
    (haddr_lt.le.trans hcTot) (haddr_lt.le.trans hcNeed_B)
    (by
      rw [kmpsStep_aligned_solve M eS dM pM _ (by dsimp only; omega) (by dsimp only; omega) rfl rfl,
        kmpsStepSolve_mode37 _ hmode]
      simp only [hpe, hpk, hpb, addr])
    (by
      rw [kmpsStep_aligned_solve M eS dM pM _ (show 33 ≤ 38 by decide) (show 38 ≤ 39 by decide)
        rfl rfl, kmpsStepSolve_mode38 _ rfl]
      have haddr_cat1 : addr < cat1.length := hlen1.symm ▸ (haddr_lt.trans_le hcTot)
      simp only [st32m, hpl, catalyticTape_at_nat haddr_cat1, Option.getD_some, sBit, xBit,
        carry', thr]) rfl rfl
  have hB32m : st32m.Bounded B :=
    ((hB1.with_head ((by decide : 32 ≤ 64).trans h64) hti1 hti1
      (haddr_lt.le.trans hcNeed_B) (haddr_lt.le.trans hcNeed_B)).with_stream hiSB
      (by omega)).with_pow ((by decide : 1 ≤ 64).trans h64) ((by decide : 1 ≤ 64).trans h64)
      hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10
  have hslice1 : catSlice cat1 st37.comp.actOff p.c = catSlice cat st37.comp.actOff p.c :=
    hout1.catSlice_eq hoff (hoff.trans (hex_le.trans hcTot))
  obtain ⟨cat2, in2, cat2Pos, q2, tr2, pw2, rp2, hin2, hlen2, hcat2, hout2, hmat2,
    hreachM, hB2⟩ :=
    reaches_matPowPass M eS dM pM hcTot st32m cat1 hlen1 hp rfl rfl rfl hoff
      (by dsimp only [st32m]; rw [hslice1]; exact hsmall)
      hB32m hinTgt hinTgt (haddr_lt.le.trans hcTot) (haddr_lt.le.trans hcTot)
  have hcat2_eq : cat2 = cat := by
    refine cat_eq_of_decodeMatRegFile_eq (base := p.extraBase) (n := p.kThr + 1) (d := p.dPow)
      (m := p.bitW) (hlen2.trans hlenCat.symm) ?_ ?_
    · rw [hmat2]
      dsimp only [st32m, p] at hslice1 hmat1 ⊢
      rw [hslice1, hmat1]
      funext r
      by_cases hr : r = 0
      · subst hr
        simp only [Function.update_self, signedOne_true, signedOne_false, one_mul, neg_mul,
          add_neg_cancel_right]
      · simp only [Function.update_of_ne hr]
    · intro j hj hout
      have hcEq' : (2 * p.dPow + 1) * (p.kThr + 1) * (p.kThr + 1) * p.bitW + p.extraBase =
          kmpsCNeed k (Fintype.card State) dM pM w.length := by
        rw [← hcNeed_eq]; dsimp only [p]; ring
      exact (hout2.trans hout1) j (hlen2 ▸ hj) (hcEq' ▸ hout)
  let st39 : KMPSState :=
    { st32m with
      head := { st32m.head with
        mode := 39, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
      tour := tr2, query := q2, pow := pw2, rip := rp2 }
  let stNext : KMPSState :=
    { st39 with
      head := { st39.head with mode := 35 },
      stream := { st39.stream with jBit := st37.stream.jBit + 1 } }
  have hB39 : st39.Bounded B := by
    simpa only [st39, st32m, Bool.false_eq_true, ↓reduceIte] using hB2
  have hr39 := kmpsSingle_solve_noflip M eS dM pM (w := w) (st := st39) (st' := stNext)
    (hin := hin2) (cat := cat) (by dsimp only [st39]; omega) (by dsimp only [st39]; omega) rfl rfl
    (by rw [kmpsStepSolve_mode39 _ rfl]) hB39 hcat2 rfl rfl
  have hrM : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st32m hinTgt cat1)
      (kmpsCfg w st39 hin2 cat) := by
    simpa only [st39, st32m, Bool.false_eq_true, ↓reduceIte, hcat2_eq] using hreachM
  exact ⟨in2, cat2Pos, q2, tr2, pw2, rp2, hin2, hcat2,
    (hr37_38.trans hrM).trans hr39,
    (hB39.with_head_mode ((by decide : 35 ≤ 64).trans h64)).with_stream hiSB (by omega)⟩

private theorem reaches_solveStreamLoop {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 35)
    (hiStart : st.stream.iStart < (kmpsParams M eS dM pM w).kThr)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hj : st.stream.jBit ≤ (kmpsParams M eS dM pM w).bitW)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    let τVal : ZMod (2 ^ p.bitW) :=
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat 0
        ⟨st.stream.iStart, by dsimp only [p]; omega⟩ (Fin.last p.kThr)
    let xVal : ZMod (2 ^ p.bitW) :=
      (A ^ p.lPow) ⟨st.stream.iStart, by dsimp only [p]; omega⟩ (Fin.last p.kThr)
    let thr := p.lPow - 2
    st.stream.carry = extractCarry τVal.val (τVal + xVal).val st.stream.jBit →
    (st.stream.seenLo = true ↔ ∃ i < st.stream.jBit, i < thr ∧ xVal.val.testBit i = true) →
    (st.stream.bitThr = true ↔ thr < st.stream.jBit ∧ xVal.val.testBit thr = true) →
    (st.stream.seenHi = true ↔ ∃ i < st.stream.jBit, thr < i ∧ xVal.val.testBit i = true) →
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (sr' : KMPSStream) (pw' : KMPSPow)
      (rp' : KMPSRip) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧
      let verdict := decide (2 ^ thr < xVal.val)
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 51, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          comp := { st.comp with ans := verdict },
          tour := tr', query := q', stream := sr', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat) ∧
        st'.Bounded B := by
  intro p B σ A τVal xVal thr
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, _, _, hthr_lt⟩ := kmpsParams_mat_bounds M eS dM pM w
  generalize hrem : (kmpsParams M eS dM pM w).bitW - st.stream.jBit = rem
  induction rem generalizing st hin htgtIn hcat htgtCat with
  | zero =>
    intro _ hlo hbt hhi
    have hjEq : st.stream.jBit = p.bitW := Nat.le_antisymm hj (Nat.sub_eq_zero_iff_le.mp hrem)
    have hpb : st.params.bitW = p.bitW := by rw [hp]
    let vRaw := st.stream.seenHi || (st.stream.bitThr && st.stream.seenLo)
    let stOut : KMPSState :=
      { st with
        head := { st.head with mode := 51, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
        comp := { st.comp with ans := vRaw } }
    have hr35 := reaches_align_solve_noflip M eS dM pM (w := w) (st := st) (st' := stOut)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by
        rw [kmpsStepSolve_mode35 _ hmode]
        simp only [stOut, hpb, hjEq, lt_irrefl, vRaw, ↓reduceIte]) rfl rfl
    have hvEq : vRaw = decide (2 ^ thr < xVal.val) := by
      have : NeZero (2 ^ p.bitW) := ⟨(Nat.two_pow_pos p.bitW).ne'⟩
      have hlt : xVal.val < 2 ^ p.bitW := ZMod.val_lt xVal
      have hthr' : thr < p.bitW := hthr_lt
      rw [Bool.eq_iff_iff, decide_eq_true_iff, two_pow_lt_iff_testBit hlt]
      simp only [vRaw, Bool.or_eq_true, Bool.and_eq_true, hhi, hbt, hlo, hjEq, hthr', true_and]
      exact ⟨fun h => h.elim Or.inl fun ⟨hb, i, _, hi, hbi⟩ => Or.inr ⟨hb, i, hi, hbi⟩,
        fun h => h.elim Or.inl fun ⟨hb, i, hi, hbi⟩ => Or.inr ⟨hb, i, hi.trans hthr', hi, hbi⟩⟩
    obtain ⟨hc1, hc2, hc3⟩ := hB.comp_le
    exact ⟨st.head.tgtIn, st.head.tgtCat, st.query, st.tour, st.stream, st.pow, st.rip, htgtIn,
      htgtCat, by simpa only [stOut, hvEq] using hr35,
      by simpa only [stOut, hvEq] using
        (hB.with_head_align.with_head_mode ((by decide : 51 ≤ 64).trans h64)).with_comp
          hc1 hc2 hc3⟩
  | succ rem' ih =>
    intro hcarry hlo hbt hhi
    have hjLt : st.stream.jBit < (kmpsParams M eS dM pM w).bitW := Nat.lt_of_sub_eq_succ hrem
    obtain ⟨cat1, in1, cat1Pos, q1, tr1, pw1, rp1, hin1, hlen1, hcat1, hout1, hmat1,
      hreachF, hB1⟩ :=
      reaches_solveStreamStep_fwd M eS dM pM hcTot st cat hlenCat hp hmode hiStart hoff hsmall
        hjLt hB hin htgtIn hcat htgtCat
    let addr := flatMatAddr p.extraBase (p.kThr + 1) p.bitW 0 st.stream.iStart p.kThr
      st.stream.jBit
    let st37 : KMPSState :=
      { st with
        head := { st.head with
          mode := 37, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
        tour := tr1, query := q1,
        stream := { st.stream with tBit := cat.getD addr false, passSign := true },
        pow := pw1, rip := rp1 }
    obtain ⟨in2, cat2Pos, q2, tr2, pw2, rp2, hin2, hcat2, hreachB, hB2⟩ :=
      reaches_solveStreamStep_bwd M eS dM pM hcTot st37 cat cat1 hlenCat hlen1 hp rfl hiStart
        hoff hsmall hjLt hout1 hmat1 hB1 hin1 rfl hcat1 rfl
    have htBit_eq : cat.getD addr false = τVal.val.testBit st.stream.jBit :=
      (congrFun (toBits_ofBits (flatMatEntryBits p.extraBase (p.kThr + 1) p.bitW cat 0
        st.stream.iStart p.kThr)) ⟨st.stream.jBit, hjLt⟩).symm
    have hsBit_eq : cat1.getD addr false = (τVal + xVal).val.testBit st.stream.jBit := by
      have hm0 :=
        congrFun (congrFun (congrFun hmat1 0) ⟨st.stream.iStart, by omega⟩) (Fin.last p.kThr)
      simp only [Function.update_self, Matrix.add_apply, signedOne_true, one_mul, decodeMatRegFile,
        Matrix.of_apply, Fin.val_zero, Fin.val_last] at hm0
      have htb := congrArg (fun z : ZMod (2 ^ p.bitW) => toBits z ⟨st.stream.jBit, hjLt⟩) hm0
      rw [toBits_ofBits] at htb
      exact htb
    let sBit := cat1.getD addr false
    let tBit := cat.getD addr false
    let xBit := sBit ^^ tBit ^^ st.stream.carry
    have hxBit_eq : xBit = xVal.val.testBit st.stream.jBit := by
      have h := extractBit_zmod_add τVal xVal ⟨st.stream.jBit, hjLt⟩
      simp only [xBit, sBit, tBit, hsBit_eq, htBit_eq, hcarry, extractBit] at h ⊢
      exact h
    let stNext : KMPSState :=
      { st37 with
        head := { st37.head with
          mode := 35, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
        tour := tr2, query := q2,
        stream := { st37.stream with
          jBit := st.stream.jBit + 1,
          carry := (tBit && xBit) || (tBit && st.stream.carry) || (xBit && st.stream.carry),
          seenLo := st.stream.seenLo || (decide (st.stream.jBit < thr) && xBit),
          bitThr := st.stream.bitThr || (decide (st.stream.jBit = thr) && xBit),
          seenHi := st.stream.seenHi || (decide (thr < st.stream.jBit) && xBit),
          passSign := false },
        pow := pw2, rip := rp2 }
    have hcarry' : stNext.stream.carry = extractCarry τVal.val (τVal + xVal).val
        stNext.stream.jBit := by
      dsimp only [stNext, xBit, sBit, tBit]
      rw [extractCarry, htBit_eq, hsBit_eq, hcarry]
    have hseen_step : ∀ (P : ℕ → Prop) [DecidablePred P] (flag : Bool),
        (flag = true ↔ ∃ i < st.stream.jBit, P i ∧ xVal.val.testBit i = true) →
        ((flag || (decide (P st.stream.jBit) && xBit)) = true ↔
          ∃ i < st.stream.jBit + 1, P i ∧ xVal.val.testBit i = true) := by
      intro P _ flag hflag
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hflag, hxBit_eq]
      exact ⟨fun h => h.elim (fun ⟨i, h1, h2, h3⟩ => ⟨i, by omega, h2, h3⟩)
          (fun ⟨h2, h3⟩ => ⟨st.stream.jBit, Nat.lt_succ_self _, h2, h3⟩),
        fun ⟨i, h1, h2, h3⟩ => if heq : i = st.stream.jBit then Or.inr ⟨heq ▸ h2, heq ▸ h3⟩
          else Or.inl ⟨i, by omega, h2, h3⟩⟩
    have hbt' : stNext.stream.bitThr = true ↔
        thr < stNext.stream.jBit ∧ xVal.val.testBit thr = true := by
      simp only [stNext, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hbt, hxBit_eq]
      exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨by omega, h2⟩)
          (fun ⟨heq, h2⟩ => ⟨by omega, heq ▸ h2⟩),
        fun ⟨h1, h2⟩ => if heq : st.stream.jBit = thr then Or.inr ⟨heq, heq ▸ h2⟩
          else Or.inl ⟨by omega, h2⟩⟩
    obtain ⟨inP', catP', q', tr', sr', pw', rp', hin', hcatP', hreach_rest, hB_rest⟩ :=
      ih stNext hp rfl hiStart hoff hsmall (by dsimp only [stNext]; exact hjLt) hB2 hin2 hin2
        hcat2 hcat2 (by dsimp only [stNext]; rw [Nat.sub_add_eq, hrem]; rfl)
        hcarry' (hseen_step (· < thr) st.stream.seenLo hlo) hbt'
        (hseen_step (thr < ·) st.stream.seenHi hhi)
    exact ⟨inP', catP', q', tr', sr', pw', rp', hin', hcatP',
      (hreachF.trans hreachB).trans hreach_rest, hB_rest⟩

private theorem mem_iff_ptmTreeMatrix_threshold_eq {α : Type} {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {enc : α ↪ List Bool} {A : Set α} {sF cF : α → ℕ}
    (hdec : DecidesCatalyticallyPr M enc A sF cF) (a : α) {s c : ℕ}
    (hs : s = sF a) (hc : c = cF a) (τ : List Bool) (hτ : τ.length = c) {K : ℕ}
    (hcard : ((ptmForest M eS (enc a) s c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest M eS (enc a) s c).treeFinset
      (encodeCatTape c (catalyticTape τ))).card)
    {T : ℕ} (hval : CatalyticPTMValid M (enc a) τ s c T)
    (hinit : (ptmForest M eS (enc a) s c).tourNext^[tStart]
        ((none, encodeCatTape c (catalyticTape τ)), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM (enc a) τ) (hval.1 []).1 (hval.1 []).2, true))
    (hcnt : (ptmForest M eS (enc a) s c).enterCount
      ((none, encodeCatTape c (catalyticTape τ)), true) tStart = iStart.val) :
    a ∈ A ↔
      2 ^ (2 ^ Nat.clog 2 (K + 1) - 2) <
        ((ptmTreeMatrix M eS (enc a) s c (encodeCatTape c (catalyticTape τ)) K) ^
          (2 ^ Nat.clog 2 (K + 1))) ⟨iStart.val, Nat.lt_succ_of_lt iStart.isLt⟩ (Fin.last K) := by
  subst hs
  subst hc
  exact mem_iff_ptmTreeMatrix_threshold M eS hdec a τ hτ hcard htStart hinit hcnt

private theorem reaches_solveSmallTree {α : Type} {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {enc : α ↪ List Bool} {A : Set α} {dM : ℕ} {pM : Polynomial ℕ}
    (hdec : DecidesCatalyticallyPr M enc A (fun a => dM * (Nat.log2 (enc a).length + 1))
      (fun a => pM.eval (enc a).length))
    (a : α) {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM (enc a).length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM (enc a)) (hmode : st.head.mode = 33)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM (enc a)).c ≤
      (kmpsParams M eS dM pM (enc a)).extraBase)
    (hsmall : ((ptmForest M eS (enc a) (kmpsParams M eS dM pM (enc a)).s
      (kmpsParams M eS dM pM (enc a)).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM (enc a)).c)).card <
      (kmpsParams M eS dM pM (enc a)).kThr)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM (enc a).length))
    (hin : st.head.inPos < (enc a).length + 2) (htgtIn : st.head.tgtIn < (enc a).length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let B := kmpsRegBound k (Fintype.card State) dM pM (enc a).length
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (sr' : KMPSStream) (pw' : KMPSPow)
      (rp' : KMPSRip) (hin' : inP' < (enc a).length + 2),
      catP' ≤ cTot ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 51, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          comp := { st.comp with ans := open scoped Classical in decide (a ∈ A) },
          tour := tr', query := q', stream := sr', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM (enc a) B cTot (kmpsCfg (enc a) st hin cat)
        (kmpsCfg (enc a) st' hin' cat) ∧ st'.Bounded B := by
  let w := enc a
  let p := kmpsParams M eS dM pM w
  let B := kmpsRegBound k (Fintype.card State) dM pM w.length
  let W := ptmWCard k (Fintype.card State) w.length p.s p.c
  let F := ptmForest M eS w p.s p.c
  let σ := catSlice cat st.comp.actOff p.c
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, hinitLt⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨_, h2WB, h2kB, _, _⟩ := kmpsParams_bounds M eS dM pM w
  have hW_eq : p.wCard = W := kmpsParams_wCard_eq M eS dM pM w
  have hs_eq : p.s = dM * (Nat.log2 w.length + 1) := kmpsParams_s_eq M eS dM pM w
  have hc_eq : p.c = pM.eval w.length := kmpsParams_c_eq M eS dM pM w
  have hinitLt' : p.initCode < W := by
    rw [← hW_eq]
    exact hinitLt
  let τAct : List Bool := List.ofFn σ
  have hτLen : τAct.length = p.c := by simp [τAct]
  have hτEnc : encodeCatTape p.c (catalyticTape τAct) = σ := encodeCatTape_catalyticTape_ofFn σ
  obtain ⟨Tdec, hval0, _, _⟩ := hdec a τAct (hτLen.trans hc_eq)
  have hval : CatalyticPTMValid M w τAct p.s p.c Tdec := by
    rw [hs_eq, hc_eq]
    exact hval0
  let v0 := encodeVertex eS (catalyticInitNTM M.toNTM w τAct) (hval.1 []).1 (hval.1 []).2
  have hv0_eq : v0 = (some ⟨p.initCode, hinitLt'⟩, σ) := by
    refine Prod.ext ?_ ?_
    · simp only [v0, encodeVertex, encodeCleanCfg_init, Option.some.injEq, Fin.mk.injEq]
      exact (kmpsParams_initCode_eq M eS dM pM w).symm
    · simp only [v0, encodeVertex, catalyticInitNTM, ↓reduceIte, hτEnc]
  have hv0_mem : v0 ∈ F.treeFinset σ := by
    rw [← hτEnc]
    exact encodeVertex_mem_treeFinset M eS hval []
  obtain ⟨iStart, hiStart_card, tStart, htStart, heqStart, hcntStart⟩ :=
    F.exists_rank_of_mem_treeFinset hv0_mem
  have hiStart_lt : iStart < p.kThr := hiStart_card.trans hsmall
  have htStart_2K : tStart ≤ 2 * p.kThr := by
    dsimp only [F, σ, p, w] at htStart hsmall ⊢
    omega
  have hbr_v0 : boundedRank F p.kThr v0 = some iStart :=
    boundedRank_eq_some_of_mem F htStart htStart_2K heqStart hcntStart
  have hpi : st.params.initCode = p.initCode := by rw [hp]
  have hpk : st.params.kThr = p.kThr := by rw [hp]
  let st13 : KMPSState :=
    { st with
      head := { st.head with mode := 13, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
      tour := { st.tour with
        fwd := false, node := p.initCode + 1, dir := true, steps := 0, cnt := 0,
        goal := 2 * p.kThr, loopRet := 34 } }
  have hr33 := reaches_align_solve_noflip M eS dM pM (w := w) (st := st) (st' := st13)
    (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
    (by
      rw [kmpsStepSolve_mode33 _ hmode]
      simp only [st13, hpi, hpk]) rfl rfl
  obtain ⟨_, htsi, htr, _, _, _, _⟩ := hB.tour_le
  have hinit1B : p.initCode + 1 ≤ B := by
    dsimp only [p, w, B] at hinitLt h2WB ⊢
    omega
  have hB13 : st13.Bounded B :=
    (hB.with_head_align.with_head_mode ((by decide : 13 ≤ 64).trans h64)).with_tour
      hinit1B htsi htr (Nat.zero_le _) (Nat.zero_le _) h2kB ((by decide : 34 ≤ 64).trans h64)
  obtain ⟨s, cnt1, cat1, in1, cat1Pos, scanI1, ret1, fwd1, scanU1, hin1, _, hlen1, hcat1,
    hslice1, hout1, hbr1, hreach13, hB1⟩ :=
    reaches_unwindBounded M eS dM pM hcTot st13 cat hlenCat hp rfl
      (by simpa only [st13, hp] using Nat.succ_le_of_lt hinitLt) (Nat.zero_le _)
      (by simpa only [st13, Nat.zero_add, Nat.sub_zero] using h2kB)
      (by simpa only [st13, hp] using hoff.trans hex_le) hB13 htgtIn htgtIn htgtCat htgtCat
  have hnode13 : ((nodeOf W (p.initCode + 1) hinitLt', σ), true) = (v0, true) := by
    rw [hv0_eq]
    simp [nodeOf]
  obtain ⟨_, _, hcnt1_eq, hx1_eq⟩ := unwindBounded_of_rank F heqStart rfl hbr_v0
    (by dsimp only [st13, F, σ, W, p, w] at hbr1 hnode13 ⊢; rwa [Nat.sub_zero, hnode13] at hbr1)
  have hcat1_eq : cat1 = cat := list_eq_of_slice_and_outside hlenCat hlen1
    (by
      dsimp only [st13, F, σ, W, p, w] at hslice1 hnode13 hx1_eq ⊢
      rw [hnode13, hx1_eq] at hslice1
      exact hslice1) hout1
  let st34 : KMPSState :=
    { st13 with
      head := { st13.head with
        mode := 34, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
      tour := { st13.tour with
        fwd := fwd1, node := 0, dir := true, scanUp := scanU1, scanIdx := scanI1,
        ret := ret1, steps := s, cnt := iStart } }
  have hst34_eq : st34 = { st13 with
      head := { st13.head with
        mode := 34, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
      tour := { st13.tour with
        fwd := fwd1, node := valOf (LocalCatForest.tourCode (F.tourPrev^[s] (v0, true))),
        dir := (F.tourPrev^[s] (v0, true)).2, scanUp := scanU1, scanIdx := scanI1,
        ret := ret1, steps := 0 + s, cnt := cnt1 } } := by
    simp [st34, hx1_eq, LocalCatForest.tourCode, valOf, hcnt1_eq]
  let st35 : KMPSState :=
    { st34 with
      head := { st34.head with mode := 35 },
      stream := KMPSStream.mk iStart 0 false false false false false true }
  have hB34 : st34.Bounded B := by
    rw [hst34_eq]
    dsimp only [st13, F, σ, W, p, w] at hB1 hnode13 ⊢
    rw [hnode13] at hB1
    exact hB1
  have hr34 := kmpsSingle_solve_noflip M eS dM pM (w := w) (st := st34) (st' := st35)
    (hin := hin1) (cat := cat) (show 33 ≤ 34 by decide) (show 34 ≤ 39 by decide) rfl rfl
    (by rw [kmpsStepSolve_mode34 _ rfl]) hB34 hcat1 rfl rfl
  have hiStartB : iStart ≤ B := by
    dsimp only [p, w, B] at hiStart_lt h2kB ⊢
    omega
  have hB35 : st35.Bounded B :=
    (hB34.with_head_mode ((by decide : 35 ≤ 64).trans h64)).with_stream hiStartB (Nat.zero_le _)
  obtain ⟨inP', catP', q', tr', sr', pw', rp', hin', hcatP', hreach35, hB'⟩ :=
    reaches_solveStreamLoop M eS dM pM hcTot st35 cat hlenCat hp rfl hiStart_lt hoff hsmall
      (Nat.zero_le _) hB35 hin1 hin1 hcat1 hcat1 rfl (by simp [st35]) (by simp [st35])
      (by simp [st35])
  have hmem : (2 ^ (p.lPow - 2) <
      (((ptmTreeMatrix M eS w p.s p.c σ p.kThr).map (Nat.cast : ℕ → ZMod (2 ^ p.bitW)) ^
        p.lPow) ⟨iStart, by omega⟩ (Fin.last p.kThr)).val) ↔ a ∈ A := by
    have hlPow_eq : p.lPow = 2 ^ Nat.clog 2 (p.kThr + 1) := by
      rw [kmpsParams_lPow_eq, kmpsParams_dPow_eq]
    have hbitW_eq : p.bitW = ptmBitWidth p.kThr := kmpsParams_bitW_eq M eS dM pM w
    rw [hlPow_eq, hbitW_eq,
      zmod_ptmTreeMatrix_pow_val M eS w p.s p.c σ p.kThr ⟨iStart, by omega⟩ (Fin.last p.kThr)]
    have hiff := mem_iff_ptmTreeMatrix_threshold_eq M eS hdec a hs_eq hc_eq τAct hτLen
      (hτEnc.symm ▸ hsmall) (iStart := ⟨iStart, hiStart_lt⟩) (tStart := tStart)
      (hτEnc.symm ▸ htStart) hval (hτEnc.symm ▸ heqStart) (hτEnc.symm ▸ hcntStart)
    rw [hτEnc] at hiff
    exact hiff.symm
  have hverdict : decide (2 ^ (p.lPow - 2) <
      (((ptmTreeMatrix M eS w p.s p.c σ p.kThr).map (Nat.cast : ℕ → ZMod (2 ^ p.bitW)) ^
        p.lPow) ⟨iStart, by omega⟩ (Fin.last p.kThr)).val) =
      open scoped Classical in decide (a ∈ A) := by
    classical
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact hmem
  have hr13' : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st13 htgtIn cat)
      (kmpsCfg w st34 hin1 cat) := by
    have hcfg34 : kmpsCfg w st34 hin1 cat = kmpsCfg w { st13 with
        head := { st13.head with
          mode := 34, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
        tour := { st13.tour with
          fwd := fwd1, node := valOf (LocalCatForest.tourCode (F.tourPrev^[s] (v0, true))),
          dir := (F.tourPrev^[s] (v0, true)).2, scanUp := scanU1, scanIdx := scanI1,
          ret := ret1, steps := 0 + s, cnt := cnt1 } } hin1 cat := by
      simp only [kmpsCfg, hst34_eq]
    rw [hcfg34]
    dsimp only [st13, F, σ, W, p, w] at hreach13 hnode13 ⊢
    rw [hnode13, hcat1_eq] at hreach13
    exact hreach13
  exact ⟨inP', catP', q', tr', sr', pw', rp', hin', hcatP',
    ((hr33.trans hr13').trans hr34).trans (by
      dsimp only [st35, st34, st13, p, w, σ] at hreach35 hverdict ⊢
      rwa [hverdict] at hreach35),
    by
      dsimp only [st35, st34, st13, p, w, σ] at hB' hverdict ⊢
      rwa [hverdict] at hB'⟩

/-! ### Brute-force fallback (`modes 46..53`) -/

/-- Generic slice-zeroing loop (`modes 52/53` and `modes 49/50`): clears catalytic bits
`[p.c .. p.c + r)` while incrementing `brIdx` from `0` to `r`. -/
private theorem reaches_zeroPrefix_loop {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot mLoop mFlip N : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = mLoop)
    (hmLoop : 40 ≤ mLoop) (hmFlip : 40 ≤ mFlip) (hmLoop64 : mLoop ≤ 64) (hmFlip64 : mFlip ≤ 64)
    (hidx0 : st.comp.brIdx = 0) (hN : N ≤ (kmpsParams M eS dM pM w).c)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep1 : ∀ (r : ℕ) (catR : List Bool) (tcR : ℕ), r < N →
      let stR : KMPSState :=
        { st with
          head := { st.head with
            mode := mLoop, inPos := st.head.tgtIn, catPos := tcR, tgtCat := tcR },
          comp := { st.comp with brIdx := r } }
      kmpsStepComp ⟨stR, inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape catR (tcR : ℤ)⟩ =
        .cont { stR with head := { stR.head with
          mode := mFlip, tgtCat := (kmpsParams M eS dM pM w).c + r } } .stay false .stay)
    (hstep2 : ∀ (r : ℕ) (catR : List Bool), r < N → catR.length = cTot →
      (∀ j < cTot, catR.getD j false =
        if (kmpsParams M eS dM pM w).c ≤ j ∧ j < (kmpsParams M eS dM pM w).c + r
        then false else cat.getD j false) →
      let p := kmpsParams M eS dM pM w
      let addr := p.c + r
      let stR : KMPSState :=
        { st with
          head := { st.head with
            mode := mFlip, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
          comp := { st.comp with brIdx := r } }
      let stNext : KMPSState :=
        { st with
          head := { st.head with
            mode := mLoop, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
          comp := { st.comp with brIdx := r + 1 } }
      kmpsStepComp ⟨stR, inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape catR (addr : ℤ)⟩ =
        .cont stNext .stay (catR.getD addr false) .stay) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    ∀ r ≤ N,
      ∃ (catR : List Bool) (tcR : ℕ),
        catR.length = cTot ∧ tcR ≤ cTot ∧
        (∀ j < cTot, catR.getD j false =
          if p.c ≤ j ∧ j < p.c + r then false else cat.getD j false) ∧
        let stR : KMPSState :=
          { st with
            head := { st.head with
              mode := mLoop, inPos := st.head.tgtIn, catPos := tcR, tgtCat := tcR },
            comp := { st.comp with brIdx := r } }
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stR htgtIn catR) ∧
          stR.Bounded B := by
  intro p B r
  obtain ⟨_, _, _, _, hmb, _, hcNeed_B, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, hcB, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨hc1, hc2, _⟩ := hB.comp_le
  have h2c : 2 * p.c ≤ p.extraBase := by
    have := kmpsParams_extraBase_eq M eS dM pM w; dsimp only [p]; omega
  induction r with
  | zero =>
    intro _
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    have hstEq :
        { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } } =
        { st with
          head := { st.head with
            mode := mLoop, inPos := st.head.tgtIn, catPos := st.head.tgtCat,
            tgtCat := st.head.tgtCat },
          comp := { st.comp with brIdx := 0 } } := by
      rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, ⟨ct, ao, bi, ib, an⟩, tr, bs, q, sr, pw, rp⟩
      dsimp only at hmode hidx0; subst hmode; subst hidx0; rfl
    exact ⟨cat, st.head.tgtCat, hlenCat, htgtCat,
      fun j _ => by rw [ite_eq_right (by omega)],
      by simpa only [← hstEq] using hal, hstEq ▸ hB.with_head_align⟩
  | succ r ih =>
    intro hr
    obtain ⟨catR, tcR, hlenR, htcR, hgetR, hreachR, hBR⟩ := ih (by omega)
    let stR : KMPSState :=
      { st with
        head := { st.head with
          mode := mLoop, inPos := st.head.tgtIn, catPos := tcR, tgtCat := tcR },
        comp := { st.comp with brIdx := r } }
    let addr := p.c + r
    have haddr_lt : addr < cTot := by dsimp only [addr, p] at *; omega
    have haddrB : addr ≤ B := by dsimp only [addr, p, B] at *; omega
    let fl := catR.getD addr false
    let cat' := if fl then flipBitList catR addr else catR
    let stNext : KMPSState :=
      { st with
        head := { st.head with
          mode := mLoop, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
        comp := { st.comp with brIdx := r + 1 } }
    have hrStep := reaches_seekCat_step M eS dM pM (m2 := mFlip) (addr := addr) (st := stR)
      (st' := stNext) (hin := htgtIn) (htgtIn := htgtIn) (cat := catR) (fl := fl)
      (by dsimp only [stR]; omega) (by omega) (hmFlip64.trans h64) hBR htcR htcR haddr_lt.le haddrB
      (by
        rw [kmpsStep_aligned_comp M eS dM pM _ (by dsimp only [stR]; omega) rfl rfl]
        exact hstep1 r catR tcR (by omega))
      (by
        rw [kmpsStep_aligned_comp M eS dM pM _ (by dsimp only; omega) rfl rfl]
        exact hstep2 r catR (by omega) hlenR hgetR) rfl rfl
    obtain ⟨_, _, htiB, _, _⟩ := hBR.head_le
    have hBNext : stNext.Bounded B :=
      (hBR.with_head (hmLoop64.trans h64) htiB htiB haddrB haddrB).with_comp hc1 hc2
        (by dsimp only [p, B] at *; omega)
    refine ⟨cat', addr, by rw [length_ite_flipBitList, hlenR], haddr_lt.le, fun j hj => ?_,
      hreachR.trans hrStep, hBNext⟩
    rw [getD_ite_flipBitList (hlenR.symm ▸ haddr_lt)]
    by_cases hja : j = addr
    · subst hja
      have hinR : p.c ≤ addr ∧ addr < p.c + (r + 1) := by dsimp only [addr]; omega
      simp only [fl, Bool.xor_self, hinR, and_self, ↓reduceIte]
    · rw [ite_eq_right hja, hgetR j hj]
      have : (p.c ≤ j ∧ j < p.c + r) ↔ (p.c ≤ j ∧ j < p.c + (r + 1)) := by
        dsimp only [addr] at hja; omega
      simp [this]

private theorem reaches_clearSlice {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 52)
    (hidx0 : st.comp.brIdx = 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    ∃ (cat' : List Bool) (tc' : ℕ),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      (∀ j < cTot, cat'.getD j false =
        if p.c ≤ j ∧ j < 2 * p.c then false else cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 54, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          comp := { st.comp with actOff := 0, brIdx := p.c, inBrute := false } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p B
  obtain ⟨_, _, _, _, hmb, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, hcB, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨hc1, _, _⟩ := hB.comp_le
  have h2c : 2 * p.c ≤ p.extraBase := by
    have := kmpsParams_extraBase_eq M eS dM pM w; dsimp only [p]; omega
  have hpc : st.params.c = p.c := by rw [hp]
  obtain ⟨cat', tc', hlen', htc', hget', hreach', hB'⟩ :=
    reaches_zeroPrefix_loop M eS dM pM (mLoop := 52) (mFlip := 53) (N := p.c) hcTot st cat
      hlenCat hp hmode (by decide) (by decide) (by decide) (by decide) hidx0 le_rfl hB hin htgtIn
      hcat htgtCat
      (fun r _ _ hr => by
        dsimp only
        rw [kmpsStepComp_mode52 _ rfl]
        simp only [hpc, p, hr, ↓reduceIte])
      (fun r catR hr hlenR _ => by
        dsimp only
        rw [kmpsStepComp_mode53 _ rfl]
        have hlt : (kmpsParams M eS dM pM w).c + r < catR.length := by dsimp only [p] at *; omega
        simp only [catalyticTape_at_nat hlt, Option.getD_some])
      p.c le_rfl
  let stEnd : KMPSState :=
    { st with
      head := { st.head with mode := 52, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
      comp := { st.comp with brIdx := p.c } }
  let stOut : KMPSState :=
    { stEnd with
      head := { stEnd.head with mode := 54 },
      comp := { stEnd.comp with actOff := 0, inBrute := false } }
  have hrEnd := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := stEnd) (st' := stOut)
    (hin := htgtIn) (cat := cat') (by dsimp only [stEnd]; omega) rfl rfl
    (by
      rw [kmpsStepComp_mode52 _ rfl]
      simp only [stEnd, stOut, hpc, lt_irrefl, ↓reduceIte]) hB' htc' rfl rfl
  exact ⟨cat', tc', hlen', htc', fun j hj => by rw [hget' j hj, two_mul], hreach'.trans hrEnd,
    (hB'.with_head_mode ((by decide : 54 ≤ 64).trans h64)).with_comp hc1 (Nat.zero_le _) hcB⟩

private theorem exists_zero_bit_of_succ_lt {c m : ℕ} (hm : m + 1 < 2 ^ c) :
    ∃ z < c, m.testBit z = false := by
  by_contra hall
  push Not at hall
  have hmod : m % 2 ^ c = 2 ^ c - 1 := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < c
    · simp [hj, Bool.eq_true_of_not_eq_false (hall j hj)]
    · simp [hj]
  have := Nat.mod_le m (2 ^ c)
  omega

private theorem reaches_incBrute {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 48)
    {m : ℕ} (hm : m + 1 < 2 ^ (kmpsParams M eS dM pM w).c)
    (hbits : ∀ i : Fin (kmpsParams M eS dM pM w).c,
      cat.getD ((kmpsParams M eS dM pM w).c + i.val) false = m.testBit i.val)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    ∃ (cat' : List Bool) (tc' brIdx' : ℕ),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      (∀ i : Fin p.c, cat'.getD (p.c + i.val) false = (m + 1).testBit i.val) ∧
      (∀ j < cTot, (j < p.c ∨ 2 * p.c ≤ j) → cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 46, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          comp := { st.comp with brIdx := brIdx' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p B
  obtain ⟨_, _, _, _, hmb, _, hcNeed_B, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨hc1, hc2, _⟩ := hB.comp_le
  have h2c : 2 * p.c ≤ p.extraBase := by
    have := kmpsParams_extraBase_eq M eS dM pM w; dsimp only [p]; omega
  have hzero := exists_zero_bit_of_succ_lt hm
  let z0 := Nat.find hzero
  have hz0_lt : z0 < p.c := (Nat.find_spec hzero).1
  have hz0_false : m.testBit z0 = false := (Nat.find_spec hzero).2
  have hz0_ones : ∀ j < z0, m.testBit j = true := fun j hj =>
    Bool.eq_true_of_not_eq_false fun hf => Nat.find_min hzero hj ⟨hj.trans hz0_lt, hf⟩
  have hpc : st.params.c = p.c := by rw [hp]
  let st49 : KMPSState :=
    { st with
      head := { st.head with mode := 49, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
      comp := { st.comp with brIdx := 0 } }
  have hr48 := reaches_align_comp_noflip M eS dM pM (w := w) (st := st) (st' := st49)
    (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) hB hcat htgtCat
    (by rw [kmpsStepComp_mode48 _ hmode]) rfl rfl
  have hB49 : st49.Bounded B :=
    (hB.with_head_align.with_head_mode ((by decide : 49 ≤ 64).trans h64)).with_comp hc1 hc2
      (Nat.zero_le _)
  obtain ⟨catZ, tcZ, hlenZ, htcZ, hgetZ, hreachZ, hBZ⟩ :=
    reaches_zeroPrefix_loop M eS dM pM (mLoop := 49) (mFlip := 50) (N := z0) hcTot st49 cat
      hlenCat hp rfl (by decide) (by decide) (by decide) (by decide) rfl hz0_lt.le hB49
      htgtIn htgtIn htgtCat htgtCat
      (fun r _ _ hr => by
        dsimp only
        rw [kmpsStepComp_mode49 _ rfl]
        simp only [st49, hpc, p, show r < (kmpsParams M eS dM pM w).c by dsimp only [p] at *; omega,
          ↓reduceIte])
      (fun r catR hr hlenR hgetR => by
        dsimp only
        rw [kmpsStepComp_mode50 _ rfl]
        have hlt : (kmpsParams M eS dM pM w).c + r < cTot := by dsimp only [p] at *; omega
        have hbit1 : catR.getD ((kmpsParams M eS dM pM w).c + r) false = true := by
          rw [hgetR ((kmpsParams M eS dM pM w).c + r) hlt, ite_eq_right (by omega),
            hbits ⟨r, hr.trans hz0_lt⟩]
          exact hz0_ones r hr
        simp only [st49, catalyticTape_at_nat (hlenR.symm ▸ hlt), Option.getD_some, hbit1,
          ↓reduceIte])
      z0 le_rfl
  let stZ : KMPSState :=
    { st49 with
      head := { st49.head with catPos := tcZ, tgtCat := tcZ },
      comp := { st49.comp with brIdx := z0 } }
  let addrZ := p.c + z0
  have haddrZ_lt : addrZ < cTot := by dsimp only [addrZ, p] at *; omega
  have haddrZB : addrZ ≤ B := by dsimp only [addrZ, p, B] at *; omega
  have hbit0 : catZ.getD addrZ false = false := by
    rw [hgetZ addrZ haddrZ_lt]
    dsimp only [addrZ, p]
    rw [ite_eq_right (by omega), hbits ⟨z0, hz0_lt⟩]
    exact hz0_false
  let stOut : KMPSState :=
    { stZ with head := { stZ.head with mode := 46, catPos := addrZ, tgtCat := addrZ } }
  have hr49_50 := reaches_seekCat_step M eS dM pM (m2 := 50) (addr := addrZ) (st := stZ)
    (st' := stOut) (hin := htgtIn) (htgtIn := htgtIn) (cat := catZ) (fl := true)
    (by dsimp only [stZ, st49]; omega) (by decide) ((by decide : 50 ≤ 64).trans h64)
    hBZ htcZ htcZ haddrZ_lt.le haddrZB
    (by
      rw [kmpsStep_aligned_comp M eS dM pM _ (by dsimp only [stZ, st49]; omega) rfl rfl,
        kmpsStepComp_mode49 _ rfl]
      simp only [stZ, st49, hpc, hz0_lt, addrZ, ↓reduceIte])
    (by
      rw [kmpsStep_aligned_comp M eS dM pM _ (show 40 ≤ 50 by decide) rfl rfl,
        kmpsStepComp_mode50 _ rfl]
      simp only [stZ, st49, stOut, catalyticTape_at_nat (hlenZ.symm ▸ haddrZ_lt),
        Option.getD_some, hbit0, Bool.false_eq_true, ↓reduceIte]) rfl rfl
  obtain ⟨_, _, htiB, _, _⟩ := hBZ.head_le
  refine ⟨flipBitList catZ addrZ, addrZ, z0, by simp [hlenZ], haddrZ_lt.le,
    fun i => ?_, fun j hj hout => ?_,
    (hr48.trans hreachZ).trans (by simpa only [↓reduceIte] using hr49_50),
    hBZ.with_head ((by decide : 46 ≤ 64).trans h64) htiB htiB haddrZB haddrZB⟩
  · rw [getD_flipBitList (hlenZ.symm ▸ haddrZ_lt),
      Nat.testBit_add_one_of_lowest hz0_false hz0_ones i.val]
    by_cases hiz : i.val = z0
    · rw [ite_eq_left (by dsimp only [addrZ]; omega), ite_eq_left (by omega), hbit0, hiz,
        hz0_false]
    · have hne : p.c + i.val ≠ addrZ := by dsimp only [addrZ]; omega
      rw [ite_eq_right hne, hgetZ (p.c + i.val) (by dsimp only [p] at *; omega)]
      by_cases hlt : i.val < z0
      · dsimp only [p]; rw [ite_eq_left (by omega), ite_eq_left (by omega), hz0_ones i.val hlt]; rfl
      · dsimp only [p]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hbits i]
  · rw [getD_flipBitList (hlenZ.symm ▸ haddrZ_lt)]
    have hne : j ≠ addrZ := by dsimp only [addrZ]; omega
    rw [ite_eq_right hne, hgetZ j hj]
    dsimp only [p] at hout hz0_lt ⊢
    rw [ite_eq_right (by omega)]

private theorem reaches_bruteSmallExit {α : Type} {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {enc : α ↪ List Bool} {A : Set α} {dM : ℕ} {pM : Polynomial ℕ}
    (hdec : DecidesCatalyticallyPr M enc A (fun a => dM * (Nat.log2 (enc a).length + 1))
      (fun a => pM.eval (enc a).length))
    (a : α) {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM (enc a).length ≤ cTot)
    (st47 : KMPSState) (cat catR : List Bool)
    (hlenCat : cat.length = cTot) (hlenR : catR.length = cTot)
    (hp : st47.params = kmpsParams M eS dM pM (enc a)) (hmode : st47.head.mode = 47)
    (hact : st47.comp.actOff = (kmpsParams M eS dM pM (enc a)).c)
    (hbr : st47.comp.inBrute = true)
    (htLt : st47.tour.steps < 2 * (kmpsParams M eS dM pM (enc a)).kThr)
    (hsm : ((ptmForest M eS (enc a) (kmpsParams M eS dM pM (enc a)).s
      (kmpsParams M eS dM pM (enc a)).c).treeFinset
      (catSlice catR st47.comp.actOff (kmpsParams M eS dM pM (enc a)).c)).card <
      (kmpsParams M eS dM pM (enc a)).kThr)
    (hzeroB : ∀ i : Fin (kmpsParams M eS dM pM (enc a)).c,
      cat.getD ((kmpsParams M eS dM pM (enc a)).c + i.val) false = false)
    (houtR : ∀ j < cTot, (j < (kmpsParams M eS dM pM (enc a)).c ∨
      2 * (kmpsParams M eS dM pM (enc a)).c ≤ j) → catR.getD j false = cat.getD j false)
    (hB : st47.Bounded (kmpsRegBound k (Fintype.card State) dM pM (enc a).length))
    (hin : st47.head.inPos < (enc a).length + 2) (hieq : st47.head.inPos = st47.head.tgtIn)
    (hcat : st47.head.catPos ≤ cTot) (hceq : st47.head.catPos = st47.head.tgtCat) :
    let p := kmpsParams M eS dM pM (enc a)
    let B := kmpsRegBound k (Fintype.card State) dM pM (enc a).length
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (sr' : KMPSStream) (pw' : KMPSPow)
      (rp' : KMPSRip) (hin' : inP' < (enc a).length + 2),
      catP' ≤ cTot ∧
      let st' : KMPSState :=
        { st47 with
          head := { st47.head with
            mode := 54, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          comp := { st47.comp with
            actOff := 0, brIdx := p.c, inBrute := false,
            ans := open scoped Classical in decide (a ∈ A) },
          tour := tr', query := q', stream := sr', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM (enc a) B cTot (kmpsCfg (enc a) st47 hin catR)
        (kmpsCfg (enc a) st' hin' cat) ∧ st'.Bounded B := by
  intro p B
  let w := enc a
  obtain ⟨_, _, _, _, hmb, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  have h2c_ex : p.c + p.c ≤ p.extraBase := by
    have := kmpsParams_extraBase_eq M eS dM pM w
    dsimp only [p, w] at *
    omega
  have hpk : st47.params.kThr = p.kThr := by rw [hp]
  let st33 : KMPSState := { st47 with head := { st47.head with mode := 33 } }
  have hr47 := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := st47) (st' := st33)
    (hin := hin) (cat := catR) (by omega) hieq hceq
    (by
      rw [kmpsStepComp_mode47 _ hmode]
      simp only [st33, hpk, p, htLt, ↓reduceIte]) hB hcat rfl rfl
  obtain ⟨in2, cat2Pos, q2, tr2, sr2, pw2, rp2, hin2, hcat2, hreach33, hB2⟩ :=
    reaches_solveSmallTree M eS hdec a hcTot st33 catR hlenR hp rfl
      (by dsimp only [st33]; rw [hact]; exact h2c_ex) hsm
      (hB.with_head_mode ((by decide : 33 ≤ 64).trans h64)) hin (hieq ▸ hin) hcat (hceq ▸ hcat)
  let st51 : KMPSState :=
    { st33 with
      head := { st33.head with
        mode := 51, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
      comp := { st33.comp with ans := open scoped Classical in decide (a ∈ A) },
      tour := tr2, query := q2, stream := sr2, pow := pw2, rip := rp2 }
  let st52 : KMPSState :=
    { st51 with head := { st51.head with mode := 52 }, comp := { st51.comp with brIdx := 0 } }
  have hr51 := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := st51) (st' := st52)
    (hin := hin2) (cat := catR) (by dsimp only [st51]; omega) rfl rfl
    (by
      rw [kmpsStepComp_mode51 _ rfl]
      simp only [st51, st52, st33, hbr, ↓reduceIte]) hB2 hcat2 rfl rfl
  obtain ⟨hc1, hc2, _⟩ := hB2.comp_le
  have hB52 : st52.Bounded B :=
    (hB2.with_head_mode ((by decide : 52 ≤ 64).trans h64)).with_comp hc1 hc2 (Nat.zero_le _)
  obtain ⟨catClr, tcClr, hlenClr, htcClr, hgetClr, hreach52, hBClr⟩ :=
    reaches_clearSlice M eS dM pM hcTot st52 catR hlenR hp rfl rfl hB52 hin2 hin2 hcat2 hcat2
  have hcatClr_eq : catClr = cat := list_eq_of_length_and_getD false (hlenClr.trans hlenCat.symm)
    fun j hj => by
      rw [hlenClr] at hj
      rw [hgetClr j hj]
      by_cases hinB : p.c ≤ j ∧ j < 2 * p.c
      · dsimp only [p, w] at hinB ⊢
        rw [ite_eq_left hinB]
        have h0 := hzeroB ⟨j - (kmpsParams M eS dM pM (enc a)).c, by omega⟩
        rw [show (kmpsParams M eS dM pM (enc a)).c +
            (j - (kmpsParams M eS dM pM (enc a)).c) = j by omega] at h0
        exact h0.symm
      · dsimp only [p, w] at hinB ⊢
        rw [ite_eq_right hinB]
        exact houtR j hj (by omega)
  exact ⟨in2, tcClr, q2, tr2, sr2, pw2, rp2, hin2, htcClr,
    ((hr47.trans hreach33).trans hr51).trans (by simpa only [hcatClr_eq] using hreach52), hBClr⟩

private theorem reaches_compSizeTest {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 40 ∨ st.head.mode = 46)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤
      (kmpsParams M eS dM pM w).extraBase)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let F := ptmForest M eS w p.s p.c
    let σ := catSlice cat st.comp.actOff p.c
    let T1 := min (2 * (F.treeFinset σ).card) (2 * p.kThr)
    let x1 := F.tourNext^[T1] ((none, σ), true)
    ∃ (cat1 : List Bool) (in1 cat1Pos scanI1 ret1 : ℕ) (scanU1 : Bool) (hin1 : in1 < w.length + 2),
      cat1.length = cTot ∧ cat1Pos ≤ cTot ∧
      catSlice cat1 st.comp.actOff p.c = LocalCatForest.tourTape x1 ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat1.getD j false = cat.getD j false) ∧
      ((F.treeFinset σ).card < p.kThr → cat1 = cat) ∧
      let stNext : KMPSState :=
        { st with
          head := { st.head with
            mode := st.head.mode + 1, inPos := in1, tgtIn := in1,
            catPos := cat1Pos, tgtCat := cat1Pos },
          tour := { st.tour with
            fwd := true, node := valOf (LocalCatForest.tourCode x1), dir := x1.2,
            scanUp := scanU1, scanIdx := scanI1, ret := ret1, steps := T1,
            goal := 2 * p.kThr, loopRet := st.head.mode + 1 } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stNext hin1 cat1) ∧
        stNext.Bounded B := by
  intro p B F σ T1 x1
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨_, _, h2kB, _, _⟩ := kmpsParams_bounds M eS dM pM w
  have hpk : st.params.kThr = p.kThr := by rw [hp]
  let st10 : KMPSState :=
    { st with
      head := { st.head with mode := 10, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
      tour := { st.tour with
        fwd := true, node := 0, dir := true, steps := 0, goal := 2 * p.kThr,
        loopRet := st.head.mode + 1 } }
  have hr40 := reaches_align_comp_noflip M eS dM pM (w := w) (st := st) (st' := st10)
    (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) hB hcat htgtCat
    (by
      rcases hmode with hm | hm
      · rw [kmpsStepComp_mode40 _ hm]
        simp only [st10, hpk, hm]
      · rw [kmpsStepComp_mode46 _ hm]
        simp only [st10, hpk, hm]) rfl rfl
  obtain ⟨_, htsi, htr, _, htc2, _, _⟩ := hB.tour_le
  have hB10 : st10.Bounded B :=
    (hB.with_head_align.with_head_mode ((by decide : 10 ≤ 64).trans h64)).with_tour
      (Nat.zero_le _) htsi htr (Nat.zero_le _) htc2 h2kB (by omega)
  obtain ⟨cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
    hrest1, hreach10, hB1⟩ :=
    reaches_sizeTest M eS dM pM hcTot st10 cat hlenCat hp rfl rfl rfl rfl rfl (by rw [hp])
      (by rw [hp]; dsimp only [st10]; exact hoff.trans hex_le)
      hB10 htgtIn htgtIn htgtCat htgtCat
  exact ⟨cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, hlen1, hcat1, hslice1, hout1, hrest1,
    hr40.trans hreach10, hB1⟩

private theorem reaches_compWalkBack {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat cat1 : List Bool)
    (hlenCat : cat.length = cTot) (hlen1 : cat1.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 41 ∨ st.head.mode = 47)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤
      (kmpsParams M eS dM pM w).extraBase)
    (hsteps : st.tour.steps = 2 * (kmpsParams M eS dM pM w).kThr)
    (hnode : st.tour.node = valOf (LocalCatForest.tourCode
      ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).tourNext^[2 *
        (kmpsParams M eS dM pM w).kThr]
        ((none, catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c), true))))
    (hdir : st.tour.dir = ((ptmForest M eS w (kmpsParams M eS dM pM w).s
      (kmpsParams M eS dM pM w).c).tourNext^[2 * (kmpsParams M eS dM pM w).kThr]
      ((none, catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c), true)).2)
    (hslice1 : catSlice cat1 st.comp.actOff (kmpsParams M eS dM pM w).c =
      LocalCatForest.tourTape ((ptmForest M eS w (kmpsParams M eS dM pM w).s
        (kmpsParams M eS dM pM w).c).tourNext^[2 * (kmpsParams M eS dM pM w).kThr]
        ((none, catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c), true)))
    (hout1 : ∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ j) →
      cat1.getD j false = cat.getD j false)
    (hB1 : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin1 : st.head.inPos < w.length + 2) (hieq : st.head.inPos = st.head.tgtIn)
    (hcat1 : st.head.catPos ≤ cTot) (hceq : st.head.catPos = st.head.tgtCat) :
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    ∃ (in2 cat2Pos : ℕ) (tr2 : KMPSTour) (hin2 : in2 < w.length + 2),
      cat2Pos ≤ cTot ∧
      let stNext : KMPSState :=
        { st with
          head := { st.head with
            mode := st.head.mode + 1, inPos := in2, tgtIn := in2,
            catPos := cat2Pos, tgtCat := cat2Pos },
          tour := tr2 }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin1 cat1) (kmpsCfg w stNext hin2 cat) ∧
        stNext.Bounded B := by
  let p := kmpsParams M eS dM pM w
  let B := kmpsRegBound k (Fintype.card State) dM pM w.length
  let W := ptmWCard k (Fintype.card State) w.length p.s p.c
  let F := ptmForest M eS w p.s p.c
  let σ := catSlice cat st.comp.actOff p.c
  let x1 := F.tourNext^[2 * p.kThr] ((none, σ), true)
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨_, _, h2kB, _, _⟩ := kmpsParams_bounds M eS dM pM w
  have hpk : st.params.kThr = p.kThr := by rw [hp]
  let st9 : KMPSState :=
    { st with
      head := { st.head with mode := 9 },
      tour := { st.tour with
        fwd := false, goal := 2 * p.kThr, steps := 0, loopRet := st.head.mode + 1 } }
  have hrStep := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := st) (st' := st9)
    (hin := hin1) (cat := cat1) (by omega) hieq hceq
    (by
      rcases hmode with hm | hm
      · rw [kmpsStepComp_mode41 _ hm]
        simp only [st9, hpk, p, hm, hsteps, lt_irrefl, ↓reduceIte]
      · rw [kmpsStepComp_mode47 _ hm]
        simp only [st9, hpk, p, hm, hsteps, lt_irrefl, ↓reduceIte]) hB1 hcat1 rfl rfl
  obtain ⟨htn1, htsi1, htr1, _, htc1, _, _⟩ := hB1.tour_le
  have hB9 : st9.Bounded B :=
    (hB1.with_head_mode ((by decide : 9 ≤ 64).trans h64)).with_tour htn1 htsi1 htr1
      (Nat.zero_le _) htc1 h2kB (by omega)
  have hW_eq : st9.params.wCard = W := by
    dsimp only [st9]
    rw [hp]
    exact kmpsParams_wCard_eq M eS dM pM w
  have hnode9 : st9.tour.node ≤ st9.params.wCard := by
    rw [hW_eq]
    dsimp only [st9]
    rw [hnode]
    exact valOf_le (LocalCatForest.tourCode x1)
  obtain ⟨cat2, in2, cat2Pos, scanI2, ret2, scanU2, hin2, hlen2, hcat2, hslice2, hout2,
    hreach9, hB2⟩ :=
    reaches_tourWalkN M eS dM pM hcTot st9 cat1 hlen1 hp rfl hnode9 (Nat.zero_le _)
      (by rw [hp]; dsimp only [st9]; exact hoff.trans hex_le)
      hB9 hin1 (hieq ▸ hin1) hcat1 (hceq ▸ hcat1)
  have hback : F.tourPrev^[2 * p.kThr] x1 = ((none, σ), true) :=
    F.tourPrev_iterate_tourNext (2 * p.kThr) _
  have hst9x : ((nodeOf W st9.tour.node (hW_eq ▸ hnode9), catSlice cat1 st9.comp.actOff p.c),
      st9.tour.dir) = x1 := by
    refine Prod.ext (Prod.ext ?_ ?_) (by dsimp only [st9]; exact hdir)
    · simp only [st9, x1, F, σ, p, hnode, LocalCatForest.tourCode, nodeOf_valOf]
    · dsimp only [st9]
      exact hslice1
  have hcat2_eq : cat2 = cat := list_eq_of_slice_and_outside hlenCat hlen2
    (by
      dsimp only [st9, p, W, F, σ] at hst9x hback hslice2 ⊢
      simp only [Nat.sub_zero, Bool.false_eq_true, ↓reduceIte] at hslice2
      rw [hst9x, hback] at hslice2
      exact hslice2)
    (fun j hj hout => (hout2 j hj hout).trans (hout1 j hj hout))
  exact ⟨in2, cat2Pos, _, hin2, hcat2,
    hrStep.trans (by
      simpa only [st9, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, hst9x, hcat2_eq] using
        hreach9),
    by simpa only [st9, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, hst9x] using hB2⟩

/-- Aligned state after a size-test / walk-back branch with updated mode, heads, and tour. -/
private abbrev compBranchState (st : KMPSState) (mode inP catP : ℕ) (tr : KMPSTour) : KMPSState :=
  { st with
    head := { st.head with
      mode := mode, inPos := inP, tgtIn := inP, catPos := catP, tgtCat := catP },
    tour := tr }

/-- Size-test (`mode 40/46 → 41/47`) combined with automatic walk-back (`mode 41/47 → 42/48`) on
large trees, always returning with the catalytic tape `cat` intact. -/
private theorem reaches_compTest_branch {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 40 ∨ st.head.mode = 46)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤
      (kmpsParams M eS dM pM w).extraBase)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let F := ptmForest M eS w p.s p.c
    let σ := catSlice cat st.comp.actOff p.c
    ((F.treeFinset σ).card < p.kThr ∧
      ∃ (in1 cat1Pos : ℕ) (tr1 : KMPSTour) (hin1 : in1 < w.length + 2),
        cat1Pos ≤ cTot ∧ tr1.steps < 2 * p.kThr ∧
        let st1 := compBranchState st (st.head.mode + 1) in1 cat1Pos tr1
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st1 hin1 cat) ∧
          st1.Bounded B) ∨
    (p.kThr ≤ (F.treeFinset σ).card ∧
      ∃ (in2 cat2Pos : ℕ) (tr2 : KMPSTour) (hin2 : in2 < w.length + 2),
        cat2Pos ≤ cTot ∧
        let st2 := compBranchState st (st.head.mode + 2) in2 cat2Pos tr2
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st2 hin2 cat) ∧
          st2.Bounded B) := by
  intro p B F σ
  obtain ⟨cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
    hrest1, hreachT, hB1⟩ :=
    reaches_compSizeTest M eS dM pM hcTot st cat hlenCat hp hmode hoff hB hin htgtIn hcat htgtCat
  let T1 := min (2 * (F.treeFinset σ).card) (2 * p.kThr)
  let stMid : KMPSState :=
    { st with
      head := { st.head with
        mode := st.head.mode + 1, inPos := in1, tgtIn := in1,
        catPos := cat1Pos, tgtCat := cat1Pos },
      tour := { st.tour with
        fwd := true,
        node := valOf (LocalCatForest.tourCode (F.tourNext^[T1] ((none, σ), true))),
        dir := (F.tourNext^[T1] ((none, σ), true)).2,
        scanUp := scanU1, scanIdx := scanI1, ret := ret1, steps := T1,
        goal := 2 * p.kThr, loopRet := st.head.mode + 1 } }
  by_cases hsm : (F.treeFinset σ).card < p.kThr
  · exact Or.inl ⟨hsm, in1, cat1Pos, stMid.tour, hin1, hcat1,
      by dsimp only [stMid, T1]; omega, by rw [hrest1 hsm] at hreachT; exact hreachT, hB1⟩
  · have hT1_eq : T1 = 2 * p.kThr := by dsimp only [T1, p] at hsm ⊢; omega
    obtain ⟨in2, cat2Pos, tr2, hin2, hcat2, hreachBack, hB2⟩ :=
      reaches_compWalkBack M eS dM pM hcTot stMid cat cat1 hlenCat hlen1 hp
        (hmode.imp (fun h => by dsimp only [stMid]; omega) (fun h => by dsimp only [stMid]; omega))
        hoff hT1_eq (by dsimp only [stMid, σ]; rw [hT1_eq]) (by dsimp only [stMid, σ]; rw [hT1_eq])
        (by dsimp only [stMid]; dsimp only [T1, σ, p] at hT1_eq; rwa [hT1_eq] at hslice1)
        hout1 hB1 hin1 rfl hcat1 rfl
    exact Or.inr ⟨by omega, in2, cat2Pos, tr2, hin2, hcat2,
      hreachT.trans hreachBack, hB2⟩

private theorem reaches_bruteSearch_loop {α : Type} {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {enc : α ↪ List Bool} {A : Set α} {dM : ℕ} {pM : Polynomial ℕ}
    (hdec : DecidesCatalyticallyPr M enc A (fun a => dM * (Nat.log2 (enc a).length + 1))
      (fun a => pM.eval (enc a).length))
    (a : α) {cTot mGood : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM (enc a).length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM (enc a))
    (hzeroB : ∀ i : Fin (kmpsParams M eS dM pM (enc a)).c,
      cat.getD ((kmpsParams M eS dM pM (enc a)).c + i.val) false = false)
    (hmGood_lt : mGood < 2 ^ (kmpsParams M eS dM pM (enc a)).c)
    (hτGood : ((ptmForest M eS (enc a) (kmpsParams M eS dM pM (enc a)).s
      (kmpsParams M eS dM pM (enc a)).c).treeFinset
      (fun i => mGood.testBit i.val)).card < (kmpsParams M eS dM pM (enc a)).kThr) :
    let w := enc a
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    ∀ (rem m : ℕ) (stR : KMPSState) (catR : List Bool)
      (hinR : stR.head.inPos < w.length + 2),
      stR.head.tgtIn < w.length + 2 →
      m ≤ mGood → mGood - m = rem → catR.length = cTot → stR.params = p →
      stR.head.mode = 46 → stR.comp.compT = st.comp.compT → stR.comp.actOff = p.c →
      stR.comp.inBrute = true → stR.bits = st.bits →
      (∀ i : Fin p.c, catR.getD (p.c + i.val) false = m.testBit i.val) →
      (∀ j < cTot, (j < p.c ∨ 2 * p.c ≤ j) → catR.getD j false = cat.getD j false) →
      stR.Bounded B → stR.head.catPos ≤ cTot → stR.head.tgtCat ≤ cTot →
      ∃ (inP' catP' brIdx' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (sr' : KMPSStream)
        (pw' : KMPSPow) (rp' : KMPSRip) (hin' : inP' < w.length + 2),
        catP' ≤ cTot ∧
        let st' : KMPSState :=
          { st with
            head := { st.head with
              mode := 54, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
            comp := { st.comp with
              actOff := 0, brIdx := brIdx', inBrute := false,
              ans := open scoped Classical in decide (a ∈ A) },
            tour := tr', query := q', stream := sr', pow := pw', rip := rp' }
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w stR hinR catR) (kmpsCfg w st' hin' cat) ∧
          st'.Bounded B := by
  intro w p B rem
  obtain ⟨_, _, _, _, hmb, _, _, _, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  have h2c_ex : p.c + p.c ≤ p.extraBase := by
    have := kmpsParams_extraBase_eq M eS dM pM w; dsimp only [p, w] at *; omega
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro m stR catR hinR htgtInR hm hrem hlenR hpR hmR hctR hactR hbrR hbitsR hgetR houtR hBR
      hcatR htgtCatR
    rcases reaches_compTest_branch M eS dM pM hcTot stR catR hlenR hpR (Or.inr hmR)
        (by rw [hactR]; exact h2c_ex) hBR hinR htgtInR hcatR htgtCatR with
      ⟨hsmR, in1, cat1Pos, tr1, hin1, hcat1, htLt, hreach46, hB1⟩ |
      ⟨hbigR, in2, cat2Pos, tr2, hin2, hcat2, hreach48, hB48⟩
    · let st47 := compBranchState stR (stR.head.mode + 1) in1 cat1Pos tr1
      obtain ⟨in2, cat2Pos, q2, tr2, sr2, pw2, rp2, hin2, hcat2, hreachExit, hBExit⟩ :=
        reaches_bruteSmallExit M eS hdec a hcTot st47 cat catR hlenCat hlenR hpR
          (by dsimp only [st47, compBranchState]; omega) hactR hbrR htLt hsmR hzeroB houtR hB1
          hin1 rfl hcat1 rfl
      have hstOut_eq :
          { st47 with
            head := { st47.head with
              mode := 54, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
            comp := { st47.comp with
              actOff := 0, brIdx := p.c, inBrute := false,
              ans := open scoped Classical in decide (a ∈ A) },
            tour := tr2, query := q2, stream := sr2, pow := pw2, rip := rp2 } =
          { st with
            head := { st.head with
              mode := 54, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
            comp := { st.comp with
              actOff := 0, brIdx := p.c, inBrute := false,
              ans := open scoped Classical in decide (a ∈ A) },
            tour := tr2, query := q2, stream := sr2, pow := pw2, rip := rp2 } := by
        rcases st with ⟨hd, pr, ⟨ct, ao, bi, ib, an⟩, tr, bs, q, sr, pw, rp⟩
        rcases stR with ⟨hdR, prR, ⟨ctR, aoR, biR, ibR, anR⟩, trR, bsR, qR, srR, pwR, rpR⟩
        dsimp only [st47, compBranchState] at hp hpR hctR hbitsR ⊢
        have hpr : prR = pr := hpR.trans hp.symm
        subst hpr; subst hbitsR; subst hctR; rfl
      exact ⟨in2, cat2Pos, p.c, q2, tr2, sr2, pw2, rp2, hin2, hcat2,
        by simpa only [hstOut_eq, p, w] using hreach46.trans hreachExit, hstOut_eq ▸ hBExit⟩
    · cases rem with
      | zero =>
        exfalso
        have hmEq : m = mGood := by omega
        have hsliceEq : catSlice catR stR.comp.actOff p.c = fun i => mGood.testBit i.val := by
          funext i; dsimp only [catSlice]; rw [hactR, hgetR i, hmEq]
        rw [hsliceEq] at hbigR
        dsimp only [p, w] at hbigR
        omega
      | succ rem' =>
        let st48 := compBranchState stR (stR.head.mode + 2) in2 cat2Pos tr2
        obtain ⟨cat3, tc3, br3, hlen3, htc3, hbits3, hout3, hreachInc, hB3⟩ :=
          reaches_incBrute M eS dM pM hcTot st48 catR hlenR hpR
            (by dsimp only [st48]; omega) (by omega) hgetR hB48 hin2 hin2 hcat2 hcat2
        let stNext : KMPSState :=
          { st48 with
            head := { st48.head with mode := 46, inPos := in2, catPos := tc3, tgtCat := tc3 },
            comp := { st48.comp with brIdx := br3 } }
        obtain ⟨inP', catP', brIdx', q', tr', sr', pw', rp', hin', hcatP', hreach_rest, hB_rest⟩ :=
          ih rem' (Nat.lt_succ_self _) (m + 1) stNext cat3 hin2 hin2 (by omega) (by omega) hlen3
            hpR rfl hctR hactR hbrR hbitsR hbits3
            (fun j hj hout => (hout3 j hj hout).trans (houtR j hj hout)) hB3 htc3 htc3
        exact ⟨inP', catP', brIdx', q', tr', sr', pw', rp', hin', hcatP',
          (hreach48.trans hreachInc).trans hreach_rest, hB_rest⟩

private theorem reaches_bruteSearch {α : Type} {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {enc : α ↪ List Bool} {A : Set α} {dM : ℕ} {pM : Polynomial ℕ}
    (hdec : DecidesCatalyticallyPr M enc A (fun a => dM * (Nat.log2 (enc a).length + 1))
      (fun a => pM.eval (enc a).length))
    (a : α) {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM (enc a).length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM (enc a)) (hmode : st.head.mode = 46)
    (hact : st.comp.actOff = (kmpsParams M eS dM pM (enc a)).c) (hbr : st.comp.inBrute = true)
    (hzeroB : ∀ i : Fin (kmpsParams M eS dM pM (enc a)).c,
      cat.getD ((kmpsParams M eS dM pM (enc a)).c + i.val) false = false)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM (enc a).length))
    (hin : st.head.inPos < (enc a).length + 2) (htgtIn : st.head.tgtIn < (enc a).length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let B := kmpsRegBound k (Fintype.card State) dM pM (enc a).length
    ∃ (inP' catP' brIdx' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (sr' : KMPSStream)
      (pw' : KMPSPow) (rp' : KMPSRip) (hin' : inP' < (enc a).length + 2),
      catP' ≤ cTot ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 54, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          comp := { st.comp with
            actOff := 0, brIdx := brIdx', inBrute := false,
            ans := open scoped Classical in decide (a ∈ A) },
          tour := tr', query := q', stream := sr', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM (enc a) B cTot (kmpsCfg (enc a) st hin cat)
        (kmpsCfg (enc a) st' hin' cat) ∧ st'.Bounded B := by
  let w := enc a
  let p := kmpsParams M eS dM pM w
  let F := ptmForest M eS w p.s p.c
  obtain ⟨_, _, h2W2b, h2bk, _, _, _, _, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  have hW_eq : p.wCard = ptmWCard k (Fintype.card State) w.length p.s p.c :=
    kmpsParams_wCard_eq M eS dM pM w
  obtain ⟨τGood, hτGood⟩ :=
    F.exists_treeFinset_card_lt (K := p.kThr) (by dsimp only [p] at *; omega)
  have : NeZero (2 ^ p.c) := ⟨(Nat.two_pow_pos p.c).ne'⟩
  let mGood : ℕ := (Catalytic.ofBits τGood).val
  have hmGood_lt : mGood < 2 ^ p.c := ZMod.val_lt _
  have hmGood_tb : (fun i : Fin p.c => mGood.testBit i.val) = τGood := toBits_ofBits τGood
  exact reaches_bruteSearch_loop M eS hdec a hcTot st cat hlenCat hp hzeroB hmGood_lt
    (hmGood_tb.symm ▸ hτGood) mGood 0 st cat hin htgtIn (Nat.zero_le _) (Nat.sub_zero _) hlenCat
    hp hmode rfl hact hbr rfl (fun i => by rw [hzeroB i]; simp) (fun _ _ _ => rfl) hB hcat htgtCat

/-! ### Recursive Euler-tour compression and exact unwinding (`modes 40..56`) -/

private theorem reaches_compSmallExit {α : Type} {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {enc : α ↪ List Bool} {A : Set α} {dM : ℕ} {pM : Polynomial ℕ}
    (hdec : DecidesCatalyticallyPr M enc A (fun a => dM * (Nat.log2 (enc a).length + 1))
      (fun a => pM.eval (enc a).length))
    (a : α) {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM (enc a).length ≤ cTot)
    (st41 : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st41.params = kmpsParams M eS dM pM (enc a)) (hmode : st41.head.mode = 41)
    (hact : st41.comp.actOff = 0) (hbr : st41.comp.inBrute = false)
    (htLt : st41.tour.steps < 2 * (kmpsParams M eS dM pM (enc a)).kThr)
    (hsm : ((ptmForest M eS (enc a) (kmpsParams M eS dM pM (enc a)).s
      (kmpsParams M eS dM pM (enc a)).c).treeFinset
      (catSlice cat 0 (kmpsParams M eS dM pM (enc a)).c)).card <
      (kmpsParams M eS dM pM (enc a)).kThr)
    (hB : st41.Bounded (kmpsRegBound k (Fintype.card State) dM pM (enc a).length))
    (hin : st41.head.inPos < (enc a).length + 2) (hieq : st41.head.inPos = st41.head.tgtIn)
    (hcat : st41.head.catPos ≤ cTot) (hceq : st41.head.catPos = st41.head.tgtCat) :
    let B := kmpsRegBound k (Fintype.card State) dM pM (enc a).length
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (sr' : KMPSStream) (pw' : KMPSPow)
      (rp' : KMPSRip) (hin' : inP' < (enc a).length + 2),
      catP' ≤ cTot ∧
      let st' : KMPSState :=
        { st41 with
          head := { st41.head with
            mode := 54, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          comp := { st41.comp with ans := open scoped Classical in decide (a ∈ A) },
          tour := tr', query := q', stream := sr', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM (enc a) B cTot (kmpsCfg (enc a) st41 hin cat)
        (kmpsCfg (enc a) st' hin' cat) ∧ st'.Bounded B := by
  let w := enc a
  let p := kmpsParams M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  have hc_ex : 0 + p.c ≤ p.extraBase := by
    have := kmpsParams_extraBase_eq M eS dM pM w
    dsimp only [p]
    omega
  have hpk : st41.params.kThr = p.kThr := by rw [hp]
  let st33 : KMPSState := { st41 with head := { st41.head with mode := 33 } }
  have hr41 := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := st41) (st' := st33)
    (hin := hin) (cat := cat) (by omega) hieq hceq
    (by
      rw [kmpsStepComp_mode41 _ hmode]
      simp only [st33, hpk, p, w, htLt, ↓reduceIte]) hB hcat rfl rfl
  obtain ⟨in2, cat2Pos, q2, tr2, sr2, pw2, rp2, hin2, hcat2, hreach33, hB2⟩ :=
    reaches_solveSmallTree M eS hdec a hcTot st33 cat hlenCat hp rfl
      (by dsimp only [st33]; rw [hact]; exact hc_ex) (by dsimp only [st33]; rw [hact]; exact hsm)
      (hB.with_head_mode ((by decide : 33 ≤ 64).trans h64)) hin (hieq ▸ hin) hcat (hceq ▸ hcat)
  let st51 : KMPSState :=
    { st33 with
      head := { st33.head with
        mode := 51, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
      comp := { st33.comp with ans := open scoped Classical in decide (a ∈ A) },
      tour := tr2, query := q2, stream := sr2, pow := pw2, rip := rp2 }
  let st54 : KMPSState := { st51 with head := { st51.head with mode := 54 } }
  have hr51 := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := st51) (st' := st54)
    (hin := hin2) (cat := cat) (by dsimp only [st51]; omega) rfl rfl
    (by
      rw [kmpsStepComp_mode51 _ rfl]
      simp only [st51, st54, st33, hbr, Bool.false_eq_true, ↓reduceIte]) hB2 hcat2 rfl rfl
  exact ⟨in2, cat2Pos, q2, tr2, sr2, pw2, rp2, hin2, hcat2,
    (hr41.trans hreach33).trans hr51, hB2.with_head_mode ((by decide : 54 ≤ 64).trans h64)⟩

private theorem reaches_compPush {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st42 : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st42.params = kmpsParams M eS dM pM w) (hmode : st42.head.mode = 42)
    (hact : st42.comp.actOff = 0)
    (htLt : st42.comp.compT + 1 < (kmpsParams M eS dM pM w).mSteps)
    (hbig : (kmpsParams M eS dM pM w).kThr ≤
      ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
        (catSlice cat 0 (kmpsParams M eS dM pM w).c)).card)
    (hB42 : st42.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin2 : st42.head.inPos < w.length + 2) (hieq : st42.head.inPos = st42.head.tgtIn)
    (hcat2 : st42.head.catPos ≤ cTot) (hceq : st42.head.catPos = st42.head.tgtCat) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let F := ptmForest M eS w p.s p.c
    let σ := catSlice cat 0 p.c
    let off1 := p.c + st42.comp.compT * p.b
    let off2 := p.c + (st42.comp.compT + 1) * p.b
    let rT := readBitsVal cat off1 (2 * p.b)
    ∃ (T2 : ℕ) (cat5 : List Bool) (in4 tc5 : ℕ) (tr4 : KMPSTour) (bs5 : KMPSBits)
      (hin4 : in4 < w.length + 2),
      let x2 := F.tourNext^[T2] ((none, σ), true)
      T2 < 2 * (F.treeFinset σ).card ∧ T2 ≤ 2 * p.kThr ∧ x2.2 = true ∧
      F.enterCount ((none, σ), true) T2 = rT ∧
      cat5.length = cTot ∧ tc5 ≤ cTot ∧
      catSlice cat5 0 p.c = LocalCatForest.tourTape x2 ∧
      (∀ i < p.b, cat5.getD (off2 + i) false = (valOf (LocalCatForest.tourCode x2)).testBit i) ∧
      (∀ j < cTot, p.c ≤ j → (j < off2 ∨ off2 + p.b ≤ j) →
        cat5.getD j false = if off1 ≤ j ∧ j < off1 + 2 * p.b then false else cat.getD j false) ∧
      let st40' : KMPSState :=
        { st42 with
          head := { st42.head with
            mode := 40, inPos := in4, tgtIn := in4, catPos := tc5, tgtCat := tc5 },
          comp := { st42.comp with compT := st42.comp.compT + 1 },
          tour := tr4, bits := bs5 }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st42 hin2 cat) (kmpsCfg w st40' hin4 cat5) ∧
        st40'.Bounded B := by
  intro p B F σ off1 off2 rT
  obtain ⟨_, _, h2W2b, h2bk, _, _, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, hmB, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨hc_ex, hoff1_end, hoff2_end, h2b_le_B, _⟩ := compOffsets_bounds M eS dM pM w htLt
  have hpc : st42.params.c = p.c := by rw [hp]
  have hpb : st42.params.b = p.b := by rw [hp]
  have hpm : st42.params.mSteps = p.mSteps := by rw [hp]
  -- Mode 42 -> 14: read & clear 2*b bits at off1
  let st14 : KMPSState :=
    { st42 with
      head := { st42.head with mode := 14 },
      bits := KMPSBits.mk off1 (2 * p.b) 0 0 1 true 43 }
  have hr42 := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := st42) (st' := st14)
    (hin := hin2) (cat := cat) (by omega) hieq hceq
    (by
      rw [kmpsStepComp_mode42 _ hmode]
      simp only [st14, hpc, hpb, hpm, p, htLt, off1, ↓reduceIte]) hB42 hcat2 rfl rfl
  have hoff1B : off1 ≤ B := (Nat.le_add_right _ _).trans (hoff1_end.trans (hex_le.trans hcNeed_B))
  have h2bB : 2 * p.b ≤ B := (Nat.le_add_left _ _).trans (hoff1_end.trans (hex_le.trans hcNeed_B))
  have hB14 : st14.Bounded B :=
    (hB42.with_head_mode ((by decide : 14 ≤ 64).trans h64)).with_bits
      hoff1B h2bB (Nat.zero_le _) (Nat.zero_le _) ((by decide : 1 ≤ 64).trans h64)
      ((by decide : 43 ≤ 64).trans h64)
  have hinTgt : st42.head.tgtIn < w.length + 2 := hieq ▸ hin2
  obtain ⟨cat3, tc3, hlen3, htc3, _, hget3, hreach14, hB3⟩ :=
    reaches_readBits M eS dM pM st14 cat hlenCat rfl rfl rfl rfl
      (hoff1_end.trans (hex_le.trans hcTot)) (hoff1_end.trans (hex_le.trans hcNeed_B))
      h2b_le_B hB14 h64 hin2 hinTgt hcat2 (hceq ▸ hcat2)
  have hrT_lt : rT < p.kThr := by
    rw [kmpsParams_kThr_eq]
    exact readBitsVal_lt cat off1 (2 * p.b)
  have hrT_card : rT < (F.treeFinset σ).card := lt_of_lt_of_le hrT_lt hbig
  let st43 : KMPSState :=
    { st14 with
      head := { st14.head with
        mode := 43, inPos := st42.head.tgtIn, catPos := tc3, tgtCat := tc3 },
      bits := { st14.bits with idx := 2 * p.b, acc := rT, pow2 := 2 ^ (2 * p.b) } }
  have hslice3 : catSlice cat3 0 p.c = σ :=
    catSlice_eq_of_disjoint_getD ((Nat.zero_add _ ▸ hc_ex).trans (hex_le.trans hcTot))
      (Nat.le_add_right _ _) (fun j hj => by simpa only [st14, true_and] using hget3 j hj)
  -- Mode 43 -> 11: findRank rT on region A
  let st11 : KMPSState :=
    { st43 with
      head := { st43.head with mode := 11 },
      tour := { st43.tour with
        fwd := true, node := 0, dir := true, steps := 0, cnt := 0, goal := rT, loopRet := 44 } }
  have hr43 := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := st43) (st' := st11)
    (hin := hinTgt) (cat := cat3) (show 40 ≤ 43 by decide) rfl rfl
    (by rw [kmpsStepComp_mode43 _ rfl]) hB3 htc3 rfl rfl
  obtain ⟨_, htsi3, htr3, _, _, _, _⟩ := hB3.tour_le
  have hrTB : rT ≤ B := (readBitsVal_lt cat off1 (2 * p.b)).le.trans h2b_le_B
  have hB11 : st11.Bounded B :=
    (hB3.with_head_mode ((by decide : 11 ≤ 64).trans h64)).with_tour (Nat.zero_le _) htsi3 htr3
      (Nat.zero_le _) (Nat.zero_le _) hrTB ((by decide : 44 ≤ 64).trans h64)
  have hslice3' : catSlice cat3 st11.comp.actOff p.c = σ := by
    simpa only [st11, st43, st14, hact] using hslice3
  obtain ⟨T2, cnt2, cat4, in4, cat4Pos, scanI4, ret4, scanU4, hin4, hT2_2K, hlen4, hcat4,
    hslice4, hout4, hltSpec4, _, hreach11, hB4⟩ :=
    reaches_findRank M eS dM pM hcTot st11 cat3 hlen3 hp rfl rfl rfl rfl rfl rfl
      (by simpa only [st11, st43, st14, hp] using hrT_lt.le)
      (Or.inl (by
        dsimp only [st11, st43, st14]
        rw [hp, hact, hslice3]
        exact hrT_card))
      (by simpa only [st11, st43, st14, hp, hact] using hc_ex.trans hex_le)
      hB11 hinTgt hinTgt htc3 htc3
  obtain ⟨hT2_card, hd2, hcnt2, _⟩ := hltSpec4 (hslice3'.symm ▸ hrT_card)
  rw [hslice3'] at hT2_card hd2 hcnt2
  let x2 := F.tourNext^[T2] ((none, σ), true)
  let node2 := valOf (LocalCatForest.tourCode x2)
  have hnode2_le : node2 ≤ p.wCard := by
    rw [kmpsParams_wCard_eq]
    exact valOf_le (LocalCatForest.tourCode x2)
  let st44 : KMPSState :=
    { st11 with
      head := { st11.head with
        mode := 44, inPos := in4, tgtIn := in4, catPos := cat4Pos, tgtCat := cat4Pos },
      tour := { st11.tour with
        node := node2, dir := x2.2, scanUp := scanU4, scanIdx := scanI4, ret := ret4,
        steps := T2, cnt := cnt2 } }
  -- Mode 44 -> 16 -> 45 -> 40: write b-bit node2 into [off2 .. off2 + b) and increment compT
  let st16 : KMPSState :=
    { st44 with
      head := { st44.head with mode := 16 },
      bits := KMPSBits.mk off2 p.b 0 node2 1 false 45 }
  have hB44 : st44.Bounded B := by
    dsimp only [st44, st11, st43, st14, node2, x2, F, σ, p] at hB4 ⊢
    rw [hact, hslice3] at hB4
    exact hB4
  have hr44 := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := st44) (st' := st16)
    (hin := hin4) (cat := cat4) (show 40 ≤ 44 by decide) rfl rfl
    (by
      rw [kmpsStepComp_mode44 _ rfl]
      simp only [st44, st16, st11, st43, st14, hpc, hpb, off2]) hB44 hcat4 rfl rfl
  have hoff2B : off2 ≤ B := (Nat.le_add_right _ _).trans (hoff2_end.trans (hex_le.trans hcNeed_B))
  have hpbB : p.b ≤ B := (Nat.le_add_left _ _).trans (hoff2_end.trans (hex_le.trans hcNeed_B))
  have hnode2B : node2 ≤ B := by
    dsimp only [p, B] at hnode2_le h2W2b h2bk h2b_le_B ⊢
    omega
  have hB16 : st16.Bounded B :=
    (hB44.with_head_mode ((by decide : 16 ≤ 64).trans h64)).with_bits
      hoff2B hpbB (Nat.zero_le _) hnode2B ((by decide : 1 ≤ 64).trans h64)
      ((by decide : 45 ≤ 64).trans h64)
  obtain ⟨cat5, tc5, hlen5, htc5, _, hget5, hreach16, hB5⟩ :=
    reaches_writeBits M eS dM pM st16 cat4 hlen4 rfl rfl
      (hoff2_end.trans (hex_le.trans hcTot)) (hoff2_end.trans (hex_le.trans hcNeed_B))
      hB16 h64 hin4 hin4 hcat4 hcat4
  let st45 : KMPSState :=
    { st16 with
      head := { st16.head with mode := 45, inPos := in4, catPos := tc5, tgtCat := tc5 },
      bits := { st16.bits with idx := p.b } }
  let st40' : KMPSState :=
    { st45 with
      head := { st45.head with mode := 40 },
      comp := { st45.comp with compT := st42.comp.compT + 1 } }
  have hr45 := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := st45) (st' := st40')
    (hin := hin4) (cat := cat5) (show 40 ≤ 45 by decide) rfl rfl
    (by rw [kmpsStepComp_mode45 _ rfl]) hB5 htc5 rfl rfl
  obtain ⟨_, _, hbr42⟩ := hB42.comp_le
  have hB40' : st40'.Bounded B :=
    (hB5.with_head_mode ((by decide : 40 ≤ 64).trans h64)).with_comp
      (htLt.le.trans hmB) (hact.symm ▸ Nat.zero_le _) hbr42
  have hcat4_out : ∀ j < cTot, p.c ≤ j → cat4.getD j false = cat3.getD j false := fun j hj hge =>
    hout4 j hj (Or.inr (by simpa only [st11, st43, st14, hact, zero_add] using hge))
  refine ⟨T2, cat5, in4, tc5, st44.tour, st45.bits, hin4, hT2_card, hT2_2K, hd2,
    hcnt2, hlen5, htc5, ?_, ?_, ?_, ?_, hB40'⟩
  · have h5eq4 := catSlice_eq_of_disjoint_getD ((Nat.zero_add _ ▸ hc_ex).trans (hex_le.trans hcTot))
      (Nat.le_add_right _ _) (fun j hj => by simpa only [st16] using hget5 j hj)
    rw [h5eq4]
    dsimp only [st11, st43, st14, x2, F, σ, p] at hslice4 ⊢
    rwa [hact, hslice3] at hslice4
  · intro i hi
    have hjC : off2 + i < cTot :=
      (Nat.add_lt_add_left hi off2).trans_le (hoff2_end.trans (hex_le.trans hcTot))
    rw [hget5 (off2 + i) hjC]
    simp only [st16, show off2 ≤ off2 + i ∧ off2 + i < off2 + p.b by omega, add_tsub_cancel_left]
    rw [hcat4_out (off2 + i) hjC ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
      hget3 (off2 + i) hjC]
    have hin1 : off1 ≤ off2 + i ∧ off2 + i < off1 + 2 * p.b := by
      dsimp only [off1, off2]
      have : (st42.comp.compT + 1) * p.b = st42.comp.compT * p.b + p.b := by ring
      omega
    simp [st14, hin1, node2, x2]
  · intro j hj hge hout2
    rw [hget5 j hj]
    have hnot2 : ¬ (off2 ≤ j ∧ j < off2 + p.b) := by omega
    simp only [st16, hnot2, ↓reduceIte]
    rw [hcat4_out j hj hge, hget3 j hj]
    simp [st14]
  · have hr11' : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st11 hinTgt cat3)
        (kmpsCfg w st44 hin4 cat4) := by
      dsimp only [st44, st11, st43, st14, node2, x2, F, σ, p] at hreach11 ⊢
      rw [hact, hslice3] at hreach11
      exact hreach11
    exact (((((hr42.trans hreach14).trans hr43).trans hr11').trans hr44).trans hreach16).trans hr45

private theorem reaches_compPop {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot T2 tCur : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st54 : KMPSState) (cat cat5 : List Bool)
    (hlenCat : cat.length = cTot) (hlen5 : cat5.length = cTot)
    (hp : st54.params = kmpsParams M eS dM pM w) (hmode : st54.head.mode = 54)
    (hact : st54.comp.actOff = 0)
    (hcompT : st54.comp.compT = tCur + 1)
    (htLt : tCur + 1 < (kmpsParams M eS dM pM w).mSteps)
    (hT2_card : T2 < 2 * ((ptmForest M eS w (kmpsParams M eS dM pM w).s
      (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat 0 (kmpsParams M eS dM pM w).c)).card)
    (hT2_2K : T2 ≤ 2 * (kmpsParams M eS dM pM w).kThr)
    (hd2 : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).tourNext^[T2]
      ((none, catSlice cat 0 (kmpsParams M eS dM pM w).c), true)).2 = true)
    (hcnt2 : (ptmForest M eS w (kmpsParams M eS dM pM w).s
      (kmpsParams M eS dM pM w).c).enterCount
      ((none, catSlice cat 0 (kmpsParams M eS dM pM w).c), true) T2 =
      readBitsVal cat ((kmpsParams M eS dM pM w).c + tCur * (kmpsParams M eS dM pM w).b)
        (2 * (kmpsParams M eS dM pM w).b))
    (hslice5 : catSlice cat5 0 (kmpsParams M eS dM pM w).c =
      LocalCatForest.tourTape ((ptmForest M eS w (kmpsParams M eS dM pM w).s
        (kmpsParams M eS dM pM w).c).tourNext^[T2]
        ((none, catSlice cat 0 (kmpsParams M eS dM pM w).c), true)))
    (hnode5 : ∀ i < (kmpsParams M eS dM pM w).b,
      cat5.getD ((kmpsParams M eS dM pM w).c + (tCur + 1) * (kmpsParams M eS dM pM w).b + i) false =
        (valOf (LocalCatForest.tourCode ((ptmForest M eS w (kmpsParams M eS dM pM w).s
          (kmpsParams M eS dM pM w).c).tourNext^[T2]
          ((none, catSlice cat 0 (kmpsParams M eS dM pM w).c), true)))).testBit i)
    (hout5 : ∀ j < cTot, (kmpsParams M eS dM pM w).c ≤ j →
      (j < (kmpsParams M eS dM pM w).c + (tCur + 1) * (kmpsParams M eS dM pM w).b ∨
        (kmpsParams M eS dM pM w).c + (tCur + 1) * (kmpsParams M eS dM pM w).b +
          (kmpsParams M eS dM pM w).b ≤ j) →
      cat5.getD j false =
        if (kmpsParams M eS dM pM w).c + tCur * (kmpsParams M eS dM pM w).b ≤ j ∧
          j < (kmpsParams M eS dM pM w).c + tCur * (kmpsParams M eS dM pM w).b +
            2 * (kmpsParams M eS dM pM w).b
        then false else cat.getD j false)
    (hB54 : st54.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin5 : st54.head.inPos < w.length + 2) (hieq : st54.head.inPos = st54.head.tgtIn)
    (hcat5 : st54.head.catPos ≤ cTot) (hceq : st54.head.catPos = st54.head.tgtCat) :
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    ∃ (in7 tc8 : ℕ) (tr7 : KMPSTour) (bs8 : KMPSBits) (hin7 : in7 < w.length + 2),
      tc8 ≤ cTot ∧
      let stOut : KMPSState :=
        { st54 with
          head := { st54.head with
            mode := 54, inPos := in7, tgtIn := in7, catPos := tc8, tgtCat := tc8 },
          comp := { st54.comp with compT := tCur },
          tour := tr7, bits := bs8 }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st54 hin5 cat5) (kmpsCfg w stOut hin7 cat) ∧
        stOut.Bounded B := by
  let p := kmpsParams M eS dM pM w
  let B := kmpsRegBound k (Fintype.card State) dM pM w.length
  let W := ptmWCard k (Fintype.card State) w.length p.s p.c
  let F := ptmForest M eS w p.s p.c
  let σ := catSlice cat 0 p.c
  let off1 := p.c + tCur * p.b
  let off2 := p.c + (tCur + 1) * p.b
  let rT := readBitsVal cat off1 (2 * p.b)
  let x2 := F.tourNext^[T2] ((none, σ), true)
  let node2 := valOf (LocalCatForest.tourCode x2)
  obtain ⟨_, _, h2W2b, h2bk, _, _, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, hmB, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨_, _, h2kB, _, _⟩ := kmpsParams_bounds M eS dM pM w
  obtain ⟨hc_ex, hoff1_end, hoff2_end, h2b_le_B, h2b1_le_B⟩ := compOffsets_bounds M eS dM pM w htLt
  have hW_eq : p.wCard = W := kmpsParams_wCard_eq M eS dM pM w
  have hnode2_le : node2 ≤ W := valOf_le (LocalCatForest.tourCode x2)
  have hnode2_lt : node2 < 2 ^ p.b := by
    dsimp only [p] at *
    omega
  have hpc : st54.params.c = p.c := by rw [hp]
  have hpb : st54.params.b = p.b := by rw [hp]
  have hpk : st54.params.kThr = p.kThr := by rw [hp]
  -- Mode 54 -> 14: decrement compT and read & clear b-bit node2 at off2
  let st14u : KMPSState :=
    { st54 with
      head := { st54.head with mode := 14 },
      comp := { st54.comp with compT := tCur },
      bits := KMPSBits.mk off2 p.b 0 0 1 true 55 }
  have hr54 := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := st54) (st' := st14u)
    (hin := hin5) (cat := cat5) (by omega) hieq hceq
    (by
      rw [kmpsStepComp_mode54 _ hmode]
      simp only [st14u, hpc, hpb, hcompT, Nat.succ_ne_zero, add_tsub_cancel_right, off2,
        ↓reduceIte]) hB54 hcat5 rfl rfl
  obtain ⟨_, _, hbr54⟩ := hB54.comp_le
  have hoff2B : off2 ≤ B := (Nat.le_add_right _ _).trans (hoff2_end.trans (hex_le.trans hcNeed_B))
  have hpbB : p.b ≤ B := (Nat.le_add_left _ _).trans (hoff2_end.trans (hex_le.trans hcNeed_B))
  have hB14u : st14u.Bounded B :=
    ((hB54.with_head_mode ((by decide : 14 ≤ 64).trans h64)).with_comp
      ((Nat.le_succ tCur).trans (htLt.le.trans hmB)) (hact.symm ▸ Nat.zero_le _) hbr54).with_bits
      hoff2B hpbB (Nat.zero_le _) (Nat.zero_le _) ((by decide : 1 ≤ 64).trans h64)
      ((by decide : 55 ≤ 64).trans h64)
  have hinTgt : st54.head.tgtIn < w.length + 2 := hieq ▸ hin5
  obtain ⟨cat6, tc6, hlen6, htc6, _, hget6, hreach14u, hB6⟩ :=
    reaches_readBits M eS dM pM st14u cat5 hlen5 rfl rfl rfl rfl
      (hoff2_end.trans (hex_le.trans hcTot)) (hoff2_end.trans (hex_le.trans hcNeed_B))
      h2b1_le_B hB14u h64 hin5 hinTgt hcat5 (hceq ▸ hcat5)
  have hread_node2 : readBitsVal cat5 off2 p.b = node2 := readBitsVal_of_bits_eq hnode2_lt hnode5
  let st55 : KMPSState :=
    { st14u with
      head := { st14u.head with
        mode := 55, inPos := st54.head.tgtIn, catPos := tc6, tgtCat := tc6 },
      bits := { st14u.bits with idx := p.b, acc := node2, pow2 := 2 ^ p.b } }
  -- Mode 55 -> 13: unwindBounded (node2, tourTape x2) -> ((none, σ), true) with cnt = rT
  let st13u : KMPSState :=
    { st55 with
      head := { st55.head with mode := 13 },
      tour := { st55.tour with
        fwd := false, node := node2, dir := true, steps := 0, cnt := 0,
        goal := 2 * p.kThr, loopRet := 56 } }
  have hB55 : st55.Bounded B := by simpa only [st55, st14u, hread_node2] using hB6
  have hr55 := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := st55) (st' := st13u)
    (hin := hinTgt) (cat := cat6) (show 40 ≤ 55 by decide) rfl rfl
    (by
      rw [kmpsStepComp_mode55 _ rfl]
      simp only [st55, st13u, st14u, hpk]) hB55 htc6 rfl rfl
  obtain ⟨_, htsi6, htr6, _, _, _, _⟩ := hB55.tour_le
  have hB13u : st13u.Bounded B :=
    (hB55.with_head_mode ((by decide : 13 ≤ 64).trans h64)).with_tour
      (hnode2_lt.le.trans h2b1_le_B) htsi6 htr6 (Nat.zero_le _) (Nat.zero_le _) h2kB
      ((by decide : 56 ≤ 64).trans h64)
  have hslice6 : catSlice cat6 0 p.c = LocalCatForest.tourTape x2 :=
    (catSlice_eq_of_disjoint_getD ((Nat.zero_add _ ▸ hc_ex).trans (hex_le.trans hcTot))
      (Nat.le_add_right _ _) (fun j hj => by simpa only [st14u, true_and] using hget6 j hj)).trans
      hslice5
  obtain ⟨sU, cntU, cat7, in7, cat7Pos, scanI7, ret7, fwd7, scanU7, hin7, _, hlen7, hcat7,
    hslice7, hout7, hbrU, hreach13u, hB7⟩ :=
    reaches_unwindBounded M eS dM pM hcTot st13u cat6 hlen6 hp rfl
      (by simpa only [st13u, st55, st14u, hp, kmpsParams_wCard_eq] using hnode2_le) (Nat.zero_le _)
      (by simpa only [st13u, Nat.zero_add, Nat.sub_zero] using h2kB)
      (by simpa only [st13u, st55, st14u, hp, hact] using hc_ex.trans hex_le)
      hB13u hinTgt hinTgt htc6 htc6
  have hx2_pair : ((nodeOf W node2 hnode2_le, catSlice cat6 st13u.comp.actOff p.c), true) = x2 := by
    dsimp only [st13u, st55, st14u, node2, LocalCatForest.tourCode]
    rw [hact, hslice6, nodeOf_valOf]
    exact Prod.ext rfl hd2.symm
  have hbr_x2 : boundedRank F p.kThr x2.1 = some rT :=
    boundedRank_eq_some_of_mem F hT2_card hT2_2K
      (show F.tourNext^[T2] ((none, σ), true) = (x2.1, true) from Prod.ext rfl hd2) hcnt2
  obtain ⟨_, _, hcntU_eq, hxU_eq⟩ := unwindBounded_of_rank F rfl hd2 hbr_x2 (by
    dsimp only [st13u, st55, st14u, p, W, F] at hx2_pair hbrU ⊢
    rwa [Nat.sub_zero, hx2_pair] at hbrU)
  let st56 : KMPSState :=
    { st13u with
      head := { st13u.head with
        mode := 56, inPos := in7, tgtIn := in7, catPos := cat7Pos, tgtCat := cat7Pos },
      tour := { st13u.tour with
        fwd := fwd7, node := valOf (LocalCatForest.tourCode (F.tourPrev^[sU] x2)),
        dir := (F.tourPrev^[sU] x2).2,
        scanUp := scanU7, scanIdx := scanI7, ret := ret7, steps := 0 + sU, cnt := rT } }
  -- Mode 56 -> 16: XOR-write 2*b-bit rT back into zeroed [off1 .. off1 + 2*b), returning to mode 54
  let st16u : KMPSState :=
    { st56 with
      head := { st56.head with mode := 16 },
      bits := KMPSBits.mk off1 (2 * p.b) 0 rT 1 false 54 }
  have hB56 : st56.Bounded B := by
    dsimp only [st56, st13u, st55, st14u, p, W, F] at hx2_pair hB7 ⊢
    rwa [hx2_pair, hcntU_eq] at hB7
  have hr56 := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := st56) (st' := st16u)
    (hin := hin7) (cat := cat7) (show 40 ≤ 56 by decide) rfl rfl
    (by
      rw [kmpsStepComp_mode56 _ rfl]
      simp only [st56, st16u, st13u, st55, st14u, hpc, hpb, off1]) hB56 hcat7 rfl rfl
  have hoff1B : off1 ≤ B := (Nat.le_add_right _ _).trans (hoff1_end.trans (hex_le.trans hcNeed_B))
  have h2bB : 2 * p.b ≤ B := (Nat.le_add_left _ _).trans (hoff1_end.trans (hex_le.trans hcNeed_B))
  have hrTB : rT ≤ B := (readBitsVal_lt cat off1 (2 * p.b)).le.trans h2b_le_B
  have hB16u : st16u.Bounded B :=
    (hB56.with_head_mode ((by decide : 16 ≤ 64).trans h64)).with_bits
      hoff1B h2bB (Nat.zero_le _) hrTB ((by decide : 1 ≤ 64).trans h64)
      ((by decide : 54 ≤ 64).trans h64)
  obtain ⟨cat8, tc8, hlen8, htc8, _, hget8, hreach16u, hB8⟩ :=
    reaches_writeBits M eS dM pM st16u cat7 hlen7 rfl rfl
      (hoff1_end.trans (hex_le.trans hcTot)) (hoff1_end.trans (hex_le.trans hcNeed_B))
      hB16u h64 hin7 hin7 hcat7 hcat7
  have hcat7_out : ∀ j < cTot, p.c ≤ j →
      cat7.getD j false = if off1 ≤ j ∧ j < off1 + 2 * p.b then false else cat.getD j false := by
    intro j hj hge
    rw [hout7 j hj (Or.inr (by simpa only [st13u, st55, st14u, hact, zero_add] using hge)),
      hget6 j hj]
    by_cases hin2 : off2 ≤ j ∧ j < off2 + p.b
    · have hin1 : off1 ≤ j ∧ j < off1 + 2 * p.b := by
        dsimp only [off1, off2] at hin2 ⊢
        have : (tCur + 1) * p.b = tCur * p.b + p.b := by ring
        omega
      simp [st14u, hin2, hin1]
    · simp only [st14u, hin2, and_false, ↓reduceIte]
      have hnot2 : j < (kmpsParams M eS dM pM w).c + (tCur + 1) * (kmpsParams M eS dM pM w).b ∨
          (kmpsParams M eS dM pM w).c + (tCur + 1) * (kmpsParams M eS dM pM w).b +
            (kmpsParams M eS dM pM w).b ≤ j := by
        dsimp only [off2, p] at hin2 ⊢
        omega
      exact hout5 j hj hge hnot2
  have hcat8_eq : cat8 = cat :=
    list_eq_of_length_and_getD false (hlen8.trans hlenCat.symm) fun j hj => by
    rw [hlen8] at hj
    rw [hget8 j hj]
    by_cases hin1 : off1 ≤ j ∧ j < off1 + 2 * p.b
    · simp only [st16u, hin1, hcat7_out j hj ((Nat.le_add_right _ _).trans hin1.1), and_self,
        ↓reduceIte, Bool.false_xor]
      have htb := testBit_readBitsVal cat off1 (2 * p.b) (j - off1)
      rw [show off1 + (j - off1) = j by omega] at htb
      simpa only [rT, show j - off1 < 2 * p.b by omega, and_self, ↓reduceIte] using htb
    · simp only [st16u, hin1, ↓reduceIte]
      by_cases hinA : j < p.c
      · have h := congrFun hslice7 ⟨j, hinA⟩
        dsimp only [catSlice, st13u, st55, st14u, p, W, F] at h hx2_pair ⊢
        rw [hact] at hx2_pair
        rw [hact, zero_add, hx2_pair, hxU_eq] at h
        simpa only [LocalCatForest.tourTape, σ, catSlice, zero_add] using h
      · simpa only [hin1, ↓reduceIte] using hcat7_out j hj (Nat.le_of_not_lt hinA)
  exact ⟨in7, tc8, st56.tour, { st16u.bits with idx := 2 * p.b }, hin7, htc8,
    ((((hr54.trans (by simpa only [st55, st14u, hread_node2] using hreach14u)).trans hr55).trans
      (by
        dsimp only [st56, st13u, st55, st14u, p, W, F] at hx2_pair hreach13u ⊢
        rwa [hx2_pair, hcntU_eq] at hreach13u)).trans hr56).trans
      (by simpa only [hcat8_eq] using hreach16u), hB8⟩

private theorem reaches_compress_and_unwind {α : Type} {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {enc : α ↪ List Bool} {A : Set α} {dM : ℕ} {pM : Polynomial ℕ}
    (hdec : DecidesCatalyticallyPr M enc A (fun a => dM * (Nat.log2 (enc a).length + 1))
      (fun a => pM.eval (enc a).length))
    (a : α) {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM (enc a).length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM (enc a)) (hmode : st.head.mode = 40)
    (hact : st.comp.actOff = 0) (hbr : st.comp.inBrute = false)
    (hcompT : st.comp.compT < (kmpsParams M eS dM pM (enc a)).mSteps)
    (hzeroPref : ∀ j < st.comp.compT * (kmpsParams M eS dM pM (enc a)).b,
      cat.getD ((kmpsParams M eS dM pM (enc a)).c + j) false = false)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM (enc a).length))
    (hin : st.head.inPos < (enc a).length + 2) (htgtIn : st.head.tgtIn < (enc a).length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let B := kmpsRegBound k (Fintype.card State) dM pM (enc a).length
    ∃ (inP' catP' brIdx' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (bs' : KMPSBits)
      (sr' : KMPSStream) (pw' : KMPSPow) (rp' : KMPSRip) (hin' : inP' < (enc a).length + 2),
      catP' ≤ cTot ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 54, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          comp := { st.comp with
            brIdx := brIdx', ans := open scoped Classical in decide (a ∈ A) },
          tour := tr', bits := bs', query := q', stream := sr', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM (enc a) B cTot (kmpsCfg (enc a) st hin cat)
        (kmpsCfg (enc a) st' hin' cat) ∧ st'.Bounded B := by
  let w := enc a
  let p := kmpsParams M eS dM pM w
  let B := kmpsRegBound k (Fintype.card State) dM pM w.length
  let F := ptmForest M eS w p.s p.c
  obtain ⟨_, _, _, _, hmb, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, hcB, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨_, _, h2kB, _, _⟩ := kmpsParams_bounds M eS dM pM w
  have hc_ex : 0 + p.c ≤ p.extraBase := by
    have := kmpsParams_extraBase_eq M eS dM pM w
    dsimp only [p]
    omega
  generalize hrem : (kmpsParams M eS dM pM w).mSteps - 1 - st.comp.compT = rem
  induction rem using Nat.strong_induction_on generalizing st cat hin htgtIn hcat htgtCat with
  | ind rem ih =>
    rcases reaches_compTest_branch M eS dM pM hcTot st cat hlenCat hp (Or.inl hmode)
        (hact.symm ▸ hc_ex) hB hin htgtIn hcat htgtCat with
      ⟨hsm, in1, cat1Pos, tr1, hin1, hcat1, htLt, hreach40, hB1⟩ |
      ⟨hbig0, in2, cat2Pos, tr2, hin2, hcat2, hreach42, hB42⟩
    · obtain ⟨in2, cat2Pos, q2, tr2, sr2, pw2, rp2, hin2, hcat2, hreachExit, hBExit⟩ :=
        reaches_compSmallExit M eS hdec a hcTot
          (compBranchState st (st.head.mode + 1) in1 cat1Pos tr1) cat hlenCat hp
          (by dsimp only [compBranchState]; omega) hact hbr htLt (hact ▸ hsm) hB1
          hin1 rfl hcat1 rfl
      exact ⟨in2, cat2Pos, st.comp.brIdx, q2, tr2, st.bits, sr2, pw2, rp2, hin2, hcat2,
        hreach40.trans hreachExit, hBExit⟩
    · let st42 := compBranchState st (st.head.mode + 2) in2 cat2Pos tr2
      have hm42 : st42.head.mode = 42 := by dsimp only [st42, compBranchState]; omega
      cases rem with
      | zero =>
        have htLast : st.comp.compT + 1 = p.mSteps := by dsimp only [p, w] at *; omega
        have hpc : st.params.c = p.c := by rw [hp]
        have hpm : st.params.mSteps = p.mSteps := by rw [hp]
        let st46 : KMPSState :=
          { st42 with
            head := { st42.head with mode := 46 },
            comp := { st42.comp with actOff := p.c, inBrute := true } }
        have hr42 := kmpsSingle_comp_noflip M eS dM pM (w := w) (st := st42) (st' := st46)
          (hin := hin2) (cat := cat) (by omega) rfl rfl
          (by
            rw [kmpsStepComp_mode42 _ hm42]
            have hnotLt : ¬ st.comp.compT + 1 < p.mSteps := by omega
            simp only [st42, st46, hpc, hpm, hnotLt, ↓reduceIte]) hB42 hcat2 rfl rfl
        obtain ⟨hc1, _, hc3⟩ := hB.comp_le
        have hB46 : st46.Bounded B :=
          (hB42.with_head_mode ((by decide : 46 ≤ 64).trans h64)).with_comp hc1 hcB hc3
        have hc_le_tb : p.c ≤ st.comp.compT * p.b := by
          have h1 : p.mSteps * p.b = st.comp.compT * p.b + p.b := by
            rw [← htLast, add_mul, one_mul]
          dsimp only [p] at *; omega
        obtain ⟨in3, cat3Pos, br3, q3, tr3, sr3, pw3, rp3, hin3, hcat3, hreach46, hB3⟩ :=
          reaches_bruteSearch M eS hdec a hcTot st46 cat hlenCat hp rfl rfl rfl
            (fun i => hzeroPref i.val (lt_of_lt_of_le i.isLt hc_le_tb)) hB46 hin2 hin2 hcat2 hcat2
        have hstOut_eq : { st46 with
            head := { st46.head with
              mode := 54, inPos := in3, tgtIn := in3, catPos := cat3Pos, tgtCat := cat3Pos },
            comp := { st46.comp with
              actOff := 0, brIdx := br3, inBrute := false,
              ans := open scoped Classical in decide (a ∈ A) },
            tour := tr3, query := q3, stream := sr3, pow := pw3, rip := rp3 } =
            { st with
              head := { st.head with
                mode := 54, inPos := in3, tgtIn := in3, catPos := cat3Pos, tgtCat := cat3Pos },
              comp := { st.comp with
                brIdx := br3, ans := open scoped Classical in decide (a ∈ A) },
              tour := tr3, bits := st.bits, query := q3, stream := sr3, pow := pw3,
              rip := rp3 } := by
          rcases st with ⟨hd, pr, ⟨ct, ao, bi, ib, an⟩, tr, bs, q, sr, pw, rp⟩
          dsimp only at hact hbr; subst hact; subst hbr; rfl
        exact ⟨in3, cat3Pos, br3, q3, tr3, st.bits, sr3, pw3, rp3, hin3, hcat3,
          by simpa only [hstOut_eq] using (hreach42.trans hr42).trans hreach46, hstOut_eq ▸ hB3⟩
      | succ rem' =>
        have htLt : st.comp.compT + 1 < (kmpsParams M eS dM pM w).mSteps := by omega
        have hbig : p.kThr ≤ (F.treeFinset (catSlice cat 0 p.c)).card := by
          rwa [hact] at hbig0
        obtain ⟨T2, cat5, in4, tc5, tr4, bs5, hin4, hT2_card, hT2_2K, hd2, hcnt2, hlen5, htc5,
          hslice5, hnode5, hout5, hreachPush, hB40'⟩ :=
          reaches_compPush M eS dM pM hcTot st42 cat hlenCat hp hm42 hact htLt hbig hB42 hin2
            rfl hcat2 rfl
        let st40' : KMPSState :=
          { st42 with
            head := { st42.head with
              mode := 40, inPos := in4, tgtIn := in4, catPos := tc5, tgtCat := tc5 },
            comp := { st42.comp with compT := st.comp.compT + 1 },
            tour := tr4, bits := bs5 }
        have hzero_rec : ∀ j < (st.comp.compT + 1) * p.b, cat5.getD (p.c + j) false = false := by
          intro j hj
          have hjC : p.c + j < cTot := by
            have : (st.comp.compT + 1) * p.b ≤ p.mSteps * p.b :=
              Nat.mul_le_mul_right p.b htLt.le
            have := kmpsParams_extraBase_eq M eS dM pM w; dsimp only [p, w] at *; omega
          rw [hout5 (p.c + j) hjC (Nat.le_add_right _ _) (Or.inl (Nat.add_lt_add_left hj p.c))]
          by_cases hge1 : st.comp.compT * p.b ≤ j
          · have hin1 : p.c + st.comp.compT * p.b ≤ p.c + j ∧
                p.c + j < p.c + st.comp.compT * p.b + 2 * p.b := by
              have : (st.comp.compT + 1) * p.b = st.comp.compT * p.b + p.b := by ring
              omega
            dsimp only [st42, p, w] at hin1 ⊢; rw [ite_eq_left hin1]
          · have hnot1 : ¬ (p.c + st.comp.compT * p.b ≤ p.c + j ∧
                p.c + j < p.c + st.comp.compT * p.b + 2 * p.b) := by omega
            dsimp only [st42, p, w] at hnot1 hge1 ⊢
            rw [ite_eq_right hnot1]; exact hzeroPref j (by omega)
        have hrem' : (kmpsParams M eS dM pM w).mSteps - 1 - st40'.comp.compT = rem' := by
          dsimp only [st40', st42]; omega
        obtain ⟨in5, cat5Pos, br5, q5, tr5, bs5', sr5, pw5, rp5, hin5, hcat5, hreachRec, hBRec⟩ :=
          ih rem' (Nat.lt_succ_self _) st40' cat5 hlen5 hp rfl hact hbr htLt hzero_rec hB40'
            hin4 hin4 htc5 htc5 hrem'
        let st54' : KMPSState :=
          { st40' with
            head := { st40'.head with
              mode := 54, inPos := in5, tgtIn := in5, catPos := cat5Pos, tgtCat := cat5Pos },
            comp := { st40'.comp with
              brIdx := br5, ans := open scoped Classical in decide (a ∈ A) },
            tour := tr5, bits := bs5', query := q5, stream := sr5, pow := pw5, rip := rp5 }
        obtain ⟨in7, tc8, tr7, bs8, hin7, htc8, hreachPop, hBPop⟩ :=
          reaches_compPop M eS dM pM hcTot st54' cat cat5 hlenCat hlen5 hp rfl hact rfl htLt
            hT2_card hT2_2K hd2 hcnt2 hslice5 hnode5 hout5 hBRec hin5 rfl hcat5 rfl
        exact ⟨in7, tc8, br5, q5, tr7, bs8, sr5, pw5, rp5, hin7, htc8,
          ((hreach42.trans hreachPush).trans hreachRec).trans hreachPop, hBPop⟩

end Cslib.Complexity.CatalyticStep

namespace Cslib.Complexity

open CatalyticStep Cslib.Catalytic
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Headline catalytic class collapses (KMPS Theorems 1–2) -/

/-- Internal `CPrL ⊆ CL` direction of KMPS Theorem 2 [KouckyMertzPyneSami2025]. -/
private theorem CPrL_subset_CL {α : Type} {enc : α ↪ List Bool} : CPrL enc ⊆ CL enc := by
  intro A hA
  rcases hA with ⟨dM, pM, _, k, State, hFin, M, hdec⟩
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  obtain ⟨pTot, cL, hcNeed_le, _, hEncLen⟩ :=
    exists_poly_kmpsRegBound k (Fintype.card State) dM pM
  refine (kmpsStepMachine M eS dM pM).mem_CL (enc := enc) (encS := eKMPSState)
    (kmpsStep_inSpace M eS dM pM) cL pTot fun a τ hτLen => ?_
  let w := enc a
  let B := kmpsRegBound k (Fintype.card State) dM pM w.length
  let cTot := pTot.eval w.length
  obtain ⟨hreachInit, hB40⟩ :=
    reaches_init M eS dM pM (w := w) (cat := τ) (cTot := cTot)
  let p := kmpsParams M eS dM pM w
  let st40 : KMPSState :=
    { kmpsInitState with
      head := { kmpsInitState.head with mode := 40, inPos := 1, tgtIn := 1, tgtCat := 0 },
      params := p,
      comp := { kmpsInitState.comp with compT := 0, actOff := 0, inBrute := false },
      tour := { kmpsInitState.tour with steps := 2 * p.s + 1 } }
  obtain ⟨inP', catP', brIdx', q', tr', bs', sr', pw', rp', hin', hcatP', hreachComp, hB54⟩ :=
    reaches_compress_and_unwind M eS hdec a (hcNeed_le w.length) st40 τ hτLen rfl rfl rfl rfl
      (kmpsParams_mSteps_pos M eS dM pM w) (fun j hj => by dsimp only [st40] at hj; simp at hj) hB40
      (by dsimp only [st40]; omega) (by dsimp only [st40]; omega) (Nat.zero_le _) (Nat.zero_le _)
  let st54 : KMPSState :=
    { st40 with
      head := { st40.head with
        mode := 54, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
      comp := { st40.comp with
        brIdx := brIdx', ans := open scoped Classical in decide (a ∈ A) },
      tour := tr', bits := bs', query := q', stream := sr', pow := pw', rip := rp' }
  let cfgHalt : CatalyticStepCfg KMPSState w :=
    { state := none, out := some (open scoped Classical in decide (a ∈ A)),
      inPos := ⟨inP', hin'⟩, catTape := catalyticTape τ, catPos := (catP' : ℤ) }
  have hstepHalt : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st54 hin' τ) = cfgHalt := by
    simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsCfg]
    rw [kmpsStep_aligned_comp M eS dM pM _ (by dsimp only [st54]; omega) rfl rfl,
      kmpsStepComp_mode54 _ rfl]
    simp only [st54, st40, cfgHalt, ↓reduceIte]
  have hreachAll : KMPSReaches M eS dM pM w B cTot
      ((kmpsStepMachine M eS dM pM).initCfg w τ) cfgHalt :=
    (hreachInit.trans hreachComp).trans
      (KMPSReaches.single hstepHalt rfl rfl hB54 (Int.natCast_nonneg _)
        (Int.ofNat_le.mpr hcatP') (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcatP'))
  obtain ⟨T, hEnd, hRunB, hCatPos⟩ := hreachAll
  refine ⟨T, fun t ht => ?_, fun t ht => ?_, by rw [hEnd], by rw [hEnd], by rw [hEnd]⟩
  · obtain ⟨stT, hstT, houtT, hBT⟩ := hRunB t ht
    exact ⟨stT, hstT, houtT, (length_eKMPSState_le hBT).trans (hEncLen w.length)⟩
  · obtain ⟨h0, h1⟩ := hCatPos t ht
    dsimp only [w] at h0 h1
    exact ⟨by omega, h1⟩

/-- **KMPS Theorem 2 (`CL = CPrL`)**: deterministic catalytic logspace equals unbounded-error
randomized catalytic logspace [KouckyMertzPyneSami2025]. Here `CPrL` uses the standard
ties-at-`1/2`-reject and absolute-halting conventions (`DecidesCatalyticallyPr` in `CPrL.lean`);
since `CPrL_{ties-reject} ⊆ CL` is at least as strong as the strict-tie convention, `CL = CPrL`
holds under both conventions. -/
theorem CL_eq_CPrL {α : Type} {enc : α ↪ List Bool} : CL enc = CPrL enc :=
  Set.Subset.antisymm CL_subset_CPrL CPrL_subset_CL

/-- **KMPS Theorem 1 (`CL = CNL`)**: deterministic and nondeterministic catalytic logspace coincide
[KouckyMertzPyneSami2025]. -/
theorem CL_eq_CNL {α : Type} {enc : α ↪ List Bool} : CL enc = CNL enc :=
  Set.Subset.antisymm CL_subset_CNL (CNL_subset_CPrL.trans CPrL_subset_CL)

/-- **Corollary of KMPS Theorem 1 and `coCL = CL` (`CL = coCNL`)**: deterministic and
co-nondeterministic catalytic logspace coincide via `compl_mem_CL` [KouckyMertzPyneSami2025]. -/
theorem CL_eq_coCNL {α : Type} {enc : α ↪ List Bool} : CL enc = coCNL enc :=
  Set.Subset.antisymm CL_subset_coCNL fun A hA =>
    compl_compl A ▸ compl_mem_CL ((CNL_subset_CPrL.trans CPrL_subset_CL) hA)

/-- **Catalytic Immerman–Szelepcsényi (`CNL = coCNL`)** [KouckyMertzPyneSami2025]. -/
theorem CNL_eq_coCNL {α : Type} {enc : α ↪ List Bool} : CNL enc = coCNL enc :=
  CL_eq_CNL.symm.trans CL_eq_coCNL

/-- **Bounded-error randomized catalytic logspace collapse (`CL = CBPL`)**
[KouckyMertzPyneSami2025]. -/
theorem CL_eq_CBPL {α : Type} {enc : α ↪ List Bool} : CL enc = CBPL enc :=
  Set.Subset.antisymm CL_subset_CBPL (CBPL_subset_CPrL.trans CPrL_subset_CL)

end Cslib.Complexity
