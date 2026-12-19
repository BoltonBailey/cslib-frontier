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
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.GeneralCompress
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSMatrix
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

/-! ### Recursive compress-or-compute specialization (`modes 40..56`) -/

private theorem kmpsCompParamsOk_kmpsParams {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot) :
    KMPSCompParamsOk M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c
      (kmpsParams M eS dM pM w) (kmpsRegBound k (Fintype.card State) dM pM w.length) cTot := by
  obtain ⟨_, _, _, _, _, _, hcNeed_B, _, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  exact
    { toKMPSCoreParamsOk := kmpsCoreParamsOk_kmpsParams M eS dM pM w
      mSteps_eq := kmpsParams_mSteps_eq M eS dM pM w
      extraBase_eq := kmpsParams_extraBase_eq M eS dM pM w
      extraBase_le_B := hex_le.trans hcNeed_B
      extraBase_le_cTot := hex_le.trans hcTot }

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
    (htLt : st.comp.compT < (kmpsParams M eS dM pM (enc a)).mSteps)
    (hzeroPref : ∀ j < st.comp.compT * (kmpsParams M eS dM pM (enc a)).b,
      cat.getD ((kmpsParams M eS dM pM (enc a)).c + j) false = false)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM (enc a).length))
    (hin : st.head.inPos < (enc a).length + 2) (htgtIn : st.head.tgtIn < (enc a).length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let B := kmpsRegBound k (Fintype.card State) dM pM (enc a).length
    ∃ (inP' catP' brIdx' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (bs' : KMPSBits) (sr' : KMPSStream)
      (pw' : KMPSPow) (rp' : KMPSRip) (hin' : inP' < (enc a).length + 2),
      catP' ≤ cTot ∧
      let st54 : KMPSState :=
        { st with
          head := { st.head with
            mode := 54, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          comp := { st.comp with brIdx := brIdx', ans := open scoped Classical in decide (a ∈ A) },
          tour := tr', bits := bs', query := q', stream := sr', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM (enc a) B cTot (kmpsCfg (enc a) st hin cat)
        (kmpsCfg (enc a) st54 hin' cat) ∧ st54.Bounded B := by
  obtain ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, hex33, hB33, hlenM, hsmM,
    hrComp, hcont⟩ :=
    reaches_compress_to_solve (isKMPSCompMachine_kmpsStepMachine M eS dM pM) st cat hlenCat
      (hp.symm ▸ kmpsCompParamsOk_kmpsParams M eS dM pM (enc a) hcTot) hmode hact hbr
      (hp.symm ▸ htLt) (by simpa only [hp] using hzeroPref) hB hin htgtIn hcat htgtCat
  obtain ⟨in51, cat51, q51, tr51, sr51, pw51, rp51, hin51, hcat51, hrSol, hB51⟩ :=
    reaches_solveSmallTree M eS hdec a hcTot st33 catMid hlenM (hp33.trans hp) hm33
      (hp ▸ hex33) (by rw [← hp]; exact hsmM) hB33 hin33 (hi33 ▸ hin33) hcp33 (hc33 ▸ hcp33)
  obtain ⟨in54, cat54, br54, tr54, bs54, hin54, hcat54, hrUnw, hB54⟩ :=
    hcont in51 cat51 (open scoped Classical in decide (a ∈ A)) tr51 q51 sr51 pw51 rp51 hin51 hcat51
      hB51
  exact ⟨in54, cat54, br54, q51, tr54, bs54, sr51, pw51, rp51, hin54, hcat54,
    (hrComp.trans hrSol).trans hrUnw, hB54⟩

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
    have hcomp54 : kmpsStep M eS dM pM
        ⟨st54, inputSymAt w ⟨inP', hin'⟩, catalyticTape τ (catP' : ℤ)⟩ =
        kmpsStepComp ⟨st54, inputSymAt w ⟨inP', hin'⟩, catalyticTape τ (catP' : ℤ)⟩ := by
      simp [kmpsStep, st54]
    rw [hcomp54, kmpsStepComp_mode54 _ rfl]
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
