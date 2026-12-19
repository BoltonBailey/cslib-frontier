/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSMatrix.RegionC
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSMatrix.Ripple
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSQuery

/-!
# Macro-step reachability for KMPS on-the-fly matrix addition (`modes 27..28`)

Proves `reaches_matAdd`: starting in `mode 28` with `(u, v) = (0, 0)`, queries every entry of
`ptmTreeMatrix M eS w p.s p.c σ p.kThr` via `reaches_queryEntry` and accumulates
`signedOne st.pow.sign * A` into matrix register `st.pow.dst` via `reaches_ripple_matEntry`,
exiting to `mode 32` while preserving all bits outside region `C`.
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

section MatAdd

variable {k : ℕ} {State : Type} [Fintype State]
  (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
  (dM : ℕ) (pM : Polynomial ℕ)

private theorem KMPSQuery.with_val_eq (q : KMPSQuery) {v : ℕ} (hv : q.val = v) :
    { q with val := v } = q := by
  cases q
  cases hv
  rfl

private def MatAddReach {w : List Bool} (cTot : ℕ)
    (st : KMPSState) (hin : st.head.inPos < w.length + 2) (cat : List Bool)
    (exitMode : ℕ) (exitPow : KMPSPow)
    (δ : Fin (2 * (kmpsParams M eS dM pM w).dPow + 1) →
      Fin ((kmpsParams M eS dM pM w).kThr + 1) →
      Fin ((kmpsParams M eS dM pM w).kThr + 1) →
      ZMod (2 ^ (kmpsParams M eS dM pM w).bitW)) : Prop :=
  let p := kmpsParams M eS dM pM w
  let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
  let B := kmpsRegBound k (Fintype.card State) dM pM w.length
  ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (rp' : KMPSRip)
    (hin' : inP' < w.length + 2),
    cat'.length = cTot ∧ catP' ≤ cTot ∧
    SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
    (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' + δ r u' v') ∧
    let st' : KMPSState :=
      { st with
        head := { st.head with
          mode := exitMode, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
        tour := tr', query := q', pow := exitPow, rip := rp' }
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
      st'.Bounded B

/-- Generic counted loop in `mode = 28` accumulating `delta` over region `C` and exiting via a
single aligned step into `exitMode` with `exitPow st.pow`. -/
private theorem reaches_matAdd_loop {w : List Bool} {cTot : ℕ}
    (exitMode : ℕ) (idx : KMPSPow → ℕ) (stepPow exitPow : KMPSPow → KMPSPow)
    (hidx_step : ∀ pw, idx (stepPow pw) = idx pw + 1)
    (hexit_step : ∀ pw, exitPow (stepPow pw) = exitPow pw)
    (Inv : KMPSState → List Bool → Prop)
    (delta : List Bool → KMPSPow → Fin (2 * (kmpsParams M eS dM pM w).dPow + 1) →
      Fin ((kmpsParams M eS dM pM w).kThr + 1) →
      Fin ((kmpsParams M eS dM pM w).kThr + 1) →
      ZMod (2 ^ (kmpsParams M eS dM pM w).bitW))
    (hExit : ∀ (st : KMPSState) (cat : List Bool) (hcfg : MatCfgOk M eS dM pM w cTot st cat),
      st.head.mode = 28 → idx st.pow = (kmpsParams M eS dM pM w).kThr + 1 → Inv st cat →
      let stOut : KMPSState :=
        { st with
          head := { st.head with
            mode := exitMode, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
          pow := exitPow st.pow }
      kmpsStepMat ⟨{ st with head := { st.head with
          inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
        inputSymAt w ⟨st.head.tgtIn, hcfg.htgtIn⟩,
        catalyticTape cat (st.head.tgtCat : ℤ)⟩ = .cont stOut .stay false .stay ∧
      stOut.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length) ∧
      (∀ r u' v', delta cat st.pow r u' v' = 0))
    (hBody : ∀ (st : KMPSState) (cat : List Bool) (hcfg : MatCfgOk M eS dM pM w cTot st cat),
      st.head.mode = 28 → idx st.pow < (kmpsParams M eS dM pM w).kThr + 1 → Inv st cat →
      let p := kmpsParams M eS dM pM w
      let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
      let B := kmpsRegBound k (Fintype.card State) dM pM w.length
      ∃ (cat1 : List Bool) (in1 cat1Pos : ℕ) (q1 : KMPSQuery) (tr1 : KMPSTour) (rp1 : KMPSRip)
        (hin1 : in1 < w.length + 2),
        let st1 : KMPSState :=
          { st with
            head := { st.head with
              mode := 28, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
            tour := tr1, query := q1, pow := stepPow st.pow, rip := rp1 }
        cat1.length = cTot ∧ cat1Pos ≤ cTot ∧
        SameOutsideRegionC p.extraBase cNeed cTot cat1 cat ∧
        Inv st1 cat1 ∧
        (∀ r u' v',
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat1 r u' v' +
            delta cat1 (stepPow st.pow) r u' v' =
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' +
            delta cat st.pow r u' v') ∧
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hcfg.hin cat) (kmpsCfg w st1 hin1 cat1) ∧
        st1.Bounded B) :
    ∀ {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat),
      st.head.mode = 28 → idx st.pow ≤ (kmpsParams M eS dM pM w).kThr + 1 → Inv st cat →
      MatAddReach M eS dM pM cTot st hcfg.hin cat exitMode (exitPow st.pow)
        (delta cat st.pow) := by
  intro st cat hcfg hmode hle hInv
  generalize hrem : (kmpsParams M eS dM pM w).kThr + 1 - idx st.pow = rem
  induction rem generalizing st cat with
  | zero =>
    obtain ⟨hstep, hBOut, hδ0⟩ := hExit st cat hcfg hmode (by omega) hInv
    exact ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, st.rip, hcfg.htgtIn,
      hcfg.hlenCat, hcfg.htgtCat, by simp, fun r u' v' => by rw [hδ0 r u' v', add_zero],
      hcfg.align_step _ (by omega) (by omega) hstep rfl rfl, hBOut⟩
  | succ rem' ih =>
    obtain ⟨cat1, in1, cat1Pos, q1, tr1, rp1, hin1, hlen1, hcat1, hout1, hInv1, hcomb, hreach1,
      hB1⟩ := hBody st cat hcfg hmode (by omega) hInv
    let st1 : KMPSState :=
      { st with
        head := { st.head with
          mode := 28, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
        tour := tr1, query := q1, pow := stepPow st.pow, rip := rp1 }
    have hidx1 : idx st1.pow = idx st.pow + 1 := hidx_step st.pow
    obtain ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout2, hmat2, hreach2, hB2⟩ :=
      ih (hcfg.with_state st1 cat1 hlen1 rfl hB1 hin1 hin1 hcat1 hcat1) rfl
        (by omega) hInv1 (by omega)
    exact ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout2.trans hout1,
      fun r u' v' => (hmat2 r u' v').trans (hcomb r u' v'),
      by simpa only [st1, hexit_step] using hreach1.trans hreach2,
      by simpa only [st1, hexit_step] using hB2⟩

private theorem reaches_matAdd_cell {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 27)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' r u' v' =
          decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat r u' v' +
            if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
              signedOne st.pow.sign * (st.query.val : ZMod (2 ^ p.bitW))
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 28, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          query := { st.query with val := 0 },
          pow := { st.pow with v := st.pow.v + 1 },
          rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hcfg.hin cat)
          (kmpsCfg w st' hcfg.htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, hk1B, _, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  generalize hval : st.query.val = val
  induction val generalizing st cat with
  | zero =>
    have hq0 := KMPSQuery.with_val_eq st.query hval
    let stOut : KMPSState :=
      { st with
        head := { st.head with mode := 28, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
        pow := { st.pow with v := st.pow.v + 1 } }
    have hr27 := hcfg.align_step stOut (by omega) (by omega)
      (by simp [kmpsStepMat, hmode, stOut, hval]) rfl rfl
    have hBOut : stOut.Bounded B :=
      (hcfg.hB.with_head_align.with_mode_le64 h64 (by decide)).with_pow_of (by grind)
    exact ⟨cat, st.head.tgtCat, st.rip, hcfg.hlenCat, hcfg.htgtCat, by simp,
      fun r u' v' => by simp, by simpa only [hq0] using hr27, by simpa only [hq0] using hBOut⟩
  | succ m ih =>
    let base := flatMatAddr p.extraBase (p.kThr + 1) p.bitW st.pow.dst st.pow.u st.pow.v 0
    let st25 : KMPSState :=
      { st with
        head := { st.head with mode := 25, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
        query := { st.query with val := m },
        rip := { base := base, pos := 0, sign := st.pow.sign, ret := 27 } }
    have hr27 := hcfg.align_step st25 (by omega) (by omega)
      (by simp [kmpsStepMat, hmode, st25, hval, hcfg.hp, base, p]) rfl rfl
    obtain ⟨hqu, hqv, hqva, hsn, hss, hsc⟩ := hcfg.hB.query_le
    have hB25 : st25.Bounded B :=
      ((hcfg.hB.with_head_align.with_mode_le64 h64 (by decide)).with_query
        hqu hqv (by omega) hsn hss hsc).with_rip
        (flatMatAddr_le_regBound M eS dM pM w hdst hu hv) (Nat.zero_le _)
        ((by decide : 27 ≤ 64).trans h64)
    obtain ⟨cat1, pos1, tc1, hlen1, htc1, hout1, hmat1, hreach25, hB1⟩ :=
      reaches_ripple_matEntry M eS dM pM
        (hcfg.with_state st25 cat hcfg.hlenCat rfl hB25 hcfg.htgtIn hcfg.htgtIn hcfg.htgtCat
          hcfg.htgtCat) rfl hdst hu hv rfl
    let st27' : KMPSState :=
      { st25 with
        head := { st25.head with mode := 27, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
        rip := { st25.rip with pos := pos1 } }
    obtain ⟨cat', tc', rp', hlen', htc', hout2, hmat2, hreach2, hB2⟩ :=
      ih (hcfg.with_state st27' cat1 hlen1 rfl hB1 hcfg.htgtIn hcfg.htgtIn htc1 htc1)
        rfl hdst hu hv rfl
    refine ⟨cat', tc', rp', hlen', htc', hout2.trans hout1, fun r u' v' => ?_,
      (hr27.trans hreach25).trans hreach2, hB2⟩
    rw [hmat2 r u' v', hmat1 r u' v']
    dsimp only [st27', st25, p]
    by_cases hEq : r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v
    · simp only [hEq, and_self, ↓reduceIte, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
      rw [add_assoc, mul_add, mul_one, add_comm (signedOne st.pow.sign)]
    · simp only [hEq, ↓reduceIte, add_zero]

private theorem reaches_matAdd_row {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 28)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v ≤ (kmpsParams M eS dM pM w).kThr + 1)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr) :
    let p := kmpsParams M eS dM pM w
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c (catSlice cat st.comp.actOff p.c) p.kThr).map Nat.cast
    MatAddReach M eS dM pM cTot st hcfg.hin cat 28 { st.pow with u := st.pow.u + 1, v := 0 }
      (fun r u' v' =>
        if (r.val = st.pow.dst ∧ u'.val = st.pow.u) ∧ st.pow.v ≤ v'.val then
          signedOne st.pow.sign * A u' v'
        else 0) := by
  let p := kmpsParams M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, hk1B, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  change p.kThr + 1 ≤ _ at hk1B
  refine reaches_matAdd_loop M eS dM pM 28 (·.v)
    (fun pw => { pw with v := pw.v + 1 }) (fun pw => { pw with u := pw.u + 1, v := 0 })
    (fun _ => rfl) (fun _ => rfl)
    (fun s ct => s.pow.dst < 2 * p.dPow + 1 ∧ s.pow.u < p.kThr + 1 ∧
      s.comp.actOff = st.comp.actOff ∧
      ((ptmForest M eS w p.s p.c).treeFinset (catSlice ct s.comp.actOff p.c)).card < p.kThr)
    (fun ct pw r u' v' =>
      if (r.val = pw.dst ∧ u'.val = pw.u) ∧ pw.v ≤ v'.val then
        signedOne pw.sign * ((ptmTreeMatrix M eS w p.s p.c
          (catSlice ct st.comp.actOff p.c) p.kThr).map Nat.cast) u' v'
      else 0)
    (fun s ct hcS hm hlim ⟨_, hu', _, _⟩ => by
      obtain ⟨h1, h2, h3, h4, h5, _, _, h8, h9, h10⟩ := hcS.hB.pow_le
      refine ⟨by simp [kmpsStepMat, hm, hcS.hp, p, hu', hlim, KMPSHead.with_mode_align_eq _ hm],
        (hcS.hB.with_head_align.with_mode_le64 h64 (by decide)).with_pow h1 h2 h3 h4 h5
          (by omega) (Nat.zero_le _) h8 h9 h10,
        fun r u' v' => by simp [Nat.not_le.mpr (lt_of_lt_of_le v'.isLt (le_of_eq hlim.symm))]⟩)
    (fun s ct hcS hm hvLt ⟨hdst', hu', hactEq, hsmall'⟩ => by
      have hoff' : s.comp.actOff + p.c ≤ p.extraBase := hactEq.symm ▸ hoff
      let st18 : KMPSState := { s with
        head := { s.head with mode := 18, inPos := s.head.tgtIn, catPos := s.head.tgtCat },
        query := { s.query with u := s.pow.u, v := s.pow.v } }
      have hr28 := hcS.align_step st18 (by omega) (by omega)
        (by simp [kmpsStepMat, hm, st18, hcS.hp, p, hu', hvLt]) rfl rfl
      obtain ⟨_, _, hqva, hsn, hss, hsc⟩ := hcS.hB.query_le
      obtain ⟨in1, cat1Pos, q1, tr1, hin1, hcat1, hq1, hreach18, hB1⟩ :=
        reaches_queryEntry M eS dM pM hcS.hcTot st18 ct hcS.hlenCat hcS.hp rfl
          (hcS.hp.symm ▸ Nat.lt_succ_iff.mp hu') (hcS.hp.symm ▸ Nat.lt_succ_iff.mp hvLt)
          (hcS.hp.symm ▸ hsmall') (hcS.hp.symm ▸ hoff'.trans hex_le)
          ((hcS.hB.with_head_align.with_mode_le64 h64 (by decide)).with_query
            (by omega) (by omega) hqva hsn hss hsc)
          hcS.htgtIn hcS.htgtIn hcS.htgtCat hcS.htgtCat
      let st27 : KMPSState := { st18 with
        head := { st18.head with
          mode := 27, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
        query := q1, tour := tr1 }
      obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach27, hB2⟩ :=
        reaches_matAdd_cell M eS dM pM
          (hcS.with_state st27 ct hcS.hlenCat rfl hB1 hin1 hin1 hcat1 hcat1) rfl hdst' hu' hvLt
      have hslice1 : catSlice cat1 s.comp.actOff p.c = catSlice ct s.comp.actOff p.c :=
        hout1.catSlice_eq hoff' (hoff'.trans (hex_le.trans hcS.hcTot))
      refine ⟨cat1, in1, tc1, { q1 with val := 0 }, tr1, rp1, hin1, hlen1, htc1, hout1,
        ⟨hdst', hu', hactEq, hslice1.symm ▸ hsmall'⟩, fun r u' v' => ?_,
        (hr28.trans hreach18).trans hreach27, hB2⟩
      rw [hmat1 r u' v', add_assoc]
      dsimp only [st27, st18, p] at hq1 hslice1 ⊢
      rw [← hactEq, hslice1, hq1,
        ← ite_step_add_tail (r.val = s.pow.dst ∧ u'.val = s.pow.u) v'.val s.pow.v]
      congr 2
      by_cases h1 : r.val = s.pow.dst ∧ u'.val = s.pow.u ∧ v'.val = s.pow.v
      · simp [h1, show (⟨s.pow.u, hu'⟩ : Fin _) = u' from Fin.ext h1.2.1.symm,
          show (⟨s.pow.v, hvLt⟩ : Fin _) = v' from Fin.ext h1.2.2.symm]
      · simp [and_assoc, h1])
    hcfg hmode hv ⟨hdst, hu, rfl, hsmall⟩

private theorem reaches_matAdd_rows {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 28)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : st.pow.u ≤ (kmpsParams M eS dM pM w).kThr + 1) (hv0 : st.pow.v = 0)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr) :
    let p := kmpsParams M eS dM pM w
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c (catSlice cat st.comp.actOff p.c) p.kThr).map Nat.cast
    MatAddReach M eS dM pM cTot st hcfg.hin cat 32 { st.pow with u := p.kThr + 1, v := 0 }
      (fun r u' v' =>
        if r.val = st.pow.dst ∧ st.pow.u ≤ u'.val then signedOne st.pow.sign * A u' v' else 0) := by
  let p := kmpsParams M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  refine reaches_matAdd_loop M eS dM pM 32 (·.u)
    (fun pw => { pw with u := pw.u + 1, v := 0 }) (fun pw => { pw with u := p.kThr + 1, v := 0 })
    (fun _ => rfl) (fun _ => rfl)
    (fun s ct => s.pow.dst < 2 * p.dPow + 1 ∧ s.pow.v = 0 ∧ s.comp.actOff = st.comp.actOff ∧
      ((ptmForest M eS w p.s p.c).treeFinset (catSlice ct s.comp.actOff p.c)).card < p.kThr)
    (fun ct pw r u' v' =>
      if r.val = pw.dst ∧ pw.u ≤ u'.val then
        signedOne pw.sign *
          ((ptmTreeMatrix M eS w p.s p.c (catSlice ct st.comp.actOff p.c) p.kThr).map Nat.cast)
            u' v'
      else 0)
    (fun s ct hcS hm hlim ⟨_, hv', _, _⟩ => by
      have hpwEq : { s.pow with u := p.kThr + 1, v := 0 } = s.pow :=
        KMPSPow.eq_of_fields rfl rfl rfl rfl rfl rfl hlim.symm hv'.symm rfl rfl rfl
      refine ⟨by simp [kmpsStepMat, hm, hcS.hp, p, hlim, hpwEq],
        by simpa only [hpwEq] using hcS.hB.with_head_align.with_mode_le64 h64 (by decide),
        fun r u' v' => by simp [Nat.not_le.mpr (lt_of_lt_of_le u'.isLt (le_of_eq hlim.symm))]⟩)
    (fun s ct hcS hm huLt ⟨hdst', hv', hactEq, hsmall'⟩ => by
      have hoff' : s.comp.actOff + p.c ≤ p.extraBase := hactEq.symm ▸ hoff
      obtain ⟨cat1, in1, cat1Pos, q1, tr1, rp1, hin1, hlen1, hcat1, hout1, hmat1, hreach1, hB1⟩ :=
        reaches_matAdd_row M eS dM pM hcS hm hdst' huLt (by omega) hoff' hsmall'
      have hslice1 : catSlice cat1 s.comp.actOff p.c = catSlice ct s.comp.actOff p.c :=
        hout1.catSlice_eq hoff' (hoff'.trans (hex_le.trans hcS.hcTot))
      refine ⟨cat1, in1, cat1Pos, q1, tr1, rp1, hin1, hlen1, hcat1, hout1,
        ⟨hdst', rfl, hactEq, hslice1.symm ▸ hsmall'⟩, fun r u' v' => ?_, hreach1, hB1⟩
      rw [hmat1 r u' v']
      dsimp only [p] at hslice1 ⊢
      rw [← hactEq, hslice1, hv', add_assoc]
      simpa only [Nat.zero_le, and_true] using
        congrArg (decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW ct r u' v' + ·)
          (ite_step_add_tail (r.val = s.pow.dst) u'.val s.pow.u
            (signedOne s.pow.sign *
              ((ptmTreeMatrix M eS w p.s p.c (catSlice ct s.comp.actOff p.c) p.kThr).map Nat.cast)
                u' v')))
    hcfg hmode hu ⟨hdst, hv0, rfl, hsmall⟩

/-- Full on-the-fly matrix addition (`mode 28` to `mode 32`): adds `signedOne st.pow.sign * A`
into matrix register `st.pow.dst` while preserving all bits outside region `C`. -/
theorem reaches_matAdd {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 28)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu0 : st.pow.u = 0) (hv0 : st.pow.v = 0)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c (catSlice cat st.comp.actOff p.c) p.kThr).map Nat.cast
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (rp' : KMPSRip)
      (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' =
        Function.update S ⟨st.pow.dst, hdst⟩
          (S ⟨st.pow.dst, hdst⟩ + signedOne st.pow.sign * A) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q',
          pow := { st.pow with u := p.kThr + 1, v := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hcfg.hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B A S
  obtain ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout', hmat', hreach', hB'⟩ :=
    reaches_matAdd_rows M eS dM pM hcfg hmode hdst (by omega) hv0 hoff hsmall
  exact ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout',
    fun_update_of_pointwise fun r u' v' => by
      simpa only [hu0, Nat.zero_le, and_true] using hmat' r u' v',
    hreach', hB'⟩

end MatAdd

end Cslib.Complexity.CatalyticStep
