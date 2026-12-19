/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSMatrix.RegionC
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSMatrix.MatAdd
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSMatrix.MatMul
import CslibFrontier.Computability.Catalytic.TransparentProgram.StackMachine

/-!
# Macro-step reachability for KMPS iterative catalytic matrix powering (`mode 32`)

Formalizes the base-37 stack-machine simulation of `matPowIterStep` in `mode 32` of `kmpsStepMat`,
dispatching base-level additions to `reaches_matAdd` (`modes 27..28`) and commutator multiplications
to `reaches_matMul` (`modes 29..31`), and proving the top-level pass specification
`reaches_matPowPass`.

## Main results

* `Cslib.Complexity.CatalyticStep.reaches_matPowPass`: complete iterative catalytic matrix-powering
  pass (`mode 32` to `mode 37`/`39`) updating matrix register `0` by `± A ^ (2 ^ dPow)` while
  restoring registers `1..2d` and preserving all bits outside region `C`.
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

section MatPow

variable {k : ℕ} {State : Type} [Fintype State]
  (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
  (dM : ℕ) (pM : Polynomial ℕ)

private def MatPowReach {w : List Bool} (cTot : ℕ)
    (st : KMPSState) (hin : st.head.inPos < w.length + 2) (cat : List Bool)
    (res : List MatPowFrame ×
      (Fin (2 * (kmpsParams M eS dM pM w).dPow + 1) →
        Matrix (Fin ((kmpsParams M eS dM pM w).kThr + 1))
          (Fin ((kmpsParams M eS dM pM w).kThr + 1))
          (ZMod (2 ^ (kmpsParams M eS dM pM w).bitW)))) : Prop :=
  let p := kmpsParams M eS dM pM w
  let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
  let B := kmpsRegBound k (Fintype.card State) dM pM w.length
  ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (pw' : KMPSPow)
    (rp' : KMPSRip) (hin' : inP' < w.length + 2),
    cat'.length = cTot ∧ catP' ≤ cTot ∧
    SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
    decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' = res.2 ∧
    pw'.stk = encodeMatPowStack res.1 ∧ pw'.stkLen = res.1.length ∧
    let st' : KMPSState :=
      { st with
        head := { st.head with
          mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
        tour := tr', query := q', pow := pw', rip := rp' }
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
      st'.Bounded B

private theorem kmpsStepMat_mode32 (x : StepInput KMPSState) (h : x.state.head.mode = 32) :
    kmpsStepMat x = kmpsStepMatMode32 x := by
  unfold kmpsStepMat
  simp only [h, show 32 ≠ 25 by decide, show 32 ≠ 26 by decide, show 32 ≠ 27 by decide,
    show 32 ≠ 28 by decide, show 32 ≠ 29 by decide, show 32 ≠ 30 by decide,
    show 32 ≠ 31 by decide, ↓reduceIte]

private theorem matPowTarget_val_of_sub {d restLen lvl : ℕ} (fWT : Bool)
    (hk : d - restLen = lvl) :
    (if restLen = 0 then 0
      else if restLen ≤ d then if fWT = true then 2 * lvl + 2 else 2 * lvl + 1
      else 0) = (matPowTarget d restLen fWT).val := by
  unfold matPowTarget
  subst hk
  split_ifs <;> rfl

/-- Shared base-37 stack unpack facts for `reaches_matPowStep_{mul,push}` and `reaches_matPowStep`.
-/
private theorem matPowStack_unpack {stk stkLen : ℕ} {f : MatPowFrame} {rest : List MatPowFrame}
    (hstk : stk = encodeMatPowStack (f :: rest)) (hstkLen : stkLen = (f :: rest).length) :
    stk ≠ 0 ∧
    stk % 37 - 1 = encodeMatPowFrame f ∧
    stk / 37 = encodeMatPowStack rest ∧
    stkLen - 1 = rest.length ∧
    decide (encodeMatPowFrame f / 18 = 1) = f.whichTarget ∧
    decide (encodeMatPowFrame f / 9 % 2 = 1) = f.sign ∧
    encodeMatPowFrame f % 9 = f.phase.val := by
  have hlt : encodeMatPowFrame f + 1 < 37 := Nat.succ_lt_succ (encodeMatPowFrame_lt f)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, encodeMatPowFrame_mod_9 f⟩
  · rw [hstk]
    exact Nat.ne_of_gt (encodeStackBase_cons_pos 37 encodeMatPowFrame f rest)
  · rw [hstk]
    exact encodeStackBase_cons_mod hlt rest
  · rw [hstk]
    exact encodeStackBase_cons_div hlt rest
  · rw [hstkLen]
    simp
  · rw [encodeMatPowFrame_div_18]
    cases f.whichTarget <;> decide
  · rw [encodeMatPowFrame_div_9_mod_2]
    cases f.sign <;> decide

private theorem reaches_matPowStep_mul {w : List Bool} {cTot k' : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 32) (f : MatPowFrame) (rest : List MatPowFrame)
    (hlenStk : (f :: rest).length ≤ (kmpsParams M eS dM pM w).dPow + 1)
    (hk : (kmpsParams M eS dM pM w).dPow - rest.length = k' + 1)
    (hph8 : f.phase.val < 8) (heven : f.phase.val % 2 = 0)
    (hstk : st.pow.stk = encodeMatPowStack (f :: rest))
    (hstkLen : st.pow.stkLen = (f :: rest).length) :
    let p := kmpsParams M eS dM pM w
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    let f' : MatPowFrame := { f with phase := ⟨f.phase.val + 1, by omega⟩ }
    let mulSign := if f.phase.val = 0 ∨ f.phase.val = 4 then f.sign else !f.sign
    let dst := matPowTarget p.dPow rest.length f.whichTarget
    MatPowReach M eS dM pM cTot st hcfg.hin cat
      (f' :: rest, Function.update S dst
        (S dst + signedOne mulSign *
          (S ⟨2 * k' + 1, by dsimp only [p]; omega⟩ *
            S ⟨2 * k' + 2, by dsimp only [p]; omega⟩))) := by
  intro p S f' mulSign dst
  obtain ⟨_, _, _, _, _, _, _, h64, h37, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, h2d2B, hd1B, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨hstkPos, hmod, hdiv, hrestLen, hdiv18, hdiv9, hmod9⟩ := matPowStack_unpack hstk hstkLen
  have hdst_val := matPowTarget_val_of_sub f.whichTarget hk
  have hdisj := matPowTarget_disjoint f.whichTarget hk
  let st29 : KMPSState :=
    { st with
      head := { st.head with mode := 29, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
      pow := { st.pow with
        stk := encodeMatPowStack (f' :: rest), dst := dst.val,
        regA := 2 * k' + 1, regB := 2 * k' + 2, sign := mulSign,
        u := 0, v := 0, w := 0, bi := 0, bj := 0 } }
  have hr32 := hcfg.align_step st29 (by omega) (by omega)
    (by
      rw [kmpsStepMat_mode32 _ hmode]
      unfold kmpsStepMatMode32
      have hcode : (if f.whichTarget then 18 else 0) + (if f.sign then 9 else 0) +
          (f.phase.val + 1) = encodeMatPowFrame f' := rfl
      simp only [st29, hcfg.hp, p, hstkPos, hmod, hdiv, hrestLen, hdiv18, hdiv9, hmod9, hk,
        hdst_val, dst, Nat.succ_ne_zero, Nat.ne_of_lt hph8, heven, hcode, add_tsub_cancel_right,
        encodeMatPowStack, encodeStackBase, mulSign, ↓reduceIte, add_assoc]) rfl rfl
  have hdstLt : dst.val < 2 * (kmpsParams M eS dM pM w).dPow + 1 := dst.isLt
  have hstkB : encodeMatPowStack (f' :: rest) ≤
      kmpsRegBound k (Fintype.card State) dM pM w.length :=
    encodeMatPowStack_le_bound (by simpa using hlenStk) h37
  have hB29 : st29.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length) :=
    (hcfg.hB.with_head_align.with_mode_le64 h64 (by decide)).with_pow_of (by
      rw [hstkLen]
      simp only [List.length_cons] at hlenStk ⊢
      grind)
  obtain ⟨cat', tc', rp', hlen', htc', hout', hmat', hreach29, hB'⟩ :=
    reaches_matMul M eS dM pM
      (hcfg.with_state st29 cat hcfg.hlenCat rfl hB29 hcfg.htgtIn hcfg.htgtIn hcfg.htgtCat
        hcfg.htgtCat) rfl dst.isLt (show 2 * k' + 1 < _ by omega) (show 2 * k' + 2 < _ by omega)
      (fun h => hdisj.1 (Fin.ext h)) (fun h => hdisj.2 (Fin.ext h)) rfl rfl rfl rfl rfl
  exact ⟨cat', st.head.tgtIn, tc', st.query, st.tour,
    { st29.pow with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 }, rp', hcfg.htgtIn,
    hlen', htc', hout', by simpa only [st29] using hmat', rfl, hstkLen, hr32.trans hreach29, hB'⟩

private theorem reaches_matPowStep_push {w : List Bool} {cTot k' : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 32) (f : MatPowFrame) (rest : List MatPowFrame)
    (hk : (kmpsParams M eS dM pM w).dPow - rest.length = k' + 1)
    (hph8 : f.phase.val < 8) (hodd : f.phase.val % 2 ≠ 0)
    (hstk : st.pow.stk = encodeMatPowStack (f :: rest))
    (hstkLen : st.pow.stkLen = (f :: rest).length) :
    let p := kmpsParams M eS dM pM w
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    let f' : MatPowFrame := { f with phase := ⟨f.phase.val + 1, by omega⟩ }
    let ch : MatPowFrame :=
      ⟨decide (f.phase.val = 3 ∨ f.phase.val = 7), decide (f.phase.val = 1 ∨ f.phase.val = 3),
        ⟨0, by decide⟩⟩
    MatPowReach M eS dM pM cTot st hcfg.hin cat (ch :: f' :: rest, S) := by
  intro p S f' ch
  obtain ⟨_, _, _, _, _, _, _, _, h37, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, hd1B, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨hstkPos, hmod, hdiv, hrestLen, hdiv18, hdiv9, hmod9⟩ := matPowStack_unpack hstk hstkLen
  let stOut : KMPSState :=
    { st with
      head := { st.head with mode := 32, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
      pow := { st.pow with
        stk := encodeMatPowStack (ch :: f' :: rest), stkLen := st.pow.stkLen + 1 } }
  have hr32 := hcfg.align_step stOut (by omega) (by omega)
    (by
      rw [kmpsStepMat_mode32 _ hmode]
      unfold kmpsStepMatMode32
      have hc1 : (if f.whichTarget then 18 else 0) + (if f.sign then 9 else 0) +
          (f.phase.val + 1) = encodeMatPowFrame f' := rfl
      have hc2 : (if decide (f.phase.val = 3 ∨ f.phase.val = 7) = true then 18 else 0) +
          (if decide (f.phase.val = 1 ∨ f.phase.val = 3) = true then 9 else 0) =
          encodeMatPowFrame ch := by
        simp [encodeMatPowFrame, ch]
      simp only [stOut, hcfg.hp, hstkPos, hmod, hdiv, hrestLen, hdiv18, hdiv9, hmod9, hk,
        Nat.succ_ne_zero, Nat.ne_of_lt hph8, hodd, hc1, hc2, encodeMatPowStack, encodeStackBase,
        ↓reduceIte, add_assoc, KMPSHead.with_mode_align_eq _ hmode]) rfl rfl
  have hlen2 : (ch :: f' :: rest).length ≤ p.dPow + 1 := by
    simp only [List.length_cons]
    dsimp only [p]
    omega
  have hstkB := encodeMatPowStack_le_bound hlen2 h37
  have hBOut : stOut.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length) :=
    (hcfg.hB.with_head_align.with_head_mode (hmode ▸ hcfg.hB.head_le.1)).with_pow_of (by
      rw [hstkLen]
      simp only [List.length_cons] at hlen2 ⊢
      grind)
  exact ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, stOut.pow, st.rip, hcfg.htgtIn,
    hcfg.hlenCat, hcfg.htgtCat, by simp, rfl, rfl, by simp [stOut, hstkLen], hr32, hBOut⟩

private theorem reaches_matPowStep {w : List Bool} {cTot : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 32) (f : MatPowFrame) (rest : List MatPowFrame)
    (hlenStk : (f :: rest).length ≤ (kmpsParams M eS dM pM w).dPow + 1)
    (hstk : st.pow.stk = encodeMatPowStack (f :: rest))
    (hstkLen : st.pow.stkLen = (f :: rest).length)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr) :
    let p := kmpsParams M eS dM pM w
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c (catSlice cat st.comp.actOff p.c) p.kThr).map Nat.cast
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    MatPowReach M eS dM pM cTot st hcfg.hin cat (matPowIterStep A p.dPow (f :: rest, S)) := by
  intro p A S
  obtain ⟨_, _, _, _, _, _, _, h64, h37, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, h2d2B, hd1B, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨hstkPos, hmod, hdiv, hrestLen, hdiv18, hdiv9, hmod9⟩ := matPowStack_unpack hstk hstkLen
  have hrest_le : rest.length ≤ p.dPow := Nat.le_of_succ_le_succ hlenStk
  have hrestStkB : encodeMatPowStack rest ≤ kmpsRegBound k (Fintype.card State) dM pM w.length :=
    encodeMatPowStack_le_bound (Nat.le_succ_of_le hrest_le) h37
  cases hk : (kmpsParams M eS dM pM w).dPow - rest.length with
  | zero =>
    let dst := matPowTarget p.dPow rest.length f.whichTarget
    let st28 : KMPSState :=
      { st with
        head := { st.head with mode := 28, inPos := st.head.tgtIn, catPos := st.head.tgtCat },
        pow := { st.pow with
          stk := encodeMatPowStack rest, stkLen := rest.length, dst := dst.val, sign := f.sign,
          u := 0, v := 0 } }
    have hr32 := hcfg.align_step st28 (by omega) (by omega)
      (by
        rw [kmpsStepMat_mode32 _ hmode]
        unfold kmpsStepMatMode32
        simp only [st28, hcfg.hp, p, hstkPos, hmod, hdiv, hrestLen, hdiv18, hdiv9, hk,
          matPowTarget_val_of_sub f.whichTarget hk, dst, ↓reduceIte]) rfl rfl
    have hB28 : st28.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length) :=
      (hcfg.hB.with_head_align.with_mode_le64 h64 (by decide)).with_pow_of (by grind [dst.isLt])
    obtain ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout', hmat', hreach28, hB'⟩ :=
      reaches_matAdd M eS dM pM
        (hcfg.with_state st28 cat hcfg.hlenCat rfl hB28 hcfg.htgtIn hcfg.htgtIn hcfg.htgtCat
          hcfg.htgtCat) rfl dst.isLt rfl rfl hoff hsmall
    rw [matPowIterStep_eq_zero A p.dPow f rest S hk]
    exact ⟨cat', inP', catP', q', tr', { st28.pow with u := p.kThr + 1, v := 0 }, rp', hin',
      hlen', hcatP', hout', hmat', rfl, rfl, hr32.trans hreach28, hB'⟩
  | succ k' =>
    rcases f with ⟨wT, sgn, ⟨ph, hph⟩⟩
    rw [matPowIterStep_succ_eq A p.dPow k' wT sgn hph rest hk S]
    by_cases h8 : ph = 8
    · subst h8
      simp only [lt_irrefl, ↓reduceDIte]
      exact ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour,
        { st.pow with stk := encodeMatPowStack rest, stkLen := rest.length }, st.rip, hcfg.htgtIn,
        hcfg.hlenCat, hcfg.htgtCat, by simp, rfl, rfl, rfl,
        hcfg.align_step _ (by omega) (by omega)
          (by
            rw [kmpsStepMat_mode32 _ hmode]
            unfold kmpsStepMatMode32
            simp only [hcfg.hp, hstkPos, hmod, hdiv, hrestLen, hmod9, hk, Nat.succ_ne_zero,
              ↓reduceIte, KMPSHead.with_mode_align_eq _ hmode]) rfl rfl,
        (hcfg.hB.with_head_align.with_head_mode (hmode ▸ hcfg.hB.head_le.1)).with_pow_of (by grind)⟩
    · have hph8 : ph < 8 := by omega
      simp only [hph8, ↓reduceDIte]
      by_cases heven : ph % 2 = 0
      · have hsgn_iff : (ph = 0 ∨ ph = 4) ↔ ph / 2 % 2 = 0 := by omega
        simpa only [heven, ↓reduceIte, ← hsgn_iff] using
          reaches_matPowStep_mul M eS dM pM hcfg hmode ⟨wT, sgn, ⟨ph, hph⟩⟩ rest hlenStk hk hph8
            heven hstk hstkLen
      · simpa only [heven, ↓reduceIte] using
          reaches_matPowStep_push M eS dM pM hcfg hmode ⟨wT, sgn, ⟨ph, hph⟩⟩ rest hk hph8 heven
            hstk hstkLen

private theorem reaches_matPowIter_noop {w : List Bool} {cTot t : ℕ}
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (stk0 : List MatPowFrame) (hmode : st.head.mode = 32)
    (hstk : st.pow.stk = encodeMatPowStack stk0) (hstkLen : st.pow.stkLen = stk0.length)
    (hfix :
      let p := kmpsParams M eS dM pM w
      let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
        (ptmTreeMatrix M eS w p.s p.c (catSlice cat st.comp.actOff p.c) p.kThr).map Nat.cast
      let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
      (matPowIterStep A p.dPow)^[t] (stk0, S) = (stk0, S)) :
    let p := kmpsParams M eS dM pM w
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c (catSlice cat st.comp.actOff p.c) p.kThr).map Nat.cast
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    MatPowReach M eS dM pM cTot st hcfg.hin cat ((matPowIterStep A p.dPow)^[t] (stk0, S)) := by
  have hal := reaches_align M eS dM pM st cat (by omega) hcfg.hB hcfg.hin hcfg.htgtIn
    hcfg.hcat hcfg.htgtCat
  have hhd := KMPSHead.with_mode_align_eq st.head hmode
  exact ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, st.pow, st.rip, hcfg.htgtIn,
    hcfg.hlenCat, hcfg.htgtCat, by simp, by rw [hfix],
    by simpa only [hfix] using hstk, by simpa only [hfix] using hstkLen,
    by simpa only [hhd] using hal, by simpa only [hhd] using hcfg.hB.with_head_align⟩

private theorem reaches_matPowIter {w : List Bool} {cTot : ℕ} (t : ℕ)
    {st : KMPSState} {cat : List Bool} (hcfg : MatCfgOk M eS dM pM w cTot st cat)
    (hmode : st.head.mode = 32)
    (stk0 : List MatPowFrame) (hlen0 : stk0.length ≤ (kmpsParams M eS dM pM w).dPow + 1)
    (hstk : st.pow.stk = encodeMatPowStack stk0) (hstkLen : st.pow.stkLen = stk0.length)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr) :
    let p := kmpsParams M eS dM pM w
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c (catSlice cat st.comp.actOff p.c) p.kThr).map Nat.cast
    let S := decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat
    MatPowReach M eS dM pM cTot st hcfg.hin cat ((matPowIterStep A p.dPow)^[t] (stk0, S)) := by
  intro p A S
  obtain ⟨_, _, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  induction t generalizing st cat stk0 with
  | zero => exact reaches_matPowIter_noop M eS dM pM hcfg stk0 hmode hstk hstkLen rfl
  | succ t ih =>
    cases stk0 with
    | nil =>
      refine reaches_matPowIter_noop M eS dM pM hcfg [] hmode hstk hstkLen ?_
      clear ih
      induction t with
      | zero => rfl
      | succ n ihn =>
        dsimp only at ihn ⊢
        rw [Function.iterate_succ_apply]
        exact ihn
    | cons f rest =>
      obtain ⟨cat1, in1, cat1Pos, q1, tr1, pw1, rp1, hin1, hlen1, hcat1, hout1, hmat1,
        hstk1, hlen1Stk, hreach1, hB1⟩ :=
        reaches_matPowStep M eS dM pM hcfg hmode f rest hlen0 hstk hstkLen hoff hsmall
      let st1 : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
          tour := tr1, query := q1, pow := pw1, rip := rp1 }
      have hslice1 : catSlice cat1 st.comp.actOff p.c = catSlice cat st.comp.actOff p.c :=
        hout1.catSlice_eq hoff (hoff.trans (hex_le.trans hcfg.hcTot))
      have hlen1_le : (matPowIterStep A p.dPow (f :: rest, S)).1.length ≤ p.dPow + 1 :=
        matPowIterStep_stack_le A p.dPow 1 (f :: rest) hlen0 S
      obtain ⟨cat', inP', catP', q', tr', pw', rp', hin', hlen', hcatP', hout2, hmat2,
        hstk2, hlen2Stk, hreach2, hB2⟩ :=
        ih (hcfg.with_state st1 cat1 hlen1 rfl hB1 hin1 hin1 hcat1 hcat1) rfl _ hlen1_le hstk1
          hlen1Stk hoff (hslice1.symm ▸ hsmall)
      dsimp only [st1] at hmat2 hstk2 hlen2Stk
      rw [hslice1, hmat1] at hmat2 hstk2 hlen2Stk
      refine ⟨cat', inP', catP', q', tr', pw', rp', hin', hlen', hcatP', hout2.trans hout1,
        ?_, ?_, ?_, hreach1.trans hreach2, hB2⟩ <;>
        rw [Function.iterate_succ_apply] <;>
        assumption

end MatPow

/-- Complete iterative catalytic matrix-powering pass (`mode 32` to `mode 37`/`39`):
adds `signedOne passSign * A ^ (2 ^ dPow)` into matrix register `0`, restores registers `1..2d`,
and preserves all bits outside region `C`. -/
theorem reaches_matPowPass {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 32)
    (hstk : st.pow.stk = if st.stream.passSign then 10 else 1) (hstkLen : st.pow.stkLen = 1)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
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
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (pw' : KMPSPow)
      (rp' : KMPSRip) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      decodeMatRegFile p.extraBase (p.kThr + 1) p.dPow p.bitW cat' =
        Function.update S (0 : Fin (2 * p.dPow + 1))
          (S 0 + signedOne st.stream.passSign * A ^ p.lPow) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := if st.stream.passSign then 37 else 39,
            inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B σ A S
  obtain ⟨_, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  let stk0 : List MatPowFrame := [⟨false, st.stream.passSign, ⟨0, by decide⟩⟩]
  have hstk0 : st.pow.stk = encodeMatPowStack stk0 := by
    rw [hstk]
    cases hps : st.stream.passSign <;>
      simp [stk0, encodeMatPowStack, encodeStackBase, encodeMatPowFrame, hps]
  obtain ⟨cat', inP', catP', q', tr', pw', rp', hin', hlen', hcatP', hout', hmat',
    hstk', _, hreach1, hB1⟩ :=
    reaches_matPowIter M eS dM pM (matPowIterSteps p.dPow)
      ⟨hcTot, hlenCat, hp, hB, hin, htgtIn, hcat, htgtCat⟩ hmode stk0 (by simp [stk0]) hstk0
      hstkLen hoff hsmall
  have hspec := matPowIterStep_spec A p.dPow st.stream.passSign S
  rw [hspec] at hmat' hstk'
  let stEnd : KMPSState :=
    { st with
      head := { st.head with
        mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
      tour := tr', query := q', pow := pw', rip := rp' }
  let stOut : KMPSState :=
    { stEnd with head := { stEnd.head with mode := if st.stream.passSign then 37 else 39 } }
  have hrEnd := kmpsSingle_mat_noflip M eS dM pM (w := w) (st := stEnd) (st' := stOut)
    (hin := hin') (cat := cat') (by decide : 25 ≤ 32) (by decide : 32 ≤ 32) rfl rfl
    (by
      rw [kmpsStepMat_mode32 _ rfl]
      unfold kmpsStepMatMode32
      have hstk0' : pw'.stk = 0 := hstk'
      simp only [stEnd, stOut, hstk0', ↓reduceIte]) hB1 hcatP' rfl rfl
  exact ⟨cat', inP', catP', q', tr', pw', rp', hin', hlen', hcatP', hout',
    by
      dsimp only [p] at hmat' ⊢
      rw [kmpsParams_lPow_eq]
      exact hmat',
    hreach1.trans hrEnd,
    hB1.with_mode_le64 h64 (by cases st.stream.passSign <;> decide)⟩

end Cslib.Complexity.CatalyticStep
