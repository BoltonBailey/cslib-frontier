/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Deterministic Verification, Tag Walk, Target Selection, and Fork Pass for Word-Level LSAG

This module defines the post-processing pipeline for a single native forking pass: deterministic
ring verification (`lsagVerifyStepDet`, `lsagVerifyOneDet`, `lsagVerifyListDet`), tag walk and
argmax selection (`lsagWalkTags`, `lsagArgmaxTag`), target selection (`lsagSelectTarget`,
`lsagFinWalk`), fork-pass post-processing (`lsagGenericForkFinish`, `lsagGenericForkPass`), and
discrete-logarithm witness extraction (`lsagForkOutput`).

## Main definitions

* `Cslib.Crypto.WordLSAGForkOut`, `LSAGVerifyAcc`, `LSAGVerifyRes`, `LSAGTargetSelection`,
  `LSAGWalkAcc`, `LSAGFinWalkOut`: framed post-processing records and fork-pass output.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagVerifyListDet`, `lsagWalkTags`,
  `lsagArgmaxTag`, `lsagSelectTarget`, `lsagGenericForkFinish`, `lsagGenericForkPass`,
  `lsagForkOutput`: deterministic verification, selection, and witness extraction.

## Main results

* `lsagTotalVerifyLen_eq_sum`: total verification step count as a sum of ring lengths.
* `isPPTOn_lsagGenericForkPass`: uniform strict-PPT certificate for `lsagGenericForkPass`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF DecodablePrimeOrderGroupFamily

/-! ### Fork-pass output and verification/walk records -/

/-- Output emitted by a native forking pass for discrete-log extraction. -/
@[ext]
structure WordLSAGForkOut where
  /-- Encoded fork position (`0` = reject, `j + 1` = fork at index `j`). -/
  forkCode : ℕ
  /-- Target public key extracted at `(k* + 1) % L`. -/
  pkTarget : List Bool
  /-- Signature key image word `I`. -/
  keyImage : List Bool
  /-- Response scalar word `s_{(k* + 1) % L}`. -/
  sTarget : List Bool
  /-- Challenge bit word `c_{(k* + 1) % L}`. -/
  cNext : List Bool
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGForkOut`. -/
enc_structure encWordLSAGForkOut : WordLSAGForkOut where
  forkCode : encUnary, pkTarget : encBits, keyImage : encBits, sTarget : encBits, cNext : encBits

/-- Accumulator carried across deterministic ring-verification steps. -/
@[ext]
structure LSAGVerifyAcc where
  /-- Current challenge word `c_t`. -/
  curC : List Bool
  /-- Current tagged random-oracle table. -/
  tbl : List WordLSAGForkEntry
  /-- Number of external `Hash` answers consumed so far. -/
  count : ℕ
  deriving DecidableEq

/-- Framed word encoding of `LSAGVerifyAcc`. -/
private enc_structure encLSAGVerifyAcc : LSAGVerifyAcc where
  curC : encBits, tbl : (encList encWordLSAGForkEntry), count : encUnary

/-- Result of deterministic verification of one or more LSAG signatures against an answer bank. -/
@[ext]
structure LSAGVerifyRes where
  /-- Whether all signatures verified. -/
  ok : Bool
  /-- Updated tagged random-oracle table. -/
  table : List WordLSAGForkEntry
  /-- Updated external `Hash` answer counter. -/
  count : ℕ
  deriving DecidableEq

/-- Framed word encoding of `LSAGVerifyRes`. -/
private enc_structure encLSAGVerifyRes : LSAGVerifyRes where
  ok : encBool, table : (encList encWordLSAGForkEntry), count : encUnary

/-- Target-signature selection emitted from the raw adversary output word and fork state. -/
@[ext]
structure LSAGTargetSelection where
  /-- Whether decoding and structural preconditions succeeded. -/
  preOk : Bool
  /-- Full list of signatures to verify against the answer bank. -/
  verifySigs : List WordLSAGForge
  /-- Selected target forgery for discrete-log extraction. -/
  target : WordLSAGForge
  deriving DecidableEq

/-- Framed word encoding of `LSAGTargetSelection`. -/
private enc_structure encLSAGTargetSelection : LSAGTargetSelection where
  preOk : encBool, verifySigs : (encList encWordLSAGForge), target : encWordLSAGForge

/-- Accumulator recording query tags and challenges during the deterministic verification walk. -/
@[ext]
structure LSAGWalkAcc where
  /-- Current challenge word `c_t`. -/
  curC : List Bool
  /-- Reversed list of table tags visited at steps `0, …, t - 1`. -/
  tagsRev : List ℕ
  /-- Reversed list of challenge words `c_0, …, c_{t - 1}`. -/
  csRev : List (List Bool)
  deriving DecidableEq

/-- Framed word encoding of `LSAGWalkAcc`. -/
private enc_structure encLSAGWalkAcc : LSAGWalkAcc where
  curC : encBits, tagsRev : (encList encUnary), csRev : (encList encBits)

/-- Combined selection, verification, and walk outputs consumed by `lsagGenericForkFinish`. -/
@[ext]
structure LSAGFinWalkOut where
  /-- Target selection output. -/
  sel : LSAGTargetSelection
  /-- Deterministic verification output. -/
  ver : LSAGVerifyRes
  /-- Ordered query tags along the target ring walk. -/
  tags : List ℕ
  /-- Ordered challenge words along the target ring walk. -/
  cs : List (List Bool)
  deriving DecidableEq

/-- Framed word encoding of `LSAGFinWalkOut`. -/
private enc_structure encLSAGFinWalkOut : LSAGFinWalkOut where
  sel : encLSAGTargetSelection, ver : encLSAGVerifyRes,
  tags : (encList encUnary), cs : (encList encBits)

namespace DecodablePrimeOrderGroupFamily

/-! ### Deterministic verification, tag walk, target selection, and fork finish -/

/-- Random-oracle query word at verification ring index `t` from current challenge `curC`. -/
@[expose] def lsagStepPt (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (hWord : List Bool) (fg : WordLSAGForge) (curC : List Bool) (t : ℕ) : List Bool :=
  let commit := F.lsagStepCommitWord d hWord fg.sig.keyImage
    (fg.ring.getD t []) (fg.sig.resp.getD t []) curC
  lsagHashPointWord fg.ring fg.sig.keyImage fg.msg commit.1 commit.2

@[local fun_prop]
private theorem computableInPolyTime_lsagStepPt_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {hWord curC : α → List Bool}
    {fg : α → WordLSAGForge} {t : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hh : ComputableInPolyTime hWord enc encBits)
    (hfg : ComputableInPolyTime fg enc encWordLSAGForge)
    (hc : ComputableInPolyTime curC enc encBits) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => F.lsagStepPt (d x) (hWord x) (fg x) (curC x) (t x))
      enc encBits := by
  realize_ppt [lsagStepPt]

private theorem ringSum_le_encList_forge (l : List WordLSAGForge) :
    (l.map fun fg => fg.ring.length).sum ≤ (encList encWordLSAGForge l).length := by
  induction l with
  | nil => simp
  | cons fg rest ih =>
    have hring := length_le_length_encList encBits fg.ring
    have hfg : fg.ring.length ≤ (encWordLSAGForge fg).length := by
      enc_len [encWordLSAGForge_apply]
    simp only [encList_cons, List.length_append, length_delimit, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

private structure LSAGStepPtIn (F : DecodablePrimeOrderGroupFamily) where
  desc : F.Desc
  tagBase : List Bool
  fg : WordLSAGForge
  curC : List Bool
  step : ℕ

private enc_structure encLSAGStepPtIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGStepPtIn F where
  desc : F.encDesc, tagBase : encBits, fg : encWordLSAGForge, curC : encBits, step : encUnary

private theorem lsagStepPt_polyBounded (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ (d : F.Desc) (hWord : List Bool) (fg : WordLSAGForge) (curC : List Bool)
      (m t : ℕ), t < fg.ring.length → curC.length ≤ m + fg.sig.c0.length →
      (F.lsagStepPt d hWord fg curC t).length ≤
        C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
          (d, m, hWord, fg)).length + 1) ^ D := by
  have hcomp : ComputableInPolyTime
      (fun x : LSAGStepPtIn F => F.lsagStepPt x.desc x.tagBase x.fg x.curC x.step)
      (encLSAGStepPtIn F) encBits := by realize_ppt
  obtain ⟨c, D, hlen⟩ := hcomp.polyBounded_length.exists_le
  refine ⟨8 ^ D * (c + 1), D, fun d hWord fg curC m t ht hcur => ?_⟩
  have hring := length_le_length_encList encBits fg.ring
  have ht2 : t ≤ (encWordLSAGForge fg).length := by enc_len [encWordLSAGForge_apply]
  have hc0 : fg.sig.c0.length ≤ (encWordLSAGForge fg).length := by
    enc_len [encWordLSAGForge_apply, encWordLSAGSig_apply]
  have hcur2 : curC.length ≤ m + (encWordLSAGForge fg).length := by omega
  have hIn : (encLSAGStepPtIn F ⟨d, hWord, fg, curC, t⟩).length + 1 ≤
      8 * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
        (d, m, hWord, fg)).length + 1) := by
    enc_len [encLSAGStepPtIn_apply, encBits_apply]
  have hp := (hlen ⟨d, hWord, fg, curC, t⟩).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hIn D))
  rw [Nat.mul_pow] at hp
  simpa only [encBits_apply] using hp.trans (by
    rw [Nat.mul_left_comm, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ c)))

/-- Single deterministic ring-verification step advancing `LSAGVerifyAcc` using `answers`. -/
@[expose] def lsagVerifyStepDet (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (answers : List (List Bool)) (acc : LSAGVerifyAcc) (t : ℕ) : LSAGVerifyAcc :=
  let x := F.lsagStepPt d hWord fg acc.curC t
  (acc.tbl.find? (fun e => e.point == x)).elim
    ((answers[acc.count]?).elim
      { acc with curC := ([] : List Bool).take m }
      fun ans => ⟨ans.take m, ⟨x, ans, acc.count + 1⟩ :: acc.tbl, acc.count + 1⟩)
    fun e => { acc with curC := e.ans.take m }

private structure LSAGVerStepPar (F : DecodablePrimeOrderGroupFamily) where
  desc : F.Desc
  chalBits : ℕ
  tagBase : List Bool
  fg : WordLSAGForge
  answers : List (List Bool)

private enc_structure encLSAGVerStepPar (F : DecodablePrimeOrderGroupFamily) :
    LSAGVerStepPar F where
  desc : F.encDesc, chalBits : encUnary, tagBase : encBits,
  fg : encWordLSAGForge, answers : (encList encBits)

@[local fun_prop]
private theorem computableInPolyTime_getElem?_bits {α : Type} {enc : α ↪ List Bool}
    {xs : α → List (List Bool)} {i : α → ℕ}
    (hxs : ComputableInPolyTime xs enc (encList encBits))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => (xs x)[i x]?) enc (encOption encBits) :=
  ComputableInPolyTime.getElem? hxs hi

private theorem computableInPolyTime_lsagVerifyStepDet (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun ((p, acc), t) =>
        F.lsagVerifyStepDet p.desc p.chalBits p.tagBase p.fg p.answers acc t)
      (encProd (encProd (encLSAGVerStepPar F) encLSAGVerifyAcc) encUnary) encLSAGVerifyAcc := by
  realize_ppt [lsagVerifyStepDet]

private def lsagVerifyTableInv (answers : List (List Bool)) (stTbl : List WordLSAGForkEntry)
    (stCount B addedCap : ℕ) (tbl : List WordLSAGForkEntry) (count : ℕ) : Prop :=
  count ≤ stCount + addedCap ∧ tbl.length ≤ stTbl.length + addedCap ∧
    ∀ e ∈ tbl, e ∈ stTbl ∨ (e.ans ∈ answers ∧ e.tag ≤ stCount + addedCap ∧ e.point.length ≤ B)

private theorem lsagVerifyTableInv_mono {answers : List (List Bool)}
    {stTbl : List WordLSAGForkEntry} {stCount B a₁ a₂ : ℕ} {tbl : List WordLSAGForkEntry}
    {count : ℕ} (ha : a₁ ≤ a₂)
    (hinv : lsagVerifyTableInv answers stTbl stCount B a₁ tbl count) :
    lsagVerifyTableInv answers stTbl stCount B a₂ tbl count := by
  rcases hinv with ⟨h1, h2, h3⟩
  exact ⟨h1.trans (Nat.add_le_add_left ha _), h2.trans (Nat.add_le_add_left ha _),
    fun e he => (h3 e he).imp id fun ⟨ha1, ht, hp⟩ =>
      ⟨ha1, ht.trans (Nat.add_le_add_left ha _), hp⟩⟩

private theorem lsagVerifyTableInv_len {answers : List (List Bool)}
    {stTbl : List WordLSAGForkEntry} {stCount B cap : ℕ} {tbl : List WordLSAGForkEntry}
    {count : ℕ} (hinv : lsagVerifyTableInv answers stTbl stCount B cap tbl count) :
    (encList encWordLSAGForkEntry tbl).length ≤ (stTbl.length + cap) *
      (2 * ((encList encWordLSAGForkEntry stTbl).length +
        2 * (B + (encList encBits answers).length + (stCount + cap) + 4)) + 1) := by
  rcases hinv with ⟨_, hlen, hmem⟩
  refine length_encList_le_mul encWordLSAGForkEntry hlen fun e he => ?_
  rcases hmem e he with hm | ⟨hans, htag, hpt⟩
  · exact (length_le_encList_of_mem encWordLSAGForkEntry hm).trans (by omega)
  · have hansLen : e.ans.length ≤ (encList encBits answers).length := by
      simpa only [encBits_apply] using length_le_encList_of_mem encBits hans
    have heLen : (encWordLSAGForkEntry e).length ≤
        2 * (B + (encList encBits answers).length + (stCount + cap) + 4) := by
      enc_len [encWordLSAGForkEntry_apply, encBits_apply]
    omega

private theorem lsagVerifyStepDet_preserves_inv (F : DecodablePrimeOrderGroupFamily)
    {d : F.Desc} {m : ℕ} {hWord : List Bool} {fg : WordLSAGForge}
    {answers : List (List Bool)} {stTbl : List WordLSAGForkEntry} {stCount B cap t : ℕ}
    {acc : LSAGVerifyAcc}
    (hpt : (F.lsagStepPt d hWord fg acc.curC t).length ≤ B)
    (hinv : lsagVerifyTableInv answers stTbl stCount B cap acc.tbl acc.count) :
    let next := F.lsagVerifyStepDet d m hWord fg answers acc t
    next.curC.length ≤ m + fg.sig.c0.length ∧
      lsagVerifyTableInv answers stTbl stCount B (cap + 1) next.tbl next.count := by
  dsimp only [lsagVerifyStepDet]
  have hinv1 := lsagVerifyTableInv_mono (Nat.le_succ cap) hinv
  cases hfind : acc.tbl.find? (fun e => e.point == F.lsagStepPt d hWord fg acc.curC t) with
  | some e =>
    exact ⟨by simp only [Option.elim_some, List.length_take]; omega,
      by simpa only [Option.elim_some] using hinv1⟩
  | none =>
    cases hans : answers[acc.count]? with
    | none =>
      exact ⟨by simp only [Option.elim_none, List.length_take]; omega,
        by simpa only [Option.elim_none] using hinv1⟩
    | some ans =>
      rcases hinv with ⟨h1, h2, _⟩
      simp only [Option.elim_none, Option.elim_some]
      refine ⟨by simp only [List.length_take]; omega, by omega,
        by simp only [List.length_cons]; omega, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr ⟨List.mem_of_getElem? hans, by dsimp only; omega, hpt⟩
      · exact hinv1.2.2 e he

/-- Run the deterministic ring-verification fold for one forgery starting from `st`. -/
@[expose] def lsagVerifyOneAcc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (st : LSAGVerifyRes) (fg : WordLSAGForge) : LSAGVerifyAcc :=
  (List.range fg.ring.length).foldl
    (F.lsagVerifyStepDet d m hWord fg answers) ⟨fg.sig.c0, st.table, st.count⟩

/-- Deterministically verify one forgery against `answers`, updating `LSAGVerifyRes`. -/
@[expose] def lsagVerifyOneDet (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (st : LSAGVerifyRes) (fg : WordLSAGForge) : LSAGVerifyRes :=
  if F.lsagVerifyFormat d m hWord fg.ring fg.sig then
    let acc := F.lsagVerifyOneAcc d m hWord answers st fg
    ⟨st.ok && (acc.curC == fg.sig.c0), acc.tbl, acc.count⟩
  else
    ⟨false, st.table, st.count⟩

private structure LSAGVerOnePar (F : DecodablePrimeOrderGroupFamily) where
  desc : F.Desc
  chalBits : ℕ
  tagBase : List Bool
  answers : List (List Bool)

private enc_structure encLSAGVerOnePar (F : DecodablePrimeOrderGroupFamily) :
    LSAGVerOnePar F where
  desc : F.encDesc, chalBits : encUnary, tagBase : encBits, answers : (encList encBits)

private theorem lsagVerifyOneDet_foldl_inv (F : DecodablePrimeOrderGroupFamily)
    {C D : ℕ}
    (hstep : ∀ (d : F.Desc) (hWord : List Bool) (fg : WordLSAGForge) (curC : List Bool)
      (m t : ℕ), t < fg.ring.length → curC.length ≤ m + fg.sig.c0.length →
      (F.lsagStepPt d hWord fg curC t).length ≤
        C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
          (d, m, hWord, fg)).length + 1) ^ D)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (stTbl : List WordLSAGForkEntry) (stCount B : ℕ) (fg : WordLSAGForge)
    (hB : C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
      (d, m, hWord, fg)).length + 1) ^ D ≤ B) :
    ∀ pref, pref <+: List.range fg.ring.length →
      let acc := pref.foldl (F.lsagVerifyStepDet d m hWord fg answers) ⟨fg.sig.c0, stTbl, stCount⟩
      acc.curC.length ≤ m + fg.sig.c0.length ∧
        lsagVerifyTableInv answers stTbl stCount B pref.length acc.tbl acc.count := by
  intro pref hpre
  induction pref using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, List.length_nil]
    exact ⟨by omega, le_rfl, le_rfl, fun _ h => Or.inl h⟩
  | append_singleton p t ih =>
    have hpt : t < fg.ring.length := List.mem_range.mp (hpre.subset (by simp))
    obtain ⟨hcur, hinv⟩ := ih (List.IsPrefix.trans ⟨[t], rfl⟩ hpre)
    have hstepPt := (hstep d hWord fg _ m t hpt hcur).trans hB
    simpa only [List.foldl_concat, List.length_append, List.length_singleton] using
      F.lsagVerifyStepDet_preserves_inv hstepPt hinv

private theorem lsagVerifyTableInv_step_sz_le {B k : ℕ}
    {answers : List (List Bool)} {tbl0 : List WordLSAGForkEntry} {cnt0 : ℕ}
    {tbl : List WordLSAGForkEntry} {cnt L : ℕ}
    (hinv : lsagVerifyTableInv answers tbl0 cnt0 B k tbl cnt)
    (hk : k ≤ L) (htblLen : tbl0.length ≤ L)
    (htblEnc : (encList encWordLSAGForkEntry tbl0).length ≤ L)
    (hanswers : (encList encBits answers).length ≤ L) (hcnt0 : cnt0 ≤ L) :
    2 * (encList encWordLSAGForkEntry tbl).length + cnt ≤
      2 * (2 * L * (2 * (L + 2 * (B + 5 * L + 4)) + 1)) + L + k := by
  have h1 : tbl0.length + k ≤ 2 * L := by omega
  have h2 : (encList encWordLSAGForkEntry tbl0).length +
      2 * (B + (encList encBits answers).length + (cnt0 + k) + 4) ≤ L + 2 * (B + 5 * L + 4) := by
    omega
  have hmul := (lsagVerifyTableInv_len hinv).trans
    (Nat.mul_le_mul h1 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h2) 1))
  have hc := hinv.1
  omega

private theorem polyBounded_lsagVerifySz {α : Type} (L : α → ℕ) (hL : PolyBounded L L)
    (C D curMul extra : ℕ) :
    PolyBounded L fun x =>
      2 * (2 * L x * (2 * (L x + 2 * (C * (2 * L x + 3) ^ D + 5 * L x + 4)) + 1)) +
        curMul * L x + extra := by
  growth_poly

private theorem computableInPolyTime_lsagVerifyOneAcc (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun ((p, st), fg) =>
        F.lsagVerifyOneAcc p.desc p.chalBits p.tagBase p.answers st fg)
      (encProd (encProd (encLSAGVerOnePar F) encLSAGVerifyRes) encWordLSAGForge)
      encLSAGVerifyAcc := by
  obtain ⟨C, D, hpt⟩ := F.lsagStepPt_polyBounded
  let E := encProd (encProd (encLSAGVerOnePar F) encLSAGVerifyRes) encWordLSAGForge
  let L := fun x : (LSAGVerOnePar F × LSAGVerifyRes) × WordLSAGForge => (E x).length
  let B := fun x : (LSAGVerOnePar F × LSAGVerifyRes) × WordLSAGForge => C * (2 * L x + 3) ^ D
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := encLSAGVerStepPar F) (encL := encList encUnary)
    (encB := encLSAGVerifyAcc) (encA := encUnary)
    (par := fun ((p, _), fg) => ⟨p.desc, p.chalBits, p.tagBase, fg, p.answers⟩)
    (list := fun (_, fg) => List.range fg.ring.length)
    (init := fun ((_, st), fg) => ⟨fg.sig.c0, st.table, st.count⟩)
    (step := fun p acc t => F.lsagVerifyStepDet p.desc p.chalBits p.tagBase p.fg p.answers acc t)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (F.computableInPolyTime_lsagVerifyStepDet)
    (fun ((p, st), fg) pref acc => acc.curC.length ≤ p.chalBits + fg.sig.c0.length ∧
      lsagVerifyTableInv p.answers st.table st.count (B ((p, st), fg)) pref.length
        acc.tbl acc.count)
    (fun ((_, _), _) => ⟨Nat.le_add_left _ _, le_rfl, le_rfl, fun _ he => Or.inl he⟩)
    (fun ((p, st), fg) pref acc t hpre ⟨hcur, hinv⟩ => by
      have ht : t < fg.ring.length := List.mem_range.mp (hpre.subset (by simp))
      have hB : C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
          (p.desc, p.chalBits, p.tagBase, fg)).length + 1) ^ D ≤ B ((p, st), fg) :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left
          (by dsimp only [L, E]; enc_len [encLSAGVerOnePar_apply]) D)
      simpa only [List.length_append, List.length_singleton] using
        F.lsagVerifyStepDet_preserves_inv ((hpt _ _ _ _ _ t ht hcur).trans hB) hinv)
    (polyBounded_lsagVerifySz L PolyBounded.self C D 6 4)
    (fun ((p, st), fg) pref acc hpre ⟨hcur, hinv⟩ => by
      have hp : pref.length ≤ fg.ring.length := by
        simpa only [List.length_range] using hpre.length_le
      have hrl := length_le_length_encList encBits fg.ring
      have hstTbl := length_le_length_encList encWordLSAGForkEntry st.table
      have hLen : fg.ring.length ≤ L ((p, st), fg) ∧ fg.sig.c0.length ≤ L ((p, st), fg) ∧
          (encList encWordLSAGForkEntry st.table).length ≤ L ((p, st), fg) ∧
          (encList encBits p.answers).length ≤ L ((p, st), fg) ∧
          st.count ≤ L ((p, st), fg) ∧ p.chalBits ≤ L ((p, st), fg) := by
        dsimp only [L, E]
        enc_len [encLSAGVerOnePar_apply, encLSAGVerifyRes_apply, encWordLSAGForge_apply,
          encWordLSAGSig_apply]
      obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ := hLen
      have hszTbl := lsagVerifyTableInv_step_sz_le hinv (hp.trans hl1) (hstTbl.trans hl3)
        hl3 hl4 hl5
      simp only [encLSAGVerifyAcc_apply, length_encProd, encBits_apply, encUnary_apply,
        List.length_replicate]
      dsimp only [B] at hszTbl
      omega)).1

private theorem computableInPolyTime_lsagVerifyOneDet (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun ((p, st), fg) =>
        F.lsagVerifyOneDet p.desc p.chalBits p.tagBase p.answers st fg)
      (encProd (encProd (encLSAGVerOnePar F) encLSAGVerifyRes) encWordLSAGForge)
      encLSAGVerifyRes := by
  have _ := F.computableInPolyTime_lsagVerifyOneAcc
  realize_ppt [lsagVerifyOneDet]

/-- Deterministically verify a list of forgeries against `answers`, starting from `(tbl, count)`. -/
@[expose] def lsagVerifyListDet (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (tbl : List WordLSAGForkEntry) (count : ℕ) (sigs : List WordLSAGForge) : LSAGVerifyRes :=
  sigs.foldl (F.lsagVerifyOneDet d m hWord answers) ⟨true, tbl, count⟩

private structure LSAGVerListIn (F : DecodablePrimeOrderGroupFamily) where
  par : LSAGVerOnePar F
  tbl : List WordLSAGForkEntry
  count : ℕ
  sigs : List WordLSAGForge

private enc_structure encLSAGVerListIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGVerListIn F where
  par : (encLSAGVerOnePar F), tbl : (encList encWordLSAGForkEntry),
  count : encUnary, sigs : (encList encWordLSAGForge)

private theorem lsagVerifyListDet_step_inv (F : DecodablePrimeOrderGroupFamily) {C D : ℕ}
    (hpt : ∀ (d : F.Desc) (hWord : List Bool) (fg : WordLSAGForge) (curC : List Bool) (m t : ℕ),
      t < fg.ring.length → curC.length ≤ m + fg.sig.c0.length →
      (F.lsagStepPt d hWord fg curC t).length ≤
        C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
          (d, m, hWord, fg)).length + 1) ^ D)
    (x : LSAGVerListIn F) (pref : List WordLSAGForge) (st : LSAGVerifyRes)
    (fg : WordLSAGForge) (hpre : pref ++ [fg] <+: x.sigs)
    (hinv : lsagVerifyTableInv x.par.answers x.tbl x.count
      (C * (2 * (encLSAGVerListIn F x).length + 3) ^ D)
      (pref.map fun fg => fg.ring.length).sum st.table st.count) :
    let st' := F.lsagVerifyOneDet x.par.desc x.par.chalBits x.par.tagBase x.par.answers st fg
    lsagVerifyTableInv x.par.answers x.tbl x.count
      (C * (2 * (encLSAGVerListIn F x).length + 3) ^ D)
      ((pref ++ [fg]).map fun fg => fg.ring.length).sum st'.table st'.count := by
  let L := (encLSAGVerListIn F x).length
  let B := C * (2 * L + 3) ^ D
  have hfg_le : (encWordLSAGForge fg).length ≤ (encList encWordLSAGForge x.sigs).length :=
    length_le_encList_of_mem encWordLSAGForge (hpre.subset (by simp))
  have hIn1 : (encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
      (x.par.desc, x.par.chalBits, x.par.tagBase, fg)).length ≤ 2 * L := by
    dsimp only [L]; enc_len [encLSAGVerListIn_apply, encLSAGVerOnePar_apply]
  have hB_fg : C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
      (x.par.desc, x.par.chalBits, x.par.tagBase, fg)).length + 1) ^ D ≤ B :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D)
  dsimp only [lsagVerifyOneDet]; split_ifs
  · have hsub := (F.lsagVerifyOneDet_foldl_inv hpt x.par.desc x.par.chalBits x.par.tagBase
      x.par.answers st.table st.count B fg hB_fg _ List.prefix_rfl).2
    rcases hinv with ⟨hi1, hi2, hi3⟩
    rcases hsub with ⟨hs1, hs2, hs3⟩
    simp only [lsagVerifyOneAcc, List.length_range, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton] at hs1 hs2 hs3 ⊢
    refine ⟨hs1.trans (by omega), hs2.trans (by omega), fun e he => ?_⟩
    rcases hs3 e he with hst | ⟨ha, ht, hp⟩
    · exact (hi3 e hst).imp id fun ⟨ha0, ht0, hp0⟩ => ⟨ha0, by omega, hp0⟩
    · exact Or.inr ⟨ha, ht.trans (by omega), hp⟩
  · exact lsagVerifyTableInv_mono (by simp) hinv

private theorem computableInPolyTime_lsagVerifyListDet_struct (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGVerListIn F =>
        F.lsagVerifyListDet x.par.desc x.par.chalBits x.par.tagBase x.par.answers
          x.tbl x.count x.sigs)
      (encLSAGVerListIn F) encLSAGVerifyRes := by
  obtain ⟨C, D, hpt⟩ := F.lsagStepPt_polyBounded
  let L := fun x : LSAGVerListIn F => (encLSAGVerListIn F x).length
  let B := fun x : LSAGVerListIn F => C * (2 * L x + 3) ^ D
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := encLSAGVerOnePar F) (encL := encList encWordLSAGForge)
    (encB := encLSAGVerifyRes) (encA := encWordLSAGForge)
    (par := fun x : LSAGVerListIn F => x.par) (list := fun x : LSAGVerListIn F => x.sigs)
    (init := fun x : LSAGVerListIn F => ⟨true, x.tbl, x.count⟩)
    (step := fun p st fg => F.lsagVerifyOneDet p.desc p.chalBits p.tagBase p.answers st fg)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (F.computableInPolyTime_lsagVerifyOneDet)
    (fun x pref st => lsagVerifyTableInv x.par.answers x.tbl x.count (B x)
      (pref.map fun fg => fg.ring.length).sum st.table st.count)
    (fun _ => ⟨le_rfl, le_rfl, fun _ he => Or.inl he⟩)
    (fun x pref st fg hpre hinv => F.lsagVerifyListDet_step_inv hpt x pref st fg hpre hinv)
    (polyBounded_lsagVerifySz L PolyBounded.self C D 2 6)
    (fun x pref st hpre hinv => by
      have hsum := (List.Sublist.sum_le_sum (hpre.sublist.map _) (fun _ _ => Nat.zero_le _)).trans
        (ringSum_le_encList_forge x.sigs)
      have hstTbl := length_le_length_encList encWordLSAGForkEntry x.tbl
      have hIn : (encList encWordLSAGForge x.sigs).length ≤ L x ∧
          (encList encWordLSAGForkEntry x.tbl).length ≤ L x ∧
          (encList encBits x.par.answers).length ≤ L x ∧ x.count ≤ L x := by
        dsimp only [L]; enc_len [encLSAGVerListIn_apply, encLSAGVerOnePar_apply]
      obtain ⟨hi1, hi2, hi3, hi4⟩ := hIn
      have hszTbl := lsagVerifyTableInv_step_sz_le hinv (hsum.trans hi1) (hstTbl.trans hi2)
        hi2 hi3 hi4
      simp only [encLSAGVerifyRes_apply, length_encProd, encBool_apply, encUnary_apply,
        List.length_replicate, List.length_singleton]
      dsimp only [B] at hszTbl
      omega)).1

@[local fun_prop]
private theorem computableInPolyTime_lsagVerifyListDet_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {m count : α → ℕ} {hWord : α → List Bool}
    {answers : α → List (List Bool)} {tbl : α → List WordLSAGForkEntry}
    {sigs : α → List WordLSAGForge}
    (hd : ComputableInPolyTime d enc F.encDesc) (hm : ComputableInPolyTime m enc encUnary)
    (hh : ComputableInPolyTime hWord enc encBits)
    (ha : ComputableInPolyTime answers enc (encList encBits))
    (ht : ComputableInPolyTime tbl enc (encList encWordLSAGForkEntry))
    (hc : ComputableInPolyTime count enc encUnary)
    (hs : ComputableInPolyTime sigs enc (encList encWordLSAGForge)) :
    ComputableInPolyTime
      (fun x => F.lsagVerifyListDet (d x) (m x) (hWord x) (answers x) (tbl x) (count x) (sigs x))
      enc encLSAGVerifyRes := by
  have harg : ComputableInPolyTime
      (fun x => (⟨⟨d x, m x, hWord x, answers x⟩, tbl x, count x, sigs x⟩ : LSAGVerListIn F))
      enc (encLSAGVerListIn F) := by fun_prop
  have h := F.computableInPolyTime_lsagVerifyListDet_struct.comp harg
  exact h

/-- Single deterministic ring-walk step recording the table tag and challenge at index `t`. -/
@[expose] def lsagWalkStep (F : DecodablePrimeOrderGroupFamily)
    (tbl : List WordLSAGForkEntry) (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (acc : LSAGWalkAcc) (t : ℕ) : LSAGWalkAcc :=
  let x := F.lsagStepPt d hWord fg acc.curC t
  (tbl.find? (fun e => e.point == x)).elim
    ⟨([] : List Bool).take m, 0 :: acc.tagsRev, acc.curC :: acc.csRev⟩
    fun e => ⟨e.ans.take m, e.tag :: acc.tagsRev, acc.curC :: acc.csRev⟩

private structure LSAGWalkIn (F : DecodablePrimeOrderGroupFamily) where
  tbl : List WordLSAGForkEntry
  desc : F.Desc
  chalBits : ℕ
  tagBase : List Bool
  fg : WordLSAGForge

private enc_structure encLSAGWalkIn (F : DecodablePrimeOrderGroupFamily) : LSAGWalkIn F where
  tbl : (encList encWordLSAGForkEntry), desc : F.encDesc, chalBits : encUnary,
  tagBase : encBits, fg : encWordLSAGForge

private theorem computableInPolyTime_lsagWalkStep (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun ((p, acc), t) => F.lsagWalkStep p.tbl p.desc p.chalBits p.tagBase p.fg acc t)
      (encProd (encProd (encLSAGWalkIn F) encLSAGWalkAcc) encUnary) encLSAGWalkAcc := by
  realize_ppt [lsagWalkStep]

/-- Fold `lsagWalkStep` across `0, …, fg.ring.length - 1`. -/
@[expose] def lsagWalkFold (F : DecodablePrimeOrderGroupFamily)
    (tbl : List WordLSAGForkEntry) (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge) :
    LSAGWalkAcc :=
  (List.range fg.ring.length).foldl
    (F.lsagWalkStep tbl d m hWord fg) ⟨fg.sig.c0, [], []⟩

/-- Ordered query tags and challenge words along the ring walk for `fg`. -/
@[expose] def lsagWalkTags (F : DecodablePrimeOrderGroupFamily)
    (tbl : List WordLSAGForkEntry) (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge) :
    List ℕ × List (List Bool) :=
  let acc := F.lsagWalkFold tbl d m hWord fg
  (acc.tagsRev.reverse, acc.csRev.reverse)

private theorem lsagWalkStep_fold_inv (F : DecodablePrimeOrderGroupFamily)
    (x : LSAGWalkIn F) (pref : List ℕ) (acc : LSAGWalkAcc) (t : ℕ)
    (h : acc.curC.length ≤ x.chalBits + x.fg.sig.c0.length ∧
      acc.tagsRev.length ≤ pref.length ∧ acc.csRev.length ≤ pref.length ∧
      (∀ tg ∈ acc.tagsRev, tg ≤ (encList encWordLSAGForkEntry x.tbl).length) ∧
      (∀ c ∈ acc.csRev, c.length ≤ x.chalBits + x.fg.sig.c0.length)) :
    let acc' := F.lsagWalkStep x.tbl x.desc x.chalBits x.tagBase x.fg acc t
    acc'.curC.length ≤ x.chalBits + x.fg.sig.c0.length ∧
      acc'.tagsRev.length ≤ (pref ++ [t]).length ∧ acc'.csRev.length ≤ (pref ++ [t]).length ∧
      (∀ tg ∈ acc'.tagsRev, tg ≤ (encList encWordLSAGForkEntry x.tbl).length) ∧
      (∀ c ∈ acc'.csRev, c.length ≤ x.chalBits + x.fg.sig.c0.length) := by
  rcases h with ⟨hcur, htl, hcl, htg, hcs⟩
  have hmk : ∀ (c : List Bool) (tg : ℕ), tg ≤ (encList encWordLSAGForkEntry x.tbl).length →
      (c.take x.chalBits).length ≤ x.chalBits + x.fg.sig.c0.length ∧
        (tg :: acc.tagsRev).length ≤ (pref ++ [t]).length ∧
        (acc.curC :: acc.csRev).length ≤ (pref ++ [t]).length ∧
        (∀ y ∈ tg :: acc.tagsRev, y ≤ (encList encWordLSAGForkEntry x.tbl).length) ∧
        (∀ y ∈ acc.curC :: acc.csRev, y.length ≤ x.chalBits + x.fg.sig.c0.length) := fun c tg ht =>
    ⟨by simp only [List.length_take]; omega,
     by simp only [List.length_cons, List.length_append]; omega,
     by simp only [List.length_cons, List.length_append]; omega,
     fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ ht) (htg y),
     fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ hcur) (hcs y)⟩
  dsimp only [lsagWalkStep]
  cases hf : x.tbl.find? (fun e => e.point == F.lsagStepPt x.desc x.tagBase x.fg acc.curC t) with
  | none => exact hmk [] 0 (Nat.zero_le _)
  | some e =>
    have htag : e.tag ≤ (encList encWordLSAGForkEntry x.tbl).length := by
      have := length_le_encList_of_mem encWordLSAGForkEntry (List.mem_of_find?_eq_some hf)
      enc_len [encWordLSAGForkEntry_apply] at this
    exact hmk e.ans e.tag htag

private theorem computableInPolyTime_lsagWalkFold_struct (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGWalkIn F => F.lsagWalkFold x.tbl x.desc x.chalBits x.tagBase x.fg)
      (encLSAGWalkIn F) encLSAGWalkAcc := by
  let L := fun x : LSAGWalkIn F => (encLSAGWalkIn F x).length
  have hL : PolyBounded L L := PolyBounded.self
  have hsz : PolyBounded L fun x =>
      4 * (2 * L x) + 1 + 2 * (L x * (2 * L x + 1)) + 1 + L x * (2 * (2 * L x) + 1) + 4 := by
    growth_poly
  exact (ComputableInPolyTime.foldlWith_spec
    (encP := encLSAGWalkIn F) (encL := encList encUnary)
    (encB := encLSAGWalkAcc) (encA := encUnary)
    (par := id) (list := fun x : LSAGWalkIn F => List.range x.fg.ring.length)
    (init := fun x : LSAGWalkIn F => ⟨x.fg.sig.c0, [], []⟩)
    (step := fun p acc t => F.lsagWalkStep p.tbl p.desc p.chalBits p.tagBase p.fg acc t)
    ComputableInPolyTime.id' (by fun_prop) (by fun_prop)
    (F.computableInPolyTime_lsagWalkStep)
    (fun x pref acc => acc.curC.length ≤ x.chalBits + x.fg.sig.c0.length ∧
      acc.tagsRev.length ≤ pref.length ∧ acc.csRev.length ≤ pref.length ∧
      (∀ tg ∈ acc.tagsRev, tg ≤ (encList encWordLSAGForkEntry x.tbl).length) ∧
      (∀ c ∈ acc.csRev, c.length ≤ x.chalBits + x.fg.sig.c0.length))
    (fun _ => ⟨Nat.le_add_left _ _, le_rfl, le_rfl,
      fun _ h => by simp at h, fun _ h => by simp at h⟩)
    (fun x pref acc t _ h => F.lsagWalkStep_fold_inv x pref acc t h)
    hsz fun x pref acc hpre ⟨hcur, htl, hcl, htg, hcs⟩ => by
      have hp : pref.length ≤ x.fg.ring.length := by
        simpa only [List.length_range] using hpre.length_le
      have hring := length_le_length_encList encBits x.fg.ring
      have hLen : x.fg.ring.length ≤ L x ∧ x.fg.sig.c0.length ≤ L x ∧
          x.chalBits ≤ L x ∧ (encList encWordLSAGForkEntry x.tbl).length ≤ L x := by
        dsimp only [L]; enc_len [encLSAGWalkIn_apply, encWordLSAGForge_apply, encWordLSAGSig_apply]
      obtain ⟨hl1, hl2, hl3, hl4⟩ := hLen
      have htags := length_encList_unary_le (htl.trans (hp.trans hl1))
        fun tg h => (htg tg h).trans hl4
      have hcsL := length_encList_le_mul encBits (b := 2 * L x) (hcl.trans (hp.trans hl1))
        fun c hc => by simp only [encBits_apply]; exact (hcs c hc).trans (by omega)
      simp only [encLSAGWalkAcc_apply, length_encProd, encBits_apply]; omega).1

@[local fun_prop]
private theorem computableInPolyTime_lsagWalkTags_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {tbl : α → List WordLSAGForkEntry}
    {d : α → F.Desc} {m : α → ℕ} {hWord : α → List Bool} {fg : α → WordLSAGForge}
    (ht : ComputableInPolyTime tbl enc (encList encWordLSAGForkEntry))
    (hd : ComputableInPolyTime d enc F.encDesc) (hm : ComputableInPolyTime m enc encUnary)
    (hh : ComputableInPolyTime hWord enc encBits)
    (hfg : ComputableInPolyTime fg enc encWordLSAGForge) :
    ComputableInPolyTime (fun x => F.lsagWalkTags (tbl x) (d x) (m x) (hWord x) (fg x))
      enc (encProd (encList encUnary) (encList encBits)) := by
  have harg : ComputableInPolyTime
      (fun x => (⟨tbl x, d x, m x, hWord x, fg x⟩ : LSAGWalkIn F)) enc (encLSAGWalkIn F) := by
    fun_prop
  have hfold' := F.computableInPolyTime_lsagWalkFold_struct.comp harg
  have hfold : ComputableInPolyTime
      (fun x => F.lsagWalkFold (tbl x) (d x) (m x) (hWord x) (fg x)) enc encLSAGWalkAcc := hfold'
  unfold lsagWalkTags
  dsimp only
  fun_prop

/-- Index attaining the maximum tag value in `tags` (earliest tie-breaker, `0` if all zero). -/
@[expose] def lsagArgmaxTag (tags : List ℕ) : ℕ :=
  ((List.range tags.length).foldl
    (fun (best : ℕ × ℕ) (t : ℕ) =>
      let v := tags.getD t 0
      if best.2 < v then (t, v) else best)
    (0, 0)).1

@[local fun_prop]
private theorem computableInPolyTime_lsagArgmaxTag :
    ComputableInPolyTime lsagArgmaxTag (encList encUnary) encUnary := by
  let L := fun tags : List ℕ => (encList encUnary tags).length
  let sz := fun tags : List ℕ => 2 * L tags + 1 + L tags
  have hL : PolyBounded L L := PolyBounded.self
  have hsz : PolyBounded L sz := by
    dsimp only [sz]
    growth_poly
  exact (ComputableInPolyTime.foldlWith_spec
    (encP := encList encUnary) (encL := encList encUnary)
    (encB := encProd encUnary encUnary) (encA := encUnary)
    (par := id) (list := fun tags : List ℕ => List.range tags.length)
    (init := fun _ : List ℕ => (0, 0))
    (step := fun tags (best : ℕ × ℕ) t =>
      let v := tags.getD t 0
      if best.2 < v then (t, v) else best)
    (ComputableInPolyTime.id') (by fun_prop) (ComputableInPolyTime.const (0, 0)) (by realize_ppt)
    (fun tags _ best => best.1 ≤ L tags ∧ best.2 ≤ L tags)
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun tags pref best t hpre ⟨hb1, hb2⟩ => by
      have ht : t < tags.length := List.mem_range.mp (hpre.subset (by simp))
      have htl : tags.length ≤ L tags := length_le_length_encList encUnary tags
      have hv : tags.getD t 0 ≤ L tags := by
        cases hg : tags[t]? with
        | none => simp only [List.getD, hg, Option.getD_none]; exact Nat.zero_le _
        | some v =>
          simp only [List.getD, hg, Option.getD_some]
          simpa only [encUnary_apply, List.length_replicate] using
            length_le_encList_of_mem encUnary (List.mem_of_getElem? hg)
      dsimp only
      split_ifs <;> exact ⟨by omega, by first | exact hv | exact hb2⟩)
    hsz (fun tags _ best _ ⟨hb1, hb2⟩ => by
      dsimp only [sz, L] at hb1 hb2 ⊢; enc_len)).1.fst'

/-- Sum of ring lengths across a list of forgeries to verify. -/
@[expose] def lsagTotalVerifyLen (sigs : List WordLSAGForge) : ℕ :=
  sigs.foldl (fun acc fg => acc + fg.ring.length) 0

/-- `lsagTotalVerifyLen` equals the sum of ring lengths. -/
theorem lsagTotalVerifyLen_eq_sum (sigs : List WordLSAGForge) :
    lsagTotalVerifyLen sigs = (sigs.map fun fg => fg.ring.length).sum := by
  have hgen : ∀ init, sigs.foldl (fun acc fg => acc + fg.ring.length) init =
      init + (sigs.map fun fg => fg.ring.length).sum := by
    induction sigs with
    | nil => intro init; simp
    | cons fg rest ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  exact (hgen 0).trans (Nat.zero_add _)

@[local fun_prop]
private theorem computableInPolyTime_lsagTotalVerifyLen :
    ComputableInPolyTime lsagTotalVerifyLen (encList encWordLSAGForge) encUnary := by
  let sz := fun sigs : List WordLSAGForge => (encList encWordLSAGForge sigs).length
  exact (ComputableInPolyTime.foldlWith_spec
    (encP := encUnit) (encL := encList encWordLSAGForge) (encB := encUnary)
    (encA := encWordLSAGForge)
    (par := fun _ : List WordLSAGForge => ()) (list := id)
    (init := fun _ : List WordLSAGForge => 0) (step := fun _ acc fg => acc + fg.ring.length)
    (ComputableInPolyTime.const ()) ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
    (by fun_prop)
    (fun _ pref acc => acc ≤ (pref.map fun fg => fg.ring.length).sum)
    (fun _ => Nat.zero_le _)
    (fun _ pref acc fg _ hacc => by
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]; omega)
    PolyBounded.self fun sigs pref acc hpre hacc => by
      simpa only [encUnary_apply, List.length_replicate] using
        hacc.trans ((List.Sublist.sum_le_sum (hpre.sublist.map _)
          (fun _ _ => Nat.zero_le _)).trans (ringSum_le_encList_forge sigs))).1

@[local fun_prop]
private theorem computableInPolyTime_lsagValidCorruptPairs_comp
    {F : DecodablePrimeOrderGroupFamily} {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pairs : α → List (List Bool × List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime pairs enc (encList (encProd encBits encBits))) :
    ComputableInPolyTime (fun x => F.lsagValidCorruptPairs (d x) (pairs x)) enc encBool := by
  realize_ppt [lsagValidCorruptPairs]

/-- Decode raw adversary output and select the verification list and target forgery. -/
@[expose] def lsagSelectTarget (F : DecodablePrimeOrderGroupFamily) (isLink : Bool)
    (ctx : WordLSAGForkContext F) (rawOut : List Bool) (st : WordLSAGForkState) :
    LSAGTargetSelection :=
  if isLink then
    let out := decoderWordLSAGLinkOut.decode rawOut
    let corruptPks := out.corruptKeys.map Prod.fst
    let usedPks := out.sigs.flatMap WordLSAGForge.ring
    let knownKI :=
      ((out.corruptKeys.filter fun p => usedPks.contains p.1).map fun p =>
        F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
      ((st.signedHonestKeys.filter usedPks.contains).map fun pk =>
        F.smul (ctx.desc, ctx.beta, pk))
    let tOpt := out.sigs.find? fun fg => !knownKI.contains fg.sig.keyImage
    let preOk := (rawOut == encWordLSAGLinkOut out) &&
      F.lsagValidCorruptPairs ctx.desc out.corruptKeys &&
      out.sigs.all (fun fg => fg.ring.all fun pk =>
        ctx.pkList.contains pk || corruptPks.contains pk) &&
      tOpt.elim false (fun _ => true)
    ⟨preOk, out.sigs, tOpt.elim ⟨[], [], ⟨[], [], []⟩⟩ id⟩
  else
    let fg := decoderWordLSAGForge.decode rawOut
    let preOk := (rawOut == encWordLSAGForge fg) &&
      fg.ring.all (fun pk => ctx.pkList.contains pk) &&
      !st.signedPairs.contains (fg.ring, fg.msg)
    ⟨preOk, [fg], fg⟩

private theorem computableInPolyTime_lsagSelectTarget_comp
    {F : DecodablePrimeOrderGroupFamily} (isLink : Bool) {α : Type} {enc : α ↪ List Bool}
    {ctx : α → WordLSAGForkContext F} {rawOut : α → List Bool} {st : α → WordLSAGForkState}
    (hc : ComputableInPolyTime ctx enc (encWordLSAGForkContext F))
    (hr : ComputableInPolyTime rawOut enc encBits)
    (hs : ComputableInPolyTime st enc encWordLSAGForkState) :
    ComputableInPolyTime (fun x => F.lsagSelectTarget isLink (ctx x) (rawOut x) (st x))
      enc encLSAGTargetSelection := by
  cases isLink <;> realize_ppt [lsagSelectTarget]

/-- Run target selection, deterministic verification, and the ring-walk tag recorder. -/
@[expose] def lsagFinWalk (F : DecodablePrimeOrderGroupFamily) (isLink : Bool)
    (input : WordLSAGForkPassInput F) (runOut : List Bool × WordLSAGForkState) : LSAGFinWalkOut :=
  let (rawOut, st) := runOut
  let sel := F.lsagSelectTarget isLink input.ctx rawOut st
  let ver := F.lsagVerifyListDet input.ctx.desc input.ctx.chalBits
    input.ctx.tagBase input.banks.answers st.table st.hashCount sel.verifySigs
  let (tags, cs) := F.lsagWalkTags ver.table input.ctx.desc input.ctx.chalBits
    input.ctx.tagBase sel.target
  ⟨sel, ver, tags, cs⟩

@[local fun_prop]
private theorem computableInPolyTime_lsagFinWalk_comp
    {F : DecodablePrimeOrderGroupFamily} (isLink : Bool) {α : Type} {enc : α ↪ List Bool}
    {input : α → WordLSAGForkPassInput F} {runOut : α → List Bool × WordLSAGForkState}
    (hi : ComputableInPolyTime input enc (encWordLSAGForkPassInput F))
    (hr : ComputableInPolyTime runOut enc (encProd encBits encWordLSAGForkState)) :
    ComputableInPolyTime (fun x => F.lsagFinWalk isLink (input x) (runOut x))
      enc encLSAGFinWalkOut := by
  have hsel := F.computableInPolyTime_lsagSelectTarget_comp isLink
    (by fun_prop : ComputableInPolyTime (fun x => (input x).ctx) enc (encWordLSAGForkContext F))
    hr.fst' hr.snd'
  have hver : ComputableInPolyTime
      (fun x => F.lsagVerifyListDet (input x).ctx.desc (input x).ctx.chalBits
        (input x).ctx.tagBase (input x).banks.answers (runOut x).2.table
        (runOut x).2.hashCount
        (F.lsagSelectTarget isLink (input x).ctx (runOut x).1 (runOut x).2).verifySigs)
      enc encLSAGVerifyRes := by fun_prop
  unfold lsagFinWalk
  dsimp only
  fun_prop

/-- Post-process one replay run into a `WordLSAGForkOut` for two-pass DL extraction. -/
@[expose] def lsagGenericForkFinish (F : DecodablePrimeOrderGroupFamily) (isLink : Bool)
    (input : WordLSAGForkPassInput F) (runOut : List Bool × WordLSAGForkState) :
    WordLSAGForkOut :=
  let fw := F.lsagFinWalk isLink input runOut
  let kStar := lsagArgmaxTag fw.tags
  let maxTag := fw.tags.getD kStar 0
  let nextIdx := (kStar + 1) % fw.sel.target.ring.length
  let qNextTag := fw.tags.getD nextIdx 0
  if fw.sel.preOk && decide (0 < fw.sel.target.ring.length) &&
      decide (lsagTotalVerifyLen fw.sel.verifySigs ≤ input.ctx.maxVerify) && fw.ver.ok &&
      decide (kStar == input.ctx.kStarGuess) && decide (0 < maxTag) &&
      decide (0 < qNextTag) && decide (qNextTag - 1 == input.ctx.qNextGuess) &&
      decide (maxTag ≤ input.banks.answers.length) then
    ⟨maxTag, fw.sel.target.ring.getD nextIdx [], fw.sel.target.sig.keyImage,
      fw.sel.target.sig.resp.getD nextIdx [], fw.cs.getD nextIdx []⟩
  else
    ⟨0, [], [], [], []⟩

private theorem computableInPolyTime_lsagGenericForkFinish (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) :
    ComputableInPolyTime (fun (input, runOut) => F.lsagGenericForkFinish isLink input runOut)
      (encProd (encWordLSAGForkPassInput F) (encProd encBits encWordLSAGForkState))
      encWordLSAGForkOut := by
  realize_ppt [lsagGenericForkFinish]

/-- One complete native forking pass: replay under `lsagForkStep` followed by post-processing. -/
@[expose] noncomputable def lsagGenericForkPass (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c d pubC pubD : ℕ)
    (input : WordLSAGForkPassInput F) : ProbComp WordLSAGForkOut :=
  F.lsagGenericForkFinish isLink input <$> F.lsagForkRun machine c d pubC pubD input

/-- `lsagGenericForkPass` is uniform strict PPT on encoded fork-pass inputs. -/
theorem isPPTOn_lsagGenericForkPass (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c d pubC pubD : ℕ) :
    IsPPTOn (encWordLSAGForkPassInput F) encWordLSAGForkOut
      (F.lsagGenericForkPass isLink machine c d pubC pubD) :=
  (F.isPPTOn_lsagForkRun machine c d pubC pubD).map_with
    (F.computableInPolyTime_lsagGenericForkFinish isLink)

/-- Extract the discrete-logarithm witness word from two forked `WordLSAGForkOut` passes. -/
@[expose] def lsagForkOutput {F : DecodablePrimeOrderGroupFamily}
    (d : F.Desc) (first second : WordLSAGForkOut) : List Bool :=
  if 0 < first.forkCode ∧ second.forkCode = first.forkCode ∧ first.cNext ≠ second.cNext then
    (PrimeOrderGroupFamily.extractNat (F.order d) (ofBits first.cNext) (ofBits second.sTarget)
      (ofBits second.cNext) (ofBits first.sTarget)).bits
  else
    []

/-- Compositional polynomial-time bridge for `lsagForkOutput`. -/
@[scoped fun_prop]
theorem computableInPolyTime_lsagForkOutput_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {f1 f2 : α → WordLSAGForkOut}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (h1 : ComputableInPolyTime f1 enc encWordLSAGForkOut)
    (h2 : ComputableInPolyTime f2 enc encWordLSAGForkOut) :
    ComputableInPolyTime (fun x => F.lsagForkOutput (d x) (f1 x) (f2 x)) enc encBits := by
  have hextract : ComputableInPolyTime (fun x => PrimeOrderGroupFamily.extractNat (F.order (d x))
      (ofBits (f1 x).cNext) (ofBits (f2 x).sTarget) (ofBits (f2 x).cNext) (ofBits (f1 x).sTarget))
      enc encNat :=
    PrimeOrderGroupFamily.computableInPolyTime_extractNat hd
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun x => decide (0 < (f1 x).forkCode ∧ (f2 x).forkCode = (f1 x).forkCode ∧
        (f1 x).cNext ≠ (f2 x).cNext)) enc encBool :=
    ComputableInPolyTime.decide_and (by fun_prop)
      (ComputableInPolyTime.decide_and
        ((by fun_prop : ComputableInPolyTime (fun x => (f2 x).forkCode) enc encUnary).decide_eq'
          (by fun_prop))
        ((by fun_prop : ComputableInPolyTime (fun x => (f1 x).cNext) enc encBits).decide_ne
          (by fun_prop)))
  unfold lsagForkOutput
  exact ComputableInPolyTime.ite_decide hcond
    (ComputableInPolyTime.natBits.comp hextract) (ComputableInPolyTime.const [])

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
