/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkProg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Zero-Tag Invariant and Pointwise Discrete-Logarithm Extraction for Word-Level LSAG

This module proves the zero-tag invariant (`LSAGZeroTagInv`, `lsagDetRun_zeroTagInv`), shows that
the selected forgery's maximum tag is strictly positive (`lsag_entry_tag_pos_of_sel`), unpacks
forked runs (`lsagForkProg_onTapes_spec`), and proves pointwise two-equation discrete-logarithm
extraction (`lsag_extractNat_of_onTapes`).

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.LSAGZeroTagInv`: invariant that tag-`0` table
  entries only record key images of honest keys already queried to `Sign`.

## Main results

* `lsagDetRun_zeroTagInv`: deterministic replay preserves `LSAGZeroTagInv`.
* `lsag_entry_tag_pos_of_sel`: the selected target signature contains a fresh external `Hash`
  entry with positive tag.
* `lsagForkProg_onTapes_spec`, `lsag_extractNat_of_onTapes`: pointwise discrete-logarithm witness
  extraction on any forked pair of answer tapes.
-/

public section

namespace Cslib.Crypto

open scoped NNReal ENNReal
open Cslib.Encoding Cslib.Probability
open _root_.Turing.MultiTapeTM (ComputableInPolyTime Decoder encUnary ofBits)

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Zero-tag invariant and two-equation discrete-logarithm extraction -/

/-- Every tag-`0` entry in `st.table` was programmed by a simulated `Sign` query in `st`. -/
@[expose] def LSAGZeroTagInv (ctx : WordLSAGForkContext F) (st : WordLSAGForkState) : Prop :=
  ∀ e ∈ st.table, e.tag = 0 →
    ∃ ring msg pk lhs rhs,
      (ring, msg) ∈ st.signedPairs ∧ pk ∈ st.signedHonestKeys ∧
      e.point = lsagHashPointWord ring (F.smul (ctx.desc, ctx.beta, pk)) msg lhs rhs

private theorem lsagInsertForkTable_zeroTagInv (ctx : WordLSAGForkContext F)
    (entries : List (List Bool × List Bool)) (tbl : List WordLSAGForkEntry)
    (pairs : List (List (List Bool) × List Bool)) (keys : List (List Bool))
    (hold : ∀ e ∈ tbl, e.tag = 0 →
      ∃ ring msg pk lhs rhs, (ring, msg) ∈ pairs ∧ pk ∈ keys ∧
      e.point = lsagHashPointWord ring (F.smul (ctx.desc, ctx.beta, pk)) msg lhs rhs)
    (hnew : ∀ kv ∈ entries,
      ∃ ring msg pk lhs rhs, (ring, msg) ∈ pairs ∧ pk ∈ keys ∧
      kv.1 = lsagHashPointWord ring (F.smul (ctx.desc, ctx.beta, pk)) msg lhs rhs) :
    ∀ e ∈ lsagInsertForkTable entries tbl, e.tag = 0 →
      ∃ ring msg pk lhs rhs, (ring, msg) ∈ pairs ∧ pk ∈ keys ∧
      e.point = lsagHashPointWord ring (F.smul (ctx.desc, ctx.beta, pk)) msg lhs rhs := by
  induction entries generalizing tbl with
  | nil => exact hold
  | cons kv rest ih =>
    apply ih
    · intro e he hz
      dsimp only [lsagInsertForkEntry] at he
      split_ifs at he
      · exact hold e he hz
      · rcases List.mem_cons.mp he with rfl | heOld
        · exact hnew kv List.mem_cons_self
        · exact hold e heOld hz
    · exact fun x hx => hnew x (List.mem_cons_of_mem _ hx)

private theorem lsagForkStep_zeroTagInv (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
    (q : Bool × List Bool) {st : WordLSAGForkState} (hinv : F.LSAGZeroTagInv ctx st) :
    F.LSAGZeroTagInv ctx (F.lsagForkStep ctx banks q st).2 := by
  rcases q with ⟨_ | _, word⟩
  · simp only [lsagForkStep, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · refine F.lsagInsertForkTable_zeroTagInv ctx _ _ _ _ ?_ ?_
      · intro e he hz
        obtain ⟨r, m, p, l, rh, hr, hp, hpt⟩ := hinv e he hz
        exact ⟨r, m, p, l, rh, List.mem_cons_of_mem _ hr, List.mem_cons_of_mem _ hp, hpt⟩
      · intro kv hkv
        dsimp only [lsagIdealEntries] at hkv
        rcases List.mem_map.mp hkv with ⟨t, _, rfl⟩
        exact ⟨_, _, _, _, _, List.mem_cons_self, List.mem_cons_self, rfl⟩
    · exact hinv
    · exact hinv
  · simp only [lsagForkStep, ↓reduceIte]
    cases st.table.find? (fun e => e.point == word) with
    | some _ => exact hinv
    | none =>
      cases banks.answers[st.hashCount]? with
      | none => exact hinv
      | some ans =>
        intro e he hz
        rcases List.mem_cons.mp he with rfl | heOld
        · simp at hz
        · exact hinv e heOld hz

/-- `lsagDetRun` preserves `LSAGZeroTagInv`. -/
theorem lsagDetRun_zeroTagInv (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks) {α : Type}
    (prog : OracleComp (fun _ : Bool × List Bool => List Bool) α) (st : WordLSAGForkState)
    (hinv : F.LSAGZeroTagInv ctx st) :
    F.LSAGZeroTagInv ctx (F.lsagDetRun ctx banks prog st).2 := by
  induction prog generalizing st with
  | pure a => exact hinv
  | liftBind q cont ih => exact ih _ _ (F.lsagForkStep_zeroTagInv ctx banks q hinv)

private theorem lsagVerifyStepDet_zeroTag_mem (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (answers : List (List Bool)) (fg : WordLSAGForge) (acc : LSAGVerifyAcc) (t : ℕ)
    {e : WordLSAGForkEntry}
    (he : e ∈ (F.lsagVerifyStepDet d m hWord fg answers acc t).tbl) (hz : e.tag = 0) :
    e ∈ acc.tbl := by
  dsimp only [lsagVerifyStepDet] at he
  cases hlu : acc.tbl.find? (fun y => y.point == F.lsagStepPt d hWord fg acc.curC t) with
  | some _ => simpa only [hlu, Option.elim_some] using he
  | none =>
    cases hans : answers[acc.count]? with
    | none => simpa only [hlu, hans, Option.elim_none] using he
    | some _ =>
      simp only [hlu, hans, Option.elim_none, Option.elim_some, List.mem_cons] at he
      rcases he with rfl | heOld
      · simp at hz
      · exact heOld

private theorem lsagVerifyListDet_zeroTag_mem (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (answers : List (List Bool)) (sigs : List WordLSAGForge)
    (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ) {e : WordLSAGForkEntry}
    (he : e ∈ (F.lsagVerifyListDet d m hWord answers tbl0 cnt0 sigs).table) (hz : e.tag = 0) :
    e ∈ tbl0 := by
  have hfold : ∀ (xs : List WordLSAGForge) (st : LSAGVerifyRes),
      e ∈ (xs.foldl (F.lsagVerifyOneDet d m hWord answers) st).table → e ∈ st.table := by
    intro xs
    induction xs with
    | nil => intro st h; exact h
    | cons fg rest ih =>
      intro st h
      have h1 := ih _ h
      dsimp only [lsagVerifyOneDet] at h1
      split_ifs at h1
      · suffices ∀ (ys : List ℕ) (a : LSAGVerifyAcc),
            e ∈ (ys.foldl (F.lsagVerifyStepDet d m hWord fg answers) a).tbl → e ∈ a.tbl from
          this (List.range fg.ring.length) ⟨fg.sig.c0, st.table, st.count⟩ h1
        intro ys
        induction ys with
        | nil => intro a ha; exact ha
        | cons k ks ihk =>
          intro a ha
          exact F.lsagVerifyStepDet_zeroTag_mem d m hWord answers fg a k (ihk _ ha) hz
      · exact h1
  exact hfold sigs ⟨true, tbl0, cnt0⟩ he

/-- Every table entry visited on the selected target forgery's walk has a strictly positive tag. -/
theorem lsag_entry_tag_pos_of_sel (isLink : Bool) (ctx : WordLSAGForkContext F)
    (rawOut : List Bool) (st : WordLSAGForkState) (hinv : F.LSAGZeroTagInv ctx st)
    (answers : List (List Bool))
    (hsel : (F.lsagSelectTarget isLink ctx rawOut st).preOk = true)
    {e : WordLSAGForkEntry}
    (he : e ∈ (F.lsagVerifyListDet ctx.desc ctx.chalBits ctx.tagBase answers
      st.table st.hashCount (F.lsagSelectTarget isLink ctx rawOut st).verifySigs).table)
    {curC : List Bool} {t : ℕ}
    (hpt : e.point = F.lsagStepPt ctx.desc ctx.tagBase
      (F.lsagSelectTarget isLink ctx rawOut st).target curC t) :
    0 < e.tag := by
  by_contra hnpos
  have hz : e.tag = 0 := Nat.eq_zero_of_not_pos hnpos
  have heSt : e ∈ st.table := F.lsagVerifyListDet_zeroTag_mem ctx.desc ctx.chalBits ctx.tagBase
    answers _ st.table st.hashCount he hz
  obtain ⟨reqRing, reqMsg, reqPk, lhs, rhs, hpair, hpk, heq⟩ := hinv e heSt hz
  rw [hpt, lsagStepPt, lsagHashPointWord, lsagHashPointWord] at heq
  have hinj := encWordLSAGHashQuery.injective heq
  have hringEq := congrArg WordLSAGHashQuery.ring hinj
  have hkiEq := congrArg WordLSAGHashQuery.keyImage hinj
  have hmsgEq := congrArg WordLSAGHashQuery.msg hinj
  dsimp only at hringEq hkiEq hmsgEq
  cases isLink
  · simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte] at hringEq hmsgEq
    simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true'] at hsel
    have hmem : st.signedPairs.contains (reqRing, reqMsg) = true := List.contains_iff_mem.mpr hpair
    rw [hringEq, hmsgEq, hmem] at hsel
    exact Bool.false_ne_true hsel.2.symm
  · obtain ⟨tfg, _, _, _, hselTfg, hnot, _⟩ := F.lsagSelectTarget_link_spec ctx rawOut st hsel
    have hmemKi : F.smul (ctx.desc, ctx.beta, reqPk) ∈
        ((decoderWordLSAGLinkOut.decode rawOut).corruptKeys.map fun p =>
          F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
        (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨reqPk, hpk, rfl⟩)
    rw [hselTfg] at hkiEq; rw [hkiEq, List.contains_iff_mem.mpr hmemKi] at hnot
    exact Bool.false_ne_true hnot.symm

private theorem lsag_extractNat_from_eq (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (h pkElem IElem : F.Carrier d) (c1 c2 s1 s2 : List Bool)
    (hc1 : c1.length = m) (hc2 : c2.length = m) (hne : c1 ≠ c2)
    (heq : F.lsagStepCommitWord d (F.encode d h) (F.encode d IElem) (F.encode d pkElem) s1 c1 =
      F.lsagStepCommitWord d (F.encode d h) (F.encode d IElem) (F.encode d pkElem) s2 c2) :
    let skExt := PrimeOrderGroupFamily.extractNat (F.order d)
      (ofBits c1) (ofBits s2) (ofBits c2) (ofBits s1)
    (skExt : ZMod (F.order d)) • F.generator d = pkElem ∧
      (skExt : ZMod (F.order d)) • h = IElem := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hlt1 : ofBits c1 < F.order d :=
    lt_of_lt_of_le (hc1 ▸ _root_.Turing.MultiTapeTM.ofBits_lt_two_pow c1) hm
  have hlt2 : ofBits c2 < F.order d :=
    lt_of_lt_of_le (hc2 ▸ _root_.Turing.MultiTapeTM.ofBits_lt_two_pow c2) hm
  have hcZ : ((ofBits c1 : ℕ) : ZMod (F.order d)) ≠ ((ofBits c2 : ℕ) : ZMod (F.order d)) := by
    intro hcast
    apply hne (_root_.Turing.MultiTapeTM.ofBits_injective_of_length_eq (hc1.trans hc2.symm) ?_)
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  simp only [lsagStepCommitWord, F.smul_encode, F.add_encode, Prod.mk.injEq] at heq
  have hextract : ∀ {A B : F.Carrier d},
      (ofBits s1 : ZMod (F.order d)) • A + (ofBits c1 : ZMod (F.order d)) • B =
        (ofBits s2 : ZMod (F.order d)) • A + (ofBits c2 : ZMod (F.order d)) • B →
      (PrimeOrderGroupFamily.extractNat (F.order d)
        (ofBits c1) (ofBits s2) (ofBits c2) (ofBits s1) : ZMod (F.order d)) • A = B := by
    intro A B hAB
    have hdiff : ((ofBits c1 : ZMod (F.order d)) - (ofBits c2 : ZMod (F.order d))) • B =
        ((ofBits s2 : ZMod (F.order d)) - (ofBits s1 : ZMod (F.order d))) • A := by
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add,
        add_comm ((ofBits c1 : ZMod (F.order d)) • B) _]
      exact hAB
    calc (PrimeOrderGroupFamily.extractNat (F.order d)
          (ofBits c1) (ofBits s2) (ofBits c2) (ofBits s1) : ZMod (F.order d)) • A
        = (((ofBits c1 : ZMod (F.order d)) - (ofBits c2 : ZMod (F.order d)))⁻¹ *
            ((ofBits s2 : ZMod (F.order d)) - (ofBits s1 : ZMod (F.order d)))) • A := by
          rw [PrimeOrderGroupFamily.extractNat_cast hcZ]
      _ = ((ofBits c1 : ZMod (F.order d)) - (ofBits c2 : ZMod (F.order d)))⁻¹ •
            (((ofBits c1 : ZMod (F.order d)) - (ofBits c2 : ZMod (F.order d))) • B) := by
          rw [mul_smul, hdiff]
      _ = B := by rw [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcZ), one_smul]
  exact ⟨hextract (F.encode_injective d heq.1), hextract (F.encode_injective d heq.2)⟩

private theorem lsag_pkTarget_mem_pkList_of_sel (isLink : Bool) (ctx : WordLSAGForkContext F)
    (rawOut : List Bool) (st : WordLSAGForkState)
    (hsel : (F.lsagSelectTarget isLink ctx rawOut st).preOk = true)
    (htb : ctx.tagBase = F.encode ctx.desc (ctx.beta • F.generator ctx.desc))
    {nextIdx : ℕ} (hnext : nextIdx < (F.lsagSelectTarget isLink ctx rawOut st).target.ring.length)
    {skExt : ℕ}
    (hpkEq : F.encode ctx.desc ((skExt : ZMod (F.order ctx.desc)) • F.generator ctx.desc) =
      (F.lsagSelectTarget isLink ctx rawOut st).target.ring.getD nextIdx [])
    (hkiEq : F.encode ctx.desc
        ((skExt : ZMod (F.order ctx.desc)) • (ctx.beta • F.generator ctx.desc)) =
      (F.lsagSelectTarget isLink ctx rawOut st).target.sig.keyImage) :
    (F.lsagSelectTarget isLink ctx rawOut st).target.ring.getD nextIdx [] ∈ ctx.pkList := by
  have hget : (F.lsagSelectTarget isLink ctx rawOut st).target.ring.getD nextIdx [] ∈
      (F.lsagSelectTarget isLink ctx rawOut st).target.ring := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnext]; exact List.getElem_mem hnext
  cases isLink
  · simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      List.all_eq_true, List.contains_iff_mem] at hsel
    exact hsel.1.2 _ hget
  · obtain ⟨tfg, htfgMem, _, _, hselTfg, hnot, hvalidPairs, hrings⟩ :=
      F.lsagSelectTarget_link_spec ctx rawOut st hsel
    rcases hrings tfg htfgMem _ (hselTfg ▸ hget) with hpkList | ⟨skWord, hpairMem⟩
    · exact hselTfg ▸ hpkList
    · have hvalid := List.all_eq_true.mp hvalidPairs (tfg.ring.getD nextIdx [], skWord) hpairMem
      simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
      have hpkSM := hvalid.2
      have hpkTfg := hpkEq.symm
      rw [hselTfg] at hpkTfg
      rw [F.smul_encode, hpkTfg] at hpkSM
      have hskEq := F.smul_generator_injective ctx.desc (F.encode_injective ctx.desc hpkSM)
      have hkiIn : tfg.sig.keyImage ∈
          ((decoderWordLSAGLinkOut.decode rawOut).corruptKeys.map fun p =>
            F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
          (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)) := by
        refine List.mem_append_left _ (List.mem_map.mpr
          ⟨(tfg.ring.getD nextIdx [], skWord), hpairMem, ?_⟩)
        have hkiTfg := hkiEq
        rw [hselTfg] at hkiTfg
        rw [htb, F.smul_encode, ← hskEq, hkiTfg]
      rw [List.contains_iff_mem.mpr hkiIn] at hnot
      exact absurd hnot.symm Bool.false_ne_true

private theorem lsag_fork_cNext_eq (d : F.Desc) {m Q_fork : ℕ} (hWord : List Bool)
    (ansVec : Fin Q_fork → BitString m) (tbl0 verTbl : List WordLSAGForkEntry)
    (cnt0 verCnt : ℕ) (sigs : List WordLSAGForge) (fg : WordLSAGForge)
    (queries : List (List Bool)) (j : Fin Q_fork)
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) verTbl verCnt)
    (hverOk : (F.lsagVerifyListDet d m hWord
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) tbl0 cnt0 sigs).ok = true)
    (hverTbl : (F.lsagVerifyListDet d m hWord
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) tbl0 cnt0 sigs).table = verTbl)
    (hfg : fg ∈ sigs) (hlen : cnt0 + lsagTotalVerifyLen sigs ≤ Q_fork)
    (hpos : 0 < fg.ring.length)
    (hmax : ((F.lsagWalkTags verTbl d m hWord fg).1.getD
      (lsagArgmaxTag (F.lsagWalkTags verTbl d m hWord fg).1) 0) = j.val + 1) :
    (F.lsagWalkTags verTbl d m hWord fg).2.getD
      ((lsagArgmaxTag (F.lsagWalkTags verTbl d m hWord fg).1 + 1) % fg.ring.length) [] =
      List.ofFn (ansVec j) := by
  obtain ⟨_, htl, _, hwalk⟩ := F.lsagVerifyListDet_mem_spec d m hWord _ sigs tbl0 cnt0
    (by simpa [List.length_ofFn] using hlen) hverOk hfg
  simp only [hverTbl] at htl hwalk
  have hklt : lsagArgmaxTag (F.lsagWalkTags verTbl d m hWord fg).1 < fg.ring.length :=
    htl ▸ lsagArgmaxTag_lt (by simpa [htl] using hpos)
  obtain ⟨eMax, heMaxF, heMaxTag, heMaxNext⟩ := hwalk _ hklt
  have htagPos : 0 < eMax.tag := by rw [← heMaxTag, hmax]; exact Nat.succ_pos _
  have hans := (hspec.2.2 eMax (List.mem_of_find?_eq_some heMaxF) htagPos).2.2.2
  have heqTag : eMax.tag - 1 = j.val := by rw [← heMaxTag, hmax, Nat.add_sub_cancel]
  rw [heqTag, List.getElem?_ofFn, dite_eq_left j.isLt] at hans
  rw [← Option.some.inj hans] at heMaxNext
  rw [heMaxNext, List.take_of_length_le (by simp)]

private theorem lsag_fork_pt_of_run (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ans : Fin Q_fork → BitString m) (j : Fin Q_fork)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hq : Q_adv + maxVerify ≤ Q_fork)
    (hout : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s)
      (List.ofFn ans)).1.1 = some j.val) :
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let det := F.lsagSeedDetRun M n maxVerify s ans
    let sel := F.lsagSelectTarget isLink ctx det.1 det.2
    let ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase (List.ofFn fun i => List.ofFn (ans i))
      det.2.table det.2.hashCount sel.verifySigs
    let wc := F.lsagWalkTags ver.table ctx.desc m ctx.tagBase sel.target
    let nextIdx := (s.kStarGuess + 1) % sel.target.ring.length
    ∃ e : WordLSAGForkEntry,
      sel.preOk = true ∧ 0 < sel.target.ring.length ∧
      F.lsagVerifyFormat ctx.desc m ctx.tagBase sel.target.ring sel.target.sig = true ∧
      wc.2.getD nextIdx [] = List.ofFn (ans j) ∧
      e.point = F.lsagStepPt ctx.desc ctx.tagBase sel.target (List.ofFn (ans j)) nextIdx ∧
      (OracleComp.runWithAnswers (fun _ : Fin m => false)
        (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s)
        (List.ofFn ans)).2[s.qNextGuess]? = some e.point := by
  have hp := (F.lsagTypedForkProg_runWithAnswers isLink M n m ringSize Q_adv maxVerify Q_fork
    s ans hadv hq).1 j.val hout
  set ctx := F.lsagTypedSeedCtx n maxVerify s
  set det := F.lsagSeedDetRun M n maxVerify s ans
  set sel := F.lsagSelectTarget isLink ctx det.1 det.2
  set ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase _ det.2.table det.2.hashCount sel.verifySigs
  have hcnt : det.2.hashCount ≤ Q_adv := F.lsag_fork_detRun_hashCnt_le M n maxVerify s ans hadv
    (by omega)
  have hmv : lsagTotalVerifyLen sel.verifySigs ≤ maxVerify := hp.totalVerify_le
  obtain ⟨hfmt, _, _, hwalk⟩ := F.lsagVerifyListDet_mem_spec ctx.desc m ctx.tagBase _ sel.verifySigs
    det.2.table det.2.hashCount (by simp [List.length_ofFn]; omega) hp.ver_ok
    (F.lsagSelectTarget_mem _ _ _ _ hp.preOk)
  have hc := F.lsag_fork_cNext_eq ctx.desc ctx.tagBase ans det.2.table ver.table det.2.hashCount
    ver.count sel.verifySigs sel.target _ j hp.tableSpec hp.ver_ok rfl
    (F.lsagSelectTarget_mem _ _ _ _ hp.preOk) (by omega) hp.ring_pos hp.maxTag_eq
  have hk := hp.kStar_eq
  have hqnPos := hp.qNext_pos
  have hqnG := hp.qNext_eq
  dsimp only [ver, sel, det, ctx, lsagTypedSeedCtx] at hc hk hqnPos hqnG
  rw [hk] at hc hqnPos hqnG
  obtain ⟨e, heF, heTag, _⟩ := hwalk ((s.kStarGuess + 1) % sel.target.ring.length)
    (Nat.mod_lt _ hp.ring_pos)
  have hqIdx := (hp.tableSpec.2.2 e (List.mem_of_find?_eq_some heF) (heTag ▸ hqnPos)).2.2.1
  dsimp only [ver, sel, det, ctx, lsagTypedSeedCtx] at heTag
  rw [← heTag, hqnG] at hqIdx
  have hfind := List.find?_some heF
  simp only [beq_iff_eq] at hfind
  refine ⟨e, hp.preOk, hp.ring_pos, hfmt, hc, ?_, hqIdx⟩
  rw [hfind]
  dsimp only [ver, sel, det, ctx, lsagTypedSeedCtx]
  rw [hc]

private theorem lsag_fork_pt_eq_of_take (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv maxVerify Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ans1 ans2 : Fin Q_fork → BitString m) (j : Fin Q_fork)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hq : Q_adv + maxVerify ≤ Q_fork)
    (hout1 : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s) (List.ofFn ans1)).1.1 =
      some j.val)
    (hout2 : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s) (List.ofFn ans2)).1.1 =
      some j.val)
    (htake : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s)
      (List.ofFn ans1)).2.take (j.val + 1) =
      (OracleComp.runWithAnswers (fun _ : Fin m => false)
        (F.lsagTypedForkProg isLink M n m ringSize Q_adv maxVerify s)
        (List.ofFn ans2)).2.take (j.val + 1)) :
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let det1 := F.lsagSeedDetRun M n maxVerify s ans1
    let det2 := F.lsagSeedDetRun M n maxVerify s ans2
    let sel1 := F.lsagSelectTarget isLink ctx det1.1 det1.2
    let sel2 := F.lsagSelectTarget isLink ctx det2.1 det2.2
    let ver1 := F.lsagVerifyListDet ctx.desc m ctx.tagBase (List.ofFn fun i => List.ofFn (ans1 i))
      det1.2.table det1.2.hashCount sel1.verifySigs
    let ver2 := F.lsagVerifyListDet ctx.desc m ctx.tagBase (List.ofFn fun i => List.ofFn (ans2 i))
      det2.2.table det2.2.hashCount sel2.verifySigs
    let nextIdx1 := (s.kStarGuess + 1) % sel1.target.ring.length
    let nextIdx2 := (s.kStarGuess + 1) % sel2.target.ring.length
    sel1.preOk = true ∧ 0 < sel1.target.ring.length ∧
      F.lsagVerifyFormat ctx.desc m ctx.tagBase sel1.target.ring sel1.target.sig = true ∧
      (F.lsagWalkTags ver1.table ctx.desc m ctx.tagBase sel1.target).2.getD nextIdx1 [] =
        List.ofFn (ans1 j) ∧
      (F.lsagWalkTags ver2.table ctx.desc m ctx.tagBase sel2.target).2.getD nextIdx2 [] =
        List.ofFn (ans2 j) ∧
      sel1.target.ring = sel2.target.ring ∧
      sel1.target.sig.keyImage = sel2.target.sig.keyImage ∧
      F.lsagStepCommitWord ctx.desc ctx.tagBase sel1.target.sig.keyImage
        (sel1.target.ring.getD nextIdx1 []) (sel1.target.sig.resp.getD nextIdx1 [])
        (List.ofFn (ans1 j)) =
      F.lsagStepCommitWord ctx.desc ctx.tagBase sel2.target.sig.keyImage
        (sel2.target.ring.getD nextIdx2 []) (sel2.target.sig.resp.getD nextIdx2 [])
        (List.ofFn (ans2 j)) := by
  have hp1 := (F.lsagTypedForkProg_runWithAnswers isLink M n m ringSize Q_adv maxVerify Q_fork
    s ans1 hadv hq).1 j.val hout1
  have hqnPos := hp1.qNext_pos
  have hqnEq := hp1.qNext_eq
  have hqnLe := hp1.qNext_le
  dsimp only [lsagTypedSeedCtx] at hqnPos hqnEq hqnLe
  obtain ⟨e1, hsel1, hring1, hfmt1, hc1, hePt1, hq1⟩ := F.lsag_fork_pt_of_run isLink M n m
    ringSize Q_adv maxVerify Q_fork s ans1 j hadv hq hout1
  obtain ⟨e2, _, _, _, hc2, hePt2, hq2⟩ := F.lsag_fork_pt_of_run isLink M n m
    ringSize Q_adv maxVerify Q_fork s ans2 j hadv hq hout2
  have hltTake : s.qNextGuess < j.val + 1 := by omega
  have hptEq : e1.point = e2.point := by
    rw [← List.getElem?_take_of_lt (l := _) hltTake, htake,
      List.getElem?_take_of_lt (l := _) hltTake] at hq1
    exact Option.some.inj (hq1.symm.trans hq2)
  rw [hePt1, hePt2, lsagStepPt, lsagStepPt, lsagHashPointWord, lsagHashPointWord] at hptEq
  have hinj := encWordLSAGHashQuery.injective hptEq
  exact ⟨hsel1, hring1, hfmt1, hc1, hc2, congrArg WordLSAGHashQuery.ring hinj,
    congrArg WordLSAGHashQuery.keyImage hinj,
    Prod.ext (congrArg WordLSAGHashQuery.lhs hinj) (congrArg WordLSAGHashQuery.rhs hinj)⟩

private theorem lsag_fork_witness_extract (isLink : Bool) {m ringSize Q_adv : ℕ}
    (s : LSAGTypedSeed F m ringSize Q_adv) {n maxVerify : ℕ}
    (hmOrd : 2 ^ m ≤ F.order s.desc) (rawOut : List Bool) (st : WordLSAGForkState) :
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let sel := F.lsagSelectTarget isLink ctx rawOut st
    let nextIdx := (s.kStarGuess + 1) % sel.target.ring.length
    sel.preOk = true →
    F.lsagVerifyFormat s.desc m ctx.tagBase sel.target.ring sel.target.sig = true →
    0 < sel.target.ring.length →
    ∀ (c1 c2 : List Bool), c1.length = m → c2.length = m → c1 ≠ c2 →
    ∀ (s1 s2 : List Bool),
      F.lsagStepCommitWord s.desc ctx.tagBase sel.target.sig.keyImage
        (sel.target.ring.getD nextIdx []) s1 c1 =
      F.lsagStepCommitWord s.desc ctx.tagBase sel.target.sig.keyImage
        (sel.target.ring.getD nextIdx []) s2 c2 →
    ∃ i₀ : Fin ringSize,
      (PrimeOrderGroupFamily.extractNat (F.order s.desc)
        (ofBits c1) (ofBits s2) (ofBits c2) (ofBits s1) : ZMod (F.order s.desc)) = s.sks i₀ := by
  intro ctx sel nextIdx hsel hfmt hringPos c1 c2 hc1 hc2 hne s1 s2 hcommitEq
  have hnextLt : nextIdx < sel.target.ring.length := Nat.mod_lt _ hringPos
  simp only [lsagVerifyFormat, Bool.and_eq_true, List.all_eq_true] at hfmt
  obtain ⟨⟨⟨⟨_, hkiElem⟩, _⟩, hringElem⟩, _⟩ := hfmt
  have hpkWord : F.isElem (s.desc, sel.target.ring.getD nextIdx []) = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnextLt]
    exact hringElem _ (List.getElem_mem hnextLt)
  obtain ⟨pkElem, _, hpkEnc⟩ := F.exists_decode_eq_some_of_isElem hpkWord
  obtain ⟨IElem, _, hkiEnc⟩ := F.exists_decode_eq_some_of_isElem hkiElem
  have htb : ctx.tagBase = F.encode ctx.desc (ctx.beta • F.generator ctx.desc) := by
    change F.encode s.desc (s.beta • F.generator s.desc) =
      F.encode s.desc (s.beta.val • F.generator s.desc)
    rw [← Nat.cast_smul_eq_nsmul (ZMod (F.order s.desc)), ZMod.natCast_zmod_val]
  have htbS : ctx.tagBase = F.encode s.desc (s.beta.val • F.generator s.desc) := htb
  obtain ⟨hskPk, hskKi⟩ := F.lsag_extractNat_from_eq s.desc hmOrd (s.beta.val • F.generator s.desc)
    pkElem IElem c1 c2 s1 s2 hc1 hc2 hne (by simpa only [htbS, hpkEnc, hkiEnc] using hcommitEq)
  have hmemPk := F.lsag_pkTarget_mem_pkList_of_sel isLink ctx rawOut st hsel htb hnextLt
    (by
      change F.encode s.desc
        ((PrimeOrderGroupFamily.extractNat (F.order s.desc) (ofBits c1) (ofBits s2)
          (ofBits c2) (ofBits s1) : ZMod (F.order s.desc)) • F.generator s.desc) =
        sel.target.ring.getD nextIdx []
      rw [hskPk, hpkEnc])
    (by
      change F.encode s.desc
        ((PrimeOrderGroupFamily.extractNat (F.order s.desc) (ofBits c1) (ofBits s2)
          (ofBits c2) (ofBits s1) : ZMod (F.order s.desc)) • (s.beta.val • F.generator s.desc)) =
        sel.target.sig.keyImage
      rw [hskKi, hkiEnc])
  obtain ⟨i₀, hi₀⟩ := List.mem_ofFn.mp (by simpa [ctx, lsagTypedSeedCtx] using hmemPk)
  have hpkEnc' : F.encode s.desc pkElem = sel.target.ring.getD nextIdx [] := hpkEnc
  rw [List.getD_eq_getElem?_getD] at hpkEnc'
  dsimp only [sel, nextIdx, ctx, lsagTypedSeedCtx] at hpkEnc' hi₀
  exact ⟨i₀, F.smul_generator_injective s.desc (F.encode_injective s.desc
    (by dsimp only; rw [hskPk, hpkEnc', ← hi₀]))⟩

/-- Unpack `Probability.Forking.onTapes` for `lsagTypedForkProg` into exact `runWithAnswers`
outputs, differing challenge answers at `j`, and agreement of the first `j + 1` queries. -/
theorem lsagForkProg_onTapes_spec (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ans1 ans2 : Fin Q_fork → BitString m)
    {j : Fin Q_fork} {idx1 idx2 : Option ℕ} {f1 f2 : WordLSAGForkOut} {q1 q2 : List (List Bool)}
    (hon : Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
        (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv))
      s ans1 ans2 = some (j, ((idx1, f1), q1), ((idx2, f2), q2))) :
    let prog := F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv s
    OracleComp.runWithAnswers (fun _ : Fin m => false) prog (List.ofFn ans1) =
        ((some j.val, f1), q1) ∧
      OracleComp.runWithAnswers (fun _ : Fin m => false) prog
          (List.ofFn (Probability.Forking.splice j ans1 ans2)) =
        ((some j.val, f2), q2) ∧
      ans1 j ≠ ans2 j ∧ q1.take (j.val + 1) = q2.take (j.val + 1) := by
  intro prog
  set rw1 := OracleComp.runWithAnswers (fun _ : Fin m => false) prog (List.ofFn ans1)
  set rw2 := OracleComp.runWithAnswers (fun _ : Fin m => false) prog
    (List.ofFn (Probability.Forking.splice j ans1 ans2))
  dsimp only [Probability.Forking.onTapes, OracleComp.forkingAlgorithm] at hon
  cases h1 : OracleComp.validIndex Q_fork rw1.2.length (OracleComp.forkNamedPosition rw1) with
  | none =>
    dsimp only [rw1, prog] at h1
    rw [h1] at hon
    simp at hon
  | some j1 =>
    dsimp only [rw1, prog] at h1
    rw [h1] at hon
    dsimp only at hon
    split_ifs at hon with hcond
    rcases Option.some.inj hon with hprod
    have hj1 : j1 = j := congrArg Prod.fst hprod
    subst hj1
    have hout1 : rw1 = ((idx1, f1), q1) := congrArg (Prod.fst ∘ Prod.snd) hprod
    have hout2 : rw2 = ((idx2, f2), q2) := congrArg (Prod.snd ∘ Prod.snd) hprod
    have hidx1 : idx1 = some j1.val := by
      have h : OracleComp.forkNamedPosition rw1 = some j1.val :=
        (OracleComp.validIndex_eq_some h1).1
      rw [hout1] at h
      exact h
    have hidx2 : idx2 = some j1.val := by
      have h : OracleComp.forkNamedPosition rw2 = some j1.val :=
        (OracleComp.validIndex_eq_some hcond.1).1
      rw [hout2] at h
      exact h
    have htake : rw1.2.take (j1.val + 1) = rw2.2.take (j1.val + 1) := by
      refine OracleComp.take_runWithAnswers _ prog ?_
      rw [Probability.Forking.ofFn_splice,
        List.take_append_of_le_length (by simp [Nat.le_of_lt j1.isLt]),
        List.take_take, Nat.min_self]
    rw [hout1, hout2] at htake
    exact ⟨hidx1 ▸ hout1, hidx2 ▸ hout2, hcond.2, htake⟩

/-- Pointwise `onTapes` discrete-logarithm extraction for a fixed seed `s`. -/
theorem lsag_extractNat_of_onTapes (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv Q_fork : ℕ) (hq : Q_adv + Q_adv ≤ Q_fork)
    (s : LSAGTypedSeed F m ringSize Q_adv) (hmOrd : 2 ^ m ≤ F.order s.desc)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n Q_adv s) s.tape).IsQueryBounded Q_adv)
    (ans1 ans2 : Fin Q_fork → BitString m)
    (j : Fin Q_fork) {idx1 idx2 : Option ℕ} {f1 f2 : WordLSAGForkOut} {q1 q2 : List (List Bool)}
    (hon : Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
        (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv))
      s ans1 ans2 = some (j, ((idx1, f1), q1), ((idx2, f2), q2))) :
    ∃ i₀ : Fin ringSize,
      (ofBits (F.lsagForkOutput s.desc f1 f2) : ZMod (F.order s.desc)) = s.sks i₀ := by
  let ans2' := Probability.Forking.splice j ans1 ans2
  obtain ⟨hrw1, hrw2, hne, htakeQ⟩ :=
    F.lsagForkProg_onTapes_spec isLink M n m ringSize Q_adv Q_fork s ans1 ans2 hon
  have hne' : ans1 j ≠ ans2' j := by simpa [ans2', Probability.Forking.splice] using hne
  have hp1d := (F.lsagTypedForkProg_runWithAnswers isLink M n m ringSize Q_adv Q_adv Q_fork
    s ans1 hadv hq).1 j.val (by rw [hrw1])
  have hp2d := (F.lsagTypedForkProg_runWithAnswers isLink M n m ringSize Q_adv Q_adv Q_fork
    s ans2' hadv hq).1 j.val (by rw [hrw2])
  obtain ⟨hsel1, hringPos1, hfmt, hc1, hc2, hringEq, hkiEq, hcommitEq⟩ :=
    F.lsag_fork_pt_eq_of_take isLink M n m ringSize Q_adv Q_adv Q_fork s ans1 ans2' j
      hadv hq (by rw [hrw1]) (by rw [hrw2]) (by simpa only [ans2', hrw1, hrw2] using htakeQ)
  have hout1 := hp1d.out_eq
  have hout2 := hp2d.out_eq
  rw [hrw1] at hout1
  rw [hrw2] at hout2
  dsimp only at hout1 hout2
  set ctx := F.lsagTypedSeedCtx n Q_adv s
  set det1 := F.lsagSeedDetRun M n Q_adv s ans1
  set det2 := F.lsagSeedDetRun M n Q_adv s ans2'
  set fg1 := (F.lsagSelectTarget isLink ctx det1.1 det1.2).target
  set fg2 := (F.lsagSelectTarget isLink ctx det2.1 det2.2).target
  have hcm : F.lsagStepCommitWord s.desc ctx.tagBase fg1.sig.keyImage
      (fg1.ring.getD ((s.kStarGuess + 1) % fg1.ring.length) [])
      (fg1.sig.resp.getD ((s.kStarGuess + 1) % fg1.ring.length) []) (List.ofFn (ans1 j)) =
      F.lsagStepCommitWord s.desc ctx.tagBase fg1.sig.keyImage
      (fg1.ring.getD ((s.kStarGuess + 1) % fg1.ring.length) [])
      (fg2.sig.resp.getD ((s.kStarGuess + 1) % fg1.ring.length) []) (List.ofFn (ans2' j)) := by
    dsimp only [ctx] at hcommitEq ⊢
    rw [← hringEq, ← hkiEq] at hcommitEq
    exact hcommitEq
  obtain ⟨i₀, hi₀Eq⟩ := F.lsag_fork_witness_extract isLink s hmOrd det1.1 det1.2 hsel1 hfmt
    hringPos1 (List.ofFn (ans1 j)) (List.ofFn (ans2' j)) (by simp) (by simp)
    (fun h => hne' (List.ofFn_injective h))
    (fg1.sig.resp.getD ((s.kStarGuess + 1) % fg1.ring.length) [])
    (fg2.sig.resp.getD ((s.kStarGuess + 1) % fg1.ring.length) []) hcm
  refine ⟨i₀, ?_⟩
  rw [hout1, hout2]
  dsimp only [lsagForkOutput]
  rw [hp1d.kStar_eq, hp2d.kStar_eq, show ctx.kStarGuess = s.kStarGuess from rfl]
  dsimp only [fg1, fg2] at hc1 hc2 hringEq hi₀Eq ⊢
  rw [hc1, hc2, hringEq]
  rw [hringEq] at hi₀Eq
  split_ifs with hif
  · rw [_root_.Turing.MultiTapeTM.ofBits_bits]
    exact hi₀Eq
  · exact absurd ⟨Nat.succ_pos _, rfl, fun h => hne' (List.ofFn_injective h)⟩ hif

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
