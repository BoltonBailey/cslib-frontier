/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkBanks
import Mathlib.Data.List.GetD

/-!
# Replay Contexts, Argmax, and Verification-Walk Invariants for Word-Level LSAG

This module defines the typed seed, replay machine, and table-query specification records
(`LSAGTypedSeed`, `LSAGTypedForkCoreOut`, `LSAGTableQuerySpec`, `LSAGReplayMachine`), and proves
the deterministic argmax (`lsagArgmaxTag_getD_ge`), verification-walk correspondence
(`lsagVerifyListDet_mem_spec`), and `LSAGTableQuerySpec` preservation lemmas
(`lsagTableQuerySpec_append_query`, `lsagForkStep_tableSpec`).

## Main definitions

* `Cslib.Crypto.LSAGTypedSeed`, `LSAGTypedForkCoreOut`, `LSAGTableQuerySpec`,
  `LSAGReplayMachine`: typed outer-experiment seed, core output, table-query invariant, and
  concrete adversary machine bundle.

## Main results

* `lsagArgmaxTag_getD_ge`: optimality of `lsagArgmaxTag`.
* `lsagVerifyListDet_mem_spec`: every verified signature's challenge walk lands in the final
  tagged table.
* `lsagTableQuerySpec_append_query`, `lsagForkStep_tableSpec`: `LSAGTableQuerySpec` preservation
  under fresh queries and `lsagForkStep`.
-/

public section

namespace Cslib.Crypto

open scoped NNReal ENNReal
open Cslib.Encoding Cslib.Probability
open _root_.Turing.MultiTapeTM (ComputableInPolyTime Decoder encUnary ofBits)

/-- Typed seed sampled by the outer experiment of `OracleComp.forkingAlgorithm`. -/
@[ext]
structure LSAGTypedSeed (F : DecodablePrimeOrderGroupFamily) (m ringSize Q_adv : ℕ) where
  /-- Group family description `d`. -/
  desc : F.Desc
  /-- Tag-base exponent `β` with `h = β • g`. -/
  beta : ZMod (F.order desc)
  /-- Honest secret keys `sk_0, …, sk_{ringSize - 1}`. -/
  sks : Fin ringSize → ZMod (F.order desc)
  /-- Guarded saved-coin tape for the adversary machine. -/
  tape : List Bool
  /-- Pre-sampled ideal-signing banks (one per adversary oracle call). -/
  simBanks : Fin Q_adv → WordLSAGSignBank
  /-- Guessed ring step `k*`. -/
  kStarGuess : ℕ
  /-- Guessed query index `pos((k* + 1) % L)`. -/
  qNextGuess : ℕ

/-- Core output of one typed forking pass before checking the guessed indices `(k*, qNext)`. -/
@[ext]
structure LSAGTypedForkCoreOut where
  /-- Whether deterministic list verification succeeded. -/
  ok : Bool
  /-- Argmax ring index `k*`. -/
  kStar : ℕ
  /-- Maximum query tag `maxTag = tags[k*]`. -/
  maxTag : ℕ
  /-- Query tag at `(k* + 1) % L`. -/
  qNextTag : ℕ
  /-- Extracted `WordLSAGForkOut` payload. -/
  out : WordLSAGForkOut
  deriving DecidableEq

/-- Invariant linking a tagged fork table to the external query/answer transcript. -/
@[expose] def LSAGTableQuerySpec (queries answers : List (List Bool))
    (tbl : List WordLSAGForkEntry) (count : ℕ) : Prop :=
  count = queries.length ∧ count ≤ answers.length ∧
  ∀ e ∈ tbl, 0 < e.tag →
    1 ≤ e.tag ∧ e.tag ≤ queries.length ∧
    queries[e.tag - 1]? = some e.point ∧
    answers[e.tag - 1]? = some e.ans

/-- Multi-tape PTM adversary together with its step-polynomial and public-input length bounds. -/
structure LSAGReplayMachine where
  /-- Number of work tapes. -/
  k : ℕ
  /-- Control state type. -/
  Control : Type
  /-- Underlying multi-tape probabilistic Turing machine. -/
  machine : _root_.Turing.MultiTapePTM k Bool Control Bool
  /-- Multiplicative step-polynomial constant. -/
  c : ℕ
  /-- Step-polynomial degree. -/
  dm : ℕ
  /-- Multiplicative public-input length constant. -/
  pubC : ℕ
  /-- Public-input length degree. -/
  pubD : ℕ

/-- Step and query budget `M.c * (M.pubC * (n + 1) ^ M.pubD + 1) ^ M.dm` at security parameter `n`.
-/
@[expose] def LSAGReplayMachine.stepBudget (M : LSAGReplayMachine) (n : ℕ) : ℕ :=
  M.c * (M.pubC * (n + 1) ^ M.pubD + 1) ^ M.dm

/-- Saved-coin execution equivalence between an oracle program `program` and `M` on input `a`. -/
@[expose] def LSAGReplayMachine.RunsProgram (M : LSAGReplayMachine)
    {F : DecodablePrimeOrderGroupFamily} {Out : Type} (encOut : Out ↪ List Bool)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (a : ℕ × WordLSAGPublicInput F) : Prop :=
  ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
    ProbOracleComp.runWith oracle (encOut <$> program a) s =
      (BitString.uniformList (M.c * ((encProd encUnary (encWordLSAGPublicInput F) a).length +
        1) ^ M.dm)).bind fun coins =>
        ProbOracleComp.runWith oracle
          (M.machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
            (encProd encUnary (encWordLSAGPublicInput F) a)) s

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Argmax, verification-walk, and table-preservation lemmas -/

/-- Passing `lsagVerifyFormat` implies the ring is nonempty. -/
theorem lsagVerifyFormat_ring_pos {d : F.Desc} {m : ℕ} {hWord : List Bool}
    {ring : List (List Bool)} {sig : WordLSAGSig}
    (hfmt : F.lsagVerifyFormat d m hWord ring sig = true) : 0 < ring.length := by
  cases hr : ring with
  | nil => simp [lsagVerifyFormat, hr] at hfmt
  | cons _ _ => exact Nat.succ_pos _

private theorem lsagArgmaxFold_mono (tags xs : List ℕ) (b : ℕ × ℕ) :
    b.2 ≤ (xs.foldl (fun (b : ℕ × ℕ) (k : ℕ) =>
      if b.2 < tags.getD k 0 then (k, tags.getD k 0) else b) b).2 := by
  induction xs generalizing b with
  | nil => exact le_rfl
  | cons z zs ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hz
    · exact (le_of_lt hz).trans (ih (z, tags.getD z 0))
    · exact ih b

private theorem lsagArgmaxFold_spec (tags xs : List ℕ) (best : ℕ × ℕ)
    (hb : best.2 ≤ tags.getD best.1 0) :
    (∀ y ∈ xs, tags.getD y 0 ≤
      (xs.foldl (fun (b : ℕ × ℕ) (k : ℕ) =>
        if b.2 < tags.getD k 0 then (k, tags.getD k 0) else b) best).2) ∧
    (xs.foldl (fun (b : ℕ × ℕ) (k : ℕ) =>
      if b.2 < tags.getD k 0 then (k, tags.getD k 0) else b) best).2 ≤
    tags.getD (xs.foldl (fun (b : ℕ × ℕ) (k : ℕ) =>
      if b.2 < tags.getD k 0 then (k, tags.getD k 0) else b) best).1 0 := by
  induction xs generalizing best with
  | nil => exact ⟨fun _ hy => absurd hy List.not_mem_nil, hb⟩
  | cons z rest ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hrest, hfin⟩ := ih (z, tags.getD z 0) le_rfl
      refine ⟨fun y hy => ?_, hfin⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact lsagArgmaxFold_mono tags rest (y, tags.getD y 0)
      · exact hrest y hy'
    · obtain ⟨hrest, hfin⟩ := ih best hb
      refine ⟨fun y hy => ?_, hfin⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (not_lt.mp hlt).trans (lsagArgmaxFold_mono tags rest best)
      · exact hrest y hy'

/-- Every entry `tags[t]` (`t < tags.length`) is at most `tags[lsagArgmaxTag tags]`. -/
theorem lsagArgmaxTag_getD_ge {tags : List ℕ} (t : ℕ) (ht : t < tags.length) :
    tags.getD t 0 ≤ tags.getD (lsagArgmaxTag tags) 0 := by
  obtain ⟨hmem, hval⟩ := lsagArgmaxFold_spec tags (List.range tags.length) (0, 0) (Nat.zero_le _)
  have h1 := hmem t (List.mem_range.mpr ht)
  dsimp only [lsagArgmaxTag]
  omega

private theorem lsagVerifyStepDet_find?_preserve
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (answers : List (List Bool)) (acc : LSAGVerifyAcc) (t : ℕ)
    {x : List Bool} {e : WordLSAGForkEntry}
    (hfind : acc.tbl.find? (fun y => y.point == x) = some e) :
    (F.lsagVerifyStepDet d m hWord fg answers acc t).tbl.find? (fun y => y.point == x) =
      some e := by
  dsimp only [lsagVerifyStepDet]
  set pt := F.lsagStepPt d hWord fg acc.curC t
  cases hlu : acc.tbl.find? (fun y => y.point == pt) with
  | some _ => simpa only [Option.elim_some] using hfind
  | none =>
    cases hans : answers[acc.count]? with
    | none => simpa only [Option.elim_none] using hfind
    | some ans =>
      have hne : (pt == x) = false := by
        by_cases heq : pt = x
        · subst heq; rw [hlu] at hfind; cases hfind
        · simp [heq]
      simp only [Option.elim_some, Option.elim_none]
      rw [List.find?_cons_of_neg (by simpa [Bool.not_eq_true] using hne)]
      exact hfind

private theorem lsagVerifyFold_find?_preserve
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (xs : List ℕ) (acc : LSAGVerifyAcc)
    {x : List Bool} {e : WordLSAGForkEntry}
    (hfind : acc.tbl.find? (fun y => y.point == x) = some e) :
    (xs.foldl (F.lsagVerifyStepDet d m hWord fg answers) acc).tbl.find?
      (fun y => y.point == x) = some e := by
  induction xs generalizing acc with
  | nil => exact hfind
  | cons k rest ih =>
    exact ih _ (F.lsagVerifyStepDet_find?_preserve d m hWord fg answers acc k hfind)

private theorem lsagVerifyListDet_find?_preserve
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (tbl : List WordLSAGForkEntry) (count : ℕ) (sigs : List WordLSAGForge)
    {x : List Bool} {e : WordLSAGForkEntry}
    (hfind : tbl.find? (fun y => y.point == x) = some e) :
    (F.lsagVerifyListDet d m hWord answers tbl count sigs).table.find?
      (fun y => y.point == x) = some e := by
  have hfold : ∀ (xs : List WordLSAGForge) (st : LSAGVerifyRes),
      st.table.find? (fun y => y.point == x) = some e →
      (xs.foldl (F.lsagVerifyOneDet d m hWord answers) st).table.find?
        (fun y => y.point == x) = some e := by
    intro xs
    induction xs with
    | nil => intro st h; exact h
    | cons fg rest ih =>
      intro st h
      dsimp only [List.foldl_cons, lsagVerifyOneDet]
      split_ifs
      · exact ih _ (F.lsagVerifyFold_find?_preserve d m hWord answers fg _ _ h)
      · exact ih _ h
  exact hfold sigs ⟨true, tbl, count⟩ hfind

private theorem lsagVerifyListDet_fold_ok_iff
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (sigs : List WordLSAGForge) (st : LSAGVerifyRes)
    (hok : (sigs.foldl (F.lsagVerifyOneDet d m hWord answers) st).ok = true) :
    st.ok = true := by
  induction sigs generalizing st with
  | nil => exact hok
  | cons fg rest ih =>
    have h1 := ih _ hok
    dsimp only [lsagVerifyOneDet] at h1
    split_ifs at h1
    · exact (Bool.and_eq_true _ _ |>.mp h1).1

private theorem lsagVerifyStepDet_curC_in_tbl
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (acc : LSAGVerifyAcc) (t : ℕ)
    (hlen : acc.count < answers.length) :
    let acc' := F.lsagVerifyStepDet d m hWord fg answers acc t
    let pt := F.lsagStepPt d hWord fg acc.curC t
    ∃ e, acc'.tbl.find? (fun y => y.point == pt) = some e ∧ acc'.curC = e.ans.take m := by
  dsimp only [lsagVerifyStepDet]
  set pt := F.lsagStepPt d hWord fg acc.curC t
  cases hlu : acc.tbl.find? (fun y => y.point == pt) with
  | some e => exact ⟨e, by simpa only [Option.elim_some] using hlu, rfl⟩
  | none =>
    cases hans : answers[acc.count]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hans) (not_le.mpr hlen)
    | some ans =>
      refine ⟨⟨pt, ans, acc.count + 1⟩, ?_, rfl⟩
      simp only [Option.elim_some, Option.elim_none, List.find?_cons_of_pos, beq_self_eq_true]

private theorem lsagVerifyFold_count_le
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (xs : List ℕ) (acc : LSAGVerifyAcc) :
    acc.count ≤ (xs.foldl (F.lsagVerifyStepDet d m hWord fg answers) acc).count ∧
    (xs.foldl (F.lsagVerifyStepDet d m hWord fg answers) acc).count ≤ acc.count + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    have h1 : acc.count ≤ (F.lsagVerifyStepDet d m hWord fg answers acc k).count ∧
        (F.lsagVerifyStepDet d m hWord fg answers acc k).count ≤ acc.count + 1 := by
      dsimp only [lsagVerifyStepDet]
      cases acc.tbl.find? _ with
      | some _ => simp
      | none => cases answers[acc.count]? <;> simp
    have h2 := ih (F.lsagVerifyStepDet d m hWord fg answers acc k)
    simp only [List.foldl_cons, List.length_cons]
    omega

private theorem lsagVerifyOneAcc_find?_mono_prefix
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (tbl0 : List WordLSAGForkEntry) (cnt0 k : ℕ) (hk : k ≤ fg.ring.length)
    {x : List Bool} {e : WordLSAGForkEntry}
    (hfind : ((List.range k).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e) :
    ((List.range fg.ring.length).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e := by
  obtain ⟨r, hr⟩ : ∃ r, fg.ring.length = k + r := ⟨fg.ring.length - k, by omega⟩
  rw [hr, List.range_add, List.foldl_append]
  exact F.lsagVerifyFold_find?_preserve d m hWord answers fg _ _ hfind

private theorem lsagWalkFold_prefix_step
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (tbl0 tbl' : List WordLSAGForkEntry) (cnt0 k : ℕ)
    (hk : k + 1 ≤ fg.ring.length) (hlen : cnt0 + fg.ring.length ≤ answers.length)
    (hmono : ∀ {x e},
      ((List.range fg.ring.length).foldl (F.lsagVerifyStepDet d m hWord fg answers)
        ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e →
      tbl'.find? (fun y => y.point == x) = some e)
    (hc : ((List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg) ⟨fg.sig.c0, [], []⟩).curC =
      ((List.range k).foldl (F.lsagVerifyStepDet d m hWord fg answers)
        ⟨fg.sig.c0, tbl0, cnt0⟩).curC) :
    let vPre := (List.range k).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩
    let wPre := (List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg) ⟨fg.sig.c0, [], []⟩
    let vNext := F.lsagVerifyStepDet d m hWord fg answers vPre k
    let wNext := F.lsagWalkStep tbl' d m hWord fg wPre k
    let pt := F.lsagStepPt d hWord fg wPre.curC k
    ∃ e, tbl'.find? (fun y => y.point == pt) = some e ∧
      wNext.curC = vNext.curC ∧ vNext.curC = e.ans.take m ∧
      wNext.tagsRev = e.tag :: wPre.tagsRev ∧ wNext.csRev = wPre.curC :: wPre.csRev := by
  intro vPre wPre vNext wNext pt
  have hcnt : vPre.count ≤ cnt0 + k := by
    simpa only [List.length_range] using
      (F.lsagVerifyFold_count_le d m hWord answers fg (List.range k) ⟨fg.sig.c0, tbl0, cnt0⟩).2
  obtain ⟨e, heFind, heCur⟩ :=
    F.lsagVerifyStepDet_curC_in_tbl d m hWord answers fg vPre k (by omega)
  have heMid : ((List.range (k + 1)).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find?
      (fun y => y.point == F.lsagStepPt d hWord fg vPre.curC k) = some e := by
    rw [List.range_succ, List.foldl_concat]; exact heFind
  have heTbl : tbl'.find? (fun y => y.point == pt) = some e := by
    rw [show pt = F.lsagStepPt d hWord fg vPre.curC k by dsimp only [pt]; rw [hc]]
    exact hmono (F.lsagVerifyOneAcc_find?_mono_prefix d m hWord answers fg tbl0 cnt0 (k + 1)
      hk heMid)
  refine ⟨e, heTbl, ?_⟩
  dsimp only [wNext, lsagWalkStep]
  rw [heTbl]
  exact ⟨heCur.symm, heCur, rfl, rfl⟩

private theorem lsagWalkFold_prefix_match
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (tbl0 tbl' : List WordLSAGForkEntry) (cnt0 k : ℕ)
    (hk : k ≤ fg.ring.length) (hlen : cnt0 + fg.ring.length ≤ answers.length)
    (hmono : ∀ {x e},
      ((List.range fg.ring.length).foldl (F.lsagVerifyStepDet d m hWord fg answers)
        ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e →
      tbl'.find? (fun y => y.point == x) = some e) :
    let vAcc := (List.range k).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩
    let wAcc := (List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg) ⟨fg.sig.c0, [], []⟩
    wAcc.curC = vAcc.curC ∧ wAcc.tagsRev.length = k ∧ wAcc.csRev.length = k ∧
    ∀ t (_ht : t < k),
      let pt := F.lsagStepPt d hWord fg (wAcc.csRev.reverse.getD t []) t
      ∃ e, tbl'.find? (fun y => y.point == pt) = some e ∧
        wAcc.tagsRev.reverse.getD t 0 = e.tag ∧
        (t + 1 < k → wAcc.csRev.reverse.getD (t + 1) [] = e.ans.take m) ∧
        (t + 1 = k → vAcc.curC = e.ans.take m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hc, htLen, hcLen, hprev⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨e, heTbl, hcurEq, hvCur, hwTags, hwCs⟩ :=
      F.lsagWalkFold_prefix_step d m hWord answers fg tbl0 tbl' cnt0 k hk hlen hmono hc
    set wPre := (List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg) ⟨fg.sig.c0, [], []⟩
    set wNext := (List.range (k + 1)).foldl (F.lsagWalkStep tbl' d m hWord fg)
      ⟨fg.sig.c0, [], []⟩
    have hwNextEq : wNext = F.lsagWalkStep tbl' d m hWord fg wPre k := by
      simp only [wNext, wPre, List.range_succ, List.foldl_concat]
    refine ⟨by rw [hwNextEq, List.range_succ, List.foldl_concat]; exact hcurEq,
      by rw [hwNextEq, hwTags, List.length_cons, htLen],
      by rw [hwNextEq, hwCs, List.length_cons, hcLen], fun t ht => ?_⟩
    have hcsRevLen : wPre.csRev.reverse.length = k := by rw [List.length_reverse, hcLen]
    have htagsRevLen : wPre.tagsRev.reverse.length = k := by rw [List.length_reverse, htLen]
    rw [hwNextEq, hwCs, hwTags, List.reverse_cons, List.reverse_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
    · obtain ⟨et, hetTbl, hetTag, hetNext, hetLast⟩ := hprev t ht'
      have hcsT := List.getD_append wPre.csRev.reverse [wPre.curC] [] t (hcsRevLen ▸ ht')
      have htagT := List.getD_append wPre.tagsRev.reverse [e.tag] 0 t (htagsRevLen ▸ ht')
      refine ⟨et, by rwa [hcsT], by rwa [htagT], fun hlt => ?_, fun heq => by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq'
      · rw [List.getD_append _ _ _ _ (hcsRevLen ▸ hlt')]; exact hetNext hlt'
      · rw [heq', List.getD_append_right _ _ _ _ (hcsRevLen ▸ le_rfl)]
        simp only [hcsRevLen, Nat.sub_self, List.getD_cons_zero, hc]
        exact hetLast heq'
    · rw [List.getD_append_right _ _ _ _ (hcsRevLen ▸ le_rfl),
        List.getD_append_right _ _ _ _ (htagsRevLen ▸ le_rfl)]
      simp only [hcsRevLen, htagsRevLen, Nat.sub_self, List.getD_cons_zero]
      exact ⟨e, heTbl, rfl, fun hlt => by omega, fun _ => by
        simpa only [List.range_succ, List.foldl_concat] using hvCur⟩

private theorem lsagWalkFold_csRev_length (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (fg : WordLSAGForge) (tbl' : List WordLSAGForkEntry) (k : ℕ) :
    ((List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg)
      ⟨fg.sig.c0, [], []⟩).csRev.length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_concat]
    dsimp only [lsagWalkStep]
    cases tbl'.find? _ <;> simp [ih]

private theorem lsagWalkFold_csRev_getD_zero (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (fg : WordLSAGForge) (tbl' : List WordLSAGForkEntry) (k : ℕ) (hkPos : 0 < k) :
    ((List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg)
      ⟨fg.sig.c0, [], []⟩).csRev.reverse.getD 0 [] = fg.sig.c0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_concat]
    cases k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, lsagWalkStep]
      cases tbl'.find? _ <;> simp
    | succ k' =>
      set wPre := (List.range (k' + 1)).foldl (F.lsagWalkStep tbl' d m hWord fg)
        ⟨fg.sig.c0, [], []⟩
      have hwLen := F.lsagWalkFold_csRev_length d m hWord fg tbl' (k' + 1)
      dsimp only [lsagWalkStep]
      cases tbl'.find? _ <;>
        · dsimp only [Option.elim]
          rw [List.reverse_cons]
          exact (List.getD_append wPre.csRev.reverse [wPre.curC] [] 0
            (by rw [List.length_reverse, hwLen]; exact Nat.succ_pos k')).trans
            (ih (Nat.succ_pos k'))

private theorem lsagVerifyListDet_cons_step
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (hd : WordLSAGForge) (rest : List WordLSAGForge) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ)
    (hlen : cnt0 + lsagTotalVerifyLen (hd :: rest) ≤ answers.length)
    (hok : (F.lsagVerifyListDet d m hWord answers tbl0 cnt0 (hd :: rest)).ok = true) :
    let st1 := F.lsagVerifyOneDet d m hWord answers ⟨true, tbl0, cnt0⟩ hd
    F.lsagVerifyFormat d m hWord hd.ring hd.sig = true ∧
      st1.count + lsagTotalVerifyLen rest ≤ answers.length ∧
      st1 = ⟨true, st1.table, st1.count⟩ := by
  dsimp only [lsagVerifyListDet, List.foldl_cons] at hok
  have hhd_ok : (F.lsagVerifyOneDet d m hWord answers ⟨true, tbl0, cnt0⟩ hd).ok = true :=
    F.lsagVerifyListDet_fold_ok_iff d m hWord answers rest _ hok
  have hfmtHd : F.lsagVerifyFormat d m hWord hd.ring hd.sig = true := by
    dsimp only [lsagVerifyOneDet] at hhd_ok
    split_ifs at hhd_ok with hfmt
    exact hfmt
  have hsum : lsagTotalVerifyLen (hd :: rest) = hd.ring.length + lsagTotalVerifyLen rest := by
    simp [lsagTotalVerifyLen_eq_sum]
  set st1 := F.lsagVerifyOneDet d m hWord answers ⟨true, tbl0, cnt0⟩ hd
  have hcnt1 : st1.count ≤ cnt0 + hd.ring.length := by
    simp only [st1, lsagVerifyOneDet, hfmtHd, ↓reduceIte]
    simpa only [lsagVerifyOneAcc, List.length_range] using
      (F.lsagVerifyFold_count_le d m hWord answers hd (List.range hd.ring.length)
        ⟨hd.sig.c0, tbl0, cnt0⟩).2
  exact ⟨hfmtHd, by omega, by rcases st1 with ⟨a, b, c⟩; subst hhd_ok; rfl⟩

private theorem lsagVerifyListDet_mem_head
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (hd : WordLSAGForge) (rest : List WordLSAGForge) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ)
    (hlen : cnt0 + lsagTotalVerifyLen (hd :: rest) ≤ answers.length)
    (hok : (F.lsagVerifyListDet d m hWord answers tbl0 cnt0 (hd :: rest)).ok = true) :
    let ver := F.lsagVerifyListDet d m hWord answers tbl0 cnt0 (hd :: rest)
    F.lsagVerifyFormat d m hWord hd.ring hd.sig = true ∧
    let wc := F.lsagWalkTags ver.table d m hWord hd
    wc.1.length = hd.ring.length ∧ wc.2.length = hd.ring.length ∧
    ∀ t (_ht : t < hd.ring.length),
      let pt := F.lsagStepPt d hWord hd (wc.2.getD t []) t
      ∃ e, ver.table.find? (fun y => y.point == pt) = some e ∧
        wc.1.getD t 0 = e.tag ∧
        wc.2.getD ((t + 1) % hd.ring.length) [] = e.ans.take m := by
  dsimp only [lsagVerifyListDet, List.foldl_cons]
  have hsum : lsagTotalVerifyLen (hd :: rest) = hd.ring.length + lsagTotalVerifyLen rest := by
    simp [lsagTotalVerifyLen_eq_sum]
  set st1 := F.lsagVerifyOneDet d m hWord answers ⟨true, tbl0, cnt0⟩ hd
  obtain ⟨hfmtHd, _, hst1Eq⟩ :=
    F.lsagVerifyListDet_cons_step d m hWord answers hd rest tbl0 cnt0 hlen hok
  set tblEnd := (rest.foldl (F.lsagVerifyOneDet d m hWord answers) st1).table
  have hmono : ∀ {x e},
      ((List.range hd.ring.length).foldl (F.lsagVerifyStepDet d m hWord hd answers)
        ⟨hd.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e →
      tblEnd.find? (fun y => y.point == x) = some e := fun hx => by
    dsimp only [tblEnd, st1]; rw [hst1Eq]
    exact F.lsagVerifyListDet_find?_preserve d m hWord answers st1.table st1.count rest
      (by simpa [st1, lsagVerifyOneDet, hfmtHd, lsagVerifyOneAcc] using hx)
  obtain ⟨_, htl, hcl, hwalk⟩ := F.lsagWalkFold_prefix_match d m hWord answers hd tbl0 tblEnd
    cnt0 hd.ring.length le_rfl (by omega) hmono
  have hcur : ((List.range hd.ring.length).foldl (F.lsagVerifyStepDet d m hWord hd answers)
      ⟨hd.sig.c0, tbl0, cnt0⟩).curC = hd.sig.c0 := by
    have hhd_ok : st1.ok = true := congrArg LSAGVerifyRes.ok hst1Eq
    simpa only [st1, lsagVerifyOneDet, hfmtHd, ↓reduceIte, Bool.true_and, beq_iff_eq,
      lsagVerifyOneAcc] using hhd_ok
  have hc0 := F.lsagWalkFold_csRev_getD_zero d m hWord hd tblEnd hd.ring.length
    (F.lsagVerifyFormat_ring_pos hfmtHd)
  refine ⟨hfmtHd, by simpa only [lsagWalkTags, lsagWalkFold, List.length_reverse] using htl,
    by simpa only [lsagWalkTags, lsagWalkFold, List.length_reverse] using hcl, fun t ht => ?_⟩
  obtain ⟨e, heF, heTag, heNext, heLast⟩ := hwalk t ht
  refine ⟨e, heF, heTag, ?_⟩
  dsimp only [lsagWalkTags, lsagWalkFold] at hc0 ⊢
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ht) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]; exact heNext hlt
  · have heq' : t + 1 = hd.ring.length := heq
    rw [heq', Nat.mod_self, hc0, ← hcur]; exact heLast heq

/-- If deterministic list verification succeeds on `sigs`, every `fg ∈ sigs` passes format checks
and its ring walk matches cached entries in `ver.table`. -/
theorem lsagVerifyListDet_mem_spec
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (sigs : List WordLSAGForge) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ)
    (hlen : cnt0 + lsagTotalVerifyLen sigs ≤ answers.length)
    (hok : (F.lsagVerifyListDet d m hWord answers tbl0 cnt0 sigs).ok = true)
    {fg : WordLSAGForge} (hfg : fg ∈ sigs) :
    let ver := F.lsagVerifyListDet d m hWord answers tbl0 cnt0 sigs
    F.lsagVerifyFormat d m hWord fg.ring fg.sig = true ∧
    let wc := F.lsagWalkTags ver.table d m hWord fg
    wc.1.length = fg.ring.length ∧ wc.2.length = fg.ring.length ∧
    ∀ t (_ht : t < fg.ring.length),
      let pt := F.lsagStepPt d hWord fg (wc.2.getD t []) t
      ∃ e, ver.table.find? (fun y => y.point == pt) = some e ∧
        wc.1.getD t 0 = e.tag ∧
        wc.2.getD ((t + 1) % fg.ring.length) [] = e.ans.take m := by
  induction sigs generalizing tbl0 cnt0 with
  | nil => cases hfg
  | cons hd rest ih =>
    rcases List.mem_cons.mp hfg with rfl | hmem
    · exact F.lsagVerifyListDet_mem_head d m hWord answers fg rest tbl0 cnt0 hlen hok
    · dsimp only [lsagVerifyListDet, List.foldl_cons]
      set st1 := F.lsagVerifyOneDet d m hWord answers ⟨true, tbl0, cnt0⟩ hd
      obtain ⟨_, hrem, hst1Eq⟩ :=
        F.lsagVerifyListDet_cons_step d m hWord answers hd rest tbl0 cnt0 hlen hok
      dsimp only [st1]
      rw [hst1Eq]
      exact ih st1.table st1.count hrem
        (by
          dsimp only [lsagVerifyListDet, st1] at hok ⊢
          rw [← hst1Eq]
          exact hok) hmem

/-- Appending one fresh tagged query preserves `LSAGTableQuerySpec`. -/
theorem lsagTableQuerySpec_append_query {queries answers : List (List Bool)}
    {tbl : List WordLSAGForkEntry} {count : ℕ}
    (hspec : LSAGTableQuerySpec queries answers tbl count)
    {pt ans : List Bool} (hlen : count + 1 ≤ answers.length)
    (hans : answers[count]? = some ans) :
    LSAGTableQuerySpec (queries ++ [pt]) answers (⟨pt, ans, count + 1⟩ :: tbl) (count + 1) := by
  rcases hspec with ⟨rfl, _, hent⟩
  refine ⟨by simp, hlen, fun e he hpos => ?_⟩
  rcases List.mem_cons.mp he with rfl | heOld
  · refine ⟨by omega, by simp, ?_, by simpa using hans⟩
    dsimp only
    rw [Nat.add_sub_cancel, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero]
  · obtain ⟨h1, h2, hq, ha⟩ := hent e heOld hpos
    exact ⟨h1, by simp; omega, by rw [List.getElem?_append_left (by omega)]; exact hq, ha⟩

private theorem lsagInsertForkTable_tableSpec {queries answers : List (List Bool)}
    {entries : List (List Bool × List Bool)} {tbl : List WordLSAGForkEntry} {count : ℕ}
    (hspec : LSAGTableQuerySpec queries answers tbl count) :
    LSAGTableQuerySpec queries answers (lsagInsertForkTable entries tbl) count := by
  induction entries generalizing tbl with
  | nil => exact hspec
  | cons kv rest ih =>
    apply ih
    dsimp only [lsagInsertForkEntry]
    split_ifs
    · exact hspec
    · rcases hspec with ⟨hc, hle, hent⟩
      refine ⟨hc, hle, fun e he hpos => ?_⟩
      rcases List.mem_cons.mp he with rfl | heOld
      · cases hpos
      · exact hent e heOld hpos

/-- `lsagForkStep` preserves `LSAGTableQuerySpec` and grows `hashCount` by at most `1`. -/
theorem lsagForkStep_tableSpec
    (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
    (req : Bool × List Bool) (st : WordLSAGForkState)
    {queries : List (List Bool)}
    (hspec : LSAGTableQuerySpec queries banks.answers st.table st.hashCount)
    (hlen : req.1 = true → (st.table.find? (fun e => e.point == req.2)).isNone = true →
      st.hashCount < banks.answers.length) :
    let queries' := if req.1 && (st.table.find? (fun e => e.point == req.2)).isNone
      then queries ++ [req.2] else queries
    LSAGTableQuerySpec queries' banks.answers (F.lsagForkStep ctx banks req st).2.table
      (F.lsagForkStep ctx banks req st).2.hashCount := by
  rcases req with ⟨_ | _, word⟩
  · simp only [lsagForkStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact lsagInsertForkTable_tableSpec hspec
    · exact hspec
    · exact hspec
  · simp only [lsagForkStep, ↓reduceIte]
    cases hlu : st.table.find? (fun e => e.point == word) with
    | some e =>
      simpa only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using hspec
    | none =>
      have hlen' : st.hashCount < banks.answers.length := hlen rfl (by simp [hlu])
      cases hans : banks.answers[st.hashCount]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp hans) (not_le.mpr hlen')
      | some ans =>
        simpa only [Option.isNone_none, Bool.and_true, ↓reduceIte] using
          lsagTableQuerySpec_append_query hspec hlen' hans

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
