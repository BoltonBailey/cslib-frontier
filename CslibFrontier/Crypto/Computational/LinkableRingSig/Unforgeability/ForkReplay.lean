/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkProg
public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.IdealGame
import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkExtract
import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.ForkExtractor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Bank-Replay Equivalence, Saved-Coin Guards, and Two-Pass Correspondence for Word-Level LSAG

This module connects the typed forking program (`ForkProg`, `ForkExtract`) to the ideal-signing
random-oracle world (`IdealSign`):

* Pre-sampled simulation-bank equivalence (`lsag_idealRO_eq_bankReplay`) and verification
  equivalence (`lsagTypedVerifyList_interpret_eq`).
* Acceptance-to-target selection (`lsagSelectTarget_of_eufCmaAccept`,
  `lsagSelectTarget_of_linkAccept`) and saved-coin replay guards (`lsagReplayGuardProg`,
  `lsagReplayCore_guard_eq_program`, `lsagReplayCore_ideal_support_enc`).
* Guess-independence (`lsagDetRun_congr_guess`, `lsagSelectTarget_congr_guess`), two-pass
  correspondence (`lsagTwoForkPasses_eq_onTapes_of_fork`), and fork-context updates
  (`lsagBuildForkContext_update_eq`).

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagReplayGuardProg`: saved-coin replay wrapper
  guarding against decoding/query-bound failures.

## Main results

* `lsag_idealRO_eq_bankReplay`, `lsagTypedVerifyList_interpret_eq`: equivalence between ideal-RO
  execution and pre-sampled bank replay.
* `lsagSelectTarget_of_eufCmaAccept`, `lsagSelectTarget_of_linkAccept`: acceptance implies valid
  target selection.
* `lsagReplayCore_guard_eq_program`, `lsagTwoForkPasses_eq_onTapes_of_fork`,
  `lsagBuildForkContext_update_eq`: replay-guard and two-pass forking correspondence.
-/

public section

namespace Cslib.Crypto

open scoped NNReal ENNReal
open Cslib.Encoding Cslib.Probability
open _root_.Turing.MultiTapeTM (ComputableInPolyTime Decoder encUnary ofBits)

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Ideal-bank replay equivalence and verification correspondence -/

private theorem lsagTypedForkStep_bank_eq_idealRO (ctx : WordLSAGForkContext F)
    {m ringMax : ℕ} (beta : ZMod (F.order ctx.desc)) (hbeta : ctx.beta = beta.val)
    (q : Bool × List Bool) (st : WordLSAGForkState)
    (hq : q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax) :
    (F.lsagIdealSignBankPMF ctx.desc m ringMax).bind (fun y =>
      (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        ((F.lsagTypedForkStepWithBank ctx y m q).run st)).map
          (fun r => (r.1, lsagForkEraseState r.2))) =
    F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta q (lsagForkEraseState st) := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagTypedForkStepWithBank, lsagIdealROHandler, StateT.run]
    simp only [Bool.false_eq_true, ↓reduceIte]
    set req := decoderWordLSAGSignReq.decode word
    split_ifs with hpre hpk
    · have hpos : 0 < req.ring.length := by
        cases hr : req.ring with
        | nil => simp [lsagSignPrecheck, hr] at hpre
        | cons _ _ => exact Nat.succ_pos _
      have hb := F.lsagIdealSignBank_eq_lsagSignIdeal ctx.desc m ringMax ctx.tagBase
        (F.smul (ctx.desc, beta.val, req.ring.getD req.signerIdx [])) req.ring req.msg st.table
        hpos (hq rfl)
      have hb' := congrArg (PMF.map fun r => (r.1, LSAGOracleState.mk r.2
        ((req.ring, req.msg) :: st.signedPairs)
        (req.ring.getD req.signerIdx [] :: st.signedHonestKeys))) hb
      simp_rw [← PMF.bind_pure_comp] at hb'
      simpa only [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map,
        PMF.monad_bind_eq_bind, PMF.map_comp, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def, lsagForkEraseState, hbeta] using hb'
    · simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.bind_const,
        lsagForkEraseState]
    · simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.bind_const,
        lsagForkEraseState]
  · dsimp only [lsagTypedForkStepWithBank, lsagIdealROHandler, StateT.run, lsagHashStep,
      lsagForkEraseState]
    simp only [↓reduceIte]
    rw [lookup_eraseTags]
    cases st.table.find? (fun e => e.point == word) with
    | some e =>
      simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.bind_const]
    | none =>
      rw [PMF.bind_const]
      simp only [Option.map_none, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
        PMF.map_bind, PMF.pure_map]
      rfl

private def lsagMixBanks {Q_adv : ℕ} (u : ℕ)
    (pref v : Fin Q_adv → WordLSAGSignBank) : Fin Q_adv → WordLSAGSignBank :=
  fun i => if i.val < u then pref i else v i

private theorem lsagMixBanks_update {Q_adv u : ℕ} (hu : u < Q_adv)
    (pref v : Fin Q_adv → WordLSAGSignBank) (y : WordLSAGSignBank) :
    lsagMixBanks u pref (Function.update v ⟨u, hu⟩ y) =
      lsagMixBanks (u + 1) (Function.update pref ⟨u, hu⟩ y) v := by
  funext i
  by_cases hlt : i.val < u
  · have hne : i ≠ ⟨u, hu⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    simp [lsagMixBanks, hlt, Nat.lt_succ_of_lt hlt, Function.update_of_ne hne]
  · by_cases heq : i.val = u
    · have hi : i = ⟨u, hu⟩ := Fin.ext heq; subst hi; simp [lsagMixBanks]
    · have hgt : u + 1 ≤ i.val := by omega
      have hne : i ≠ ⟨u, hu⟩ := fun h => heq (congrArg Fin.val h)
      simp [lsagMixBanks, hlt, Nat.not_lt_of_ge hgt, Function.update_of_ne hne]

private theorem lsagTypedForkStepWithBank_used (ctx : WordLSAGForkContext F) (y : WordLSAGSignBank)
    (m : ℕ) (q : Bool × List Bool) (st : WordLSAGForkState) (ans : List Bool)
    (st' : WordLSAGForkState)
    (hmem : (ans, st') ∈ (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
      ((F.lsagTypedForkStepWithBank ctx y m q).run st)).support) :
    st'.used = st.used + 1 := by
  rcases q with ⟨_ | _, word⟩
  all_goals
    dsimp only [lsagTypedForkStepWithBank, StateT.run] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte] at hmem
    try split_ifs at hmem
    try split at hmem
  all_goals
    simp only [interp_norm] at hmem
    supp_cases hmem
    rfl

private theorem lsag_idealRO_eq_bankReplay_aux
    (ctx : WordLSAGForkContext F) {m ringMax Q_adv : ℕ} (beta : ZMod (F.order ctx.desc))
    (hbeta : ctx.beta = beta.val)
    {prog : OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)} {N : ℕ}
    (hd : prog.IsQueryBounded N)
    (hq : prog.QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)) :
    ∀ (st : WordLSAGForkState) (pref : Fin Q_adv → WordLSAGSignBank), st.used + N ≤ Q_adv →
      ((PMF.iid (F.lsagIdealSignBankPMF ctx.desc m ringMax) Q_adv).bind fun v =>
        ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          ((OracleComp.interpret
            (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
            (F.lsagTypedForkStep ctx (List.ofFn (lsagMixBanks st.used pref v)) m)
            prog).run st)).map (Prod.map id lsagForkEraseState))) =
      ProbOracleComp.runWith
        (F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta)
        (OracleComp.interpret (fun q => ProbOracleComp.query q) prog)
        (lsagForkEraseState st) := by
  induction hd with
  | pure x N =>
    intro st pref _
    simp [ProbOracleComp.runWith_pure, OracleComp.interpret_pure, StateT.run_pure,
      PMF.pure_map, PMF.bind_const]
  | liftBind req cont N _ ih =>
    intro st pref hle
    obtain ⟨hreq, hcontQ⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
    have hu' : st.used < Q_adv := by omega
    conv_lhs =>
      rw [← PMF.iid_bind_update (F.lsagIdealSignBankPMF ctx.desc m ringMax) ⟨st.used, hu'⟩]
      simp only [PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm]
    have hbody : ∀ y : WordLSAGSignBank,
        ((PMF.iid (F.lsagIdealSignBankPMF ctx.desc m ringMax) Q_adv).bind fun v =>
          ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
            ((OracleComp.interpret
              (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
              (F.lsagTypedForkStep ctx (List.ofFn (lsagMixBanks st.used pref
                (Function.update v ⟨st.used, hu'⟩ y))) m)
              (OracleComp.query (spec := fun _ : Bool × List Bool => List Bool) req >>= cont)).run
                st)).map (Prod.map id lsagForkEraseState))) =
        ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          ((F.lsagTypedForkStepWithBank ctx y m req).run st)).map
            (fun r => (r.1, lsagForkEraseState r.2))).bind fun r =>
          ProbOracleComp.runWith (F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta)
            (OracleComp.interpret (fun q => ProbOracleComp.query q) (cont r.1)) r.2 := by
      intro y
      have hstep : ∀ v : Fin Q_adv → WordLSAGSignBank,
          (F.lsagTypedForkStep ctx (List.ofFn (lsagMixBanks st.used pref
            (Function.update v ⟨st.used, hu'⟩ y))) m req).run st =
          (F.lsagTypedForkStepWithBank ctx y m req).run st := fun v => by
        dsimp only [lsagTypedForkStep, StateT.run]
        have hget : (List.ofFn (lsagMixBanks st.used pref
            (Function.update v ⟨st.used, hu'⟩ y))).getD st.used ⟨[], []⟩ = y := by
          simp [List.getD_eq_getElem?_getD, hu', lsagMixBanks]
        rw [hget]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        PMF.monad_bind_eq_bind, PMF.map_bind]
      simp_rw [hstep, lsagMixBanks_update hu' pref _ y]
      rw [PMF.bind_comm, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      have hsu := F.lsagTypedForkStepWithBank_used ctx y m req st r.1 r.2 hr
      rw [← hsu]
      exact ih r.1 (hcontQ r.1) r.2 (Function.update pref ⟨st.used, hu'⟩ y) (by omega)
    simp_rw [hbody, ← PMF.bind_bind]
    rw [F.lsagTypedForkStep_bank_eq_idealRO ctx beta hbeta req st hreq, OracleComp.interpret_bind,
      OracleComp.interpret_query, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]

/-- Interpreting `prog` under pre-sampled i.i.d. `lsagIdealSignBankPMF` banks and erasing fork
tags equals running `prog` under `lsagIdealROHandler`. -/
theorem lsag_idealRO_eq_bankReplay (ctx : WordLSAGForkContext F) {m ringMax Q_adv : ℕ}
    (beta : ZMod (F.order ctx.desc)) (hbeta : ctx.beta = beta.val)
    {prog : OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)}
    (hd : prog.IsQueryBounded Q_adv)
    (hq : prog.QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)) :
    ((PMF.iid (F.lsagIdealSignBankPMF ctx.desc m ringMax) Q_adv).bind fun v =>
      ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        ((OracleComp.interpret
          (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
          (F.lsagTypedForkStep ctx (List.ofFn v) m) prog).run ⟨[], [], [], 0, 0, 0⟩)).map
            (Prod.map id lsagForkEraseState))) =
      ProbOracleComp.runWith
        (F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta)
        (OracleComp.interpret (fun q => ProbOracleComp.query q) prog) {} := by
  have h := F.lsag_idealRO_eq_bankReplay_aux (m := m) (Q_adv := Q_adv) ctx beta hbeta hd hq
    ⟨[], [], [], 0, 0, 0⟩ (fun _ => ⟨[], []⟩) (by simp)
  have hmix : lsagMixBanks 0 (fun _ : Fin Q_adv => (⟨[], []⟩ : WordLSAGSignBank)) = id :=
    funext fun v => funext fun i => by simp [lsagMixBanks]
  rw [hmix] at h
  simpa [lsagForkEraseState] using h

private theorem lsagTypedVerifyStep_interpret_eq (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (fg : WordLSAGForge) (acc : LSAGVerifyAcc) (t : ℕ) :
    (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
      (F.lsagTypedVerifyStep d m hWord fg acc t)).map
        (fun a => ((t + 1, a.curC), a.tbl.map fun e => (e.point, e.ans))) =
    ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagVerifyStep d m hWord fg.ring fg.msg fg.sig (t, acc.curC))
      (acc.tbl.map fun e => (e.point, e.ans)) := by
  dsimp only [lsagTypedVerifyStep, lsagVerifyStep, lsagHashStep, lsagStepPt]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure]
  rw [lookup_eraseTags]
  cases acc.tbl.find? (fun e => e.point == lsagHashPointWord fg.ring fg.sig.keyImage fg.msg
      (F.lsagStepCommitWord d hWord fg.sig.keyImage (fg.ring.getD t []) (fg.sig.resp.getD t [])
        acc.curC).1
      (F.lsagStepCommitWord d hWord fg.sig.keyImage (fg.ring.getD t []) (fg.sig.resp.getD t [])
        acc.curC).2) with
  | some e =>
    simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.pure_bind]
  | none =>
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map,
      Option.map_none, PMF.bind_map]
    rfl

private theorem lsagTypedVerifyFold_interpret_eq (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (fg : WordLSAGForge) :
    ∀ (k : ℕ) (cur0 : List Bool) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ),
      (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        ((List.range k).foldlM (F.lsagTypedVerifyStep d m hWord fg)
          ⟨cur0, tbl0, cnt0⟩)).map
          (fun a => ((k, a.curC), a.tbl.map fun e => (e.point, e.ans))) =
      ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (OracleComp.iterate k (F.lsagVerifyStep d m hWord fg.ring fg.msg fg.sig) (0, cur0))
        (tbl0.map fun e => (e.point, e.ans)) := by
  intro k
  induction k with
  | zero =>
    intro cur0 tbl0 cnt0
    simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, OracleComp.interpret_pure,
      PMF.pure_map]
  | succ k ih =>
    intro cur0 tbl0 cnt0
    simp only [List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure,
      OracleComp.iterate_succ, OracleComp.interpret_bind, ProbOracleComp.runWith_bind,
      PMF.monad_bind_eq_bind, PMF.map_bind, ← ih cur0 tbl0 cnt0, PMF.bind_map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun a =>
      F.lsagTypedVerifyStep_interpret_eq d m hWord fg a k)

private theorem lsagTypedVerifyOne_interpret_eq (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (st : LSAGVerifyRes) (fg : WordLSAGForge) :
    (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
      (F.lsagTypedVerifyOne d m hWord st fg)).map
        (fun r => (r.ok, r.table.map fun e => (e.point, e.ans))) =
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
      (st.table.map fun e => (e.point, e.ans))).map (fun r => (st.ok && r.1, r.2)) := by
  dsimp only [lsagTypedVerifyOne, lsagVerifyWord]
  split_ifs
  · have hfold := F.lsagTypedVerifyFold_interpret_eq d m hWord fg fg.ring.length fg.sig.c0
      st.table st.count
    have hmap := congrArg
      (PMF.map fun r : (ℕ × List Bool) × _ => (st.ok && (r.1.2 == fg.sig.c0), r.2)) hfold
    simp only [PMF.map_comp, Function.comp_def] at hmap
    rw [← PMF.bind_pure_comp] at hmap
    simpa only [OracleComp.interpret_bind, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, ProbOracleComp.runWith_map,
      PMF.map_comp, Function.comp_def, Prod.map, id_eq] using hmap
  · simp [OracleComp.interpret_pure, ProbOracleComp.runWith_pure, PMF.pure_map]

/-- Interpreting `lsagTypedVerifyList` under uniform `Hash` answers and erasing tags equals
running `lsagVerifyWord` over the list under `lsagHashStep`. -/
theorem lsagTypedVerifyList_interpret_eq (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (sigs : List WordLSAGForge) :
    ∀ (st : LSAGVerifyRes),
      (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        (sigs.foldlM (F.lsagTypedVerifyOne d m hWord) st)).map
          (fun r => (r.ok, r.table.map fun e => (e.point, e.ans))) =
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (sigs.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
        (st.table.map fun e => (e.point, e.ans))).map (fun r => (st.ok && r.1.all id, r.2)) := by
  induction sigs with
  | nil =>
    intro st; simp [ProbOracleComp.runWith_pure, OracleComp.interpret_pure, PMF.pure_map]
  | cons fg rest ih =>
    intro st
    simp only [List.foldlM_cons, List.mapM_cons, bind_pure_comp, OracleComp.interpret_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, PMF.map_bind,
      PMF.monad_bind_eq_bind]
    have hlhs :
        (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          (F.lsagTypedVerifyOne d m hWord st fg)).bind (fun r =>
          (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
            (rest.foldlM (F.lsagTypedVerifyOne d m hWord) r)).map
              (fun r2 => (r2.ok, r2.table.map fun e => (e.point, e.ans)))) =
        ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          (F.lsagTypedVerifyOne d m hWord st fg)).map
            (fun r => (r.ok, r.table.map fun e => (e.point, e.ans)))).bind fun p =>
          (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
            (rest.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig) p.2).map
              (fun r2 => (p.1 && r2.1.all id, r2.2)) := by
      rw [PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun r => ih r)
    rw [hlhs, F.lsagTypedVerifyOne_interpret_eq d m hWord st fg, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun b1 => ?_)
    simp only [Function.comp_def, PMF.map_comp, Prod.map, id_eq, List.all_cons, Bool.and_assoc]

/-! ### Acceptance-to-target selection and saved-coin replay adapter -/

private theorem lsag_exists_unaccounted_of_allUnlinked (ctx : WordLSAGForkContext F)
    (out : WordLSAGLinkOut) (st : LSAGOracleState)
    (hunl : lsagAllUnlinked (out.sigs.map WordLSAGForge.sig) = true)
    (hlt : out.corruptKeys.length + st.signedHonestKeys.dedup.length < out.sigs.length) :
    let knownKI := (out.corruptKeys.map fun p => F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
      (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk))
    (out.sigs.find? fun fg => !knownKI.contains fg.sig.keyImage).isSome = true := by
  classical
  intro knownKI
  by_contra hnone
  have hfn : out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage) = none := by
    cases h : out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage) with
    | none => rfl
    | some _ => rw [h] at hnone; exact False.elim (hnone rfl)
  have hsub : (out.sigs.map fun fg => fg.sig.keyImage).toFinset ⊆ knownKI.toFinset := by
    intro ki hmem
    rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨fg, hfg, rfl⟩
    simpa [List.mem_toFinset, List.contains_iff_mem] using List.find?_eq_none.mp hfn fg hfg
  have hnodup : (out.sigs.map fun fg => fg.sig.keyImage).Nodup := by
    simpa [List.map_map, Function.comp_def] using lsagAllUnlinked_nodup hunl
  have hcard1 : out.sigs.length ≤ knownKI.toFinset.card := by
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnodup, List.length_map] at this
  have hmap : (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)).toFinset.card ≤
      st.signedHonestKeys.dedup.length := by
    have h1 : (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)).toFinset =
        st.signedHonestKeys.toFinset.image (fun pk => F.smul (ctx.desc, ctx.beta, pk)) := by
      ext x; simp
    have h2 : st.signedHonestKeys.toFinset.card = st.signedHonestKeys.dedup.length := by
      simpa [List.toFinset_dedup] using
        List.toFinset_card_of_nodup (List.nodup_dedup st.signedHonestKeys)
    exact h2 ▸ h1 ▸ Finset.card_image_le
  have hcard2 : knownKI.toFinset.card ≤
      out.corruptKeys.length + st.signedHonestKeys.dedup.length := by
    have hU : knownKI.toFinset =
        (out.corruptKeys.map fun p => F.smul (ctx.desc, ofBits p.2, ctx.tagBase)).toFinset ∪
        (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)).toFinset := by
      ext x; simp [knownKI]
    rw [hU]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add ((List.toFinset_card_le _).trans (by simp)) hmap)
  omega

/-- EUF-CMA acceptance implies `lsagSelectTarget false` succeeds on `[fg]`. -/
theorem lsagSelectTarget_of_eufCmaAccept (ctx : WordLSAGForkContext F) (fg : WordLSAGForge)
    (forkSt : WordLSAGForkState)
    (hver : F.lsagVerifyFormat ctx.desc ctx.chalBits ctx.tagBase fg.ring fg.sig = true)
    (hacc : lsagEufCmaAccept ctx.pkList fg (lsagForkEraseState forkSt) true = true) :
    let sel := F.lsagSelectTarget false ctx (encWordLSAGForge fg) forkSt
    sel.preOk = true ∧ sel.verifySigs = [fg] ∧ 0 < sel.target.ring.length := by
  simp only [lsagEufCmaAccept, Bool.true_and, Bool.and_eq_true, lsagForkEraseState] at hacc
  simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte,
    decoderWordLSAGForge.decode_enc fg, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  exact ⟨hacc, trivial, F.lsagVerifyFormat_ring_pos hver⟩

/-- Linkability acceptance implies `lsagSelectTarget true` selects an unaccounted target forgery. -/
theorem lsagSelectTarget_of_linkAccept (ctx : WordLSAGForkContext F) (out : WordLSAGLinkOut)
    (forkSt : WordLSAGForkState)
    (hfmt : ∀ fg ∈ out.sigs,
      F.lsagVerifyFormat ctx.desc ctx.chalBits ctx.tagBase fg.ring fg.sig = true)
    (hacc : F.lsagLinkabilityAccept ctx.desc ctx.pkList out
      (lsagForkEraseState forkSt) (out.sigs.map fun _ => true) = true) :
    let sel := F.lsagSelectTarget true ctx (encWordLSAGLinkOut out) forkSt
    sel.preOk = true ∧ sel.verifySigs = out.sigs ∧ 0 < sel.target.ring.length := by
  simp only [lsagLinkabilityAccept, Bool.and_eq_true, lsagForkEraseState] at hacc
  rcases hacc with ⟨⟨⟨⟨⟨hcor, _⟩, _⟩, hring⟩, hunl⟩, hlt⟩
  have hopt := F.lsag_exists_unaccounted_of_allUnlinked ctx out (lsagForkEraseState forkSt) hunl
    (of_decide_eq_true hlt)
  simp only [lsagSelectTarget, ↓reduceIte, decoderWordLSAGLinkOut.decode_enc out,
    beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  cases hf : out.sigs.find? (fun fg => !((out.corruptKeys.map fun p =>
      F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
      (forkSt.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk))).contains
        fg.sig.keyImage) with
  | none => rw [lsagForkEraseState] at hopt; dsimp only at hopt; rw [hf] at hopt; contradiction
  | some tfg =>
    exact ⟨⟨⟨hcor, hring⟩, rfl⟩, trivial,
      F.lsagVerifyFormat_ring_pos (hfmt tfg (List.mem_of_find?_eq_some hf))⟩

/-- Public-input length guard wrapping an adversary program so it returns a default value on
oversized inputs. -/
@[expose] noncomputable def lsagReplayGuardProg {Out : Type} {encOut : Out ↪ List Bool}
    (decOut : Decoder encOut)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (pubC pubD : ℕ) (x : ℕ × WordLSAGPublicInput F) : FunctionOracleComp Bool Out :=
  if (encProd encUnary (encWordLSAGPublicInput F) x).length ≤ pubC * (x.1 + 1) ^ pubD then
    program x
  else
    pure (decOut.decode [])

/-- Uniform polynomial query-count and ring-length bounds for `lsagReplayGuardProg` from
`IsOraclePPTOn`. -/
theorem lsagReplayGuardProg_query_bounds {Out : Type} {encOut : Out ↪ List Bool}
    (decOut : Decoder encOut)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encOut program)
    (pubC pubD : ℕ) :
    ∃ (Q_real ringMaxReal : ℕ → ℕ),
      ComputableInPolyTime Q_real encUnary encUnary ∧
      ComputableInPolyTime ringMaxReal encUnary encUnary ∧
      ∀ n (d : F.Desc) (hWord : List Bool) (pkList : List (List Bool)),
        (F.lsagReplayGuardProg decOut program pubC pubD
          (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
        (F.lsagReplayGuardProg decOut program pubC pubD
          (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
          (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤
            ringMaxReal n) := by
  obtain ⟨qc, qd, hqb⟩ := hprog.query_bounds
  obtain ⟨dc, dd, hringB⟩ := length_decoderWordLSAGSignReq_ring_le
  let Q_real : ℕ → ℕ := fun n => qc * (pubC * (n + 1) ^ pubD + 1) ^ qd
  let ringMaxReal : ℕ → ℕ := fun n => dc * (Q_real n + 1) ^ dd
  refine ⟨Q_real, ringMaxReal, by dsimp only [Q_real]; fun_prop,
    by dsimp only [ringMaxReal, Q_real]; fun_prop, fun n d hWord pkList => ?_⟩
  dsimp only [lsagReplayGuardProg]
  split_ifs with hlen
  · obtain ⟨h1, h2⟩ := hqb (n, ⟨d, hWord, pkList⟩)
    have hpow : qc * ((encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, hWord, pkList⟩)).length + 1) ^ qd ≤ Q_real n :=
      Nat.mul_le_mul_left qc (Nat.pow_le_pow_left (by omega) qd)
    refine ⟨h1.mono hpow, h2.mono fun req hreq _ => ?_⟩
    exact (hringB req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left
      (by omega : req.2.length + 1 ≤ Q_real n + 1) dd))
  · exact ⟨OracleComp.IsCostBounded.pure _ _, OracleComp.QueriesSatisfy.pure _⟩

/-- Transfer explicit bounded-input query bounds of `program` to `lsagReplayGuardProg`. -/
theorem lsagReplayGuardProg_query_bounds_of_bounded {Out : Type} {encOut : Out ↪ List Bool}
    (decOut : Decoder encOut)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (pubC pubD : ℕ) (setup : ℕ → PMF F.Desc) (Q_real ringMaxReal : ℕ → ℕ) (n : ℕ)
    (hqb : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, hWord, pkList⟩)).length ≤ pubC * (n + 1) ^ pubD →
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false →
          (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n)) :
    ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (F.lsagReplayGuardProg decOut program pubC pubD
        (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (F.lsagReplayGuardProg decOut program pubC pubD
        (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false →
          (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n) := by
  intro d hd hWord pkList
  dsimp only [lsagReplayGuardProg]
  split_ifs with hlen
  · exact hqb d hd hWord pkList hlen
  · exact ⟨OracleComp.IsCostBounded.pure _ _, OracleComp.QueriesSatisfy.pure _⟩

/-- Guarding `program` leaves `lsagGenericGameReal` unchanged when all real public inputs satisfy
the polynomial length bound. -/
theorem lsagGenericGameReal_guard_eq {Out Ver : Type} {encOut : Out ↪ List Bool}
    (decOut : Decoder encOut) (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (pubC pubD : ℕ) (n : ℕ)
    (hlen : ∀ d ∈ (setup n).support,
      ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
      ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
        (encProd encUnary (encWordLSAGPublicInput F)
          (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubC * (n + 1) ^ pubD) :
    F.lsagGenericGameReal setup ringSize chalBits program verifyProg accept n =
      F.lsagGenericGameReal setup ringSize chalBits
        (F.lsagReplayGuardProg decOut program pubC pubD) verifyProg accept n := by
  unfold lsagGenericGameReal
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd =>
    Probability.PMF.bind_congr_on_support _ _ _ fun hWord hh =>
    Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
  simp only [lsagReplayGuardProg, hlen d hd hWord hh kp hkp, ↓reduceIte]

private theorem lsagReplayCore_runWith_eq_encOut {Out : Type} {encOut : Out ↪ List Bool}
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (M : LSAGReplayMachine) (ctx : WordLSAGForkContext F)
    (hrun : M.RunsProgram encOut program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩))
    (hlen : (encProd encUnary (encWordLSAGPublicInput F)
      (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)).length ≤
      M.pubC * (ctx.secParam + 1) ^ M.pubD)
    (oracle : Bool × List Bool → StateT LSAGOracleState PMF (List Bool)) :
    (BitString.uniformList (M.stepBudget ctx.secParam)).bind (fun tape =>
      ProbOracleComp.runWith oracle
        (OracleComp.interpret (fun q => ProbOracleComp.query q)
          (F.lsagReplayCore M ctx tape)) {}) =
      ProbOracleComp.runWith oracle
        (encOut <$> program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)) {} := by
  have hck : M.c * ((encProd encUnary (encWordLSAGPublicInput F)
      (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)).length + 1) ^ M.dm ≤
      M.stepBudget ctx.secParam :=
    Nat.mul_le_mul_left M.c (Nat.pow_le_pow_left (by omega) M.dm)
  rw [hrun LSAGOracleState oracle {}, ← BitString.uniformList_take hck, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun tape => ?_)
  rw [← F.lsagSavedReplay_eq_interpret_lift M ctx tape]
  simp only [lsagSavedReplay, hlen, ↓reduceIte, Function.comp_def]

/-- Running `program` in the ideal RO equals sampling a uniform coin tape and running
`lsagReplayCore`, then decoding the raw output word. -/
theorem lsagReplayCore_guard_eq_program {Out : Type} {encOut : Out ↪ List Bool}
    (decOut : Decoder encOut) {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (M : LSAGReplayMachine) (ctx : WordLSAGForkContext F)
    (hrun : M.RunsProgram encOut program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩))
    (hlen : (encProd encUnary (encWordLSAGPublicInput F)
      (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)).length ≤
      M.pubC * (ctx.secParam + 1) ^ M.pubD) :
    ProbOracleComp.runWith
      (F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
        (ctx.beta : ZMod (F.order ctx.desc)))
      (program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)) {} =
      (BitString.uniformList (M.stepBudget ctx.secParam)).bind fun tape =>
        (ProbOracleComp.runWith
          (F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
            (ctx.beta : ZMod (F.order ctx.desc)))
          (OracleComp.interpret (fun q => ProbOracleComp.query q)
            (F.lsagReplayCore M ctx tape)) {}).map (Prod.map decOut.decode id) := by
  set oracle := F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
    (ctx.beta : ZMod (F.order ctx.desc))
  rw [← PMF.map_bind, F.lsagReplayCore_runWith_eq_encOut M ctx hrun hlen oracle,
    ProbOracleComp.runWith_map, PMF.map_comp]
  have hm : Prod.map decOut.decode (id : LSAGOracleState → LSAGOracleState) ∘
      Prod.map encOut id = id := by ext ⟨o, st⟩ <;> simp [decOut.decode_enc]
  rw [hm, PMF.map_id]

/-- Every output in the ideal-RO support of `lsagReplayCore` is a canonical encoding of length at
most `M.stepBudget ctx.secParam`. -/
theorem lsagReplayCore_ideal_support_enc {Out : Type} {encOut : Out ↪ List Bool}
    (decOut : Decoder encOut) {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (M : LSAGReplayMachine) (ctx : WordLSAGForkContext F)
    (hrun : M.RunsProgram encOut program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩))
    (hlen : (encProd encUnary (encWordLSAGPublicInput F)
      (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)).length ≤
      M.pubC * (ctx.secParam + 1) ^ M.pubD)
    (tape : List Bool) (htape : tape ∈ (BitString.uniformList (M.stepBudget ctx.secParam)).support)
    (rawOut : List Bool) (st : LSAGOracleState)
    (hmem : (rawOut, st) ∈ (ProbOracleComp.runWith
      (F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
        (ctx.beta : ZMod (F.order ctx.desc)))
      (OracleComp.interpret (fun q => ProbOracleComp.query q)
        (F.lsagReplayCore M ctx tape)) {}).support) :
    rawOut = encOut (decOut.decode rawOut) ∧ rawOut.length ≤ M.stepBudget ctx.secParam := by
  set fullIn := encProd encUnary (encWordLSAGPublicInput F)
    (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)
  set oracle := F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
    (ctx.beta : ZMod (F.order ctx.desc))
  have hmemAll : (rawOut, st) ∈ (ProbOracleComp.runWith oracle
      (encOut <$> program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)) {}).support :=
    F.lsagReplayCore_runWith_eq_encOut M ctx hrun hlen oracle ▸
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨tape, htape, hmem⟩
  rw [ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hmemAll
  obtain ⟨⟨out, st'⟩, _, heq⟩ := hmemAll
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  refine ⟨congrArg encOut (decOut.decode_enc out).symm, ?_⟩
  have hrunEq : ProbOracleComp.runWith oracle
      (OracleComp.interpret (fun q => ProbOracleComp.query q) (F.lsagReplayCore M ctx tape)) {} =
      (OracleComp.interpret (m := StateT LSAGOracleState PMF) oracle
        (F.lsagReplayCore M ctx tape)).run {} := by
    rw [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
    exact congrArg (fun f => (OracleComp.interpret (m := StateT LSAGOracleState PMF) f
      (F.lsagReplayCore M ctx tape)).run {})
      (funext fun q => ProbOracleComp.interpret_query _ _ (q.1, q.2))
  rw [hrunEq] at hmem
  dsimp only [lsagReplayCore] at hmem
  rw [ite_eq_left hlen] at hmem
  exact (M.machine.length_output_runCoins_le (fun op word => OracleComp.query (op, word))
    oracle (tape.take (M.c * (fullIn.length + 1) ^ M.dm)) fullIn (encOut out) {} st' hmem).trans
    ((List.length_take_le _ _).trans
      (Nat.mul_le_mul_left M.c (Nat.pow_le_pow_left (by omega) M.dm)))

/-! ### Guess-independence, two-pass correspondence, and exponent sampling closeness -/

/-- `lsagDetRun` depends only on `(desc, tagBase, pkList, beta)` of `ctx`. -/
theorem lsagDetRun_congr_guess {ctx1 ctx2 : WordLSAGForkContext F}
    (hd : ctx1.desc = ctx2.desc) (ht : ctx1.tagBase = ctx2.tagBase)
    (hp : ctx1.pkList = ctx2.pkList) (hb : ctx1.beta = ctx2.beta)
    (banks : WordLSAGForkBanks) {α : Type}
    (prog : OracleComp (fun _ : Bool × List Bool => List Bool) α) (st : WordLSAGForkState) :
    F.lsagDetRun ctx1 banks prog st = F.lsagDetRun ctx2 banks prog st := by
  have hstep : ∀ req s, F.lsagForkStep ctx1 banks req s = F.lsagForkStep ctx2 banks req s := by
    intro req s
    cases ctx1
    cases ctx2
    dsimp only at hd ht hp hb
    subst hd ht hp hb
    rfl
  induction prog generalizing st with
  | pure a => rfl
  | liftBind q cont ih =>
    simp only [lsagDetRun, hstep]
    exact ih _ _

/-- `lsagSelectTarget` depends only on `(desc, tagBase, pkList, beta)` of `ctx`. -/
theorem lsagSelectTarget_congr_guess (isLink : Bool) {ctx1 ctx2 : WordLSAGForkContext F}
    (hd : ctx1.desc = ctx2.desc) (ht : ctx1.tagBase = ctx2.tagBase)
    (hp : ctx1.pkList = ctx2.pkList) (hb : ctx1.beta = ctx2.beta)
    (rawOut : List Bool) (st : WordLSAGForkState) :
    F.lsagSelectTarget isLink ctx1 rawOut st = F.lsagSelectTarget isLink ctx2 rawOut st := by
  cases ctx1
  cases ctx2
  dsimp only at hd ht hp hb
  subst hd ht hp hb
  rfl

/-- `F.sampleExp n d` is within `1 / 2 ^ n` of `ZMod.val` of a uniform `ZMod (F.order d)`. -/
theorem lsag_closeTo_sampleExp_val (n : ℕ) (d : F.Desc) :
    CloseTo (ProbComp.eval (F.sampleExp n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val) (1 / 2 ^ n : ℝ≥0) := by
  have hlt : ∀ {b : ℕ}, b ∈ (ProbComp.eval (F.sampleExp n d)).support → b < F.order d := by
    intro b hb
    rw [PrimeOrderGroupFamily.sampleExp, ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hb
    rcases hb with ⟨x, _, rfl⟩
    exact Nat.mod_lt x.val (F.prime_order d).pos
  have hself : (ProbComp.eval (F.sampleExp n d)).map (fun b : ℕ => (b : ZMod (F.order d)).val) =
      ProbComp.eval (F.sampleExp n d) := by
    rw [← PMF.bind_pure_comp]
    conv_rhs => rw [← PMF.bind_pure (ProbComp.eval (F.sampleExp n d))]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun b hb =>
      congrArg PMF.pure (ZMod.val_natCast_of_lt (hlt hb))
  simpa only [PMF.map_comp, Function.comp_def, hself] using
    (F.closeTo_uniform_sampleExp n d).symm.map ZMod.val

private theorem lsagGenericForkFinish_of_forkProg (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv Q_fork : ℕ) (hle : Q_adv + Q_adv ≤ Q_fork)
    (s : LSAGTypedSeed F m ringSize Q_adv)
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n Q_adv s) s.tape).IsQueryBounded Q_adv)
    (ans : Fin Q_fork → BitString m) {j : ℕ}
    (ho : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv s) (List.ofFn ans)).1.1 = some j) :
    F.lsagGenericForkFinish isLink ⟨F.lsagTypedSeedCtx n Q_adv s, s.tape,
      ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (ans i)⟩⟩
      (F.lsagSeedDetRun M n Q_adv s ans) =
    (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv s) (List.ofFn ans)).1.2 := by
  have hp := (F.lsagTypedForkProg_runWithAnswers isLink M n m ringSize Q_adv Q_adv Q_fork
    s ans hadv hle).1 j ho
  have hmax := hp.maxTag_eq
  have hmaxLe : j + 1 ≤ (List.ofFn fun i : Fin Q_fork => List.ofFn (ans i)).length := by
    have hjlt := hp.j_lt
    have hlenQ := hp.len_le
    simp only [List.length_ofFn]
    omega
  rw [hp.out_eq]
  unfold lsagGenericForkFinish lsagFinWalk
  have hcb : (F.lsagTypedSeedCtx n Q_adv s).chalBits = m := rfl
  have hmv : (F.lsagTypedSeedCtx n Q_adv s).maxVerify = Q_adv := rfl
  dsimp only
  simp only [hcb, hmv]
  split_ifs with hif
  · rw [hmax]
  · exfalso
    apply hif
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hp.preOk, hp.ring_pos⟩, hp.totalVerify_le⟩, hp.ver_ok⟩, hp.kStar_eq⟩,
      by rw [hmax]; exact Nat.succ_pos _⟩, hp.qNext_pos⟩, hp.qNext_eq⟩, by rw [hmax]; exact hmaxLe⟩

/-- On any pair of tapes that forks `lsagTypedForkProg`, `lsagTwoForkPasses` deterministically
outputs `lsagForkOutput s.desc f1 f2`. -/
theorem lsagTwoForkPasses_eq_onTapes_of_fork (isLink : Bool) (M : LSAGReplayMachine)
    (n m ringSize Q_adv Q_fork : ℕ) (hle : Q_adv + Q_adv ≤ Q_fork)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ans1 ans2 : Fin Q_fork → BitString m)
    (j : Fin Q_fork) {idx1 idx2 : Option ℕ} {f1 f2 : WordLSAGForkOut} {q1 q2 : List (List Bool)}
    (hadv : (F.lsagReplayCore M (F.lsagTypedSeedCtx n Q_adv s) s.tape).IsQueryBounded Q_adv)
    (hon : Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
        (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv))
      s ans1 ans2 = some (j, ((idx1, f1), q1), ((idx2, f2), q2))) :
    ProbComp.eval (F.lsagTwoForkPasses isLink M.machine M.c M.dm M.pubC M.pubD
      (F.lsagTypedSeedCtx n Q_adv s) s.tape (List.ofFn s.simBanks)
      (List.ofFn fun i => List.ofFn (ans1 i))
      (List.ofFn fun i => List.ofFn (ans2 i))) =
      PMF.pure (F.lsagForkOutput s.desc f1 f2) := by
  obtain ⟨hrw1, hrw2, _, _⟩ :=
    F.lsagForkProg_onTapes_spec isLink M n m ringSize Q_adv Q_fork s ans1 ans2 hon
  have ho1 : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv s) (List.ofFn ans1)).1.1 =
      some j.val := by rw [hrw1]
  have ho2 : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv s)
      (List.ofFn (Probability.Forking.splice j ans1 ans2))).1.1 =
      some j.val := by rw [hrw2]
  have hf1 : f1 = (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv s) (List.ofFn ans1)).1.2 := by
    rw [hrw1]
  have hf2 : f2 = (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink M n m ringSize Q_adv Q_adv s)
      (List.ofFn (Probability.Forking.splice j ans1 ans2))).1.2 := by
    rw [hrw2]
  have hp1 := F.lsagGenericForkFinish_of_forkProg isLink M n m ringSize Q_adv Q_fork hle s
    hadv ans1 ho1
  have hp2 := F.lsagGenericForkFinish_of_forkProg isLink M n m ringSize Q_adv Q_fork hle s
    hadv (Probability.Forking.splice j ans1 ans2) ho2
  have hsp : (List.ofFn fun i : Fin Q_fork => List.ofFn (ans1 i)).take (f1.forkCode - 1) ++
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ans2 i)).drop (f1.forkCode - 1) =
      List.ofFn fun i : Fin Q_fork =>
        List.ofFn (Probability.Forking.splice j ans1 ans2 i) := by
    have hfcode : f1.forkCode = j.val + 1 := by
      rw [hf1]
      exact congrArg WordLSAGForkOut.forkCode
        ((F.lsagTypedForkProg_runWithAnswers isLink M n m ringSize Q_adv Q_adv Q_fork
          s ans1 hadv hle).1 j.val ho1).out_eq
    rw [hfcode, Nat.add_sub_cancel]
    simpa only [List.map_append, List.map_take, List.map_drop, List.map_ofFn,
      Function.comp_def] using
      (congrArg (List.map (List.ofFn (n := m)))
        (Probability.Forking.ofFn_splice j ans1 ans2)).symm
  dsimp only [lsagSeedDetRun] at hp1 hp2
  dsimp only [lsagTwoForkPasses, lsagGenericForkPass]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, F.lsagForkRun_eq_pure_lsagDetRun M,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
  rw [hp1, ← hf1, hsp, hp2, ← hf2]
  rfl

/-- Embedding the discrete-log challenge `α • g` at `iTarget` via `lsagBuildForkContext` yields
`lsagTypedSeedCtx` with `Function.update sks0 ⟨iTarget, hi⟩ α`. -/
theorem lsagBuildForkContext_update_eq (n : ℕ) (d : F.Desc) (m : ℕ) (α beta : ZMod (F.order d))
    {ringSize : ℕ} (sks0 : Fin ringSize → ZMod (F.order d)) {iTarget : ℕ} (hi : iTarget < ringSize)
    (maxVer kStarGuess qNextGuess Q_adv : ℕ) (tape : List Bool)
    (simBanks : Fin Q_adv → WordLSAGSignBank) :
    F.lsagBuildForkContext n d m (F.encode d (α • F.generator d)) beta.val iTarget maxVer
      kStarGuess qNextGuess (List.ofFn fun i => (sks0 i).val) =
      F.lsagTypedSeedCtx n maxVer
        (⟨d, beta, Function.update sks0 ⟨iTarget, hi⟩ α, tape, simBanks, kStarGuess, qNextGuess⟩ :
          LSAGTypedSeed F m ringSize Q_adv) := by
  dsimp only [lsagBuildForkContext, lsagTypedSeedCtx]
  have hlt : iTarget < (List.ofFn fun i : Fin ringSize => (sks0 i).val).length := by
    rw [List.length_ofFn]; exact hi
  simp only [hlt, ↓reduceIte]
  have htb : F.smul (d, beta.val, F.encode d (F.generator d)) =
      F.encode d (beta • F.generator d) := by rw [F.smul_encode, ZMod.natCast_zmod_val]
  have hpk : (List.ofFn fun i : Fin ringSize => (sks0 i).val).map
      (fun s => F.smul (d, s, F.encode d (F.generator d))) =
      List.ofFn fun i : Fin ringSize => F.encode d (sks0 i • F.generator d) := by
    rw [List.map_ofFn]; congr 1; funext i; dsimp only [Function.comp_def]
    rw [F.smul_encode, ZMod.natCast_zmod_val]
  rw [htb, hpk]
  simp only [WordLSAGForkContext.mk.injEq, true_and, and_true]
  have hset : (List.ofFn fun i : Fin ringSize => F.encode d (sks0 i • F.generator d)).set iTarget
      (F.encode d (α • F.generator d)) =
      (List.ofFn fun i : Fin ringSize => F.encode d (sks0 i • F.generator d)).take iTarget ++
        F.encode d (α • F.generator d) ::
          (List.ofFn fun i : Fin ringSize => F.encode d (sks0 i • F.generator d)).drop
            (iTarget + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left (by simp [hi])]
  rw [← hset]
  refine List.ext_getElem (by simp) fun i hi' _ => ?_
  by_cases h : i = iTarget <;> simp [h, Fin.ext_iff, Ne.symm]

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
