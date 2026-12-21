/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.SimCore
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Protocol
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.GameHop

/-!
# Shared-CRS Corrupt-Committer Simulation and Binding for `UCJointStateCRS`

This module proves exact `0`-error simulation for `0 ∈ C ∧ 1 ∈ C` (`eval_exec_jucCRS_corruptBoth`)
and unconditional straight-line extraction (`0 ∈ C ∧ 1 ∉ C`, `advantage_jucCRS_corruptCommitter_le`)
for `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSProtocol F d m` against
`(fcom.multiSession (Fin m)).toProtocol` using `jucCRSSim` across all `m` sessions sharing one
CRS triple (#8377, #5293).

## Design

* For `0 ∈ C ∧ 1 ∈ C`, every party query is dropped and every channel query yields an idle/ack
  reply, preserving `JucCRSState.empty m` and the initial simulator state `(simInitCorrupt, fSt0)`.
* For `0 ∈ C ∧ 1 ∉ C`, an eager-session normalization replaces lazy `none` copies in
  `fcom.multiSession` with `some .idle` (`eval_execIdeal_corrupt_eq_bind_exponents_eager`), and a
  forward state map (`corruptCommitterIdeal`) simulates `jucFixedCRSMachine` directly into the
  ideal machine on any shared non-DDH CRS (`t ≠ x * s`), extracting every session `j : Fin m`
  simultaneously via `dualModeExtract_eq_some_of_verify` and giving pointwise advantage at most
  `(F.order (d κ))⁻¹ + 1 / 2 ^ κ`, independent of `m`.

## Model boundary

All theorems hold in this library's fixed-`m`, single-committer (`0 → 1`), single static corruption
set `C`, pull-based UC execution model with approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`). Honest-committer DDH reductions (`0 ∉ C`) and strict-PPT
emulation certificates live in follow-up `UCJointStateCRS` modules (#8377).

## Main results

* `Cslib.Crypto.Protocols.UC.JointStateCRS.eval_exec_jucCRS_corruptBoth`: exact `0`-error PMF
  simulation when both committer `0` and receiver `1` are corrupted (`0 ∈ C ∧ 1 ∈ C`),
  independent of `m`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.advantage_jucCRS_corruptCommitter_le`: unconditional
  pointwise advantage bound `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` against the dummy adversary when
  `0 ∈ C ∧ 1 ∉ C`, independent of `m`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open JointStateCRSInternal
open scoped ENNReal NNReal

private theorem mem_support_pure_snd {α State : Type} {inv : State → Prop} {a : α} {s' : State}
    (hinv : inv s') : ∀ x s, (x, s) ∈ (PMF.pure (a, s')).support → inv s :=
  fun _ _ hp => by rw [PMF.mem_support_pure_iff] at hp; cases hp; exact hinv

private theorem evalMultiFcomSimProg_ret_step {m κ : ℕ} {State : Type} {C : Finset (Fin 2)}
    {B q : ℕ}
    {represent : State → JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState}
    {inv : State → Prop} {r : JucCRSRoutedR} {st : State}
    {simSt : JucCRSSimState m} {idealSt : MultiSessionState 2 (Fin m) CommitmentState}
    (hsan : sanitizeJucCRSSimState B q simSt = simSt)
    (hinv : inv st) (hrep : represent st = (simSt, idealSt)) :
    (∀ a s', (a, s') ∈ (PMF.pure (r, st)).support → inv s') ∧
    PMF.pure (r, represent st) =
      (evalMultiFcomSimProg κ C (pure (r, sanitizeJucCRSSimState B q simSt)) idealSt).map
        fun ((reply, simState), idealState) => (reply, (simState, idealState)) := by
  simp only [hsan, evalMultiFcomSimProg_pure, PMF.pure_map, hrep]
  exact ⟨mem_support_pure_snd hinv, trivial⟩

private theorem evalMultiFcomSimProg_party_then_backdoor {m κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (j : Fin m) (inp : CommitmentInput) (bd : CommitmentBackdoor)
    {α : Type} (p : ProbOracleComp (netSpec (JucIdealNetQ m) JucIdealNetR) α)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    evalMultiFcomSimProg κ C
        (do let _ ← queryNet (.inl (0, ⟨j, inp⟩)); let _ ← queryNet (.inr ⟨j, bd⟩); p) fSt =
      let s1 := (((fSt.sessions j).getD .idle).stepInput 0 0 inp).2
      let s2 := (s1.stepBackdoor bd).2
      evalMultiFcomSimProg κ C p
        { fSt with sessions := Function.update fSt.sessions j (some s2) } := by
  uc_norm! [evalMultiFcomSimProg_bind, evalMultiFcomSimProg_query_inl_of_mem κ h0 j,
    evalMultiFcomSimProg_query_inr, Option.getD_some, Function.update_idem, Function.update_self]

/-! ### Corrupt-committer initialization and eager-session normalization -/

private def simInitCorrupt (F : PrimeOrderGroupFamily) (desc : F.Desc) (m : ℕ)
    (x s t : ZMod (F.order desc)) : JucCRSSimState m :=
  let crs := crsOfExponents F desc x s t
  { x := x.val, s := s.val, wh := crs.h, wu := crs.u, wv := crs.v,
    wDelta := F.encode desc ((t - x * s) • F.generator desc) }

private theorem execIdeal_init_corrupt (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) :
    (execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).init.eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            PMF.pure (simInitCorrupt F (d κ) m (x : ZMod (F.order (d κ)))
              (s : ZMod (F.order (d κ))) (t : ZMod (F.order (d κ))),
              ({ secParam := κ, corrupted := C, sessions := fun _ => none } :
                MultiSessionState 2 (Fin m) CommitmentState)) := by
  dsimp only [execMachine, liftAdversary, Machine.liftRight, Machine.comp, corruptRouter,
    IdealFunctionality.toProtocol, IdealFunctionality.multiSession, jucCRSSim, jucCRSSimWith]
  simp only [h0, ↓reduceIte, simInitCorrupt, crsOfExponents, F.smul_encode,
    ZMod.natCast_add_sub_mod_eq_sub, Nat.cast_mul, ZMod.val_natCast, pmf_norm]
  rfl

private theorem eval_execIdeal_corrupt_eq_bind_exponents (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (prog : ProbOracleComp (JucCRSExecSpec m) Bool) :
    ((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).run prog).eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            (ProbOracleComp.runWith
              (fun q st => Machine.closeEval
                (((execMachine (fcom.multiSession (Fin m)).toProtocol
                  (jucCRSSim F d m) κ C).handle q).run st))
              prog (simInitCorrupt F (d κ) m x s t,
                ({ secParam := κ, corrupted := C, sessions := fun _ => none } :
                  MultiSessionState 2 (Fin m) CommitmentState))).map Prod.fst := by
  rw [SSP.eval_run_eq_runWith, execIdeal_init_corrupt F d m κ h0]
  change ((F.sampleExp κ (d κ)).eval.bind fun x =>
      (F.sampleExp κ (d κ)).eval.bind fun s =>
        (F.sampleExp κ (d κ)).eval.bind fun t =>
          PMF.pure (simInitCorrupt F (d κ) m (x : ZMod (F.order (d κ)))
            (s : ZMod (F.order (d κ))) (t : ZMod (F.order (d κ))),
            ({ secParam := κ, corrupted := C, sessions := fun _ => none } :
              MultiSessionState 2 (Fin m) CommitmentState))).bind
    (fun st => (ProbOracleComp.runWith
      (fun q st => Machine.closeEval
        (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
          q).run st))
      prog st).map Prod.fst) = _
  simp only [pmf_norm]
  rfl

private def eagerFcomState {m : ℕ} (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    MultiSessionState 2 (Fin m) CommitmentState :=
  { fSt with sessions := fun j => some ((fSt.sessions j).getD .idle) }

private theorem eagerFcomState_session_getD {m : ℕ}
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) (j : Fin m) :
    ((eagerFcomState fSt).sessions j).getD .idle = (fSt.sessions j).getD .idle := by
  cases hs : fSt.sessions j <;>
    simp only [eagerFcomState, hs, Option.getD_some, Option.getD_none]

private theorem eagerFcomState_update {m : ℕ} (fSt : MultiSessionState 2 (Fin m) CommitmentState)
    (j : Fin m) (st : CommitmentState) :
    eagerFcomState { fSt with sessions := Function.update fSt.sessions j (some st) } =
      { eagerFcomState fSt with
        sessions := Function.update (eagerFcomState fSt).sessions j (some st) } := by
  dsimp only [eagerFcomState]
  congr 1; funext k; by_cases hk : k = j
  · subst hk; simp only [Function.update_self, Option.getD_some]
  · simp only [Function.update_of_ne hk]

private theorem evalMultiFcomSimProg_eager {m : ℕ} {α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (p : ProbOracleComp (netSpec (JucIdealNetQ m) JucIdealNetR) α)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    (evalMultiFcomSimProg κ C p fSt).map (Prod.map id eagerFcomState) =
      evalMultiFcomSimProg κ C p (eagerFcomState fSt) := by
  induction p using OracleComp.induction generalizing fSt with
  | pure a => simp only [evalMultiFcomSimProg_pure, PMF.pure_map, Prod.map_apply, id_eq]
  | query_bind q k ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rw [evalMultiFcomSimProg_bind, evalMultiFcomSimProg_bind, PMF.map_bind]
    rcases q with n | (⟨i, ⟨j, inp⟩⟩ | ⟨j, bd⟩)
    · simp only [evalMultiFcomSimProg_query_coin κ C, PMF.bind_map, Function.comp_def, ih]
    · rw [show OracleComp.query (spec := probOracleSpec (netSpec (JucIdealNetQ m) JucIdealNetR))
          (Sum.inr (Sum.inl (i, ⟨j, inp⟩))) =
          queryNet (NetQ := JucIdealNetQ m) (NetR := JucIdealNetR) (Sum.inl (i, ⟨j, inp⟩)) from rfl]
      by_cases hi : i ∈ C
      · rw [evalMultiFcomSimProg_query_inl_of_mem κ hi, evalMultiFcomSimProg_query_inl_of_mem κ hi]
        simp only [PMF.pure_bind, eagerFcomState_session_getD, ← eagerFcomState_update]
        exact ih _ _
      · rw [evalMultiFcomSimProg_query_inl_of_notMem κ hi,
          evalMultiFcomSimProg_query_inl_of_notMem κ hi]
        simp only [PMF.pure_bind, ih]
    · rw [show OracleComp.query (spec := probOracleSpec (netSpec (JucIdealNetQ m) JucIdealNetR))
          (Sum.inr (Sum.inr ⟨j, bd⟩)) =
          queryNet (NetQ := JucIdealNetQ m) (NetR := JucIdealNetR) (Sum.inr ⟨j, bd⟩) from rfl,
        evalMultiFcomSimProg_query_inr, evalMultiFcomSimProg_query_inr]
      simp only [PMF.pure_bind, eagerFcomState_session_getD, ← eagerFcomState_update]
      exact ih _ _

private theorem eval_execIdeal_corrupt_eq_bind_exponents_eager (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (prog : ProbOracleComp (JucCRSExecSpec m) Bool) :
    ((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).run prog).eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            (ProbOracleComp.runWith
              (fun q st => Machine.closeEval
                (((execMachine (fcom.multiSession (Fin m)).toProtocol
                  (jucCRSSim F d m) κ C).handle q).run st))
              prog (simInitCorrupt F (d κ) m x s t,
                ({ secParam := κ, corrupted := C, sessions := fun _ => some .idle } :
                  MultiSessionState 2 (Fin m) CommitmentState))).map Prod.fst := by
  rw [eval_execIdeal_corrupt_eq_bind_exponents F d m κ h0]
  refine congrArg _ (funext fun x => congrArg _ (funext fun s => congrArg _ (funext fun t => ?_)))
  let f := fun q (st : JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState) =>
    Machine.closeEval (((execMachine (fcom.multiSession (Fin m)).toProtocol
      (jucCRSSim F d m) κ C).handle q).run st)
  let rep : JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState →
      JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState :=
    fun st => (st.1, eagerFcomState st.2)
  let initSt : JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState :=
    (simInitCorrupt F (d κ) m x s t,
      { secParam := κ, corrupted := C, sessions := fun _ => none })
  have hrun := ProbOracleComp.runWith_map_fst_of_invariant f f rep (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun q ⟨stS, fSt⟩ _ => ?_) prog initSt trivial
  · dsimp only [f, rep, eagerFcomState, initSt] at hrun
    simp only [Option.getD_none] at hrun
    exact hrun
  dsimp only [f, rep]
  rcases q with ⟨i, req⟩ | qNet
  · by_cases hi : i ∈ C
    · uc_norm! [closeEval_execIdeal_inl_of_mem F d m κ hi]
    · uc_norm! [closeEval_execIdeal_inl_of_notMem F d m κ hi, eagerFcomState_session_getD,
        eagerFcomState_update]
  · uc_norm! [closeEval_execIdeal_inr]
    have he := congrArg (PMF.map fun ((r, sS), fS) => (r, (sS, fS)))
      (evalMultiFcomSimProg_eager κ C (((jucCRSSim F d m κ C).handle qNet).run stS) fSt)
    uc_norm at he
    exact he

/-! ### Forward corrupt-committer state correspondence and sanitization -/

private noncomputable def corruptSlotIdeal (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x : ZMod (F.order desc)) (wDelta : List Bool) (stR : CRSReceiverState) :
    JucCRSSimSlot × CommitmentState :=
  match stR with
  | .waiting => ({}, .idle)
  | .committed c =>
    let valid := decide (c.c₁.length ≤ F.elemLenBound desc ∧ c.c₂.length ≤ F.elemLenBound desc)
    let ext := if valid then dualModeExtract F desc x.val wDelta c else none
    ({ recState := .committed (if valid then some c else none), extracted := ext },
      .committed (ext.getD false) true)
  | .opened b => ({ recState := .opened, extracted := some b },
    .active b { opened := true, recDelivered := true, openDelivered := true })

private noncomputable def corruptCommitterIdeal (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (x s t : ZMod (F.order (d κ))) (st : JucCRSState m) :
    JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState :=
  let base := simInitCorrupt F (d κ) m x s t
  let pairs := fun j => corruptSlotIdeal F (d κ) x base.wDelta (st j).receiver
  ({ base with slots := fun j => (pairs j).1 },
    { secParam := κ, corrupted := C, sessions := fun j => some ((pairs j).2) })

private theorem sanitize_corruptCommitterIdeal (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (x s t : ZMod (F.order (d κ))) (st : JucCRSState m) :
    sanitizeJucCRSSimState (F.elemLenBound (d κ)) (F.order (d κ))
        (corruptCommitterIdeal F d m κ C x s t st).1 =
      (corruptCommitterIdeal F d m κ C x s t st).1 := by
  have hx : x.val % F.order (d κ) = x.val := Nat.mod_eq_of_lt x.val_lt
  have hs : s.val % F.order (d κ) = s.val := Nat.mod_eq_of_lt s.val_lt
  have hcEnc : ∀ g, clampWord (F.elemLenBound (d κ)) (F.encode (d κ) g) = F.encode (d κ) g :=
    fun g => clampWord_of_le (F.length_encode_le_elemLenBound (d κ) g)
  have hslots : (fun j : Fin m => sanitizeJucCRSSimSlot (F.elemLenBound (d κ)) (F.order (d κ))
      ((corruptCommitterIdeal F d m κ C x s t st).1.slots j)) =
      (corruptCommitterIdeal F d m κ C x s t st).1.slots := by
    funext j
    cases hr : (st j).receiver with
    | waiting | opened _ =>
      simp only [corruptCommitterIdeal, hr, corruptSlotIdeal, sanitizeJucCRSSimSlot,
        Option.map_none]
    | committed c =>
      by_cases hv : c.c₁.length ≤ F.elemLenBound (d κ) ∧ c.c₂.length ≤ F.elemLenBound (d κ)
      · simp only [corruptCommitterIdeal, hr, corruptSlotIdeal, hv, and_self, decide_true,
          ↓reduceIte, sanitizeJucCRSSimSlot, Option.map_none]
      · simp only [corruptCommitterIdeal, hr, corruptSlotIdeal, decide_eq_false hv,
          Bool.false_eq_true, ↓reduceIte, sanitizeJucCRSSimSlot, Option.map_none]
  simp only [sanitizeJucCRSSimState, corruptCommitterIdeal, simInitCorrupt, crsOfExponents, hx, hs,
    hcEnc] at hslots ⊢
  rw [hslots]

private theorem corruptCommitterIdeal_crs (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (x s t : ZMod (F.order (d κ))) (st : JucCRSState m) :
    ({ h := (corruptCommitterIdeal F d m κ C x s t st).1.wh
       u := (corruptCommitterIdeal F d m κ C x s t st).1.wu
       v := (corruptCommitterIdeal F d m κ C x s t st).1.wv } : CRSTriple) =
      crsOfExponents F (d κ) x s t := rfl

private theorem corruptCommitterIdeal_recState (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (x s t : ZMod (F.order (d κ))) (st : JucCRSState m)
    (j : Fin m) :
    ((corruptCommitterIdeal F d m κ C x s t st).1.slots j).recState = match (st j).receiver with
      | .waiting => .waiting
      | .committed c => .committed (if decide (c.c₁.length ≤ F.elemLenBound (d κ) ∧
          c.c₂.length ≤ F.elemLenBound (d κ)) then some c else none)
      | .opened _ => .opened := by
  cases h : (st j).receiver <;> simp only [corruptCommitterIdeal, corruptSlotIdeal, h]

private theorem corruptCommitterIdeal_slot (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (x s t : ZMod (F.order (d κ))) (st : JucCRSState m)
    (j : Fin m) :
    (corruptCommitterIdeal F d m κ C x s t st).1.slots j =
      (corruptSlotIdeal F (d κ) x (simInitCorrupt F (d κ) m x s t).wDelta (st j).receiver).1 :=
  rfl

private theorem corruptCommitterIdeal_session (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (x s t : ZMod (F.order (d κ))) (st : JucCRSState m)
    (j : Fin m) :
    (corruptCommitterIdeal F d m κ C x s t st).2.sessions j =
      some (corruptSlotIdeal F (d κ) x (simInitCorrupt F (d κ) m x s t).wDelta (st j).receiver).2 :=
  rfl

private theorem closeEval_execIdeal_inr_corrupt (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (x s t : ZMod (F.order (d κ)))
    (q : JucCRSRoutedQ m) (st : JucCRSState m) :
    Machine.closeEval (((execMachine (fcom.multiSession (Fin m)).toProtocol
        (jucCRSSim F d m) κ C).handle (.inr q)).run
        (corruptCommitterIdeal F d m κ C x s t st)) =
      (evalMultiFcomSimProg κ C (((jucCRSSim F d m κ C).handle q).run
          (corruptCommitterIdeal F d m κ C x s t st).1)
        (corruptCommitterIdeal F d m κ C x s t st).2).map
        fun ((reply, simState), idealState) => (reply, (simState, idealState)) :=
  closeEval_execIdeal_inr F d m κ C q _ _

private theorem corruptCommitterIdeal_update (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) (C : Finset (Fin 2)) (x s t : ZMod (F.order (d κ)))
    (st : JucCRSState m) (j : Fin m) (sl' : JucCRSSlot) :
    corruptCommitterIdeal F d m κ C x s t (Function.update st j sl') =
      let pair := corruptSlotIdeal F (d κ) x (simInitCorrupt F (d κ) m x s t).wDelta sl'.receiver
      let cur := corruptCommitterIdeal F d m κ C x s t st
      ({ cur.1 with slots := Function.update cur.1.slots j pair.1 },
        { cur.2 with sessions := Function.update cur.2.sessions j (some pair.2) }) := by
  dsimp only [corruptCommitterIdeal]
  have hsl : (fun k => (corruptSlotIdeal F (d κ) x (simInitCorrupt F (d κ) m x s t).wDelta
      (Function.update st j sl' k).receiver).1) = Function.update
      (fun k => (corruptSlotIdeal F (d κ) x (simInitCorrupt F (d κ) m x s t).wDelta
        (st k).receiver).1) j (corruptSlotIdeal F (d κ) x (simInitCorrupt F (d κ) m x s t).wDelta
        sl'.receiver).1 := by
    funext k; by_cases hk : k = j
    · subst hk; simp only [Function.update_self]
    · simp only [Function.update_of_ne hk]
  have hse : (fun k => some (corruptSlotIdeal F (d κ) x (simInitCorrupt F (d κ) m x s t).wDelta
      (Function.update st j sl' k).receiver).2) = Function.update
      (fun k => some (corruptSlotIdeal F (d κ) x (simInitCorrupt F (d κ) m x s t).wDelta
        (st k).receiver).2) j (some (corruptSlotIdeal F (d κ) x
        (simInitCorrupt F (d κ) m x s t).wDelta sl'.receiver).2) := by
    funext k; by_cases hk : k = j
    · subst hk; simp only [Function.update_self]
    · simp only [Function.update_of_ne hk]
  simp only [hsl, hse]

private theorem sanitize_corruptCommitterIdeal_update (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) (C : Finset (Fin 2)) (x s t : ZMod (F.order (d κ)))
    (st : JucCRSState m) (j : Fin m) (rc : CRSReceiverState) :
    let pair := corruptSlotIdeal F (d κ) x (simInitCorrupt F (d κ) m x s t).wDelta rc
    let cur := corruptCommitterIdeal F d m κ C x s t st
    sanitizeJucCRSSimState (F.elemLenBound (d κ)) (F.order (d κ))
        { cur.1 with slots := Function.update cur.1.slots j pair.1 } =
      { cur.1 with slots := Function.update cur.1.slots j pair.1 } := by
  simpa only [corruptCommitterIdeal_update] using
    sanitize_corruptCommitterIdeal F d m κ C x s t (Function.update st j ⟨.idle, rc⟩)

private theorem eval_fixedCRS_eq_runWith_ideal_of_invariant (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m κ : ℕ) (C : Finset (Fin 2)) (x s t : ZMod (F.order (d κ)))
    (prog : ProbOracleComp (JucCRSExecSpec m) Bool)
    (initIdeal : JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState)
    (represent : JucCRSState m → JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState)
    (inv : JucCRSState m → Prop) (hinv0 : inv (JucCRSState.empty m))
    (hrep0 : represent (JucCRSState.empty m) = initIdeal)
    (hstep : ∀ q st, inv st →
      (∀ a st', (a, st') ∈ (Machine.closeEval (((jucFixedCRSMachine F (d κ) m
          (crsOfExponents F (d κ) x s t) κ C).handle q).run st)).support → inv st') ∧
      (Machine.closeEval (((jucFixedCRSMachine F (d κ) m
          (crsOfExponents F (d κ) x s t) κ C).handle q).run st)).map
          (fun (a, st') => (a, represent st')) =
        Machine.closeEval (((execMachine (fcom.multiSession (Fin m)).toProtocol
          (jucCRSSim F d m) κ C).handle q).run (represent st))) :
    ((jucFixedCRSMachine F (d κ) m (crsOfExponents F (d κ) x s t) κ C).run prog).eval =
      (ProbOracleComp.runWith
        (fun q st => Machine.closeEval
          (((execMachine (fcom.multiSession (Fin m)).toProtocol
            (jucCRSSim F d m) κ C).handle q).run st))
        prog initIdeal).map Prod.fst := by
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (JucCRSState.empty m) (ProbComp.eval_pure _),
    ← hrep0]
  exact ProbOracleComp.runWith_map_fst_of_invariant
    (fun q st => Machine.closeEval
      (((jucFixedCRSMachine F (d κ) m (crsOfExponents F (d κ) x s t) κ C).handle q).run st))
    (fun q st => Machine.closeEval
      (((execMachine (fcom.multiSession (Fin m)).toProtocol
        (jucCRSSim F d m) κ C).handle q).run st))
    represent inv (fun q st hs => (hstep q st hs).1) (fun q st hs => (hstep q st hs).2)
    prog _ hinv0

/-! ### Case 1: Both parties corrupted (`0 ∈ C ∧ 1 ∈ C`) -/

/-- Exact `0`-error simulation when both committer `0` and receiver `1` are corrupted,
even under approximate exponent sampling across any number `m` of sessions. -/
theorem eval_exec_jucCRS_corruptBoth (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR)
    (κ : ℕ) (z : List Bool) :
    (exec (jucCRSProtocol F d m) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) C Z κ z).eval := by
  rw [exec_dummyAdversary, eval_exec_jucCRSProtocol_eq_bind_exponents, exec,
    eval_execIdeal_corrupt_eq_bind_exponents F d m κ h0]
  refine congrArg _ (funext fun x => congrArg _ (funext fun s => congrArg _ (funext fun t => ?_)))
  let stS0 := simInitCorrupt F (d κ) m (x : ZMod (F.order (d κ))) (s : ZMod (F.order (d κ)))
    (t : ZMod (F.order (d κ)))
  let fSt0 : MultiSessionState 2 (Fin m) CommitmentState :=
    { secParam := κ, corrupted := C, sessions := fun _ => none }
  refine eval_fixedCRS_eq_runWith_ideal_of_invariant F d m κ C x s t (Z κ z) (stS0, fSt0)
    (fun _ => (stS0, fSt0)) (fun st => st = JucCRSState.empty m) rfl rfl
    fun q st hst => ?_
  subst hst
  have hclamp : clampCRS (F.elemLenBound (d κ)) (crsOfExponents F (d κ) x s t) =
      crsOfExponents F (d κ) x s t := clampCRS_crsOfExponents F (d κ) x s t
  have hsan : sanitizeJucCRSSimState (F.elemLenBound (d κ)) (F.order (d κ)) stS0 = stS0 := by
    have h := sanitize_corruptCommitterIdeal F d m κ C x s t (JucCRSState.empty m)
    change sanitizeJucCRSSimState (F.elemLenBound (d κ)) (F.order (d κ)) stS0 = stS0 at h
    exact h
  have hcrs_stS0 : ({ h := stS0.wh, u := stS0.wu, v := stS0.wv } : CRSTriple) =
      crsOfExponents F (d κ) x s t := rfl
  have hRet := fun {r} => evalMultiFcomSimProg_ret_step (κ := κ) (C := C)
    (represent := fun (_ : JucCRSState m) => (stS0, fSt0))
    (inv := fun st => st = JucCRSState.empty m) (r := r) (st := JucCRSState.empty m) hsan rfl rfl
  rcases q with ⟨i, req⟩ | qNet
  · have hi : i ∈ C := by fin_cases i <;> assumption
    uc_norm! [closeEval_execIdeal_inl_of_mem F d m κ hi]
    simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, hi, ↓reduceIte,
      StateT.run, JucCRSSlot.ofPair_toPair, Function.update_eq_self, uc_norm, pmf_norm]
    exact ⟨mem_support_pure_snd rfl, rfl⟩
  · uc_norm! [closeEval_execIdeal_inr]
    rcases qNet with ⟨i, req⟩ | ⟨j, qj⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
      (dsimp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, jucCRSSim,
        jucCRSSimWith, StateT.run]; rw [hsan])
    · rw [Machine.closeEval_pure, PMF.pure_map]
      exact hRet
    · cases qj with
      | readCommit | readOpen =>
        simp only [h0, ↓reduceIte, JucCRSSlot.toPair, JucCRSState.empty, JucCRSSlot.ofPair,
          uc_norm, pmf_norm]
        rw [show Function.update (JucCRSState.empty m) j { } = JucCRSState.empty m from
          Function.update_eq_self j (JucCRSState.empty m)]
        exact hRet
      | deliverCommit | deliverOpen =>
        simp only [h1, ↓reduceIte, JucCRSSlot.ofPair_toPair, Function.update_eq_self,
          uc_norm, pmf_norm]
        exact hRet
    · rw [hcrs_stS0, hclamp]
      by_cases hi : i ∈ C <;>
        (simp only [hi, ↓reduceIte, Machine.closeEval_pure, PMF.pure_map]; exact hRet)
    · rw [hcrs_stS0, hclamp]
      simp only [Machine.closeEval_pure, PMF.pure_map]; exact hRet

/-! ### Case 2: Corrupted committer, honest receiver (`0 ∈ C ∧ 1 ∉ C`) -/

private theorem mk_slot_eq {sl : JucCRSSlot} {rc : CRSReceiverState} (hr : sl.receiver = rc) :
    ({ committer := sl.committer, receiver := rc } : JucCRSSlot) = sl := by
  cases sl; cases hr; rfl

private theorem mk_slot_committer_eq {sl : JucCRSSlot}
    {cm : CommitterState CRSCommitMsg CRSOpenMsg} (hc : sl.committer = cm) :
    ({ committer := cm, receiver := sl.receiver } : JucCRSSlot) = sl := by
  cases sl; cases hc; rfl

private theorem committer_idle_update {m : ℕ} {st : JucCRSState m}
    (hinv : ∀ k, (st k).committer = .idle) (j : Fin m) {rc : CRSReceiverState} :
    ∀ k, (Function.update st j { committer := .idle, receiver := rc } k).committer = .idle :=
  fun k => by
    by_cases hk : k = j
    · subst hk; simp only [Function.update_self]
    · simp only [Function.update_of_ne hk, hinv k]

private theorem corruptStep_deliverCommit_waiting (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (j : Fin m) (c : CRSCommitMsg) (st : JucCRSState m)
    (hinv : ∀ k, (st k).committer = .idle) (hrv : (st j).receiver = .waiting) :
    (∀ a st', (a, st') ∈ (Machine.closeEval (((jucFixedCRSMachine F (d κ) m
        (crsOfExponents F (d κ) x s t) κ C).handle
        (.inr (.inr (.inl ⟨j, .deliverCommit c⟩)))).run st)).support →
        ∀ k, (st' k).committer = .idle) ∧
      (Machine.closeEval (((jucFixedCRSMachine F (d κ) m
          (crsOfExponents F (d κ) x s t) κ C).handle
          (.inr (.inr (.inl ⟨j, .deliverCommit c⟩)))).run st)).map
          (fun (a, st') => (a, corruptCommitterIdeal F d m κ C x s t st')) =
        Machine.closeEval (((execMachine (fcom.multiSession (Fin m)).toProtocol
          (jucCRSSim F d m) κ C).handle (.inr (.inr (.inl ⟨j, .deliverCommit c⟩)))).run
          (corruptCommitterIdeal F d m κ C x s t st)) := by
  have hbase_x : (corruptCommitterIdeal F d m κ C x s t st).1.x = x.val := rfl
  have hbase_w : (corruptCommitterIdeal F d m κ C x s t st).1.wDelta =
      (simInitCorrupt F (d κ) m x s t).wDelta := rfl
  rw [closeEval_execIdeal_inr_corrupt]
  dsimp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, jucCRSSim,
    jucCRSSimWith, StateT.run]
  rw [sanitize_corruptCommitterIdeal]
  simp only [h0, h1, ↓reduceIte, JucCRSSlot.toPair, hinv j, hrv, JucCRSSlot.ofPair,
    Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map, corruptCommitterIdeal_update,
    corruptCommitterIdeal_recState, hbase_x, hbase_w]
  uc_norm! [evalMultiFcomSimProg_party_then_backdoor h0 j, corruptCommitterIdeal_session,
    corruptCommitterIdeal_slot, hrv, corruptSlotIdeal, Option.getD_some, ValComState.stepInput,
    ValComState.stepBackdoor, ValComState.applyDeliverCommit, ValComState.committed,
    evalMultiFcomSimProg_pure]
  have hsan_post := sanitize_corruptCommitterIdeal_update F d κ C x s t st j (.committed c)
  simp only [hbase_x, hbase_w, corruptSlotIdeal] at hsan_post
  rw [hsan_post]
  exact ⟨mem_support_pure_snd (committer_idle_update hinv j), rfl⟩

private theorem corruptStep_deliverCommit (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (j : Fin m) (c : CRSCommitMsg) (st : JucCRSState m)
    (hinv : ∀ k, (st k).committer = .idle) :
    (∀ a st', (a, st') ∈ (Machine.closeEval (((jucFixedCRSMachine F (d κ) m
        (crsOfExponents F (d κ) x s t) κ C).handle
        (.inr (.inr (.inl ⟨j, .deliverCommit c⟩)))).run st)).support →
        ∀ k, (st' k).committer = .idle) ∧
      (Machine.closeEval (((jucFixedCRSMachine F (d κ) m
          (crsOfExponents F (d κ) x s t) κ C).handle
          (.inr (.inr (.inl ⟨j, .deliverCommit c⟩)))).run st)).map
          (fun (a, st') => (a, corruptCommitterIdeal F d m κ C x s t st')) =
        Machine.closeEval (((execMachine (fcom.multiSession (Fin m)).toProtocol
          (jucCRSSim F d m) κ C).handle (.inr (.inr (.inl ⟨j, .deliverCommit c⟩)))).run
          (corruptCommitterIdeal F d m κ C x s t st)) := by
  cases hrv : (st j).receiver with
  | waiting => exact corruptStep_deliverCommit_waiting F d κ h0 h1 x s t j c st hinv hrv
  | committed _ | opened _ =>
    have hsan_st := sanitize_corruptCommitterIdeal F d m κ C x s t st
    rw [closeEval_execIdeal_inr_corrupt]
    dsimp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, jucCRSSim,
      jucCRSSimWith, StateT.run]
    rw [hsan_st, corruptCommitterIdeal_recState F d m κ C x s t st j, hrv]
    simp only [h1, ↓reduceIte, JucCRSSlot.toPair, hrv, JucCRSSlot.ofPair, mk_slot_eq hrv,
      Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map]
    exact evalMultiFcomSimProg_ret_step (κ := κ) (C := C)
      (represent := corruptCommitterIdeal F d m κ C x s t)
      (inv := fun st => ∀ k, (st k).committer = .idle)
      (simSt := (corruptCommitterIdeal F d m κ C x s t st).1)
      (idealSt := (corruptCommitterIdeal F d m κ C x s t st).2)
      hsan_st hinv Prod.mk.eta.symm

private theorem corruptStep_deliverOpen_accept (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (ht : t ≠ x * s) (j : Fin m) (c : CRSCommitMsg)
    (o : CRSOpenMsg) (st : JucCRSState m) (hinv : ∀ k, (st k).committer = .idle)
    (hrv : (st j).receiver = .committed c)
    (hver : dualModeVerify F (d κ) (crsOfExponents F (d κ) x s t) c o = true) :
    (∀ a st', (a, st') ∈ (Machine.closeEval (((jucFixedCRSMachine F (d κ) m
        (crsOfExponents F (d κ) x s t) κ C).handle
        (.inr (.inr (.inl ⟨j, .deliverOpen o⟩)))).run st)).support →
        ∀ k, (st' k).committer = .idle) ∧
      (Machine.closeEval (((jucFixedCRSMachine F (d κ) m
          (crsOfExponents F (d κ) x s t) κ C).handle
          (.inr (.inr (.inl ⟨j, .deliverOpen o⟩)))).run st)).map
          (fun (a, st') => (a, corruptCommitterIdeal F d m κ C x s t st')) =
        Machine.closeEval (((execMachine (fcom.multiSession (Fin m)).toProtocol
          (jucCRSSim F d m) κ C).handle (.inr (.inr (.inl ⟨j, .deliverOpen o⟩)))).run
          (corruptCommitterIdeal F d m κ C x s t st)) := by
  have hclamp := clampCRS_crsOfExponents F (d κ) x s t
  have hcc : c = dualModeCommit F (d κ) (crsOfExponents F (d κ) x s t) o.bit o.rand :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp hver).2
  have hlen := hcc ▸ length_dualModeCommit_le F (d κ) x s t o.bit o.rand
  have hext : dualModeExtract F (d κ) x.val (simInitCorrupt F (d κ) m x s t).wDelta c =
      some o.bit := dualModeExtract_eq_some_of_verify F (d κ) x s t ht c o hver
  rw [closeEval_execIdeal_inr_corrupt]
  dsimp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, jucCRSSim,
    jucCRSSimWith, StateT.run]
  rw [sanitize_corruptCommitterIdeal]
  simp only [h0, h1, ↓reduceIte, JucCRSSlot.toPair, hinv j, hrv, JucCRSSlot.ofPair, decide_true,
    Bool.true_or, hclamp, hver, corruptCommitterIdeal_update, corruptCommitterIdeal_crs,
    corruptCommitterIdeal_slot, corruptSlotIdeal, hlen, and_self, hext, beq_self_eq_true,
    Bool.and_self, uc_norm, pmf_norm]
  uc_norm! [evalMultiFcomSimProg_party_then_backdoor h0 j, corruptCommitterIdeal_session, hrv,
    corruptSlotIdeal, hlen, and_self, hext, Option.getD_some, ValComState.stepInput,
    ValComState.applyOpen, ValComState.committed, ValComState.stepBackdoor,
    ValComState.applyDeliverOpen, Bool.and_self, ↓reduceIte, evalMultiFcomSimProg_pure]
  have hsan_post := sanitize_corruptCommitterIdeal_update F d κ C x s t st j (.opened o.bit)
  dsimp only [corruptSlotIdeal] at hsan_post
  rw [hsan_post]
  exact ⟨mem_support_pure_snd (committer_idle_update hinv j), rfl⟩

private theorem corruptStep_party (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {m : ℕ}
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (i : Fin 2) (req : SubSessionInput (Fin m) CommitmentInput)
    (st : JucCRSState m) (hinv : ∀ j, (st j).committer = .idle) :
    (∀ a st', (a, st') ∈ (Machine.closeEval (((jucFixedCRSMachine F (d κ) m
        (crsOfExponents F (d κ) x s t) κ C).handle (.inl (i, req))).run st)).support →
        ∀ j, (st' j).committer = .idle) ∧
      (Machine.closeEval (((jucFixedCRSMachine F (d κ) m
          (crsOfExponents F (d κ) x s t) κ C).handle (.inl (i, req))).run st)).map
          (fun (a, st') => (a, corruptCommitterIdeal F d m κ C x s t st')) =
        Machine.closeEval (((execMachine (fcom.multiSession (Fin m)).toProtocol
          (jucCRSSim F d m) κ C).handle (.inl (i, req))).run
          (corruptCommitterIdeal F d m κ C x s t st)) := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [show Machine.closeEval (((execMachine (fcom.multiSession (Fin m)).toProtocol
        (jucCRSSim F d m) κ C).handle (.inl (0, req))).run
        (corruptCommitterIdeal F d m κ C x s t st)) = _ from
      closeEval_execIdeal_inl_of_mem F d m κ h0 req _ _]
    simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, h0, ↓reduceIte,
      StateT.run, JucCRSSlot.ofPair_toPair, Function.update_eq_self, uc_norm, pmf_norm]
    exact ⟨mem_support_pure_snd hinv, rfl⟩
  · have hi1 : i = 1 := by omega
    subst hi1
    let stI := corruptCommitterIdeal F d m κ C x s t st
    rw [show Machine.closeEval (((execMachine (fcom.multiSession (Fin m)).toProtocol
        (jucCRSSim F d m) κ C).handle (.inl (1, req))).run stI) = _ from
      closeEval_execIdeal_inl_of_notMem F d m κ h1 req stI.1 stI.2]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rcases req with ⟨ssid, inp⟩
    cases hrv : (st ssid).receiver <;> cases inp <;>
      simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, h1, h10,
        ↓reduceIte, StateT.run, JucCRSSlot.toPair, hrv, JucCRSSlot.ofPair, mk_slot_eq hrv,
        Function.update_eq_self, stI, corruptCommitterIdeal_session, corruptSlotIdeal,
        Option.getD_some, ValComState.stepInput, ValComState.receiverView, ValComState.committed,
        Bool.false_eq_true, uc_norm, pmf_norm]
    all_goals
      refine ⟨mem_support_pure_snd hinv, congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl ?_))⟩
      cases hstI : (corruptCommitterIdeal F d m κ C x s t st).2 with
      | mk sec cor ses =>
        refine congrArg (MultiSessionState.mk sec cor) (funext fun k => ?_)
        by_cases hk : k = ssid
        · subst hk
          refine (congrFun (congrArg MultiSessionState.sessions hstI) k).symm.trans ?_
          refine Eq.trans ?_ (Function.update_self k _ ses).symm
          simp only [corruptCommitterIdeal_session, hrv, corruptSlotIdeal]
          rfl
        · exact (Function.update_of_ne hk _ ses).symm

private theorem corruptStep_deliverOpen (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (ht : t ≠ x * s) (j : Fin m) (o : CRSOpenMsg)
    (st : JucCRSState m) (hinv : ∀ k, (st k).committer = .idle) :
    (∀ a st', (a, st') ∈ (Machine.closeEval (((jucFixedCRSMachine F (d κ) m
        (crsOfExponents F (d κ) x s t) κ C).handle
        (.inr (.inr (.inl ⟨j, .deliverOpen o⟩)))).run st)).support →
        ∀ k, (st' k).committer = .idle) ∧
      (Machine.closeEval (((jucFixedCRSMachine F (d κ) m
          (crsOfExponents F (d κ) x s t) κ C).handle
          (.inr (.inr (.inl ⟨j, .deliverOpen o⟩)))).run st)).map
          (fun (a, st') => (a, corruptCommitterIdeal F d m κ C x s t st')) =
        Machine.closeEval (((execMachine (fcom.multiSession (Fin m)).toProtocol
          (jucCRSSim F d m) κ C).handle (.inr (.inr (.inl ⟨j, .deliverOpen o⟩)))).run
          (corruptCommitterIdeal F d m κ C x s t st)) := by
  have hclamp := clampCRS_crsOfExponents F (d κ) x s t
  have hsan_st := sanitize_corruptCommitterIdeal F d m κ C x s t st
  have hcrs_st := corruptCommitterIdeal_crs F d m κ C x s t st
  have hrec_st := corruptCommitterIdeal_recState F d m κ C x s t st j
  have hRet := fun {r} => evalMultiFcomSimProg_ret_step (κ := κ) (C := C)
    (represent := corruptCommitterIdeal F d m κ C x s t)
    (inv := fun st => ∀ k, (st k).committer = .idle) (r := r) (st := st) hsan_st hinv rfl
  cases hrv : (st j).receiver with
  | waiting | opened _ =>
    rw [closeEval_execIdeal_inr_corrupt]
    dsimp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, jucCRSSim,
      jucCRSSimWith, StateT.run]
    rw [hsan_st, hrec_st, hrv]
    simp only [h1, ↓reduceIte, JucCRSSlot.toPair, hrv, JucCRSSlot.ofPair, mk_slot_eq hrv,
      Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map]
    exact hRet
  | committed c =>
    by_cases hver : dualModeVerify F (d κ) (crsOfExponents F (d κ) x s t) c o = true
    · exact corruptStep_deliverOpen_accept F d κ h0 h1 x s t ht j c o st hinv hrv hver
    · have hvF := Bool.eq_false_iff.mpr hver
      rw [closeEval_execIdeal_inr_corrupt]
      dsimp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, jucCRSSim,
        jucCRSSimWith, StateT.run]
      rw [hsan_st, hrec_st, hrv, hcrs_st]
      simp only [h0, h1, hclamp, JucCRSSlot.toPair, hrv, decide_true, Bool.true_or, Bool.true_and,
        hvF, Bool.false_eq_true, ↓reduceIte, JucCRSSlot.ofPair, mk_slot_eq hrv,
        Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map]
      cases decide (c.c₁.length ≤ F.elemLenBound (d κ) ∧
          c.c₂.length ≤ F.elemLenBound (d κ)) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hRet
      | true =>
        simp only [hvF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hRet

private theorem eval_fixedCRS_eq_ideal_corruptCommitter_of_ne (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (ht : t ≠ x * s)
    (prog : ProbOracleComp (JucCRSExecSpec m) Bool) :
    ((jucFixedCRSMachine F (d κ) m (crsOfExponents F (d κ) x s t) κ C).run prog).eval =
      (ProbOracleComp.runWith
        (fun q st => Machine.closeEval
          (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
            q).run st))
        prog (simInitCorrupt F (d κ) m x s t,
          ({ secParam := κ, corrupted := C, sessions := fun _ => some .idle } :
            MultiSessionState 2 (Fin m) CommitmentState))).map Prod.fst := by
  have hclamp := clampCRS_crsOfExponents F (d κ) x s t
  refine eval_fixedCRS_eq_runWith_ideal_of_invariant F d m κ C x s t prog _
    (corruptCommitterIdeal F d m κ C x s t) (fun st => ∀ j, (st j).committer = .idle)
    (fun _ => rfl) rfl fun q st hinv => ?_
  rcases q with ⟨i, req⟩ | qNet
  · exact corruptStep_party F d κ h0 h1 x s t i req st hinv
  · have hsan_st := sanitize_corruptCommitterIdeal F d m κ C x s t st
    have hcrs_st := corruptCommitterIdeal_crs F d m κ C x s t st
    have hRet := fun {r} => evalMultiFcomSimProg_ret_step (κ := κ) (C := C)
      (represent := corruptCommitterIdeal F d m κ C x s t)
      (inv := fun st => ∀ j, (st j).committer = .idle)
      (simSt := (corruptCommitterIdeal F d m κ C x s t st).1)
      (idealSt := (corruptCommitterIdeal F d m κ C x s t st).2)
      (r := r) (st := st) hsan_st hinv Prod.mk.eta.symm
    rcases qNet with ⟨i, req⟩ | ⟨j, qj⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩
    · rw [closeEval_execIdeal_inr_corrupt]
      dsimp only [jucFixedCRSMachine, jucFixedCRSMachineWith, jucCRSSim, jucCRSSimWith, StateT.run]
      rw [hsan_st, Machine.closeEval_pure, PMF.pure_map]
      exact hRet
    · cases qj with
      | readCommit | readOpen =>
        rw [closeEval_execIdeal_inr_corrupt]
        dsimp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, jucCRSSim,
          jucCRSSimWith, StateT.run]
        rw [hsan_st]
        simp only [h0, ↓reduceIte, JucCRSSlot.toPair, hinv j, JucCRSSlot.ofPair,
          mk_slot_committer_eq (hinv j), Function.update_eq_self, uc_norm, pmf_norm]
        exact hRet
      | deliverCommit c => exact corruptStep_deliverCommit F d κ h0 h1 x s t j c st hinv
      | deliverOpen o => exact corruptStep_deliverOpen F d κ h0 h1 x s t ht j o st hinv
    · rw [closeEval_execIdeal_inr_corrupt]
      dsimp only [jucFixedCRSMachine, jucFixedCRSMachineWith, jucCRSSim, jucCRSSimWith, StateT.run]
      rw [hsan_st, hcrs_st, hclamp]
      by_cases hi : i ∈ C <;>
        (simp only [hi, ↓reduceIte, Machine.closeEval_pure, PMF.pure_map]; exact hRet)
    · rw [closeEval_execIdeal_inr_corrupt]
      dsimp only [jucFixedCRSMachine, jucFixedCRSMachineWith, jucCRSSim, jucCRSSimWith, StateT.run]
      rw [hsan_st, hcrs_st, hclamp]
      simp only [Machine.closeEval_pure, PMF.pure_map]
      exact hRet

/-- Unconditional pointwise advantage bound against the dummy adversary when committer `0` is
corrupted and receiver `1` is honest: across any `m` sessions sharing one CRS and for any (even
unbounded) environment `Z` and auxiliary input `z`, distinguishing advantage is at most
`(F.order (d κ))⁻¹ + 1 / 2 ^ κ`, independent of `m`. -/
theorem advantage_jucCRS_corruptCommitter_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR)
    (κ : ℕ) (z : List Bool) :
    advantage (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol
        (dummyAdversary 2 _ _) (jucCRSSim F d m) C Z κ z ≤
      (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ := by
  let desc := d κ
  let qOrd := F.order desc
  rw [advantage, exec_dummyAdversary, eval_exec_jucCRSProtocol_eq_bind_exponents, exec,
    eval_execIdeal_corrupt_eq_bind_exponents_eager F d m κ h0]
  let realG : ZMod qOrd → ZMod qOrd → ZMod qOrd → Game := fun x s t =>
    ((jucFixedCRSMachine F desc m (crsOfExponents F desc x s t) κ C).run (Z κ z)).eval
  let idealG : ZMod qOrd → ZMod qOrd → ZMod qOrd → Game := fun x s t =>
    (ProbOracleComp.runWith
      (fun q st => Machine.closeEval
        (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
          q).run st))
      (Z κ z) (simInitCorrupt F desc m x s t,
        ({ secParam := κ, corrupted := C, sessions := fun _ => some .idle } :
          MultiSessionState 2 (Fin m) CommitmentState))).map Prod.fst
  peel_binds x s
  exact F.advantage_bind_sampleExp_of_eq_of_ne κ desc ((x : ZMod qOrd) * s)
    (realG (x : ZMod qOrd) (s : ZMod qOrd)) (idealG (x : ZMod qOrd) (s : ZMod qOrd))
    fun t ht => eval_fixedCRS_eq_ideal_corruptCommitter_of_ne F d m κ h0 h1 x s t ht (Z κ z)

end Cslib.Crypto.Protocols.UC.JointStateCRS
