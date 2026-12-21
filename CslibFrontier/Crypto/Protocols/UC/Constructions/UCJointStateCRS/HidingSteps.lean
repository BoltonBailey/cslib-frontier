/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.SimCore
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.HidingSteps
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Honest-Committer Step Kernels and Pre-Sampling Reductions for `UCJointStateCRS`

Internal closed multi-session transition kernels and session-by-session exponent pre-sampling
reductions (`≤ m / 2 ^ κ`) for the honest-committer (`0 ∉ C`) and fixed-CRS branches of the
shared-CRS joint-state commitment protocol `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSProtocol`
and its unified simulator `jucCRSSim` (#8377).

All declarations live under `Cslib.Crypto.Protocols.UC.JointStateCRS.JointStateCRSInternal` and
bridge `jucFixedCRSMachine` and `jucCRSSim` toward the computational DDH reduction tracked in #8377.
While `jucFixedCRSStepWithPMFs` lifts per-session transitions directly from `fixedCRSStepWithPMF`,
`jucIdealSimStepWithPMFs` cannot lift directly from single-session `idealSimStepWithPMF` because
`jucCRSSimWith` maintains a monolithic `JucCRSSimState m` sharing `(x, s, wh, wu, wv)` across
`m` slots and `(fcom.multiSession (Fin m)).toProtocol` initializes session slots lazily as `none`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.JointStateCRS.JointStateCRSInternal.JucCRSExecQ`: query type alias for
  `JucCRSExecSpec m`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.JointStateCRSInternal.jucFixedCRSStepWithPMFs`:
  parameterized fixed-CRS multi-session step kernel lifted directly from `fixedCRSStepWithPMF`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.JointStateCRSInternal.jucSimInitHonest`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.JointStateCRSInternal.applySlotUpd`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.JointStateCRSInternal.jucIdealSlotNet`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.JointStateCRSInternal.jucIdealSimStepWithPMFs`:
  honest-committer (`0 ∉ C`) ideal simulator initial state and closed multi-session step kernel.

## Main results

* `JointStateCRSInternal.closeEval_jucFixedCRSMachine_eq_stepWithPMFs`,
  `JointStateCRSInternal.advantage_jucFixedCRS_sampleExp_uniform_le`:
  fixed-CRS step kernel identification (lifted from `closeEval_fixedCRSMachine_eq_stepWithPMF`)
  and `m`-step exponent pre-sampling bound (`≤ m / 2 ^ κ`).
* `JointStateCRSInternal.execIdeal_juc_init_honest`,
  `JointStateCRSInternal.closeEval_execIdeal_eq_jucIdealSimStepWithPMFs`,
  `JointStateCRSInternal.advantage_jucIdealSim_uniform_sampleExp_le`:
  honest-committer ideal initialization, step kernel identification, and `m`-step lazy-equivocation
  pre-sampling bound (`≤ m / 2 ^ κ`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS.JointStateCRSInternal

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.CRSCommitmentInternal
open ProbOracleComp
  (presampleRelate runWith_presample presample_pure_step presample_draw_step presample_indep_step
    presample_map_indep presample_coord_ne presample_coord_self)
open scoped ENNReal NNReal

/-! ### Shared `m`-step exponent pre-sampling telescope -/

private theorem advantage_sampleExp_uniform_coord_le {Query : Type} {spec : Query → Type}
    (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ} (κ : ℕ) {State : Type}
    (step : (Fin m → PMF (ZMod (F.order desc))) → (q : Query) → StateT State PMF (spec q))
    (prog : ProbOracleComp spec Bool) (s₀ : State)
    (hpresample : ∀ (dR : Fin m → PMF (ZMod (F.order desc))) (j₀ : Fin m)
        (d₀ : PMF (ZMod (F.order desc))),
      (ProbOracleComp.runWith (step (Function.update dR j₀ d₀)) prog s₀).map Prod.fst =
        d₀.bind fun r =>
          (ProbOracleComp.runWith (step (Function.update dR j₀ (PMF.pure r))) prog s₀).map
            Prod.fst) :
    Game.advantage
      ((ProbOracleComp.runWith (step (fun _ => PMF.uniformOfFintype (ZMod (F.order desc)))) prog
        s₀).map Prod.fst)
      ((ProbOracleComp.runWith (step (fun _ =>
        (F.sampleExp κ desc).eval.map (Nat.cast : ℕ → ZMod (F.order desc)))) prog s₀).map
        Prod.fst) ≤
      (m : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  refine (Game.advantage_coord_hybrid_le
    (fun ds => (ProbOracleComp.runWith (step ds) prog s₀).map Prod.fst)
    (PMF.uniformOfFintype (ZMod (F.order desc)))
    ((F.sampleExp κ desc).eval.map (Nat.cast : ℕ → ZMod (F.order desc)))
    (1 / (2 : ℝ≥0) ^ κ) ?_ ?_).trans_eq (mul_one_div _ _)
  · intro j₀ ds
    exact ⟨fun r =>
      (ProbOracleComp.runWith (step (Function.update ds j₀ (PMF.pure r))) prog s₀).map Prod.fst,
      fun d => hpresample ds j₀ d⟩
  · intro g
    rw [PMF.bind_map, Game.advantage_comm]
    exact F.advantage_bind_sampleExp_le κ desc g

/-! ### Lifted fixed-CRS multi-session kernel and `m`-step pre-sampling -/

/-- Query type alias for `JucCRSExecSpec m`. -/
abbrev JucCRSExecQ (m : ℕ) : Type :=
  (Fin 2 × SubSessionInput (Fin m) CommitmentInput) ⊕ JucCRSRoutedQ m

/-- Closed multi-session step kernel of `jucFixedCRSMachine` parameterized by per-session
exponent laws `dR : Fin m → PMF (ZMod (F.order desc))`, lifting per-session party and channel
steps directly from `fixedCRSStepWithPMF`. -/
@[expose] noncomputable def jucFixedCRSStepWithPMFs (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (crs : CRSTriple) (C : Finset (Fin 2)) (dR : Fin m → PMF (ZMod (F.order desc))) :
    (q : JucCRSExecQ m) → StateT (JucCRSState m) PMF (JucCRSExecSpec m q)
  | .inl (i, req), st =>
    (fixedCRSStepWithPMF F desc crs C (dR req.ssid) (.inl (i, req.input)) (st req.ssid).toPair).map
      fun p => (p.1, Function.update st req.ssid (JucCRSSlot.ofPair p.2))
  | .inr (.inl _), st => PMF.pure (.inl none, st)
  | .inr (.inr (.inl ⟨j, nq⟩)), st =>
    (fixedCRSStepWithPMF F desc crs C (dR j) (.inr (.inr (.inl nq))) (st j).toPair).map
      fun p => (p.1, Function.update st j (JucCRSSlot.ofPair p.2))
  | .inr (.inr (.inr (.inl (i, ())))), st =>
    let crs' := clampCRS (F.elemLenBound desc) crs
    if i ∈ C then PMF.pure (.inr (.inr (.inl (some crs'))), st)
    else PMF.pure (.inr (.inr (.inl none)), st)
  | .inr (.inr (.inr (.inr ()))), st =>
    PMF.pure (.inr (.inr (.inr (clampCRS (F.elemLenBound desc) crs))), st)

/-- Single-step closed transition law of `jucFixedCRSMachine` in terms of
`jucFixedCRSStepWithPMFs`, lifted directly from `closeEval_fixedCRSMachine_eq_stepWithPMF`. -/
theorem closeEval_jucFixedCRSMachine_eq_stepWithPMFs (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (crs : CRSTriple) (κ : ℕ) (C : Finset (Fin 2)) (q : JucCRSExecQ m)
    (st : JucCRSState m) :
    Machine.closeEval (((jucFixedCRSMachine F desc m crs κ C).handle q).run st) =
      jucFixedCRSStepWithPMFs F desc crs C
        (fun _ => (F.sampleExp κ desc).eval.map (Nat.cast : ℕ → ZMod (F.order desc))) q st := by
  rcases q with ⟨i, req⟩ | ⟨_ | ⟨⟨j, nq⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩
  · change Machine.closeEval (Functor.map
        (fun p => (p.1, Function.update st req.ssid (JucCRSSlot.ofPair p.2)))
        (((fixedCRSMachine F desc crs κ C).handle (.inl (i, req.input))).run
          (st req.ssid).toPair)) = _
    rw [Machine.closeEval_map, closeEval_fixedCRSMachine_eq_stepWithPMF]; rfl
  · exact Machine.closeEval_pure _
  · change Machine.closeEval (Functor.map
        (fun p => (p.1, Function.update st j (JucCRSSlot.ofPair p.2)))
        (((fixedCRSMachine F desc crs κ C).handle (.inr (.inr (.inl nq)))).run
          (st j).toPair)) = _
    rw [Machine.closeEval_map, closeEval_fixedCRSMachine_eq_stepWithPMF]; rfl
  · dsimp only [jucFixedCRSMachine, jucFixedCRSMachineWith, jucFixedCRSStepWithPMFs, StateT.run]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, Machine.closeEval_pure]
  · exact Machine.closeEval_pure _

private noncomputable def jucFixedSlotRead (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (sl : JucCRSSlot) : Option (ZMod (F.order desc)) :=
  fixedCRSRead F desc sl.toPair

private theorem jucFixedCRSStep_presample_slot (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (crs : CRSTriple) (C : Finset (Fin 2)) (dR : Fin m → PMF (ZMod (F.order desc)))
    (j₀ : Fin m) (d₀ : PMF (ZMod (F.order desc))) (j : Fin m) (fq : CRSExecQ)
    (st : JucCRSState m) :
    let step := fun d (s : JucCRSState m) =>
      (fixedCRSStepWithPMF F desc crs C (Function.update dR j₀ d j) fq (s j).toPair).map
        fun p => (p.1, Function.update s j (JucCRSSlot.ofPair p.2))
    (step d₀ st).bind (fun p =>
        (presampleRelate d₀ (fun s => jucFixedSlotRead F desc (s j₀)) p.2).map (p.1, ·)) =
      (presampleRelate d₀ (fun s => jucFixedSlotRead F desc (s j₀)) st).bind fun p =>
        (step (PMF.pure p.2) p.1).map fun x => (x.1, (x.2, p.2)) := by
  intro step
  by_cases hj : j = j₀
  · subst hj
    dsimp only [step]
    simp only [Function.update_self]
    exact presample_coord_self (jucFixedSlotRead F desc) (fixedCRSRead F desc)
      JucCRSSlot.toPair JucCRSSlot.ofPair (fun _ => rfl) (fun _ => rfl) j st
      (fun d => fixedCRSStepWithPMF F desc crs C d fq)
      (fixedCRSStepWithPMF_presample_step F desc crs C d₀ fq (st j).toPair)
  · dsimp only [step]
    rw [Function.update_of_ne hj]
    exact presample_coord_ne (jucFixedSlotRead F desc) hj st
      (fixedCRSStepWithPMF F desc crs C (dR j) fq (st j).toPair) JucCRSSlot.ofPair
      fun _ => by dsimp only [step]; rw [Function.update_of_ne hj]

private theorem runWith_jucFixedCRSStep_presample_at (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (crs : CRSTriple) (C : Finset (Fin 2)) (dR : Fin m → PMF (ZMod (F.order desc)))
    (j₀ : Fin m) (d₀ : PMF (ZMod (F.order desc))) (prog : ProbOracleComp (JucCRSExecSpec m) Bool) :
    (ProbOracleComp.runWith (jucFixedCRSStepWithPMFs F desc crs C (Function.update dR j₀ d₀))
        prog (JucCRSState.empty m)).map Prod.fst =
      d₀.bind fun r =>
        (ProbOracleComp.runWith
          (jucFixedCRSStepWithPMFs F desc crs C (Function.update dR j₀ (PMF.pure r)))
          prog (JucCRSState.empty m)).map Prod.fst := by
  refine runWith_presample (fun d => jucFixedCRSStepWithPMFs F desc crs C (Function.update dR j₀ d))
    d₀ (fun s => jucFixedSlotRead F desc (s j₀)) (JucCRSState.empty m) rfl ?_ prog
  intro q st
  rcases q with ⟨i, req⟩ | ⟨_ | ⟨⟨j, nq⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩
  · exact jucFixedCRSStep_presample_slot F desc crs C dR j₀ d₀ req.ssid (.inl (i, req.input)) st
  · exact presample_pure_step rfl fun _ => by simp only [jucFixedCRSStepWithPMFs, PMF.pure_map]
  · exact jucFixedCRSStep_presample_slot F desc crs C dR j₀ d₀ j (.inr (.inr (.inl nq))) st
  · dsimp only [jucFixedCRSStepWithPMFs]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact presample_pure_step rfl fun _ => by simp only [PMF.pure_map]
    · simp only [hi, ↓reduceIte]
      exact presample_pure_step rfl fun _ => by simp only [PMF.pure_map]
  · exact presample_pure_step rfl fun _ => by simp only [jucFixedCRSStepWithPMFs, PMF.pure_map]

/-- Replacing `jucFixedCRSMachine`'s `m` approximate `sampleExp` commitment randomness draws
with uniform `ZMod (F.order desc)` costs advantage at most `m / 2 ^ κ`. -/
theorem advantage_jucFixedCRS_sampleExp_uniform_le (F : PrimeOrderGroupFamily)
    (desc : F.Desc) {m : ℕ} (crs : CRSTriple) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (JucCRSExecSpec m) Bool) :
    Game.advantage
      ((ProbOracleComp.runWith (jucFixedCRSStepWithPMFs F desc crs C
        (fun _ => PMF.uniformOfFintype (ZMod (F.order desc)))) prog
        (JucCRSState.empty m)).map Prod.fst)
      ((ProbOracleComp.runWith (fun q st =>
        Machine.closeEval (((jucFixedCRSMachine F desc m crs κ C).handle q).run st)) prog
        (JucCRSState.empty m)).map Prod.fst) ≤
      (m : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  have hfun : (fun q st => Machine.closeEval
        (((jucFixedCRSMachine F desc m crs κ C).handle q).run st)) =
      jucFixedCRSStepWithPMFs F desc crs C
        (fun _ => (F.sampleExp κ desc).eval.map (Nat.cast : ℕ → ZMod (F.order desc))) :=
    funext fun q => funext fun st =>
      closeEval_jucFixedCRSMachine_eq_stepWithPMFs F desc crs κ C q st
  rw [hfun]
  exact advantage_sampleExp_uniform_coord_le F desc κ (jucFixedCRSStepWithPMFs F desc crs C) prog
    (JucCRSState.empty m) fun dR j₀ d₀ =>
      runWith_jucFixedCRSStep_presample_at F desc crs C dR j₀ d₀ prog

/-! ### Honest-committer ideal step kernel and `m`-step pre-sampling -/

/-- Initial simulator state of `jucCRSSim` when `0 ∉ C` for shared trapdoor exponents `(x, s)`. -/
@[expose] def jucSimInitHonest (F : PrimeOrderGroupFamily) (desc : F.Desc) (m : ℕ)
    (x s : ZMod (F.order desc)) : JucCRSSimState m :=
  let crs := crsOfExponents F desc x s (x * s)
  { x := x.val, s := s.val, wh := crs.h, wu := crs.u, wv := crs.v, wDelta := [] }

/-- Initial joint-state distribution of the ideal execution when `0 ∉ C`. -/
theorem execIdeal_juc_init_honest (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) :
    (execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).init.eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          PMF.pure (jucSimInitHonest F (d κ) m (x : ZMod (F.order (d κ)))
            (s : ZMod (F.order (d κ))),
            ({ secParam := κ, corrupted := C, sessions := fun _ => none } :
              MultiSessionState 2 (Fin m) CommitmentState)) := by
  dsimp only [execMachine, liftAdversary, Machine.liftRight, Machine.comp, corruptRouter,
    IdealFunctionality.toProtocol, IdealFunctionality.multiSession, jucCRSSim, jucCRSSimWith]
  simp only [h0, ↓reduceIte, jucSimInitHonest, crsOfExponents, F.smul_encode, ZMod.val_natCast,
    ZMod.natCast_mod, Nat.cast_mul, pmf_norm]
  rfl

/-- Pure state update helper for one session slot `j` and one `fcom.multiSession` entry. -/
@[expose] def applySlotUpd {m : ℕ} (j : Fin m) (st : JucCRSSimState m)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState)
    (upd : Option JucCRSSimSlot × Option CommitmentState) :
    JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState :=
  let st' := match upd.1 with
    | none => st
    | some sl' => { st with slots := Function.update st.slots j sl' }
  let fSt' := match upd.2 with
    | none => fSt
    | some cs' => { fSt with sessions := Function.update fSt.sessions j (some cs') }
  (st', fSt')

/-- Single-slot ideal network transition PMF for `jucCRSSim` when `0 ∉ C`. -/
@[expose] noncomputable def jucIdealSlotNet (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (d₀ : PMF (ZMod (F.order desc))) (x s : ℕ) (nq : CRSCommitNetQ)
    (sl : JucCRSSimSlot) (cs : CommitmentState) :
    PMF (CRSCommitNetR × Option JucCRSSimSlot × Option CommitmentState) :=
  let qOrd := F.order desc
  match nq with
  | .readCommit =>
    match sl.simCommit with
    | some sc => PMF.pure (.commitMsg (some sc.msg), none, none)
    | none =>
      match cs with
      | .idle => PMF.pure (.commitMsg none, none, some .idle)
      | .active _ _ => d₀.map fun r₀ =>
        let msg := simCommitPair F desc x r₀
        (.commitMsg (some msg), some { sl with simCommit := some { msg := msg, rand := r₀.val } },
          some cs)
  | .readOpen =>
    match cs with
    | .idle => PMF.pure (.openMsg none, none, some .idle)
    | .active b ph =>
      if ph.opened then
        match sl.simCommit with
        | some sc =>
          let rOpen := if b then (sc.rand + qOrd - s % qOrd) % qOrd else sc.rand
          PMF.pure (.openMsg (some { bit := b, rand := rOpen }), none, some cs)
        | none => d₀.map fun r₀ =>
          let msg := simCommitPair F desc x r₀
          let rOpen := if b then (r₀.val + qOrd - s % qOrd) % qOrd else r₀.val
          (.openMsg (some { bit := b, rand := rOpen }),
            some { sl with simCommit := some { msg := msg, rand := r₀.val } }, some cs)
      else PMF.pure (.openMsg none, none, some cs)
  | .deliverCommit c =>
    if (1 : Fin 2) ∈ C then PMF.pure (.ack, none, none)
    else match sl.recState with
    | .waiting =>
      match sl.simCommit with
      | some sc =>
        if c = sc.msg then
          PMF.pure (.ack, some { sl with recState := .committed none }, some cs.applyDeliverCommit)
        else PMF.pure (.ack, none, none)
      | none =>
        match cs with
        | .idle => PMF.pure (.ack, none, some .idle)
        | .active b ph => d₀.map fun r₀ =>
          let msg := simCommitPair F desc x r₀
          let sl₁ := { sl with simCommit := some { msg := msg, rand := r₀.val } }
          if c = msg then
            (.ack, some { sl₁ with recState := .committed none },
              some (.active b { ph with recDelivered := true }))
          else (.ack, some sl₁, some cs)
    | _ => PMF.pure (.ack, none, none)
  | .deliverOpen o =>
    if (1 : Fin 2) ∈ C then PMF.pure (.ack, none, none)
    else match sl.recState, sl.simCommit, cs with
    | .committed _, some _, .idle => PMF.pure (.ack, none, some .idle)
    | .committed _, some sc, .active b' ph =>
      if ph.opened then
        let rOpen := if b' then (sc.rand + qOrd - s % qOrd) % qOrd else sc.rand
        if o = { bit := b', rand := rOpen } then
          PMF.pure (.ack, some { sl with recState := .opened },
            some (cs.stepBackdoor .deliverOpen).2)
        else PMF.pure (.ack, none, some cs)
      else PMF.pure (.ack, none, some cs)
    | _, _, _ => PMF.pure (.ack, none, none)

/-- Closed multi-session ideal step kernel when `0 ∉ C`, parameterized by per-session
equivocation randomness laws `dR : Fin m → PMF (ZMod (F.order desc))`. -/
@[expose] noncomputable def jucIdealSimStepWithPMFs (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (C : Finset (Fin 2)) (dR : Fin m → PMF (ZMod (F.order desc))) :
    (q : JucCRSExecQ m) →
      StateT (JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState) PMF
        (JucCRSExecSpec m q)
  | .inl (i, req), (stRaw, fSt) =>
    if i ∈ C then PMF.pure (none, (stRaw, fSt))
    else
      let step := ((fSt.sessions req.ssid).getD .idle).stepInput 0 i req.input
      PMF.pure (step.1, (stRaw, { fSt with
        sessions := Function.update fSt.sessions req.ssid (some step.2) }))
  | .inr (.inl _), (stRaw, fSt) =>
    PMF.pure (.inl none, (sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw, fSt))
  | .inr (.inr (.inl ⟨j, nq⟩)), (stRaw, fSt) =>
    let st := sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw
    (jucIdealSlotNet F desc C (dR j) st.x st.s nq (st.slots j) ((fSt.sessions j).getD .idle)).map
      fun (reply, upd) =>
        let p := applySlotUpd j st fSt upd
        (.inr (.inl reply), (sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) p.1, p.2))
  | .inr (.inr (.inr (.inl (i, ())))), (stRaw, fSt) =>
    let st := sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw
    let crs : CRSTriple := { h := st.wh, u := st.wu, v := st.wv }
    PMF.pure (.inr (.inr (.inl (if i ∈ C then some crs else none))), (st, fSt))
  | .inr (.inr (.inr (.inr ()))), (stRaw, fSt) =>
    let st := sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw
    PMF.pure (.inr (.inr (.inr { h := st.wh, u := st.wu, v := st.wv })), (st, fSt))

private noncomputable def slotNetStepEq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {m : ℕ}
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin m) (nq : CRSCommitNetQ)
    (stRaw : JucCRSSimState m) (fSt : MultiSessionState 2 (Fin m) CommitmentState) : Prop :=
  let desc := d κ
  let st := sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw
  let uQ := (F.sampleExp κ desc).eval.map (Nat.cast : ℕ → ZMod (F.order desc))
  (evalMultiFcomSimProg κ C (((jucCRSSim F d m κ C).handle
      (.inr (.inl ⟨j, nq⟩))).run stRaw) fSt).map
      (fun ((reply, simState), idealState) => (reply, (simState, idealState))) =
    (jucIdealSlotNet F desc C uQ st.x st.s nq (st.slots j) ((fSt.sessions j).getD .idle)).map
      fun (reply, upd) =>
        let p := applySlotUpd j st fSt upd
        ((.inr (.inl reply) : JucCRSExecSpec m (.inr (.inr (.inl ⟨j, nq⟩)))),
          (sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) p.1, p.2))

private theorem closeEval_execIdeal_slotNet_read (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (j : Fin m)
    (stRaw : JucCRSSimState m) (fSt : MultiSessionState 2 (Fin m) CommitmentState)
    (nq : CRSCommitNetQ) (hnq : nq = .readCommit ∨ nq = .readOpen) :
    slotNetStepEq F d κ C j nq stRaw fSt := by
  let st := sanitizeJucCRSSimState (F.elemLenBound (d κ)) (F.order (d κ)) stRaw
  dsimp only [slotNetStepEq, jucCRSSim, jucCRSSimWith, StateT.run]
  rcases hnq with rfl | rfl
  · simp only [h0, ↓reduceIte, jucIdealSlotNet]
    cases (st.slots j).simCommit with
    | some _ => simp only [evalMultiFcomSimProg_pure, PMF.pure_map, applySlotUpd]
    | none =>
      cases hcs : (fSt.sessions j).getD .idle with
      | idle =>
        simp only [evalMultiFcomSimProg_bind_query, hcs, ValComState.backdoorView,
          evalMultiFcomSimProg_pure, PMF.pure_map, applySlotUpd]
      | active _ _ =>
        simp only [evalMultiFcomSimProg_bind_query, hcs, ValComState.backdoorView_active,
          evalMultiFcomSimProg_bind_sample, evalMultiFcomSimProg_pure, pmf_norm, simCommitPair,
          ZMod.val_natCast, F.smul_encode, ZMod.natCast_mod, Nat.cast_mul, applySlotUpd]
        rw [← PMF.bind_pure_comp]; rfl
  · simp only [h0, ↓reduceIte, evalMultiFcomSimProg_bind_query, jucIdealSlotNet]
    cases hcs : (fSt.sessions j).getD .idle with
    | idle =>
      simp only [ValComState.backdoorView, evalMultiFcomSimProg_pure, PMF.pure_map, applySlotUpd]
    | active _ ph =>
      have hs_mod :
          (sanitizeJucCRSSimState (F.elemLenBound (d κ)) (F.order (d κ)) stRaw).s %
              F.order (d κ) =
            (sanitizeJucCRSSimState (F.elemLenBound (d κ)) (F.order (d κ)) stRaw).s :=
        Nat.mod_mod _ _
      by_cases hop : ph.opened <;>
        simp only [hop, ValComState.backdoorView_active, Bool.false_eq_true, ↓reduceIte,
          evalMultiFcomSimProg_pure, PMF.pure_map, applySlotUpd, sanitizeJucCRSSimState_idem]
      cases (st.slots j).simCommit with
      | some _ =>
        simp only [evalMultiFcomSimProg_pure, PMF.pure_map, sanitizeJucCRSSimState_idem, hs_mod]
      | none =>
        simp only [evalMultiFcomSimProg_bind_sample, evalMultiFcomSimProg_pure, pmf_norm,
          simCommitPair, ZMod.val_natCast, F.smul_encode, ZMod.natCast_mod]
        rw [← PMF.bind_pure_comp]
        simp only [hs_mod]
        rfl

private theorem closeEval_execIdeal_slotNet_deliverCommit (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {m : ℕ} (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (j : Fin m)
    (c : CRSCommitMsg) (stRaw : JucCRSSimState m)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    slotNetStepEq F d κ C j (.deliverCommit c) stRaw fSt := by
  let st := sanitizeJucCRSSimState (F.elemLenBound (d κ)) (F.order (d κ)) stRaw
  dsimp only [slotNetStepEq, jucCRSSim, jucCRSSimWith, StateT.run]
  by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp only [h1, h0, ↓reduceIte, evalMultiFcomSimProg_pure, PMF.pure_map, jucIdealSlotNet,
      applySlotUpd, sanitizeJucCRSSimState_idem]
  cases (st.slots j).recState with
  | waiting =>
    cases (st.slots j).simCommit with
    | some sc =>
      by_cases hcc : c = sc.msg <;>
        simp only [hcc, ↓reduceIte, evalMultiFcomSimProg_bind, evalMultiFcomSimProg_query_inr,
          ValComState.stepBackdoor, PMF.pure_bind, evalMultiFcomSimProg_pure, PMF.pure_map,
          sanitizeJucCRSSimState_idem]
    | none =>
      cases hcs : (fSt.sessions j).getD .idle with
      | idle =>
        simp only [evalMultiFcomSimProg_bind_query, hcs, ValComState.backdoorView,
          evalMultiFcomSimProg_pure, PMF.pure_map, sanitizeJucCRSSimState_idem]
      | active _ _ =>
        simp only [evalMultiFcomSimProg_bind_query, hcs, ValComState.backdoorView_active,
          evalMultiFcomSimProg_bind_sample, pmf_norm, simCommitPair, ZMod.val_natCast,
          F.smul_encode, ZMod.natCast_mod, Nat.cast_mul]
        rw [← PMF.bind_pure_comp]; refine congrArg _ (funext fun r₀ => ?_)
        dsimp only [Function.comp_def]
        split_ifs <;> simp only [evalMultiFcomSimProg_bind, evalMultiFcomSimProg_query_inr,
          ValComState.stepBackdoor, ValComState.applyDeliverCommit, evalMultiFcomSimProg_pure,
          PMF.pure_bind, PMF.pure_map, Function.update_self, Option.getD_some,
          Function.update_idem]
  | committed _ | opened =>
    simp only [evalMultiFcomSimProg_pure, PMF.pure_map, sanitizeJucCRSSimState_idem]

private theorem closeEval_execIdeal_slotNet_deliverOpen (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {m : ℕ} (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (j : Fin m)
    (o : CRSOpenMsg) (stRaw : JucCRSSimState m)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    slotNetStepEq F d κ C j (.deliverOpen o) stRaw fSt := by
  let st := sanitizeJucCRSSimState (F.elemLenBound (d κ)) (F.order (d κ)) stRaw
  dsimp only [slotNetStepEq, jucCRSSim, jucCRSSimWith, StateT.run]
  by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp only [h1, h0, ↓reduceIte, evalMultiFcomSimProg_pure, PMF.pure_map, jucIdealSlotNet,
      applySlotUpd, sanitizeJucCRSSimState_idem]
  cases (st.slots j).recState <;>
    simp only [evalMultiFcomSimProg_pure, PMF.pure_map, sanitizeJucCRSSimState_idem]
  cases (st.slots j).simCommit with
  | none =>
    simp only [evalMultiFcomSimProg_pure, PMF.pure_map, sanitizeJucCRSSimState_idem]
  | some sc =>
    cases hcs : (fSt.sessions j).getD .idle with
    | idle =>
      simp only [evalMultiFcomSimProg_bind_query, hcs, ValComState.backdoorView,
        evalMultiFcomSimProg_pure, PMF.pure_map, sanitizeJucCRSSimState_idem]
    | active b' ph =>
      simp only [evalMultiFcomSimProg_bind_query, hcs, ValComState.backdoorView_active]
      have hs_mod :
          (sanitizeJucCRSSimState (F.elemLenBound (d κ)) (F.order (d κ)) stRaw).s %
              F.order (d κ) =
            (sanitizeJucCRSSimState (F.elemLenBound (d κ)) (F.order (d κ)) stRaw).s :=
        Nat.mod_mod _ _
      by_cases hop : ph.opened
      · simp only [hop, ↓reduceIte]
        let rOpen := if b' then (sc.rand + F.order (d κ) - st.s) % F.order (d κ) else sc.rand
        by_cases hoo : o = { bit := b', rand := rOpen }
        · simp only [hoo, rOpen, st, ↓reduceIte, evalMultiFcomSimProg_bind,
            evalMultiFcomSimProg_query_inr, ValComState.stepBackdoor, evalMultiFcomSimProg_pure,
            PMF.pure_bind, Function.update_self, Option.getD_some, Function.update_idem,
            PMF.pure_map, hs_mod]
        · simp only [hoo, rOpen, st, ↓reduceIte, evalMultiFcomSimProg_pure, PMF.pure_map,
            sanitizeJucCRSSimState_idem, hs_mod]
      · simp only [hop, Bool.false_eq_true, ↓reduceIte, evalMultiFcomSimProg_pure, PMF.pure_map,
          sanitizeJucCRSSimState_idem]

/-- Single-step closed transition law of the honest-committer (`0 ∉ C`) ideal execution in terms
of `jucIdealSimStepWithPMFs`. -/
theorem closeEval_execIdeal_eq_jucIdealSimStepWithPMFs (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (q : JucCRSExecQ m) (stPair : JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState) :
    Machine.closeEval
        (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
          q).run stPair) =
      jucIdealSimStepWithPMFs F (d κ) C
        (fun _ => (F.sampleExp κ (d κ)).eval.map (Nat.cast : ℕ → ZMod (F.order (d κ))))
        q stPair := by
  rcases stPair with ⟨stRaw, fSt⟩
  rcases q with ⟨i, req⟩ | qAdv
  · by_cases hi : i ∈ C <;> simp only [jucIdealSimStepWithPMFs, hi, ↓reduceIte]
    · exact closeEval_execIdeal_inl_of_mem F d m κ hi req stRaw fSt
    · exact closeEval_execIdeal_inl_of_notMem F d m κ hi req stRaw fSt
  · refine (closeEval_execIdeal_inr F d m κ C qAdv stRaw fSt).trans ?_
    rcases qAdv with _ | ⟨j, nq⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩
    · simp only [jucCRSSim, jucCRSSimWith, StateT.run, jucIdealSimStepWithPMFs,
        evalMultiFcomSimProg_pure, PMF.pure_map, sanitizeJucCRSSimState_idem]; rfl
    · cases nq with
      | readCommit => exact closeEval_execIdeal_slotNet_read F d κ h0 j stRaw fSt _ (.inl rfl)
      | readOpen => exact closeEval_execIdeal_slotNet_read F d κ h0 j stRaw fSt _ (.inr rfl)
      | deliverCommit c => exact closeEval_execIdeal_slotNet_deliverCommit F d κ h0 j c stRaw fSt
      | deliverOpen o => exact closeEval_execIdeal_slotNet_deliverOpen F d κ h0 j o stRaw fSt
    · by_cases hi : i ∈ C <;>
        simp only [jucCRSSim, jucCRSSimWith, StateT.run, jucIdealSimStepWithPMFs, hi, ↓reduceIte,
          evalMultiFcomSimProg_pure, PMF.pure_map, sanitizeJucCRSSimState_idem] <;> rfl
    · simp only [jucCRSSim, jucCRSSimWith, StateT.run, jucIdealSimStepWithPMFs,
        evalMultiFcomSimProg_pure, PMF.pure_map, sanitizeJucCRSSimState_idem]; rfl

private noncomputable def jucIdealSimRead (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (j₀ : Fin m) (p : JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState) :
    Option (ZMod (F.order desc)) :=
  ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) p.1).slots j₀).simCommit.map
    fun sc => (sc.rand : ZMod (F.order desc))

private theorem jucIdealSimRead_sanitize_fst (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (j₀ : Fin m) (st : JucCRSSimState m)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    jucIdealSimRead F desc j₀
      (sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) st, fSt) =
      jucIdealSimRead F desc j₀ (st, fSt) := by
  simp only [jucIdealSimRead, sanitizeJucCRSSimState_idem]

private theorem jucIdealSimRead_upd_preserves (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (j j₀ : Fin m) (stRaw : JucCRSSimState m) (fSt : MultiSessionState 2 (Fin m) CommitmentState)
    (upd : Option JucCRSSimSlot × Option CommitmentState)
    (hsim : j = j₀ → ∀ sl', upd.1 = some sl' →
      sl'.simCommit =
        ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw).slots j₀).simCommit) :
    let st := sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw
    jucIdealSimRead F desc j₀
      (sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) (applySlotUpd j st fSt upd).1,
        (applySlotUpd j st fSt upd).2) =
      jucIdealSimRead F desc j₀ (stRaw, fSt) := by
  intro st; rw [jucIdealSimRead_sanitize_fst]
  rcases upd with ⟨_ | sl', cs?⟩
  · dsimp only [jucIdealSimRead, applySlotUpd, st]
    rw [sanitizeJucCRSSimState_idem]
  · by_cases hj : j = j₀
    · subst hj
      dsimp only [jucIdealSimRead, applySlotUpd, sanitizeJucCRSSimState]
      simp only [Function.update_self, sanitizeJucCRSSimSlot, hsim rfl sl' rfl]
      have hid := congrArg (fun x : JucCRSSimState m => (x.slots j).simCommit)
        (sanitizeJucCRSSimState_idem (F.elemLenBound desc) (F.order desc) stRaw)
      dsimp only [sanitizeJucCRSSimState, sanitizeJucCRSSimSlot] at hid ⊢
      rw [hid]
    · dsimp only [jucIdealSimRead, applySlotUpd, sanitizeJucCRSSimState, st]
      simp only [Function.update_of_ne (Ne.symm hj)]
      have hid := congrArg (fun x : JucCRSSimState m => (x.slots j₀).simCommit)
        (sanitizeJucCRSSimState_idem (F.elemLenBound desc) (F.order desc) stRaw)
      dsimp only [sanitizeJucCRSSimState, sanitizeJucCRSSimSlot] at hid ⊢
      rw [hid]

private theorem jucIdealSimRead_draw (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (j₀ : Fin m) (stRaw : JucCRSSimState m) (fSt : MultiSessionState 2 (Fin m) CommitmentState)
    (r₀ : ZMod (F.order desc)) (msg : CRSCommitMsg) (rS : CRSSimRec)
    (cs? : Option CommitmentState) :
    let st := sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw
    let sl₁ : JucCRSSimSlot :=
      { st.slots j₀ with simCommit := some { msg := msg, rand := r₀.val }, recState := rS }
    jucIdealSimRead F desc j₀
      (sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc)
          (applySlotUpd j₀ st fSt (some sl₁, cs?)).1,
        (applySlotUpd j₀ st fSt (some sl₁, cs?)).2) = some r₀ := by
  intro st sl₁
  rw [jucIdealSimRead_sanitize_fst]
  rcases cs? with _ | cs <;>
    simp only [jucIdealSimRead, applySlotUpd, sanitizeJucCRSSimState, Function.update_self,
      sanitizeJucCRSSimSlot, sl₁, Option.map_some, ZMod.natCast_mod, ZMod.natCast_zmod_val]

private theorem jucIdealSimStep_presample_deliverCommit (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (C : Finset (Fin 2)) (dR : Fin m → PMF (ZMod (F.order desc))) (j : Fin m)
    (d₀ : PMF (ZMod (F.order desc))) (c : CRSCommitMsg) (stRaw : JucCRSSimState m)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    let step := fun d => jucIdealSimStepWithPMFs F desc C (Function.update dR j d)
    (step d₀ (.inr (.inr (.inl ⟨j, .deliverCommit c⟩))) (stRaw, fSt)).bind
        (fun p => (presampleRelate d₀ (jucIdealSimRead F desc j) p.2).map (p.1, ·)) =
      (presampleRelate d₀ (jucIdealSimRead F desc j) (stRaw, fSt)).bind fun p =>
        (step (PMF.pure p.2) (.inr (.inr (.inl ⟨j, .deliverCommit c⟩))) p.1).map fun x =>
          (x.1, (x.2, p.2)) := by
  intro step
  let hpure (upd : Option JucCRSSimSlot × Option CommitmentState)
      (h : ∀ sl', upd.1 = some sl' → sl'.simCommit =
        ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw).slots j).simCommit) :=
    jucIdealSimRead_upd_preserves F desc j j stRaw fSt upd fun _ => h
  dsimp only [step, jucIdealSimStepWithPMFs, jucIdealSlotNet]; rw [Function.update_self]
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte, PMF.pure_map]
  · exact presample_pure_step (hpure (none, none) fun _ h => by cases h) fun _ => rfl
  · cases hrec :
        ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw).slots j).recState
    with
    | committed _ | opened =>
      simp only [PMF.pure_map]
      exact presample_pure_step (hpure (none, none) fun _ h => by cases h) fun _ => by
        simp only [hrec, PMF.pure_map]
    | waiting =>
      cases hsc :
          ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc)
            stRaw).slots j).simCommit with
      | none =>
        cases hcs : (fSt.sessions j).getD .idle with
        | idle =>
          simp only [PMF.pure_map]
          exact presample_pure_step (hpure (none, some .idle) fun _ h => by cases h) fun _ => by
            simp only [hrec, hsc, hcs, PMF.pure_map]
        | active _ _ =>
          simp only [PMF.map_comp, Function.comp_def]
          exact presample_draw_step (by simp only [jucIdealSimRead, hsc, Option.map_none])
            (fun r₀ => by split_ifs <;> exact jucIdealSimRead_draw F desc j stRaw fSt r₀ _ _ _)
            fun _ => by simp only [hrec, hsc, hcs, Function.update_self, PMF.pure_map]
      | some sc =>
        by_cases hcc : c = sc.msg
        · simp only [hcc, ite_true, PMF.pure_map]
          exact presample_pure_step
            (hpure _ fun _ h => by cases h; exact hsc.symm) fun _ => by
              simp only [hrec, hsc, ite_true, PMF.pure_map]
        · simp only [hcc, ite_false, PMF.pure_map]
          exact presample_pure_step (hpure (none, none) fun _ h => by cases h) fun _ => by
            simp only [hrec, hsc, hcc, ite_false, PMF.pure_map]

private theorem jucIdealSimStep_presample_deliverOpen (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (C : Finset (Fin 2)) (dR : Fin m → PMF (ZMod (F.order desc))) (j : Fin m)
    (d₀ : PMF (ZMod (F.order desc))) (o : CRSOpenMsg) (stRaw : JucCRSSimState m)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    let step := fun d => jucIdealSimStepWithPMFs F desc C (Function.update dR j d)
    (step d₀ (.inr (.inr (.inl ⟨j, .deliverOpen o⟩))) (stRaw, fSt)).bind
        (fun p => (presampleRelate d₀ (jucIdealSimRead F desc j) p.2).map (p.1, ·)) =
      (presampleRelate d₀ (jucIdealSimRead F desc j) (stRaw, fSt)).bind fun p =>
        (step (PMF.pure p.2) (.inr (.inr (.inl ⟨j, .deliverOpen o⟩))) p.1).map fun x =>
          (x.1, (x.2, p.2)) := by
  intro step
  refine presample_indep_step _ (fun _ _ hm => ?_) fun r => by
    dsimp only [step, jucIdealSimStepWithPMFs, jucIdealSlotNet]
  supp_cases hm [step, jucIdealSimStepWithPMFs, jucIdealSlotNet] with
    ⟨⟨reply, sl', cs?⟩, hm, -, rfl⟩
  refine jucIdealSimRead_upd_preserves F desc j j stRaw fSt (sl', cs?) fun _ sl₁ hsl => ?_
  subst hsl
  rcases hm with ⟨-, hm⟩ | ⟨-, hm⟩
  · cases hm
  · split at hm
    · supp_cases hm
    · split_ifs at hm
      all_goals supp_cases hm
      all_goals rfl
    · supp_cases hm

private theorem jucIdealSimStep_presample_read (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (C : Finset (Fin 2)) (dR : Fin m → PMF (ZMod (F.order desc))) (j : Fin m)
    (d₀ : PMF (ZMod (F.order desc))) (nq : CRSCommitNetQ)
    (hnq : nq = .readCommit ∨ nq = .readOpen) (stRaw : JucCRSSimState m)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    let step := fun d => jucIdealSimStepWithPMFs F desc C (Function.update dR j d)
    (step d₀ (.inr (.inr (.inl ⟨j, nq⟩))) (stRaw, fSt)).bind
        (fun p => (presampleRelate d₀ (jucIdealSimRead F desc j) p.2).map (p.1, ·)) =
      (presampleRelate d₀ (jucIdealSimRead F desc j) (stRaw, fSt)).bind fun p =>
        (step (PMF.pure p.2) (.inr (.inr (.inl ⟨j, nq⟩))) p.1).map fun x =>
          (x.1, (x.2, p.2)) := by
  intro step
  let hpure (cs? : Option CommitmentState) :=
    jucIdealSimRead_upd_preserves F desc j j stRaw fSt (none, cs?) fun _ _ h => by cases h
  dsimp only [step, jucIdealSimStepWithPMFs, jucIdealSlotNet]
  rw [Function.update_self]
  rcases hnq with rfl | rfl
  · cases hsc :
        ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw).slots j).simCommit
    · cases hcs : (fSt.sessions j).getD .idle
      · simp only [PMF.pure_map]
        exact presample_pure_step (hpure (some .idle)) fun _ => by
          dsimp only [step, jucIdealSimStepWithPMFs, jucIdealSlotNet]
          simp only [hsc, hcs, PMF.pure_map]
      · simp only [PMF.map_comp, Function.comp_def]
        exact presample_draw_step (by simp only [jucIdealSimRead, hsc, Option.map_none])
          (fun r₀ => jucIdealSimRead_draw F desc j stRaw fSt r₀ _ _ _)
          fun _ => by
            dsimp only [step, jucIdealSimStepWithPMFs, jucIdealSlotNet]
            simp only [hsc, hcs, Function.update_self, PMF.pure_map]
    · simp only [PMF.pure_map]
      exact presample_pure_step (hpure none) fun _ => by
        dsimp only [step, jucIdealSimStepWithPMFs, jucIdealSlotNet]
        simp only [hsc, PMF.pure_map]
  · cases hcs : (fSt.sessions j).getD .idle with
    | idle =>
      simp only [PMF.pure_map]
      exact presample_pure_step (hpure (some .idle)) fun _ => by
        dsimp only [step, jucIdealSimStepWithPMFs, jucIdealSlotNet]
        simp only [hcs, PMF.pure_map]
    | active b ph =>
      cases hop : ph.opened <;> simp only [hop, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
      · exact presample_pure_step (hpure (some (.active b ph))) fun _ => by
          dsimp only [step, jucIdealSimStepWithPMFs, jucIdealSlotNet]
          simp only [hcs, hop, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
      · cases hsc :
            ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc)
              stRaw).slots j).simCommit
        · simp only [PMF.map_comp, Function.comp_def]
          exact presample_draw_step (by simp only [jucIdealSimRead, hsc, Option.map_none])
            (fun r₀ => jucIdealSimRead_draw F desc j stRaw fSt r₀ _ _ _)
            fun _ => by
              dsimp only [step, jucIdealSimStepWithPMFs, jucIdealSlotNet]
              simp only [hcs, hop, hsc, ↓reduceIte, Function.update_self, PMF.pure_map]
        · simp only [PMF.pure_map]
          exact presample_pure_step (hpure (some (.active b ph))) fun _ => by
            dsimp only [step, jucIdealSimStepWithPMFs, jucIdealSlotNet]
            simp only [hcs, hop, hsc, ↓reduceIte, PMF.pure_map]

private theorem jucIdealSimStep_presample_slot (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (C : Finset (Fin 2)) (dR : Fin m → PMF (ZMod (F.order desc))) (j₀ : Fin m)
    (d₀ : PMF (ZMod (F.order desc))) (j : Fin m) (nq : CRSCommitNetQ) (stRaw : JucCRSSimState m)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) :
    let step := fun d => jucIdealSimStepWithPMFs F desc C (Function.update dR j₀ d)
    (step d₀ (.inr (.inr (.inl ⟨j, nq⟩))) (stRaw, fSt)).bind
        (fun p => (presampleRelate d₀ (jucIdealSimRead F desc j₀) p.2).map (p.1, ·)) =
      (presampleRelate d₀ (jucIdealSimRead F desc j₀) (stRaw, fSt)).bind fun p =>
        (step (PMF.pure p.2) (.inr (.inr (.inl ⟨j, nq⟩))) p.1).map fun x => (x.1, (x.2, p.2)) := by
  intro step
  by_cases hj : j = j₀
  · subst hj
    cases nq with
    | readCommit => exact jucIdealSimStep_presample_read F desc C dR j d₀ _ (.inl rfl) stRaw fSt
    | readOpen => exact jucIdealSimStep_presample_read F desc C dR j d₀ _ (.inr rfl) stRaw fSt
    | deliverCommit c =>
      exact jucIdealSimStep_presample_deliverCommit F desc C dR j d₀ c stRaw fSt
    | deliverOpen o =>
      exact jucIdealSimStep_presample_deliverOpen F desc C dR j d₀ o stRaw fSt
  · dsimp only [step, jucIdealSimStepWithPMFs]
    rw [Function.update_of_ne hj]
    let st := sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) stRaw
    refine presample_map_indep (d₀ := d₀) (s := (stRaw, fSt)) (jucIdealSimRead F desc j₀)
      (jucIdealSlotNet F desc C (dR j) st.x st.s nq (st.slots j) ((fSt.sessions j).getD .idle))
      (fun p => (.inr (.inl p.1) : JucCRSExecSpec m (.inr (.inr (.inl ⟨j, nq⟩)))))
      (fun p q =>
        let qst := sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) q.1
        let p' := applySlotUpd j qst q.2 p.2
        (sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) p'.1, p'.2))
      (fun p => jucIdealSimRead_upd_preserves F desc j j₀ stRaw fSt p.2 fun h => (hj h).elim)
      fun r => by
        dsimp only [step, jucIdealSimStepWithPMFs]
        rw [Function.update_of_ne hj]

private theorem runWith_jucIdealSimStep_presample_at (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (C : Finset (Fin 2)) (dR : Fin m → PMF (ZMod (F.order desc))) (j₀ : Fin m)
    (d₀ : PMF (ZMod (F.order desc))) (st₀ : JucCRSSimState m)
    (fSt₀ : MultiSessionState 2 (Fin m) CommitmentState)
    (h₀ : ((sanitizeJucCRSSimState (F.elemLenBound desc) (F.order desc) st₀).slots j₀).simCommit =
      none)
    (prog : ProbOracleComp (JucCRSExecSpec m) Bool) :
    (ProbOracleComp.runWith (jucIdealSimStepWithPMFs F desc C (Function.update dR j₀ d₀))
        prog (st₀, fSt₀)).map Prod.fst =
      d₀.bind fun r₀ =>
        (ProbOracleComp.runWith
          (jucIdealSimStepWithPMFs F desc C (Function.update dR j₀ (PMF.pure r₀)))
          prog (st₀, fSt₀)).map Prod.fst := by
  refine runWith_presample (fun d => jucIdealSimStepWithPMFs F desc C (Function.update dR j₀ d))
    d₀ (jucIdealSimRead F desc j₀) (st₀, fSt₀) (by simp only [jucIdealSimRead, h₀, Option.map_none])
    ?_ prog
  intro q ⟨stRaw, fSt⟩
  rcases q with ⟨i, req⟩ | ⟨_ | ⟨⟨j, nq⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩
  · dsimp only [jucIdealSimStepWithPMFs]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact presample_pure_step rfl fun _ => by simp only [PMF.pure_map]
    · simp only [hi, ↓reduceIte]
      exact presample_pure_step rfl fun _ => by simp only [PMF.pure_map]
  · exact presample_pure_step (by simp only [jucIdealSimRead, sanitizeJucCRSSimState_idem])
      fun _ => by simp only [jucIdealSimStepWithPMFs, PMF.pure_map]
  · exact jucIdealSimStep_presample_slot F desc C dR j₀ d₀ j nq stRaw fSt
  · dsimp only [jucIdealSimStepWithPMFs]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact presample_pure_step (by simp only [jucIdealSimRead, sanitizeJucCRSSimState_idem])
        fun _ => by simp only [PMF.pure_map]
    · simp only [hi, ↓reduceIte]
      exact presample_pure_step (by simp only [jucIdealSimRead, sanitizeJucCRSSimState_idem])
        fun _ => by simp only [PMF.pure_map]
  · exact presample_pure_step (by simp only [jucIdealSimRead, sanitizeJucCRSSimState_idem])
      fun _ => by simp only [jucIdealSimStepWithPMFs, PMF.pure_map]

/-- Replacing `jucCRSSim`'s `m` approximate `sampleExp` lazy equivocation draws (`0 ∉ C`) with
uniform `ZMod (F.order (d κ))` costs advantage at most `m / 2 ^ κ`. -/
theorem advantage_jucIdealSim_uniform_sampleExp_le (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (x s : ZMod (F.order (d κ))) (prog : ProbOracleComp (JucCRSExecSpec m) Bool) :
    Game.advantage
      ((ProbOracleComp.runWith (jucIdealSimStepWithPMFs F (d κ) C
        (fun _ => PMF.uniformOfFintype (ZMod (F.order (d κ))))) prog
        (jucSimInitHonest F (d κ) m x s,
          { secParam := κ, corrupted := C, sessions := fun _ => none })).map Prod.fst)
      ((ProbOracleComp.runWith (fun q st => Machine.closeEval
        (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
          q).run st)) prog
        (jucSimInitHonest F (d κ) m x s,
          { secParam := κ, corrupted := C, sessions := fun _ => none })).map Prod.fst) ≤
      (m : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  have hfun : (fun q st => Machine.closeEval
        (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
          q).run st)) =
      jucIdealSimStepWithPMFs F (d κ) C
        (fun _ => (F.sampleExp κ (d κ)).eval.map (Nat.cast : ℕ → ZMod (F.order (d κ)))) :=
    funext fun q => funext fun st => closeEval_execIdeal_eq_jucIdealSimStepWithPMFs F d m κ h0 q st
  rw [hfun]
  exact advantage_sampleExp_uniform_coord_le F (d κ) κ (jucIdealSimStepWithPMFs F (d κ) C) prog
    (jucSimInitHonest F (d κ) m x s,
      { secParam := κ, corrupted := C, sessions := fun _ => none })
    fun dR j₀ d₀ => runWith_jucIdealSimStep_presample_at F (d κ) C dR j₀ d₀ _ _ rfl prog

end Cslib.Crypto.Protocols.UC.JointStateCRS.JointStateCRSInternal
