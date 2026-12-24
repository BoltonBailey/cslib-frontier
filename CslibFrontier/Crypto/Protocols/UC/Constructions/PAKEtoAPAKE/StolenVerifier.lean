/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityBase
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Stolen-Verifier Client-to-Server Separation for Bare Salted-Hash `PAKE-to-aPAKE`

This module proves that even in the local programmable random-oracle `(fpake, fro)`-hybrid model,
the bare salted-hash `PAKE-to-aPAKE` compiler (`pakeToApakeLocalProtocol`) without asymmetric
client-to-server authentication does **not** UC-realize unmodified `fapakeUniform`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.APAKE`):

On `C = {1}` (honest server `0`, corrupted client `1`), the `9`-call environment
`stolenVerifierImpersonateEnv keyLen` registers a random `κ`-bit password `pw` on honest server
`0`, triggers `compromiseFile`, steals `(salt, rw)` via `readPwdFile`, opens a server session, and
uses `rw` directly in `fpake.testPwd` + `fpake.newKey` + `deliverClientConfirm` to force honest
server `0` to accept an in-domain chosen session key `List.replicate (keyLen κ) false` with
probability `1`. In `fapakeUniform`, `impersonate`
compromises only client sessions `(1, sid)` and never server sessions `(0, sid)`, so forcing
honest server `0` to output a key requires guessing `pw`, which succeeds with probability at most
`4 * pS.eval κ / 2 ^ κ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.stolenVerifierImpersonateEnv`: `9`-call local environment
  separating `pakeToApakeLocalProtocol` from unmodified `fapakeUniform` on `C = {1}` after
  `compromiseFile`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.stolenVerifierImpersonateEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_pakeToApakeLocal_stolenVerifier`: call-budget
  certificate and real-world execution analysis proving acceptance probability `1` against
  `pakeToApakeLocalProtocol`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_fapake_stolenVerifier_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.advantage_pakeToApakeLocal_stolenVerifier_ge`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.not_realizes_pakeToApakeLocal_fapake`: quantitative ideal
  upper bound, distinguishing advantage lower bound, and asymptotic stolen-verifier separation
  against unmodified `fapakeUniform`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability ForMathlib.List
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open scoped NNReal ENNReal

/-- `9`-call local-UC environment separating `pakeToApakeLocalProtocol` from unmodified
`fapakeUniform` on `C = {1}`: registers a random `κ`-bit password on honest server `0`, triggers
`compromiseFile`, steals `(salt, rw)`, opens a server session, uses `rw` in `fpake.testPwd` +
`fpake.newKey` + `deliverClientConfirm` to force honest server `0` to output an in-domain key
`List.replicate (keyLen κ) false`, and polls honest server `0`. -/
@[expose] def stolenVerifierImpersonateEnv (keyLen : ℕ → ℕ) :
    Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) :=
  fun κ _ => do
    let kStar : List Bool := List.replicate (keyLen κ) false
    let pw ← ProbOracleComp.sample (BitString.uniformBits κ)
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (.inl (0, .storePwdFile ⟨[]⟩ pw))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (.inl (0, .compromiseFile ⟨[]⟩))
    let rFile ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (.inr (.inr (.outer (.readPwdFile ⟨[]⟩))))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (.inl (0, .serverSession ⟨[]⟩ ⟨[]⟩))
    match rFile with
    | .inr (.inl (.pwdFile (some (_, rw)))) =>
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        (.inr (.inr (.sub 0 (.inr (.testPwd ⟨[]⟩ 0 rw)))))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        (.inr (.inr (.sub 0 (.inr (.newKey ⟨[]⟩ 0 (some { key := kStar, kcS := [], kcC := [] }))))))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        (.inr (.inr (.outer (.deliverClientConfirm ⟨[]⟩ []))))
      let out ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
        (.inl (0, .poll ⟨[]⟩))
      return decide (out = some (.key kStar))
    | _ => return false

/-- `stolenVerifierImpersonateEnv` makes at most `9` calls per execution. -/
theorem stolenVerifierImpersonateEnv_polyBounded (keyLen : ℕ → ℕ) :
    (stolenVerifierImpersonateEnv keyLen).PolyBounded 9 := fun κ _ => by
  have hq {q m} {k : PAKEtoAPAKELocalExecSpec q → ProbOracleComp PAKEtoAPAKELocalExecSpec Bool}
      (hk : ∀ r, OracleComp.IsQueryBounded (k r) m) :
      OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (1 + m) :=
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind hk
  rw [Polynomial.eval_ofNat, show (9 : ℕ) = 1 + (1 + (1 + (1 + (1 + 4)))) by norm_num]
  refine (Machine.isQueryBounded_sample (BitString.uniformBits_isQueryBounded κ)).bind fun _ =>
    hq fun _ => hq fun _ => hq fun rFile => hq fun _ => ?_
  rcases rFile with _ | ((_ | ⟨_, _⟩) | _ | _ | _) | _ <;>
    try exact OracleComp.IsCostBounded.pure _ 4
  exact hq fun _ => hq fun _ => hq fun _ => hq fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Real-world execution of `stolenVerifierImpersonateEnv` against
`(pakeToApakeLocalProtocol, dummyAdversary)` on `C = {1}` outputs `true` with probability `1`. -/
theorem eval_exec_pakeToApakeLocal_stolenVerifier
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    (exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (dummyAdversary 2 _ _) {1} (stolenVerifierImpersonateEnv keyLen) κ z).eval =
      PMF.pure true := by
  rw [pakeToApakeLocalProtocol, eval_exec_pakeToApakeLocal_eq_runWith]
  unfold stolenVerifierImpersonateEnv
  set step := realLocalStep true saltLen outLen keyLen kcLen κ {1}
  set st0 : RealLocalState := realLocalInit κ {1}
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_uniformBits,
    PMF.map_bind]
  drop_uniform with pw
  have hstep1 : step (.inl (0, .storePwdFile ⟨[]⟩ pw)) st0 =
      (BitString.uniformList (saltLen κ)).bind fun salt =>
        (BitString.uniformList (outLen κ)).map fun rw =>
          (none,
            ⟨st0.proto.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := false },
              st0.pake, [({ uid := ⟨[]⟩, salt := salt, pw := pw }, rw)]⟩) := by
    simp only [step, realLocalStep, realLocalStepParty, h01, ↓reduceIte, st0, realLocalInit,
      PAKEtoAPAKEState.getFile, List.lookup_nil, memoize, decide_false,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
    rfl
  rw [ProbOracleComp.runWith_query, hstep1, PMF.bind_bind]
  drop_uniform with salt
  drop_uniform with rw
  let cache := [(({ uid := ⟨[]⟩, salt, pw } : PAKEtoAPAKEHashQuery), rw)]
  let mk (p : PAKEtoAPAKEState) (pk : PAKEState PAKEKeyBundle) : RealLocalState := ⟨p, pk, cache⟩
  let p0 := st0.proto.setFile ⟨[]⟩ { salt, rw, compromised := false }
  change (ProbOracleComp.runWith step _ (mk p0 st0.pake)).bind _ = PMF.pure true
  simp [ProbOracleComp.runWith_query, step, realLocalStep, realLocalStepParty,
    realLocalStepOuterNet, realLocalStepSub, h01, mk, p0, st0, realLocalInit, fpakeOnInput,
    fpakeOnBackdoor, extractBundle, PAKEtoAPAKEState.getFile, PAKEtoAPAKEState.getServer,
    PAKEtoAPAKEState.setFile, PAKEtoAPAKEState.setServer, PAKEState.isCorrupt, PAKEState.getRecord,
    PAKEState.setRecord, upsertAssoc, ProbComp.eval_pure, List.length_replicate]

/-! ### Password-blind `C = {1}` `fapake` abstraction and ideal-world upper bound -/

/-- Abstract `C = {1}` state of `fapakeUniform` after `compromiseFile`: either no server session
is open (`none`), or server session `(0, ⟨[]⟩)` is open with flags `(interrupted, aborted)`. -/
private abbrev BlindC1State : Type := Option (Bool × Bool)

/-- Concrete `fapakeUniform` state corresponding to `BlindC1State` for a hidden password `pw`. -/
private def fapakeC1StateOf (κ : ℕ) (pw : List Bool) (st : BlindC1State) :
    APAKEState (List Bool) :=
  { secParam := κ
    serverCorrupt := false
    clientCorrupt := true
    files := [(⟨[]⟩, { password := pw, compromised := true })]
    sessions := match st with
      | none => []
      | some (interrupted, aborted) =>
        [({ party := 0, sid := ⟨[]⟩ },
          { uid := ⟨[]⟩
            password := none
            status := if interrupted then .interrupted else .fresh
            outcome := if aborted then some .abort else none })] }

/-- Password-blind transition of `fapakeUniform` on `C = {1}` after `compromiseFile`, returning the
routed answer, updated `BlindC1State`, and optional password guess extracted from `offlineTestPwd`
or `testPwd`. -/
private def blindFapakeC1Step (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
    (st : BlindC1State) :
    (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR × BlindC1State) × Option (List Bool) :=
  match q with
  | .inl _ => ((.inl none, st), none)
  | .inr .listFiles => ((.inr (.fileList [(⟨[]⟩, true)]), st), none)
  | .inr (.readFile uid) =>
    ((.inr (.fileStatus (if uid = ⟨[]⟩ then some true else none)), st), none)
  | .inr (.stealPwdFile _) => ((.inr (.fileStatus none), st), none)
  | .inr (.offlineTestPwd uid pwGuess) =>
    ((.inr (.testResult false), st), if uid = ⟨[]⟩ then some pwGuess else none)
  | .inr .listSessions =>
    match st with
    | none => ((.inr (.sessionList []), none), none)
    | some (interrupted, aborted) =>
      let v : APAKESessionView :=
        { uid := ⟨[]⟩
          status := if interrupted then .interrupted else .fresh
          completed := aborted }
      ((.inr (.sessionList [({ party := 0, sid := ⟨[]⟩ }, v)]), st), none)
  | .inr (.readSession sid p) =>
    match st with
    | some (interrupted, aborted) =>
      if p = 0 ∧ sid = ⟨[]⟩ then
        let v : APAKESessionView :=
          { uid := ⟨[]⟩
            status := if interrupted then .interrupted else .fresh
            completed := aborted }
        ((.inr (.sessionView (some v)), st), none)
      else ((.inr (.sessionView none), st), none)
    | none => ((.inr (.sessionView none), none), none)
  | .inr (.testPwd sid p pwGuess) =>
    match st with
    | some (false, false) =>
      if p = 0 ∧ sid = ⟨[]⟩ then
        ((.inr (.testResult false), some (true, false)), some pwGuess)
      else ((.inr (.testResult false), st), none)
    | _ => ((.inr (.testResult false), st), none)
  | .inr (.impersonate _ _) => ((.inr (.testResult false), st), none)
  | .inr (.abort sid p) | .inr (.newKey sid p _) =>
    match st with
    | some (interrupted, _) =>
      if p = 0 ∧ sid = ⟨[]⟩ then
        let v : APAKESessionView :=
          { uid := ⟨[]⟩
            status := if interrupted then .interrupted else .fresh
            completed := true }
        ((.inr (.keyDelivered (some v)), some (interrupted, true)), none)
      else ((.inr (.keyDelivered none), st), none)
    | none => ((.inr (.keyDelivered none), none), none)

/-- On `C = {1}` after `compromiseFile`, every routed query whose extracted password guess misses
`pw` agrees deterministically with `blindFapakeC1Step` and preserves `fapakeC1StateOf κ pw`. -/
private theorem handle_corruptRouter_fapake_C1_match (keyLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) (st : BlindC1State)
    (hno : (blindFapakeC1Step q st).2 ≠ some pw) :
    let ((r, st'), _) := blindFapakeC1Step q st
    Machine.closeEval (((corruptRouter ({1} : Finset (Fin 2))
        ((fapakeUniform keyLen).toProtocol κ {1})).handle (.inr q)).run (fapakeC1StateOf κ pw st)) =
      PMF.pure (r, fapakeC1StateOf κ pw st') := by
  have hkeyNe : ∀ {p : Fin 2} {sid : PAKESessionId}, ¬ (p = 0 ∧ sid = ⟨[]⟩) →
      ({ party := p, sid := sid } : PAKESessionKey) ≠ { party := 0, sid := ⟨[]⟩ } :=
    fun hp h => hp ⟨congrArg PAKESessionKey.party h, congrArg PAKESessionKey.sid h⟩
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
      uc_norm! [closeEval_corruptRouter_inr_inl_notMem ({1} : Finset (Fin 2))
        ((fapakeUniform keyLen).toProtocol κ {1}) h01]
    · have h11 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
      uc_norm! [closeEval_corruptRouter_inr_inl_mem ({1} : Finset (Fin 2))
        ((fapakeUniform keyLen).toProtocol κ {1}) h11]
      rcases st with _ | ⟨i1, a1⟩
      all_goals
        simp [IdealFunctionality.toProtocol, fapakeUniform, fapake, StateT.run, fapakeOnInput,
          fapakeC1StateOf, APAKEState.isCorrupt, blindFapakeC1Step, ProbOracleComp.sample_pure,
          Machine.closeEval_pure]
        rfl
  · uc_norm! [corruptRouter_handle_inr_inr]
    dsimp only [IdealFunctionality.toProtocol, fapakeUniform, fapake, StateT.run]
    have hpure {r0 : APAKEBackR} {st' : BlindC1State}
        (h : fapakeOnBackdoor (fun κ => BitString.uniformBits (keyLen κ)) bq
          (fapakeC1StateOf κ pw st) (fun k key => decide (key.length = keyLen k)) =
          pure (r0, fapakeC1StateOf κ pw st')) :
        PMF.map (fun p : APAKEBackR × _ =>
            ((Sum.inr p.1 : RoutedNetR (APAKEOutput (List Bool)) APAKEBackR), p.2))
          (Machine.closeEval (ProbOracleComp.sample (fapakeOnBackdoor
            (fun κ => BitString.uniformBits (keyLen κ)) bq (fapakeC1StateOf κ pw st)
            (fun k key => decide (key.length = keyLen k))))) =
          PMF.pure (.inr r0, fapakeC1StateOf κ pw st') := by
      rw [h, ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_map]
    cases bq with
    | listFiles | stealPwdFile _ | listSessions | impersonate _ _ =>
      rcases st with _ | ⟨_, _ | _⟩
      all_goals exact hpure (by
        simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.fileViews, APAKEState.sessionViews,
          APAKESessionRecord.toView, APAKEState.getRecord, List.lookup_cons,
          beq_false_of_ne (hkeyNe (p := 1) (sid := _) (by simp)), blindFapakeC1Step])
    | readFile uid =>
      rcases st with _ | ⟨_, _⟩ <;> by_cases hu : uid = ⟨[]⟩
      all_goals exact hpure (by
        simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getFile, List.lookup_cons,
          beq_false_of_ne, blindFapakeC1Step, hu])
    | offlineTestPwd uid pwGuess =>
      have hne : uid = ⟨[]⟩ → pwGuess ≠ pw := fun h he => hno (by simp [blindFapakeC1Step, h, he])
      rcases st with _ | ⟨_, _⟩ <;> by_cases hu : uid = ⟨[]⟩
      all_goals exact hpure (by
        simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getFile, List.lookup_cons,
          beq_false_of_ne, blindFapakeC1Step, hu, hne])
    | readSession sid p | abort sid p | newKey sid p _ | testPwd sid p _ =>
      rcases st with _ | ⟨i1, a1⟩
      · exact hpure (by simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getView,
          APAKEState.getRecord, blindFapakeC1Step])
      · by_cases hp : p = 0 ∧ sid = ⟨[]⟩
        · rcases hp with ⟨rfl, rfl⟩
          cases i1 <;> cases a1
          all_goals
            dsimp only [blindFapakeC1Step] at hno ⊢
            try simp only [and_self, ↓reduceIte] at hno ⊢
            exact hpure (by
              simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getView, APAKEState.getRecord,
                APAKEState.setRecord, APAKESessionRecord.toView, APAKEState.freshPartnerOutcome,
                APAKEState.sessionPassword, APAKEState.getFile, APAKEState.isCorrupt, partner,
                upsertAssoc, beq_false_of_ne,
                show ∀ g : List Bool, some g ≠ some pw → g ≠ pw from fun _ h he => h (by simp [he]),
                hno])
        · cases i1 <;> cases a1
          all_goals
            dsimp only [blindFapakeC1Step]
            try simp only [hp, ↓reduceIte]
            exact hpure (by
              simp [fapakeOnBackdoor, fapakeC1StateOf, APAKEState.getView, APAKEState.getRecord,
                List.lookup_cons, beq_false_of_ne (hkeyNe hp)])

/-- Single-step routed network/backdoor transition of `fapakeUniform` on `C = {1}`. -/
private noncomputable def fapakeC1RealStep (keyLen : ℕ → ℕ) (κ : ℕ)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) (sF : APAKEState (List Bool)) :
    PMF (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) q × APAKEState (List Bool)) :=
  Machine.closeEval (((corruptRouter ({1} : Finset (Fin 2))
    ((fapakeUniform keyLen).toProtocol κ {1})).handle (.inr q)).run sF)

/-- Ideal-world execution unfolding of `stolenVerifierImpersonateEnv` against `fapakeUniform` on
`C = {1}` into four sequential `ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)` activations. -/
private theorem eval_exec_fapake_stolenVerifier_eq
    (keyLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    let qFile : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ := .inr (.outer (.readPwdFile ⟨[]⟩))
    let qTest : List Bool → RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      fun rw => .inr (.sub 0 (.inr (.testPwd ⟨[]⟩ 0 rw)))
    let kStar : List Bool := List.replicate (keyLen κ) false
    let qNewKey : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.sub 0 (.inr (.newKey ⟨[]⟩ 0 (some { key := kStar, kcS := [], kcC := [] }))))
    let qDeliv : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.outer (.deliverClientConfirm ⟨[]⟩ []))
    (exec (fapakeUniform keyLen).toProtocol S {1}
      (stolenVerifierImpersonateEnv keyLen) κ z).eval =
      (S κ {1}).init.eval.bind fun sS =>
        (BitString.uniformList κ).bind fun pw =>
          (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle qFile).run sS)
            (fapakeC1StateOf κ pw none)).bind fun ⟨⟨rFile, sS₁⟩, sF₁⟩ =>
            let sF₁' := (fapakeOnInput 0 (.serverSession ⟨[]⟩ ⟨[]⟩) sF₁).2
            match rFile with
            | .inr (.inl (.pwdFile (some (_, rw)))) =>
              (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
                (((S κ {1}).handle (qTest rw)).run sS₁) sF₁').bind fun ⟨⟨_, sS₂⟩, sF₂⟩ =>
                (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
                  (((S κ {1}).handle qNewKey).run sS₂) sF₂).bind fun ⟨⟨_, sS₃⟩, sF₃⟩ =>
                  (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
                    (((S κ {1}).handle qDeliv).run sS₃) sF₃).map fun ⟨_, sF₄⟩ =>
                    decide ((fapakeOnInput 0 (.poll ⟨[]⟩) sF₄).1 = some (.key kStar))
            | _ => PMF.pure false := by
  intro qFile qTest kStar qNewKey qDeliv
  let M := execMachine (fapakeUniform keyLen).toProtocol S κ {1}
  let mkM (sS : (S κ {1}).State) (sF : APAKEState (List Bool)) : M.State := (sS, sF)
  have hparty (x : APAKEInput) (sSi : (S κ {1}).State) (sF : APAKEState (List Bool)) :
      (M.handle (.inl (0, x))).run (mkM sSi sF) =
      pure ((fapakeOnInput 0 x sF).1, mkM sSi (fapakeOnInput 0 x sF).2) := by
    have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    uc_norm! [execMachine_handle_inl_of_notMem (fapakeUniform keyLen).toProtocol S κ {1} h01,
      IdealFunctionality.toProtocol, fapakeUniform, fapake, mkM]
  have hrunS (q : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (sS : (S κ {1}).State) (sF : APAKEState (List Bool)) :
      Machine.closeEval ((M.handle (.inr q)).run (mkM sS sF)) =
        (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle q).run sS) sF).map
          fun x => (x.1.1, mkM x.1.2 x.2) := by
    dsimp only [M, mkM]
    uc_norm! [execMachine_handle_inr, closeEval_runFrom_liftNet, fapakeC1RealStep]
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  change M.init.eval.bind (fun st => PMF.map Prod.fst (Machine.closeEval
    (M.runFrom (stolenVerifierImpersonateEnv keyLen κ z) st))) = _
  rw [show M.init.eval =
      (S κ {1}).init.eval.map fun sS =>
        mkM sS { secParam := κ, serverCorrupt := false, clientCorrupt := true } by
    simp [M, mkM, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, IdealFunctionality.toProtocol, fapakeUniform, fapake, PMF.map], PMF.bind_map]
  refine congrArg ((S κ {1}).init.eval.bind ·) (funext fun sS => ?_)
  dsimp only [Function.comp_def, stolenVerifierImpersonateEnv]
  uc_norm! [BitString.eval_uniformBits]
  refine congrArg ((BitString.uniformList κ).bind ·) (funext fun pw => ?_)
  uc_norm! [hparty, hrunS, show (fapakeOnInput 0 (.compromiseFile ⟨[]⟩)
      (fapakeOnInput 0 (.storePwdFile ⟨[]⟩ pw)
        { secParam := κ, serverCorrupt := false, clientCorrupt := true }).2).2 =
      fapakeC1StateOf κ pw none by
    simp [fapakeOnInput, fapakeC1StateOf, APAKEState.isCorrupt, APAKEState.getFile,
      APAKEState.setFile, upsertAssoc]]
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨rFile, sS₁⟩, sF₁⟩ => ?_)
  uc_norm! [hparty]
  rcases rFile with _ | ((_ | ⟨_, rw⟩) | _ | _ | _) | _ <;>
    try solve | simp [Machine.runFrom_pure, Machine.closeEval_pure]
  uc_norm! [hrunS]
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨_, sS₂⟩, sF₂⟩ => ?_)
  uc_norm! [hrunS]
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨_, sS₃⟩, sF₃⟩ => ?_)
  uc_norm! [hrunS]
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨_, sS₄⟩, sF₄⟩ => ?_)
  uc_norm! [hparty]

/-- Password-blind transition kernel for `fapakeUniform` on `C = {1}` tracking extracted password
guesses in a watched list. -/
private noncomputable def fapakeC1BlindStep
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
    (st : BlindC1State × List (List Bool)) :
    PMF (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) q ×
      (BlindC1State × List (List Bool))) :=
  let ((r, st'), mw) := blindFapakeC1Step q st.1
  PMF.pure (r, (st', match mw with | some w => w :: st.2 | none => st.2))

/-- Support characterization of `fapakeC1BlindStep`: each step adds at most one watched password and
preserves all previously watched passwords. -/
private theorem mem_support_fapakeC1BlindStep
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
    (st : BlindC1State) (ws : List (List Bool))
    (r : netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) q)
    (st' : BlindC1State) (ws' : List (List Bool))
    (hm : (r, (st', ws')) ∈ (fapakeC1BlindStep q (st, ws)).support) :
    ws'.length ≤ ws.length + 1 ∧ (∀ pw, pw ∈ ws → pw ∈ ws') := by
  dsimp only [fapakeC1BlindStep] at hm
  supp_cases hm
  cases (blindFapakeC1Step q st).2 with
  | none => exact ⟨Nat.le_succ _, fun _ h => h⟩
  | some w => exact ⟨le_rfl, fun _ h => List.mem_cons_of_mem w h⟩

/-- Single-activation identical-until-bad coupling between `fapakeC1RealStep` and
`fapakeC1BlindStep` for any `fapakeUniform` adversary program on `C = {1}`. -/
private theorem runWith_fapakeC1_le_blind {α : Type} (keyLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
        (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR)) α)
    (st : BlindC1State) (ws : List (List Bool))
    (contR : α × APAKEState (List Bool) → PMF Bool)
    (contB : α × (BlindC1State × List (List Bool)) → PMF Bool)
    (hcont : ∀ a st' ws', pw ∉ ws' →
      contR (a, fapakeC1StateOf κ pw st') true ≤ contB (a, (st', ws')) true)
    (hone : ∀ a st' ws', pw ∈ ws' → contB (a, (st', ws')) true = 1) :
    ((ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) prog (fapakeC1StateOf κ pw st)).bind
        contR) true ≤
      ((ProbOracleComp.runWith fapakeC1BlindStep prog (st, ws)).bind contB) true := by
  refine runWith_le_blind_with_watched pw (fapakeC1RealStep keyLen κ) fapakeC1BlindStep
    (fun sR st0 => sR = fapakeC1StateOf κ pw st0)
    (fun nq st0 ws0 r st1 ws1 hm hmem => (mem_support_fapakeC1BlindStep nq st0 ws0 r st1 ws1 hm).2
      pw hmem)
    (fun nq sR st0 ws0 hrel _ => by
      subst hrel
      by_cases hhit : (blindFapakeC1Step nq st0).2 = some pw
      · exact .inl fun r st1 ws1 hm => by
          supp_cases hm [fapakeC1BlindStep]
          rw [hhit]
          exact List.mem_cons_self
      · have hst : fapakeC1RealStep keyLen κ nq (fapakeC1StateOf κ pw st0) =
            PMF.pure ((blindFapakeC1Step nq st0).1.1,
              fapakeC1StateOf κ pw (blindFapakeC1Step nq st0).1.2) :=
          handle_corruptRouter_fapake_C1_match keyLen κ pw nq st0 hhit
        refine .inr ⟨fun _ => ((blindFapakeC1Step nq st0).1.2,
            match (blindFapakeC1Step nq st0).2 with | some w => w :: ws0 | none => ws0),
          fun r sR' hm => by
            rw [hst] at hm
            supp_cases hm
            rfl,
          by simp [hst, fapakeC1BlindStep]⟩)
    prog contR contB (fun | a, _, st0, ws0, rfl, hnot => hcont a st0 ws0 hnot) hone
    (fapakeC1StateOf κ pw st) st ws rfl

/-- Password-blind transition of `BlindC1State` when honest server `0` opens session `⟨[]⟩`. -/
private def openBlindServerC1 : BlindC1State → BlindC1State
  | none => some (false, false)
  | some x => some x

/-- Password-blind four-activation tail of `stolenVerifierImpersonateEnv` against `fapakeUniform`
on `C = {1}`, returning the final watched-password list. -/
private noncomputable def fapakeC1BlindTail (keyLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (rFile : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
    (sS₁ : (S κ {1}).State) (st₁ : BlindC1State) (ws₁ : List (List Bool)) :
    PMF (List (List Bool)) :=
  match rFile with
  | .inr (.inl (.pwdFile (some (_, rw)))) =>
    let qTest : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.sub 0 (.inr (.testPwd ⟨[]⟩ 0 rw)))
    let qNewKey : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.sub 0 (.inr (.newKey ⟨[]⟩ 0
        (some { key := List.replicate (keyLen κ) false, kcS := [], kcC := [] }))))
    let qDeliv : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.outer (.deliverClientConfirm ⟨[]⟩ []))
    (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qTest).run sS₁)
      (openBlindServerC1 st₁, ws₁)).bind fun ⟨⟨_, sS₂⟩, st₂, ws₂⟩ =>
      (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qNewKey).run sS₂)
        (st₂, ws₂)).bind fun ⟨⟨_, sS₃⟩, st₃, ws₃⟩ =>
        (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qDeliv).run sS₃)
          (st₃, ws₃)).map fun ⟨_, _, ws₄⟩ => ws₄
  | _ => PMF.pure ws₁

/-- Password-blind four-activation chain of `stolenVerifierImpersonateEnv` against `fapakeUniform`
on `C = {1}`, collecting all offline and online password guesses made by `S`. -/
private noncomputable def fapakeC1BlindChain (keyLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (sS : (S κ {1}).State) : PMF (List (List Bool)) :=
  let qFile : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ := .inr (.outer (.readPwdFile ⟨[]⟩))
  (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle qFile).run sS)
    (none, [])).bind fun ⟨⟨rFile, sS₁⟩, st₁, ws₁⟩ => fapakeC1BlindTail keyLen S κ rFile sS₁ st₁ ws₁

/-- Every watched-password list emitted by `fapakeC1BlindChain` for a `pS`-bounded simulator `S`
has length at most `4 * pS.eval κ`. -/
private theorem fapakeC1BlindChain_watched_length_le (keyLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (sS : (S κ {1}).State)
    (wsF : List (List Bool))
    (hm : wsF ∈ (fapakeC1BlindChain keyLen S κ sS).support) :
    wsF.length ≤ 4 * pS.eval κ := by
  supp_cases hm [fapakeC1BlindChain] with ⟨⟨⟨rFile, sS₁⟩, st₁, ws₁⟩, hm₁, hrest⟩
  have hl {q s st w a st' w'}
      (h : (a, (st', w')) ∈ (ProbOracleComp.runWith fapakeC1BlindStep (((S κ {1}).handle q).run s)
        (st, w)).support) : w'.length ≤ w.length + pS.eval κ :=
    runWith_watched_length_le fapakeC1BlindStep
      (fun q st0 w0 r st1 w1 hm => (mem_support_fapakeC1BlindStep q st0 w0 r st1 w1 hm).1)
      (((S κ {1}).handle q).run s) ((hS κ {1}).2 q s) st w h
  have hl₁ : ws₁.length ≤ pS.eval κ := by simpa using hl hm₁
  rcases rFile with _ | ((_ | ⟨_, rw⟩) | _ | _ | _) | _
  case inr.inl.pwdFile.some =>
    supp_cases hrest [fapakeC1BlindTail] with
      ⟨⟨⟨_, sS₂⟩, st₂, ws₂⟩, hm₂, ⟨⟨_, sS₃⟩, st₃, ws₃⟩, hm₃, ⟨⟨_, sS₄⟩, st₄, ws₄⟩, hm₄, rfl⟩
    have := hl hm₂
    have := hl hm₃
    have := hl hm₄
    dsimp only at *
    omega
  all_goals
    supp_cases hrest [fapakeC1BlindTail]
    omega

/-- Per-password coupling: for every fixed password `pw`, the four-activation real execution of
`stolenVerifierImpersonateEnv` against `fapakeUniform` on `C = {1}` outputs `true` with probability
at most the probability that `pw` appears in the watched list of `fapakeC1BlindChain`. -/
private theorem fapakeC1_real_le_blindChain
    (keyLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (sS : (S κ {1}).State) (pw : List Bool) :
    let qFile : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ := .inr (.outer (.readPwdFile ⟨[]⟩))
    let qTest : List Bool → RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      fun rw => .inr (.sub 0 (.inr (.testPwd ⟨[]⟩ 0 rw)))
    let kStar : List Bool := List.replicate (keyLen κ) false
    let qNewKey : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.sub 0 (.inr (.newKey ⟨[]⟩ 0 (some { key := kStar, kcS := [], kcC := [] }))))
    let qDeliv : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ :=
      .inr (.outer (.deliverClientConfirm ⟨[]⟩ []))
    ((ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle qFile).run sS)
      (fapakeC1StateOf κ pw none)).bind fun ⟨⟨rFile, sS₁⟩, sF₁⟩ =>
      let sF₁' := (fapakeOnInput 0 (.serverSession ⟨[]⟩ ⟨[]⟩) sF₁).2
      match rFile with
      | .inr (.inl (.pwdFile (some (_, rw)))) =>
        (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
          (((S κ {1}).handle (qTest rw)).run sS₁) sF₁').bind fun ⟨⟨_, sS₂⟩, sF₂⟩ =>
          (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
            (((S κ {1}).handle qNewKey).run sS₂) sF₂).bind fun ⟨⟨_, sS₃⟩, sF₃⟩ =>
            (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ)
              (((S κ {1}).handle qDeliv).run sS₃) sF₃).map fun ⟨_, sF₄⟩ =>
              decide ((fapakeOnInput 0 (.poll ⟨[]⟩) sF₄).1 = some (.key kStar))
      | _ => PMF.pure false) true ≤
    ((fapakeC1BlindChain keyLen S κ sS).bind fun ws =>
      if pw ∈ ws then PMF.pure true else PMF.pure false) true := by
  intro qFile qTest kStar qNewKey qDeliv
  let chk (ws : List (List Bool)) : PMF Bool := if pw ∈ ws then PMF.pure true else PMF.pure false
  have hstep (q') (cR : (S κ {1}).State → APAKEState (List Bool) → PMF Bool)
      (cB : (S κ {1}).State → BlindC1State → List (List Bool) → PMF Bool)
      (hle : ∀ s' st' ws', cR s' (fapakeC1StateOf κ pw st') true ≤ cB s' st' ws' true)
      (hone : ∀ s' st' ws', pw ∈ ws' → cB s' st' ws' true = 1) :=
    And.intro
      (fun s' st' ws' => runWith_fapakeC1_le_blind keyLen κ pw (((S κ {1}).handle q').run s')
        st' ws' (fun x => cR x.1.2 x.2) (fun x => cB x.1.2 x.2.1 x.2.2)
        (fun a st1 ws1 _ => hle a.2 st1 ws1) (fun a st1 ws1 h => hone a.2 st1 ws1 h))
      (fun s' st' ws' hmem => runWith_bind_eq_one_of_mem pw fapakeC1BlindStep
        (fun nq s0 w0 r s1 w1 hm h => (mem_support_fapakeC1BlindStep nq s0 w0 r s1 w1 hm).2 pw h)
        (fun x => cB x.1.2 x.2.1 x.2.2) (fun a st1 ws1 h => hone a.2 st1 ws1 h)
        (((S κ {1}).handle q').run s') st' ws' hmem)
  let r4 (s' : (S κ {1}).State) (sF : APAKEState (List Bool)) : PMF Bool :=
    (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle qDeliv).run s') sF).bind
      fun x => PMF.pure (decide ((fapakeOnInput 0 (.poll ⟨[]⟩) x.2).1 = some (.key kStar)))
  let r3 (s' : (S κ {1}).State) (sF : APAKEState (List Bool)) : PMF Bool :=
    (ProbOracleComp.runWith (fapakeC1RealStep keyLen κ) (((S κ {1}).handle qNewKey).run s') sF).bind
      fun x => r4 x.1.2 x.2
  have h4 := hstep qDeliv
    (fun _ sF => PMF.pure (decide ((fapakeOnInput 0 (.poll ⟨[]⟩) sF).1 = some (.key kStar))))
    (fun _ _ ws => chk ws)
    (fun _ st₄ _ => by
      rcases st₄ with _ | ⟨_, _ | _⟩ <;>
        simp [fapakeC1StateOf, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getRecord])
    (fun _ _ _ h => by simp [chk, h])
  have h3 := hstep qNewKey r4 _ h4.1 h4.2
  have h2 (rw : List Bool) := hstep (qTest rw) r3 _ h3.1 h3.2
  have hserver (st₁ : BlindC1State) : (fapakeOnInput 0 (.serverSession ⟨[]⟩ ⟨[]⟩)
      (fapakeC1StateOf κ pw st₁)).2 = fapakeC1StateOf κ pw (openBlindServerC1 st₁) := by
    rcases st₁ with _ | ⟨i1, a1⟩ <;>
      simp [openBlindServerC1, fapakeOnInput, fapakeC1StateOf, APAKEState.isCorrupt,
        APAKEState.getFile, APAKEState.getRecord, APAKEState.setRecord, upsertAssoc]
  simpa only [fapakeC1BlindChain, PMF.bind_bind] using
    runWith_fapakeC1_le_blind keyLen κ pw (((S κ {1}).handle qFile).run sS) none [] _
      (fun ⟨⟨rFile, sS₁⟩, st₁, ws₁⟩ => (fapakeC1BlindTail keyLen S κ rFile sS₁ st₁ ws₁).bind chk)
      (fun ⟨rFile, sS₁⟩ st₁ ws₁ _ => by
        rcases rFile with _ | ((_ | ⟨_, rw⟩) | _ | _ | _) | _ <;> try solve | simp
        dsimp only [fapakeC1BlindTail]
        rw [hserver st₁]
        simp only [pmf_norm]
        exact (h2 rw).1 sS₁ (openBlindServerC1 st₁) ws₁)
      (fun ⟨rFile, sS₁⟩ st₁ ws₁ hmem => by
        rcases rFile with _ | ((_ | ⟨_, rw⟩) | _ | _ | _) | _ <;>
          try solve | simp [fapakeC1BlindTail, chk, hmem]
        dsimp only [fapakeC1BlindTail]
        simp only [pmf_norm]
        exact (h2 rw).2 sS₁ (openBlindServerC1 st₁) ws₁ hmem)

/-- Ideal-world upper bound for `stolenVerifierImpersonateEnv`: against `fapakeUniform` on
`C = {1}`, every `pS`-bounded simulator causes honest server `0` to output `key kStar` with
probability at most `4 * pS.eval κ / 2 ^ κ`. -/
theorem eval_exec_fapake_stolenVerifier_le
    (keyLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (z : List Bool) :
    (exec (fapakeUniform keyLen).toProtocol S {1}
        (stolenVerifierImpersonateEnv keyLen) κ z).eval true ≤
      (((4 * pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
  rw [eval_exec_fapake_stolenVerifier_eq keyLen S κ z, PMF.bind_apply]
  refine (tsum_le_tsum
      (g := fun sS => (S κ {1}).init.eval sS * (((4 * pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ))
      fun sS => mul_le_mul_right ?_ _).trans ?_
  · refine (?_ : _ ≤ ((BitString.uniformList κ).bind fun pw =>
        (fapakeC1BlindChain keyLen S κ sS).bind fun ws =>
          if pw ∈ ws then PMF.pure true else PMF.pure false) true).trans ?_
    · rw [PMF.bind_apply, PMF.bind_apply]
      exact tsum_le_tsum fun pw =>
        mul_le_mul_right (by simpa only using fapakeC1_real_le_blindChain keyLen S κ sS pw) _
    · simpa only [add_zero, id_eq] using bind_uniformList_blind_le κ (4 * pS.eval κ) 0
        (fapakeC1BlindChain keyLen S κ sS) id (fun _ _ => PMF.pure false)
        (fapakeC1BlindChain_watched_length_le keyLen S hS κ sS) (fun _ _ _ _ => by simp)
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Quantitative lower bound on the stolen-verifier distinguishing advantage of
`stolenVerifierImpersonateEnv`: `1 ≤ advantage + 4 * pS.eval κ / 2 ^ κ`. -/
theorem advantage_pakeToApakeLocal_stolenVerifier_ge
    (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (z : List Bool) :
    (1 : ℝ≥0) ≤
      advantage (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
        (fapakeUniform keyLen).toProtocol (dummyAdversary 2 _ _) S {1}
        (stolenVerifierImpersonateEnv keyLen) κ z +
      ((4 * pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  have hsucc : Game.succProbability (exec (fapakeUniform keyLen).toProtocol S {1}
      (stolenVerifierImpersonateEnv keyLen) κ z).eval ≤
      ((4 * pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
    ennreal_to_nnreal [Game.succProbability] using
      eval_exec_fapake_stolenVerifier_le keyLen S hS κ z
  rw [advantage, eval_exec_pakeToApakeLocal_stolenVerifier, Game.advantage_pure_true_left]
  exact ((Game.succProbability_add_failProbability _).symm.trans (add_comm _ _)).trans_le
    (add_le_add_right hsucc _)

/-- **Stolen-verifier client-to-server separation:** bare salted-hash `pakeToApakeLocalProtocol`
without asymmetric client authentication does not UC-realize unmodified `fapakeUniform`. -/
theorem not_realizes_pakeToApakeLocal_fapake
    (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    ¬ Realizes (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
        (fapakeUniform keyLen) := by
  intro hreal
  obtain ⟨S, pS, hS, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν, hadv⟩ := hsim 9
  have hpoly : Negligible (fun κ => ((4 * pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
    have h2 : Negligible (fun κ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ κ) :=
      negligible_inv_two_pow_of_eventually_le (Filter.Eventually.of_forall fun _ => le_rfl)
    simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, mul_one_div] using (by negligible :
      Negligible (fun κ => (((4 * pS).eval κ : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / (2 : ℝ≥0) ^ κ)))
  refine not_negligible_of_eventually_ge one_ne_zero (Filter.Eventually.of_forall fun κ =>
    (advantage_pakeToApakeLocal_stolenVerifier_ge saltLen outLen keyLen kcLen S hS κ []).trans
      (add_le_add_left (hadv {1} (stolenVerifierImpersonateEnv keyLen)
        (stolenVerifierImpersonateEnv_polyBounded keyLen) κ []) _)) (hν.add hpoly)

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
