/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Converse
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PPT

/-! # Tests for deriving EUF-CMA security from UC emulation of `fsig` -/

public section

namespace Cslib.Crypto.Protocols.UC.SignatureConverseTests

open Turing.MultiTapeTM Cslib.Probability

/-! ### Concrete insecure scheme, forgers, and adversarial simulators -/

/-- Trivially forgeable scheme that signs every message with itself and uses non-empty keys. -/
def echoScheme : WordSignatureScheme where
  keyGen _ := pure ([true], [false])
  sign _ msg := pure msg
  verify _ msg sig := decide (msg = sig)
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign _ _ _ _ _ _ hsig := by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp
      (by simpa only [ProbComp.eval_pure] using hsig)
    simp

/-- Queries the signing oracle on `[false]`, then outputs the unqueried valid pair
`([true], [true])`. -/
private def freshForger : Forger := fun _ _ => do
  let _ ← List.take 0 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [false])
  return ([true], [true])

/-- Queries the signing oracle on `[true]` and replays the returned signature on `[true]`. -/
private def replayForger : Forger := fun _ _ => do
  let sig ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [true])
  return ([true], sig)

/-- Outputs an unqueried message `[true]` with an invalid signature `[false]`. -/
private def badSigForger : Forger := fun _ _ => pure ([true], [false])

/-- Strict oracle-PPT certificate for `freshForger`. -/
private theorem isOraclePPT_freshForger :
    IsOraclePPT (encPair encBits encBits) freshForger :=
  ((IsOraclePPTOn.query_take () (ComputableInPolyTime.const [false])
    (ComputableInPolyTime.const 0)).map
    (ComputableInPolyTime.const (encOut := encPair encBits encBits) ([true], [true]))).congr
    fun _ _ _ _ => by simp only [freshForger, map_eq_bind_pure_comp, bind_assoc]; rfl

/-- Ideal adversary that registers `[true]`, answers every signing request with `[]`, and always
tries to force acceptance via `deliverVerify true`. -/
private def forceAcceptSim :
    ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (.inl none, s)
      | .inr .tickKeyGen => fun s => do
        let _ ← queryNet (.inr (.deliverKeyGen [true]))
        return (.inr (), s)
      | .inr .tickSign => fun s => do
        let _ ← queryNet (.inr (.deliverSign []))
        return (.inr (), s)
      | .inr .tickVerify => fun s => do
        let _ ← queryNet (.inr (.deliverVerify true))
        return (.inr (), s) }

/-! ### Concrete real-world executions -/

/-- In the real execution, `sigForgerEnv freshForger` accepts after signing `[false]` and forging
on the unqueried message `[true]`. -/
private theorem echoScheme_eufCma_fresh (κ : ℕ) :
    (echoScheme.eufCmaGame freshForger κ).eval = PMF.pure true := by
  simp only [WordSignatureScheme.eufCmaGame, echoScheme, freshForger,
    WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_pure,
    ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_map, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, pure_bind, bind_assoc]
  dsimp only [StateT.run]
  simp only [SignatureScheme.signingOracleOn, ↓reduceIte, pure_bind, map_pure,
    ProbComp.eval_pure, PMF.pure_bind]
  rfl

example (κ : ℕ) :
    (exec (sigProtocol echoScheme) (dummyAdversary 2 _ _) ∅
      (sigForgerEnv freshForger) κ []).eval = PMF.pure true :=
  (eval_exec_sigProtocol_sigForgerEnv echoScheme freshForger κ []).trans (echoScheme_eufCma_fresh κ)

/-- Replaying a queried message is rejected in the real execution. -/
example (κ : ℕ) :
    (exec (sigProtocol echoScheme) (dummyAdversary 2 _ _) ∅
      (sigForgerEnv replayForger) κ []).eval = PMF.pure false := by
  rw [eval_exec_sigProtocol_sigForgerEnv]
  simp only [WordSignatureScheme.eufCmaGame, echoScheme, replayForger,
    WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    OracleComp.interpret_bind, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
    StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, pure_bind]
  dsimp only [StateT.run]
  simp only [SignatureScheme.signingOracleOn, ↓reduceIte, pure_bind, ProbComp.eval_pure,
    PMF.pure_bind]
  rfl

/-- An invalid signature on an unqueried message is rejected in the real execution. -/
example (κ : ℕ) :
    (exec (sigProtocol echoScheme) (dummyAdversary 2 _ _) ∅
      (sigForgerEnv badSigForger) κ []).eval = PMF.pure false := by
  rw [eval_exec_sigProtocol_sigForgerEnv]
  simp only [WordSignatureScheme.eufCmaGame, echoScheme, badSigForger, OracleComp.interpret_pure,
    StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  rfl

/-! ### Concrete ideal-world executions -/

/-- Direct state-level check: once signer `0` generates key `[true]` and signs `[false]`,
`fsigOnBackdoor (.deliverVerify true)` rejects the unqueried forgery `[true]`. -/
example :
    let s0 : SigState := { signerCorrupt := false }
    let s1 := (fsigOnInput 0 .keyGen s0).2
    let s2 := (fsigOnBackdoor (.deliverKeyGen [true]) s1).2
    let s3 := (fsigOnInput 0 (.sign [false]) s2).2
    let s4 := (fsigOnBackdoor (.deliverSign []) s3).2
    let s5 := (fsigOnInput 1 (.verify [true] [true] [true]) s4).2
    let s6 := (fsigOnBackdoor (.deliverVerify true) s5).2
    (fsigOnInput 1 .pollVerify s6).1 = some (.verified false) := by
  decide

/-- Direct state-level check for the cross-phase edge case: leaving `pendingSign = some [false]`
stuck until after `verify [true] [true] [true]`, then delivering `deliverSign []` followed by
`deliverVerify true`, still produces `some (.verified false)`. -/
example :
    let s0 : SigState := { signerCorrupt := false }
    let s1 := (fsigOnInput 0 .keyGen s0).2
    let s2 := (fsigOnBackdoor (.deliverKeyGen [true]) s1).2
    let s3 := (fsigOnInput 0 (.sign [false]) s2).2
    let s4 := (fsigOnInput 1 (.verify [true] [true] [true]) s3).2
    let s5 := (fsigOnBackdoor (.deliverSign []) s4).2
    let s6 := (fsigOnBackdoor (.deliverVerify true) s5).2
    (fsigOnInput 1 .pollVerify s6).1 = some (.verified false) := by
  decide

/-- Instantiation of `eval_exec_fsig_sigForgerEnv`: even when the simulator answers `tickVerify`
with `deliverVerify true`, the ideal execution of `fsig` rejects the unqueried forgery `[true]`. -/
example (κ : ℕ) :
    (exec fsig.toProtocol forceAcceptSim ∅ (sigForgerEnv freshForger) κ []).eval =
      PMF.pure false :=
  eval_exec_fsig_sigForgerEnv forceAcceptSim freshForger κ []

/-! ### Strict-PPT reduction and end-to-end refutation via `eufCma_of_emulatesOn` -/

/-- `sigForgerEnv freshForger` is certified uniform strict PPT. -/
example : (sigForgerEnv freshForger).IsPPT sigPartyPort sigRealNetPort :=
  isPPT_sigForgerEnv isOraclePPT_freshForger

/-- End-to-end negative test: `echoScheme`'s protocol does not computationally emulate `fsig`. -/
theorem not_emulatesOn_echoScheme : ¬ Computational.EmulatesOn sigPartyPort sigRealNetPort
    (sigSource echoScheme sigRealNetPort) (sigTarget _ _)
    (sigProtocol echoScheme) fsig.toProtocol := by
  intro h
  have hneg := (eufCma_of_emulatesOn echoScheme h).negligible freshForger isOraclePPT_freshForger
  have hone : (fun κ => Game.succProbability (echoScheme.eufCmaGame freshForger κ).eval) =
      fun _ => 1 := funext fun κ => by simp [echoScheme_eufCma_fresh κ, Game.succProbability]
  exact not_negligible_const one_ne_zero (hone ▸ hneg)

/-- Abstract instantiation: computational UC emulation also implies fixed-length `EUFCMA` on
`S.toSignatureScheme`. -/
example (S : WordSignatureScheme)
    (h : Computational.EmulatesOn sigPartyPort sigRealNetPort
      (sigSource S sigRealNetPort) (sigTarget _ _)
      (sigProtocol S) fsig.toProtocol) :
    S.toSignatureScheme.EUFCMA :=
  (eufCma_of_emulatesOn S h).toSignatureScheme

end Cslib.Crypto.Protocols.UC.SignatureConverseTests
