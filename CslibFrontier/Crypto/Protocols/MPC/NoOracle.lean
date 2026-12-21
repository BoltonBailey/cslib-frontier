/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Basic

/-!
# Deterministic execution of plain point-to-point MPC protocols

A protocol over `noOracleSpec` makes no oracle calls, so once the parties' inputs and coins are
fixed its execution in `noOracleWorld` is deterministic. This module computes the received
transcripts, party views, and outputs of such an execution directly, for any number of parties
`m`, and shows that evaluation in `noOracleWorld` is the point mass at them.

This is original infrastructure, not a cited result.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.stepsExecDet`: received transcripts of a `noOracleSpec` execution
  from fixed initial states.
* `Cslib.Crypto.Protocols.MPC.protocolViewDet`, `Cslib.Crypto.Protocols.MPC.protocolOutDet`:
  party views and outputs of a `noOracleSpec` protocol from fixed inputs and coins.

## Main results

* `Cslib.Crypto.Protocols.MPC.stepsEvalWith_noOracle_eq_pure`: evaluating a `noOracleSpec`
  execution in `noOracleWorld` is `PMF.pure (stepsExecDet steps st)`.
* `Cslib.Crypto.Protocols.MPC.protocol_evalWith_noOracle_eq`: evaluating a `noOracleSpec`
  protocol in `noOracleWorld` equals mapping deterministic honest views and outputs over
  `OracleComp.pi proto.sampleCoins`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

/-- Received transcripts of `steps` from initial states `st` when `spec = noOracleSpec`. -/
@[expose] def stepsExecDet {m : ℕ} {State Out : Fin m → Type} {sc : Schedule m noOracleSpec}
    (steps : Steps State Out sc) (st : (i : Fin m) → State i) : (i : Fin m) → sc.Received i :=
  match steps with
  | .done _ => fun _ => ()
  | .message (sender := s) send next =>
    let r := Round.deliverMessage (spec := noOracleSpec) (send (st s))
    fun i => (r i, stepsExecDet next (fun j => (st j, r j)) i)
  | .oracle (op := op) .. => Empty.elim op

/-- Evaluating `steps` in `noOracleWorld` is deterministic: it is the point mass at
`stepsExecDet steps st`. -/
theorem stepsEvalWith_noOracle_eq_pure {m : ℕ} {State Out : Fin m → Type}
    {sc : Schedule m noOracleSpec} (steps : Steps State Out sc) (st : (i : Fin m) → State i) :
    steps.evalWith noOracleWorld st = PMF.pure (stepsExecDet steps st) :=
  match steps with
  | .done _ => rfl
  | .message _ next => by
    simp [stepsExecDet, stepsEvalWith_noOracle_eq_pure next]
  | .oracle (op := op) .. => Empty.elim op

/-- Party views of a `noOracleSpec` protocol from inputs `x` and coins `r`. -/
@[expose] def protocolViewDet {m : ℕ} {sc : Schedule m noOracleSpec} {In Coins Out : Fin m → Type}
    (proto : Protocol m noOracleSpec sc In Coins Out) (x : (i : Fin m) → In i)
    (r : (i : Fin m) → Coins i) (i : Fin m) : PartyView In Coins sc i :=
  ⟨x i, r i, stepsExecDet proto.steps (fun j => (x j, r j)) i⟩

/-- Party outputs of a `noOracleSpec` protocol from inputs `x` and coins `r`. -/
@[expose] def protocolOutDet {m : ℕ} {sc : Schedule m noOracleSpec} {In Coins Out : Fin m → Type}
    (proto : Protocol m noOracleSpec sc In Coins Out) (x : (i : Fin m) → In i)
    (r : (i : Fin m) → Coins i) (i : Fin m) : Out i :=
  proto.outputOfView i (protocolViewDet proto x r i)

/-- Evaluating a no-oracle `MPC.Protocol` in `noOracleWorld` on inputs `inputs` equals mapping
deterministic honest views and outputs over `OracleComp.pi proto.sampleCoins`. -/
theorem protocol_evalWith_noOracle_eq {m : ℕ} {sc : Schedule m noOracleSpec}
    {In Coins Out : Fin m → Type} (proto : Protocol m noOracleSpec sc In Coins Out)
    (inputs : (i : Fin m) → In i) :
    proto.evalWith noOracleWorld inputs =
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map fun coins =>
        (fun i => protocolViewDet proto inputs coins i,
         fun i => protocolOutDet proto inputs coins i) := by
  rw [Protocol.evalWith_eq]
  simp_rw [stepsEvalWith_noOracle_eq_pure, PMF.pure_map]
  rfl

end Cslib.Crypto.Protocols.MPC
