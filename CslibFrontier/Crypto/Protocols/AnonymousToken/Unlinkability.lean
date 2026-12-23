/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.Scheme
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability.Protocol
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability.Experiment
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability.BalancePartition
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability.SimHybrid
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Malicious-issuer unlinkability for VOLE-ACT

This module completes and re-exports the finite query-bounded malicious-issuer unlinkability
formalization for VOLE-ACT (`[VOLEACT2026]`, Protocol Specification / Initial Issuance `#issuance`
and Spending `#spending`, `#7068`). Supporting definitions and intermediate lemmas are factored
into four cohesive submodules:

1. `CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability.Protocol`:
   deterministic-evaluation opening commitments (`OpeningCommitment`), committed note messages
   (`CommitMsg`), issuance/spend statement-witness relations enforcing `(V1)`–`(V4)`
   (`validStatement`), and multi-instance ZK proof oracles and games (`ProverSystem`,
   `realProofOracle`, `simProofOracle`, `multiProofZKRealGame`, `multiProofZKSimGame`).
2. `CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability.Experiment`:
   adaptive malicious-issuer unlinkability adversary and client-note records (`UnlinkAdversary`,
   `ClientNote`, `spendAdmissible`), oracle-based issuance/spend programs (`unlinkOracleProgram`),
   and guarded/unguarded experiments (`unlinkabilityExperiment`,
   `unguardedUnlinkabilityExperiment`).
3. `CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability.BalancePartition`:
   concrete initial-balance and refund balance-partitioning adversaries
   (`balancePartitionInitAdversary`, `balancePartitionRefundAdversary`) breaking the unguarded
   experiment with `Game.advantage = 1` and collapsing to `Game.advantage = 0` under the
   cross-branch non-abort guard.
4. `CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability.SimHybrid`:
   simulator hybrid loops (`SimEnv`, `challengeLoopSim`, `preLoopSim`, `runSimProgram`), cutoff
   congruence, the `G0 → G1` oracle-to-simulator equivalence (`unlinkOracleProgram_sim_eq`), and
   challenge-bit independence at the final hybrid `G4` (`g4_false_eq_true`).

This top-level module provides the `Commitment.Scheme` adapter (`OpeningCommitment.toScheme`), the
multi-instance ZK distinguisher (`zkDistinguisher`) and its query bound, the pause/resume
commitment-hiding reduction (`unlinkHidingReduction`), and the black-box adaptive malicious-issuer
unlinkability bound (`unlinkabilityExperiment_advantage_le`, original to this library;
`[VOLEACT2026]` `#proof-status` leaves unlinkability open):

`Adv^unlink ≤ 2 * Adv^ZK + 2 * (2 + preRounds + challengeSpends) * Adv^hide`.

Non-black-box `G8 → G8.5` CRT witness-reuse decoupling lives in
`CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecoupling`; certified word-level PPT
reductions and asymptotic theorems live in `UnlinkabilityPolyTime`.

## Main definitions

* `OpeningCommitment.toScheme`: `Commitment.Scheme` adapter for an `OpeningCommitment`.
* `zkDistinguisher`: explicit multi-instance ZK distinguisher wrapping `unlinkOracleProgram`.
* `challengeLoopPause`, `preLoopPause`, `runPause`, `resumeAfterCom`: pause/resume decomposition
  isolating commitment slot `pauseSlot` for the `TwoStage` hiding reduction.
* `UnlinkHidingState`, `unlinkHidingReduction`: explicit `TwoStage` commitment-hiding reduction.

## Main results

* `OpeningCommitment.toScheme_correct`: honest openings emitted by `Com.toScheme.commit` verify.
* `zkDistinguisher_isQueryBounded`: `zkDistinguisher` makes at most
  `2 + preRounds + challengeSpends` queries to `ProofSpec`.
* `unlinkabilityExperiment_advantage_le`: concrete black-box adaptive unlinkability reduction bound.

## Implementation notes

* **Single-slot pause/resume invariant:** `runPause env adv b pauseSlot` runs the simulator hybrid
  with dummy commitments on slots `< pauseSlot` and pauses immediately before slot `pauseSlot`,
  returning `(msgReal, msgDummy, cont)`. Feeding `Com.eval ck msgReal r` vs `Com.eval ck msgDummy r`
  into `resumeAfterCom` reconstructs `runSimProgram` at cutoff `pauseSlot` vs `pauseSlot + 1`
  (`runPause_resume_eq`), enabling a uniform hybrid average over `Fin (2 + preRounds +
  challengeSpends)` via `Game.advantage_hybrid_average`.
* `OpeningCommitment.toScheme`, `zkDistinguisher`, `challengeLoopPause`, `preLoopPause`,
  `runPause`, `resumeAfterCom`, and `unlinkHidingReduction` are marked `@[expose]` so certified
  word-level equivalences in `UnlinkabilityPolyTime` can unfold them directly without `import all`.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Initial Issuance (`#issuance`), Spending
  (`#spending`), and Proof Status (`#proof-status`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability
open Probability.PMF (uniformOfFintype)
open scoped ENNReal NNReal

section OpeningCommitmentScheme

variable {CommitKey Message C Opening : Type} [DecidableEq C]

/-- Package an `OpeningCommitment` as a `Commitment.Scheme`. -/
@[expose] def OpeningCommitment.toScheme [Nontrivial Message]
    (Com : OpeningCommitment CommitKey Message C Opening) :
    Commitment.Scheme CommitKey Message C Opening where
  keyGen := Com.keyGen
  commit ck m := do
    let r ← Com.openSample
    return (Com.eval ck m r, r)
  verify ck m c r := decide (Com.eval ck m r = c)
  nontrivial_msg := exists_pair_ne Message

/-- Every honest opening emitted by `Com.toScheme.commit` passes `Com.toScheme.verify`. -/
theorem OpeningCommitment.toScheme_correct [Nontrivial Message]
    (Com : OpeningCommitment CommitKey Message C Opening) :
    Com.toScheme.Correct := by
  intro ck _ m c r hmem
  dsimp only [OpeningCommitment.toScheme] at hmem ⊢
  supp_cases hmem
  simp

end OpeningCommitmentScheme

variable {CommitKey PK C Context Nullifier O Sig Target SK Proof State : Type}

section ZKDistinguisher

variable (Com : OpeningCommitment CommitKey (CommitMsg Nullifier Context) C O)
variable (nfGen : ProbComp Nullifier) (tag : C → ℕ → Target)
variable (S : Signature.Scheme PK SK Target Sig) (bound : ℕ)

/-- Explicit multi-instance ZK distinguisher for the adaptive unlinkability reduction (concrete
query-bounded step, `#7068`; certified word-level witness `zkDistinguisherWord` in
`UnlinkabilityPolyTime`): draws a uniform challenge bit `b ← Bool`, runs `unlinkOracleProgram`
on `b`, and tests whether the adversary's output equals `b` (giving the factor of `2` via
`Game.advantage_le_two_mul_uniform_bool_xor`). -/
@[expose] noncomputable def zkDistinguisher {preRounds challengeSpends : ℕ}
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
      preRounds challengeSpends) (ck : CommitKey) :
    ProbOracleComp (ProofSpec PK C Context Nullifier O Sig Proof) Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let g ← unlinkOracleProgram Com nfGen tag S bound adv true b ck
  return decide (g = b)

/-- `zkDistinguisher` makes at most `2 + preRounds + challengeSpends` calls to `ProofOracle`. -/
theorem zkDistinguisher_isQueryBounded {preRounds challengeSpends : ℕ}
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
      preRounds challengeSpends) (ck : CommitKey) :
    ProbOracleComp.IsQueryBounded (zkDistinguisher Com nfGen tag S bound adv ck)
      (2 + preRounds + challengeSpends) := by
  simp only [zkDistinguisher]
  exact ProbOracleComp.isCostBounded_sample_bind fun b =>
    (unlinkOracleProgram_isQueryBounded Com nfGen tag S bound adv true b ck).bind_pure

end ZKDistinguisher

section PauseResume

variable {preRounds challengeSpends : ℕ}
variable (env : SimEnv CommitKey PK C Context Nullifier O Sig Target SK Proof)
variable (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
  preRounds challengeSpends)

/-- Challenge pause step: stops right before commitment slot `idx` equals `pauseSlot`. -/
@[expose] def challengeLoopPause (pk : PK) (ctx : Context) (pauseSlot : ℕ)
    (rem : ℕ) (hrem : rem ≤ challengeSpends)
    (noteAct : SimNote Nullifier) (balOther refOther : ℕ) (st : State) :
    ProbComp (PauseResult PK Context C Nullifier Proof State preRounds challengeSpends) :=
  match rem with
  | 0 => do
    let g ← adv.guess st
    return ⟨⟨env.dummyNf, ctx, 0⟩, ⟨env.dummyNf, ctx, 0⟩, .done g⟩
  | rem' + 1 =>
    let j : Fin challengeSpends := ⟨challengeSpends - (rem' + 1), by omega⟩
    let idx := 2 + preRounds + (challengeSpends - (rem' + 1))
    do
      let choice ← adv.chooseChallenge j st
      let okAct := spendAdmissible env.bound noteAct.bal noteAct.ref choice.debit
      let okOther := spendAdmissible env.bound balOther refOther choice.debit
      if !(okAct && okOther) then
        return ⟨⟨env.dummyNf, ctx, 0⟩, ⟨env.dummyNf, ctx, 0⟩, .done false⟩
      else
        let nfPrime ← env.nfGen
        let tPrime := noteAct.bal + noteAct.ref - choice.debit
        let realMsg : CommitMsg Nullifier Context := ⟨nfPrime, ctx, tPrime⟩
        let dummyMsg : CommitMsg Nullifier Context := ⟨env.dummyNf, ctx, 0⟩
        if idx = pauseSlot then
          return ⟨realMsg, dummyMsg,
            .chal pk ctx noteAct balOther refOther choice.st choice.debit nfPrime tPrime
              j.val j.isLt⟩
        else
          let rPrime ← env.Com.openSample
          let cPrime := env.Com.eval env.ck
            (if idx < pauseSlot then dummyMsg else realMsg) rPrime
          let pi ← env.sys.simulate env.ck (.spend ⟨pk, ctx, noteAct.nf, choice.debit, cPrime⟩)
          let resp ← adv.finalizeChallenge j choice.st noteAct.nf choice.debit cPrime pi
          if !(resp.refund < env.bound &&
              env.S.verify pk (env.tag cPrime resp.refund) resp.sig) then
            return ⟨dummyMsg, dummyMsg, .done false⟩
          else
            let noteNext : SimNote Nullifier := ⟨nfPrime, tPrime, resp.refund⟩
            challengeLoopPause pk ctx pauseSlot rem' (by omega)
              noteNext (balOther + refOther - choice.debit) resp.refund resp.st

/-- Pre-challenge pause step: stops right before commitment slot `idx` equals `pauseSlot`. -/
@[expose] def preLoopPause (pk : PK) (ctx : Context) (b : Bool) (pauseSlot : ℕ)
    (rem : ℕ) (hrem : rem ≤ preRounds)
    (note0 note1 : SimNote Nullifier) (st : State) :
    ProbComp (PauseResult PK Context C Nullifier Proof State preRounds challengeSpends) :=
  match rem with
  | 0 =>
    if b then
      challengeLoopPause env adv pk ctx pauseSlot challengeSpends (le_refl _)
        note1 note0.bal note0.ref st
    else
      challengeLoopPause env adv pk ctx pauseSlot challengeSpends (le_refl _)
        note0 note1.bal note1.ref st
  | rem' + 1 =>
    let i : Fin preRounds := ⟨preRounds - (rem' + 1), by omega⟩
    let idx := 2 + (preRounds - (rem' + 1))
    do
      let choice ← adv.choosePre i st
      let noteSel := if choice.client then note1 else note0
      if !spendAdmissible env.bound noteSel.bal noteSel.ref choice.debit then
        return ⟨⟨env.dummyNf, ctx, 0⟩, ⟨env.dummyNf, ctx, 0⟩, .done false⟩
      else
        let nfPrime ← env.nfGen
        let tPrime := noteSel.bal + noteSel.ref - choice.debit
        let realMsg : CommitMsg Nullifier Context := ⟨nfPrime, ctx, tPrime⟩
        let dummyMsg : CommitMsg Nullifier Context := ⟨env.dummyNf, ctx, 0⟩
        if idx = pauseSlot then
          return ⟨realMsg, dummyMsg,
            .pre b pk ctx note0 note1 choice.client choice.debit choice.st nfPrime tPrime
              i.val i.isLt⟩
        else
          let rPrime ← env.Com.openSample
          let cPrime := env.Com.eval env.ck
            (if idx < pauseSlot then dummyMsg else realMsg) rPrime
          let pi ← env.sys.simulate env.ck (.spend ⟨pk, ctx, noteSel.nf, choice.debit, cPrime⟩)
          let resp ← adv.finalizePre i choice.st noteSel.nf choice.debit cPrime pi
          if !(resp.refund < env.bound &&
              env.S.verify pk (env.tag cPrime resp.refund) resp.sig) then
            return ⟨dummyMsg, dummyMsg, .done false⟩
          else
            let noteUpdated : SimNote Nullifier := ⟨nfPrime, tPrime, resp.refund⟩
            let note0' := if choice.client then note0 else noteUpdated
            let note1' := if choice.client then noteUpdated else note1
            preLoopPause pk ctx b pauseSlot rem' (by omega) note0' note1' resp.st

/-- Full hybrid prefix up to pause slot `pauseSlot`. -/
@[expose] def runPause (b : Bool) (pauseSlot : ℕ) :
    ProbComp (PauseResult PK Context C Nullifier Proof State preRounds challengeSpends) := do
  let initOut ← adv.init env.ck
  let dummyMsg : CommitMsg Nullifier Context := ⟨env.dummyNf, initOut.ctx, 0⟩
  if !(0 < initOut.t0 && initOut.t0 < env.bound &&
      0 < initOut.t1 && initOut.t1 < env.bound) then
    return ⟨dummyMsg, dummyMsg, .done false⟩
  else
    let nf0 ← env.nfGen
    if 0 = pauseSlot then
      return ⟨⟨nf0, initOut.ctx, initOut.t0⟩, dummyMsg,
        .issue0 b initOut.pk initOut.ctx initOut.t0 initOut.t1 initOut.st nf0⟩
    else
      let r0 ← env.Com.openSample
      let c0 := env.Com.eval env.ck dummyMsg r0
      let pi0 ← env.sys.simulate env.ck (.issue ⟨initOut.ctx, c0, initOut.t0⟩)
      let nf1 ← env.nfGen
      if 1 = pauseSlot then
        return ⟨⟨nf1, initOut.ctx, initOut.t1⟩, dummyMsg,
          .issue1 b initOut.pk initOut.ctx initOut.t0 initOut.t1 initOut.st nf0 c0 pi0 nf1⟩
      else
        let r1 ← env.Com.openSample
        let c1 := env.Com.eval env.ck dummyMsg r1
        let pi1 ← env.sys.simulate env.ck (.issue ⟨initOut.ctx, c1, initOut.t1⟩)
        let issResp ← adv.issue initOut.st c0 pi0 c1 pi1
        if !(env.S.verify initOut.pk (env.tag c0 0) issResp.s0 &&
            env.S.verify initOut.pk (env.tag c1 0) issResp.s1) then
          return ⟨dummyMsg, dummyMsg, .done false⟩
        else
          preLoopPause env adv initOut.pk initOut.ctx b pauseSlot preRounds (le_refl _)
            ⟨nf0, initOut.t0, 0⟩ ⟨nf1, initOut.t1, 0⟩ issResp.st

/-- Resume simulator hybrid after receiving challenge commitment `cStar` at slot `pauseSlot`. -/
@[expose] def resumeAfterCom (pauseSlot : ℕ)
    (cont : SimContinuation PK Context C Nullifier Proof State preRounds challengeSpends)
    (cStar : C) : ProbComp Bool :=
  match cont with
  | .done res => pure res
  | .issue0 b pk ctx t0 t1 st nf0 => do
    let pi0 ← env.sys.simulate env.ck (.issue ⟨ctx, cStar, t0⟩)
    let nf1 ← env.nfGen
    let r1 ← env.Com.openSample
    let c1 := env.Com.eval env.ck ⟨nf1, ctx, t1⟩ r1
    let pi1 ← env.sys.simulate env.ck (.issue ⟨ctx, c1, t1⟩)
    let issResp ← adv.issue st cStar pi0 c1 pi1
    if !(env.S.verify pk (env.tag cStar 0) issResp.s0 &&
        env.S.verify pk (env.tag c1 0) issResp.s1) then
      return false
    else
      preLoopSim env adv pk ctx b (pauseSlot + 1) preRounds (le_refl _)
        ⟨nf0, t0, 0⟩ ⟨nf1, t1, 0⟩ issResp.st
  | .issue1 b pk ctx t0 t1 st nf0 c0 pi0 nf1 => do
    let pi1 ← env.sys.simulate env.ck (.issue ⟨ctx, cStar, t1⟩)
    let issResp ← adv.issue st c0 pi0 cStar pi1
    if !(env.S.verify pk (env.tag c0 0) issResp.s0 &&
        env.S.verify pk (env.tag cStar 0) issResp.s1) then
      return false
    else
      preLoopSim env adv pk ctx b (pauseSlot + 1) preRounds (le_refl _)
        ⟨nf0, t0, 0⟩ ⟨nf1, t1, 0⟩ issResp.st
  | .pre b pk ctx note0 note1 cClient d st nfPrime tPrime i hi => do
    let noteSel := if cClient then note1 else note0
    let pi ← env.sys.simulate env.ck (.spend ⟨pk, ctx, noteSel.nf, d, cStar⟩)
    let resp ← adv.finalizePre ⟨i, hi⟩ st noteSel.nf d cStar pi
    if !(resp.refund < env.bound && env.S.verify pk (env.tag cStar resp.refund) resp.sig) then
      return false
    else
      let noteUpdated : SimNote Nullifier := ⟨nfPrime, tPrime, resp.refund⟩
      let note0' := if cClient then note0 else noteUpdated
      let note1' := if cClient then noteUpdated else note1
      preLoopSim env adv pk ctx b (pauseSlot + 1) (preRounds - (i + 1)) (by omega)
        note0' note1' resp.st
  | .chal pk ctx noteAct balOther refOther st d nfPrime tPrime j hj => do
    let pi ← env.sys.simulate env.ck (.spend ⟨pk, ctx, noteAct.nf, d, cStar⟩)
    let resp ← adv.finalizeChallenge ⟨j, hj⟩ st noteAct.nf d cStar pi
    if !(resp.refund < env.bound && env.S.verify pk (env.tag cStar resp.refund) resp.sig) then
      return false
    else
      let noteNext : SimNote Nullifier := ⟨nfPrime, tPrime, resp.refund⟩
      challengeLoopSim env adv pk ctx (pauseSlot + 1) (challengeSpends - (j + 1)) (by omega)
        noteNext (balOther + refOther - d) resp.refund resp.st

/-- Shared single-spend-step pause/resume equivalence for `challengeLoopPause_resume_eq` and
`preLoopPause_resume_eq`. -/
private lemma eval_spendPause_resume_step
    (pk : PK) (ctx : Context) (isDummy : Bool) (idx pauseSlot : ℕ) (hslot : idx ≤ pauseSlot)
    (realMsg : CommitMsg Nullifier Context) (nf : Nullifier) (debit : ℕ)
    (finalize : C → Proof → ProbComp (SpendResp Sig State))
    (cont : SimContinuation PK Context C Nullifier Proof State preRounds challengeSpends)
    (kPause : SpendResp Sig State →
      ProbComp (PauseResult PK Context C Nullifier Proof State preRounds challengeSpends))
    (kSim : ℕ → SpendResp Sig State → ProbComp Bool)
    (hEq : ∀ cStar, resumeAfterCom env adv pauseSlot cont cStar = do
      let pi ← env.sys.simulate env.ck (.spend ⟨pk, ctx, nf, debit, cStar⟩)
      let resp ← finalize cStar pi
      if !(resp.refund < env.bound && env.S.verify pk (env.tag cStar resp.refund) resp.sig) then
        return false
      else kSim (pauseSlot + 1) resp)
    (hCongr : idx = pauseSlot → ∀ resp, kSim (pauseSlot + 1) resp = kSim pauseSlot resp)
    (hLt : idx < pauseSlot → ∀ resp,
      ProbComp.eval (do
        let res ← kPause resp
        let r ← env.Com.openSample
        resumeAfterCom env adv pauseSlot res.cont
          (env.Com.eval env.ck (if isDummy then res.msgDummy else res.msgReal) r)) =
      ProbComp.eval (kSim (if isDummy then pauseSlot + 1 else pauseSlot) resp)) :
    (ProbComp.eval (if idx = pauseSlot then pure ⟨realMsg, ⟨env.dummyNf, ctx, 0⟩, cont⟩ else do
      let rPrime ← env.Com.openSample
      let cPrime := env.Com.eval env.ck
        (if idx < pauseSlot then ⟨env.dummyNf, ctx, 0⟩ else realMsg) rPrime
      let pi ← env.sys.simulate env.ck (.spend ⟨pk, ctx, nf, debit, cPrime⟩)
      let resp ← finalize cPrime pi
      if !(resp.refund < env.bound && env.S.verify pk (env.tag cPrime resp.refund) resp.sig) then
        return ⟨⟨env.dummyNf, ctx, 0⟩, ⟨env.dummyNf, ctx, 0⟩, .done false⟩
      else kPause resp)).bind (fun res => (ProbComp.eval env.Com.openSample).bind fun r =>
        ProbComp.eval (resumeAfterCom env adv pauseSlot res.cont
          (env.Com.eval env.ck (if isDummy then res.msgDummy else res.msgReal) r))) =
    (ProbComp.eval env.Com.openSample).bind fun rPrime =>
      let cPrime := env.Com.eval env.ck
        (if idx < (if isDummy then pauseSlot + 1 else pauseSlot) then ⟨env.dummyNf, ctx, 0⟩
          else realMsg) rPrime
      (ProbComp.eval (env.sys.simulate env.ck (.spend ⟨pk, ctx, nf, debit, cPrime⟩))).bind fun pi =>
        (ProbComp.eval (finalize cPrime pi)).bind fun resp =>
          ProbComp.eval (if !(resp.refund < env.bound &&
              env.S.verify pk (env.tag cPrime resp.refund) resp.sig) then pure false
            else kSim (if isDummy then pauseSlot + 1 else pauseSlot) resp) := by
  by_cases heq : idx = pauseSlot
  · -- At the pause slot, `isDummy` chooses between `realMsg` (cutoff `pauseSlot`) and `dummyMsg`.
    cases isDummy
    · simp only [heq, ↓reduceIte, Bool.false_eq_true, Nat.lt_irrefl, pmf_norm, hEq]
      peel_binds rPrime pi resp
      exact congrArg ProbComp.eval (ite_congr rfl (fun _ => rfl) fun _ => hCongr heq resp)
    · simp [heq, pmf_norm, hEq]
  · -- Strictly before `pauseSlot`, both sides commit to `dummyMsg` and recurse via `hLt`.
    have hlt : idx < pauseSlot := by omega
    have hlt' : idx < (if isDummy then pauseSlot + 1 else pauseSlot) := by split_ifs <;> omega
    simp only [heq, ↓reduceIte, hlt, hlt', pmf_norm]
    peel_binds rPrime pi resp
    cases decide (resp.refund < env.bound) &&
        env.S.verify pk (env.tag (env.Com.eval env.ck
          ⟨env.dummyNf, ctx, 0⟩ rPrime) resp.refund) resp.sig
    · simp [resumeAfterCom, pmf_norm, PMF.bind_const]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simpa only [pmf_norm] using hLt hlt resp

/-- Pausing `challengeLoopPause` at `pauseSlot` and committing `msgReal` (`isDummy = false`) or
`msgDummy` (`isDummy = true`) reconstructs `challengeLoopSim` at cutoff `pauseSlot` or
`pauseSlot + 1`. -/
private lemma challengeLoopPause_resume_eq
    (pk : PK) (ctx : Context) (isDummy : Bool) (pauseSlot rem : ℕ)
    (hrem : rem ≤ challengeSpends)
    (hslot : 2 + preRounds + (challengeSpends - rem) ≤ pauseSlot)
    (noteAct : SimNote Nullifier) (balOther refOther : ℕ) (st : State) :
    ProbComp.eval (do
        let res ← challengeLoopPause env adv pk ctx pauseSlot rem hrem noteAct balOther
          refOther st
        let r ← env.Com.openSample
        resumeAfterCom env adv pauseSlot res.cont
          (env.Com.eval env.ck (if isDummy then res.msgDummy else res.msgReal) r)) =
      ProbComp.eval (challengeLoopSim env adv pk ctx
        (if isDummy then pauseSlot + 1 else pauseSlot) rem hrem noteAct balOther refOther st) := by
  induction rem generalizing noteAct balOther refOther st with
  | zero =>
    simp [challengeLoopPause, challengeLoopSim, resumeAfterCom, pmf_norm, PMF.map, PMF.bind_const]
  | succ rem' ih =>
    simp only [challengeLoopPause, challengeLoopSim, pmf_norm]
    peel_binds choice
    cases spendAdmissible env.bound noteAct.bal noteAct.ref choice.debit &&
        spendAdmissible env.bound balOther refOther choice.debit
    · simp [resumeAfterCom, pmf_norm, PMF.bind_const]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
      peel_binds nfPrime
      have hrem_eq : challengeSpends - (challengeSpends - (rem' + 1) + 1) = rem' := by omega
      exact eval_spendPause_resume_step env adv pk ctx isDummy
        (2 + preRounds + (challengeSpends - (rem' + 1))) pauseSlot (by omega)
        ⟨nfPrime, ctx, noteAct.bal + noteAct.ref - choice.debit⟩ noteAct.nf choice.debit
        (adv.finalizeChallenge ⟨challengeSpends - (rem' + 1), by omega⟩ choice.st noteAct.nf
          choice.debit)
        (.chal pk ctx noteAct balOther refOther choice.st choice.debit nfPrime
          (noteAct.bal + noteAct.ref - choice.debit) (challengeSpends - (rem' + 1)) (by omega))
        (fun resp => challengeLoopPause env adv pk ctx pauseSlot rem' (by omega)
          ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, resp.refund⟩
          (balOther + refOther - choice.debit) resp.refund resp.st)
        (fun hop resp => challengeLoopSim env adv pk ctx hop rem' (by omega)
          ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, resp.refund⟩
          (balOther + refOther - choice.debit) resp.refund resp.st)
        (fun _ => by simp only [resumeAfterCom, hrem_eq])
        (fun heq _ => challengeLoopSim_cutoff_congr env adv pk ctx (pauseSlot + 1) pauseSlot
          rem' (by omega) (by omega) (by omega) _ _ _ _)
        (fun hlt _ => ih (by omega) (by omega) _ _ _ _)

/-- Pausing `preLoopPause` at `pauseSlot` and committing `msgReal` (`isDummy = false`) or
`msgDummy` (`isDummy = true`) reconstructs `preLoopSim` at cutoff `pauseSlot` or
`pauseSlot + 1`. -/
private lemma preLoopPause_resume_eq
    (pk : PK) (ctx : Context) (b isDummy : Bool) (pauseSlot rem : ℕ) (hrem : rem ≤ preRounds)
    (hslot : 2 + (preRounds - rem) ≤ pauseSlot)
    (note0 note1 : SimNote Nullifier) (st : State) :
    ProbComp.eval (do
        let res ← preLoopPause env adv pk ctx b pauseSlot rem hrem note0 note1 st
        let r ← env.Com.openSample
        resumeAfterCom env adv pauseSlot res.cont
          (env.Com.eval env.ck (if isDummy then res.msgDummy else res.msgReal) r)) =
      ProbComp.eval (preLoopSim env adv pk ctx b
        (if isDummy then pauseSlot + 1 else pauseSlot) rem hrem note0 note1 st) := by
  induction rem generalizing note0 note1 st with
  | zero =>
    cases b <;> exact challengeLoopPause_resume_eq env adv pk ctx isDummy pauseSlot challengeSpends
      (le_refl _) (by omega) _ _ _ st
  | succ rem' ih =>
    simp only [preLoopPause, preLoopSim, pmf_norm]
    peel_binds choice
    set noteSel := if choice.client then note1 else note0
    cases spendAdmissible env.bound noteSel.bal noteSel.ref choice.debit
    · simp [resumeAfterCom, pmf_norm, PMF.bind_const]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
      peel_binds nfPrime
      have hrem_eq : preRounds - (preRounds - (rem' + 1) + 1) = rem' := by omega
      exact eval_spendPause_resume_step env adv pk ctx isDummy
        (2 + (preRounds - (rem' + 1))) pauseSlot (by omega)
        ⟨nfPrime, ctx, noteSel.bal + noteSel.ref - choice.debit⟩ noteSel.nf choice.debit
        (adv.finalizePre ⟨preRounds - (rem' + 1), by omega⟩ choice.st noteSel.nf choice.debit)
        (.pre b pk ctx note0 note1 choice.client choice.debit choice.st nfPrime
          (noteSel.bal + noteSel.ref - choice.debit) (preRounds - (rem' + 1)) (by omega))
        (fun resp =>
          let noteUpdated : SimNote Nullifier :=
            ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
          preLoopPause env adv pk ctx b pauseSlot rem' (by omega)
            (if choice.client then note0 else noteUpdated)
            (if choice.client then noteUpdated else note1) resp.st)
        (fun hop resp =>
          let noteUpdated : SimNote Nullifier :=
            ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
          preLoopSim env adv pk ctx b hop rem' (by omega)
            (if choice.client then note0 else noteUpdated)
            (if choice.client then noteUpdated else note1) resp.st)
        (fun _ => by simp only [resumeAfterCom, hrem_eq, noteSel])
        (fun heq _ => preLoopSim_cutoff_congr env adv pk ctx b (pauseSlot + 1) pauseSlot
          rem' (by omega) (by omega) (by omega) _ _ _)
        (fun hlt _ => ih (by omega) (by omega) _ _ _)

/-- Full prefix `runPause` with `msgReal` (`isDummy = false`) or `msgDummy` (`isDummy = true`)
reconstructs `runSimProgram` at cutoff `pauseSlot` or `pauseSlot + 1`. -/
private lemma runPause_resume_eq (b isDummy : Bool) (pauseSlot : ℕ) :
    ProbComp.eval (do
        let res ← runPause env adv b pauseSlot
        let r ← env.Com.openSample
        resumeAfterCom env adv pauseSlot res.cont
          (env.Com.eval env.ck (if isDummy then res.msgDummy else res.msgReal) r)) =
      ProbComp.eval (runSimProgram env adv b (if isDummy then pauseSlot + 1 else pauseSlot)) := by
  simp only [runPause, runSimProgram, pmf_norm]
  peel_binds initOut
  cases decide (0 < initOut.t0) && decide (initOut.t0 < env.bound) &&
      decide (0 < initOut.t1) && decide (initOut.t1 < env.bound)
  · simp [resumeAfterCom, pmf_norm, PMF.bind_const]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
    peel_binds nf0
    -- Case 1: pause at client 0's issuance commitment (`pauseSlot = 0`).
    by_cases h0 : 0 = pauseSlot
    · subst pauseSlot
      cases isDummy
      · simp only [↓reduceIte, Bool.false_eq_true, resumeAfterCom, pmf_norm]
        simp only [Nat.lt_irrefl, Nat.not_lt_zero, ↓reduceIte]
        peel_binds r0 pi0 nf1 r1 pi1 issResp
        split_ifs
        · rfl
        · exact congrArg ProbComp.eval (preLoopSim_cutoff_congr env adv initOut.pk initOut.ctx b
            1 0 preRounds (le_refl _) (by omega) (by omega) _ _ _)
      · simp [resumeAfterCom, pmf_norm]
    · -- Case 2: past slot 0, check client 1's issuance commitment (`pauseSlot = 1`).
      have h0lt' : 0 < (if isDummy then pauseSlot + 1 else pauseSlot) := by split_ifs <;> omega
      simp only [h0, h0lt', ↓reduceIte, pmf_norm]
      peel_binds r0 pi0 nf1
      by_cases h1 : 1 = pauseSlot
      · subst pauseSlot
        cases isDummy
        · simp only [↓reduceIte, Bool.false_eq_true, resumeAfterCom, pmf_norm]
          simp only [Nat.lt_irrefl, ↓reduceIte]
          peel_binds r1 pi1 issResp
          split_ifs
          · rfl
          · exact congrArg ProbComp.eval (preLoopSim_cutoff_congr env adv initOut.pk initOut.ctx b
              2 1 preRounds (le_refl _) (by omega) (by omega) _ _ _)
        · simp [resumeAfterCom, pmf_norm]
      · -- Case 3: pause inside the pre-challenge or challenge spend loops (`2 ≤ pauseSlot`).
        have h1lt' : 1 < (if isDummy then pauseSlot + 1 else pauseSlot) := by split_ifs <;> omega
        simp only [h1, h1lt', ↓reduceIte, pmf_norm]
        peel_binds r1 pi1 issResp
        cases env.S.verify initOut.pk (env.tag (env.Com.eval env.ck
              ⟨env.dummyNf, initOut.ctx, 0⟩ r0) 0) issResp.s0 &&
            env.S.verify initOut.pk (env.tag (env.Com.eval env.ck
              ⟨env.dummyNf, initOut.ctx, 0⟩ r1) 0) issResp.s1
        · simp [resumeAfterCom, pmf_norm, PMF.bind_const]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simpa only [pmf_norm] using
            preLoopPause_resume_eq env adv initOut.pk initOut.ctx b isDummy pauseSlot
              preRounds (le_refl _) (by omega) ⟨nf0, initOut.t0, 0⟩ ⟨nf1, initOut.t1, 0⟩
              issResp.st

end PauseResume

section MainReduction

/-- Private state preserved across the two stages of `unlinkHidingReduction`. -/
structure UnlinkHidingState
    (CommitKey PK Context C Nullifier Proof State : Type)
    (preRounds challengeSpends : ℕ) where
  /-- Commitment key `ck`. -/
  ck : CommitKey
  /-- Sampled dummy nullifier used across dummy-message commitment slots. -/
  dummyNf : Nullifier
  /-- Sampled challenge bit `b`. -/
  b : Bool
  /-- Sampled commitment hybrid slot `hop`. -/
  hop : Fin (2 + preRounds + challengeSpends)
  /-- Continuation frozen immediately before commitment slot `hop`. -/
  cont : SimContinuation PK Context C Nullifier Proof State preRounds challengeSpends

/-- Explicit `TwoStage` commitment-hiding reduction for the adaptive unlinkability reduction
(concrete query-bounded step, `#7068`; certified word-level witness `unlinkHidingReductionWord`
in `UnlinkabilityPolyTime`): samples `dummyNf ← nfGen`, uniform challenge bit `b ← Bool`, and
random commitment hybrid slot `hop ← Fin (2 + preRounds + challengeSpends)`, runs the simulator
up to `hop`, submits `(msgReal, msgDummy)` to `Com.toScheme`, and tests whether the resumed
adversary guesses `b`. -/
@[expose] noncomputable def unlinkHidingReduction {preRounds challengeSpends : ℕ}
    (Com : OpeningCommitment CommitKey (CommitMsg Nullifier Context) C O)
    (nfGen : ProbComp Nullifier)
    (tag : C → ℕ → Target) (S : Signature.Scheme PK SK Target Sig) (bound : ℕ)
    (sys : ProverSystem CommitKey PK C Context Nullifier O Sig Proof)
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
      preRounds challengeSpends) :
    TwoStage CommitKey (MessagePair (CommitMsg Nullifier Context)) C Bool
      (UnlinkHidingState CommitKey PK Context C Nullifier Proof State
        preRounds challengeSpends) where
  choose ck := do
    have : NeZero (2 + preRounds + challengeSpends) := ⟨by omega⟩
    let dummyNf ← nfGen
    let b ← ProbComp.uniform Bool
    let hop ← ProbComp.uniform (Fin (2 + preRounds + challengeSpends))
    let env : SimEnv CommitKey PK C Context Nullifier O Sig Target SK Proof :=
      ⟨Com, nfGen, tag, S, bound, sys, ck, dummyNf⟩
    let res ← runPause env adv b hop.val
    return (⟨res.msgReal, res.msgDummy⟩, ⟨ck, dummyNf, b, hop, res.cont⟩)
  guess st cStar := do
    let env : SimEnv CommitKey PK C Context Nullifier O Sig Target SK Proof :=
      ⟨Com, nfGen, tag, S, bound, sys, st.ck, st.dummyNf⟩
    let g ← resumeAfterCom env adv st.hop.val st.cont cStar
    return decide (g = st.b)

/-- Adaptive malicious-issuer unlinkability reduction step (`#7068`), original to this library as
a finite query-bounded bound for `[VOLEACT2026]` (`#issuance` and `#spending`; `[VOLEACT2026]`
`#proof-status` leaves unlinkability open): for any adaptive adversary `adv` against
`unlinkabilityExperiment`,
`Adv^unlink ≤ 2 * Adv^ZK + 2 * (2 + preRounds + challengeSpends) * Adv^hide`
via `zkDistinguisher` and `unlinkHidingReduction`.
When `preRounds = 0`, the hiding factor specializes directly to `2 * (2 + challengeSpends)`.
The leading factor of `2` converts the `[0, 1]` two-world `Game.advantage` into `[0, 1/2]`
bit-guessing bias via `Game.advantage_le_two_mul_uniform_bool_xor`, and replacing all
`2 + preRounds + challengeSpends` emitted commitments sequentially via
`Game.advantage_hybrid_average` avoids guessing which pre-challenge spend terminates each client's
branch under adaptive `choosePre` (certified in `UnlinkabilityPolyTime`). -/
theorem unlinkabilityExperiment_advantage_le [DecidableEq C]
    [Nonempty Nullifier] [Nonempty Context] {preRounds challengeSpends : ℕ}
    (Com : OpeningCommitment CommitKey (CommitMsg Nullifier Context) C O)
    (nfGen : ProbComp Nullifier)
    (tag : C → ℕ → Target) (S : Signature.Scheme PK SK Target Sig) (bound : ℕ)
    (sys : ProverSystem CommitKey PK C Context Nullifier O Sig Proof)
    (adv : UnlinkAdversary CommitKey PK Context C Nullifier Proof Sig State
      preRounds challengeSpends) :
    (Game.advantage
      (unlinkabilityExperiment Com nfGen tag S bound sys adv false)
      (unlinkabilityExperiment Com nfGen tag S bound sys adv true) : ℝ) ≤
      2 * (Game.advantage
        (multiProofZKRealGame Com tag S bound sys (zkDistinguisher Com nfGen tag S bound adv))
        (multiProofZKSimGame Com tag S bound sys (zkDistinguisher Com nfGen tag S bound adv)) :
          ℝ) +
        2 * ((2 + preRounds + challengeSpends : ℕ) : ℝ) *
          (Experiment.advantage
            (Com.toScheme.hidingExperiment
              (unlinkHidingReduction Com nfGen tag S bound sys adv) false)
            (Com.toScheme.hidingExperiment
              (unlinkHidingReduction Com nfGen tag S bound sys adv) true) : ℝ) := by
  let N := 2 + preRounds + challengeSpends
  let bitGame (fn : CommitKey → Bool → ProbComp Bool) : Game :=
    ProbComp.eval (Com.keyGen >>= fun ck =>
      ProbComp.uniform Bool >>= fun b => fn ck b >>= fun g => pure (decide (g = b)))
  let envOf (ck : CommitKey) (dummyNf : Nullifier) :
      SimEnv CommitKey PK C Context Nullifier O Sig Target SK Proof :=
    ⟨Com, nfGen, tag, S, bound, sys, ck, dummyNf⟩
  let g0Fn (ck : CommitKey) (b : Bool) : ProbComp Bool :=
    (unlinkOracleProgram Com nfGen tag S bound adv true b ck).run
      (realProofOracle Com tag S bound sys ck)
  let hybFn (h : ℕ) : Game :=
    (ProbComp.eval nfGen).bind fun dummyNf =>
      bitGame fun ck b => runSimProgram (envOf ck dummyNf) adv b h
  let g0 (b : Bool) : Game := unlinkabilityExperiment Com nfGen tag S bound sys adv b
  let g4 (b : Bool) : Game :=
    (ProbComp.eval nfGen).bind fun dummyNf =>
      ProbComp.eval (Com.keyGen >>= fun ck => runSimProgram (envOf ck dummyNf) adv b N)
  -- Step 1: Identify the real and simulated multi-instance ZK games with `G0` and `hybFn 0`.
  have hzkReal : multiProofZKRealGame Com tag S bound sys
      (zkDistinguisher Com nfGen tag S bound adv) = bitGame g0Fn := by
    simp [multiProofZKRealGame, zkDistinguisher, bitGame, g0Fn,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_uniform, pmf_norm]
  have hzkSim : multiProofZKSimGame Com tag S bound sys
      (zkDistinguisher Com nfGen tag S bound adv) = hybFn 0 := by
    simp only [hybFn, multiProofZKSimGame, zkDistinguisher, bitGame]
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
      ProbComp.eval_uniform, pmf_norm]
    refine (PMF.bind_const nfGen.eval _).symm.trans ?_
    peel_binds dummyNf ck b
    rw [unlinkOracleProgram_sim_eq (envOf ck dummyNf) adv b]
  -- Step 2: Identify `G4` as bit-independent and connect `g0`/`g4` via `uniformBool_xor`.
  have hg4_eq : g4 false = g4 true := by
    simp only [g4, ProbComp.eval_bind]
    peel_binds dummyNf ck
    exact g4_false_eq_true (envOf ck dummyNf) adv
  have hxor_not (fn : Bool → Game) :
      ((uniformOfFintype Bool).bind fun b => (fn b).map (fun g => g ^^ b)).map Bool.not =
        (uniformOfFintype Bool).bind fun b => (fn b).map (fun g => decide (g = b)) := by
    simp only [pmf_norm]
    peel_binds b g
    cases g <;> cases b <;> rfl
  have hxor0 : ((uniformOfFintype Bool).bind fun b => (g0 b).map (fun g => g ^^ b)).map Bool.not =
      bitGame g0Fn := by
    rw [hxor_not g0]
    simp only [bitGame, g0, unlinkabilityExperiment, g0Fn]
    simp only [ProbComp.eval_uniform, pmf_norm, PMF.map]
    pmf_swap
  have hxor4 : ((uniformOfFintype Bool).bind fun b => (g4 b).map (fun g => g ^^ b)).map Bool.not =
      hybFn N := by
    rw [hxor_not g4]
    simp only [hybFn, g4, bitGame, ProbComp.eval_uniform, pmf_norm, PMF.map]
    pmf_swap
  -- Step 3: Express the hiding experiment as the uniform average of the `N` hybrid hops.
  have : NeZero N := ⟨by omega⟩
  have hhide_eq (bHide : Bool) :
      ProbComp.eval (Com.toScheme.hidingExperiment
        (unlinkHidingReduction Com nfGen tag S bound sys adv) bHide) =
        (uniformOfFintype (Fin N)).bind fun h : Fin N =>
          hybFn (if bHide then h.val + 1 else h.val) := by
    simp only [Commitment.Scheme.eval_hidingExperiment, Game.withSetup, eval_lrExperiment,
      unlinkHidingReduction, OpeningCommitment.toScheme, Commitment.Scheme.commitment]
    simp only [hybFn, bitGame, envOf, ProbComp.eval_uniform, pmf_norm, ite_true]
    pmf_swap with h dummyNf ck b
    have hsel (res : PauseResult PK Context C Nullifier Proof State preRounds challengeSpends) :
        MessagePair.select ⟨res.msgReal, res.msgDummy⟩ bHide =
          if bHide then res.msgDummy else res.msgReal := by
      cases bHide <;> rfl
    simp_rw [hsel]
    have hr := runPause_resume_eq (envOf ck dummyNf) adv b bHide h.val
    simpa only [envOf, pmf_norm] using congrArg (·.bind fun g => PMF.pure (decide (g = b))) hr
  have hhybSide (bHide : Bool) :
      ((uniformOfFintype (Fin N)).bind fun i =>
        if i.val < N then hybFn (if bHide then i.val + 1 else i.val) else PMF.pure false) =
      ProbComp.eval (Com.toScheme.hidingExperiment
        (unlinkHidingReduction Com nfGen tag S bound sys adv) bHide) := by
    rw [hhide_eq bHide]
    peel_binds i
    exact ite_eq_left i.isLt
  have hhyb := Game.advantage_hybrid_average hybFn N N le_rfl
  have hhybL := by simpa only [Bool.false_eq_true, ↓reduceIte] using hhybSide false
  have hhybR := by simpa only [↓reduceIte] using hhybSide true
  rw [hhybL, hhybR] at hhyb
  -- Step 4: Combine the uniform-XOR bound, ZK triangle hop, and averaged hiding bound.
  have hxor_bound := Game.advantage_le_two_mul_uniform_bool_xor g0 g4
  rw [← Game.advantage_not _ ((uniformOfFintype Bool).bind fun b => (g4 b).map fun g => g ^^ b),
    hxor0, hxor4, hg4_eq, Game.advantage_self, add_zero] at hxor_bound
  have htri : (bitGame g0Fn).advantage (hybFn N) ≤ _ :=
    (Game.advantage_triangle (bitGame g0Fn) (hybFn 0) (hybFn N)).trans_eq
      (by rw [hhyb, ← hzkReal, ← hzkSim])
  exact_mod_cast (hxor_bound.trans (mul_le_mul_of_nonneg_left htri zero_le)).trans_eq
    (by
      dsimp only [N]
      push_cast
      ring)

end MainReduction

end Cslib.Crypto.AnonymousToken.Unlinkability
