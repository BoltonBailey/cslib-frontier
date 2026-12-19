/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Conservation
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.Det
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.Salted
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Extracted-model VOLE-ACT credit conservation in the lazy ROM

Formalizes the lazy classical random-oracle-model extracted single-issuer VOLE-ACT
credit-conservation experiment at `tag = Prod.mk` (original to this library), its explicit
target-forgery and commitment-binding reductions (`romTargetForger`,
`detCommitmentBindingReduction`, `saltedCommitmentBindingReduction`), and end-to-end conservation
bounds composing the deterministic unsalted and salted ROM EUF-CMA reductions with keyless
commitment binding.

## Main definitions

* `ROMExtractedAdversary`, `romRequestCost`, `romDirectHashCost`, `ROMExtractedCallBounded`,
  `romExtractedIssuerHandler`, `runROMExtractedConservation`,
  `romExtractedConservationExperiment`: lazy-ROM extracted VOLE-ACT credit-conservation game at
  `tag = Prod.mk`.
* `romTargetForgerHandler`, `romTargetForger`, `romFindBindingCollision`, `romBindingExperiment`,
  `detBindingProgHandler`, `detBindingProg`, `detCommitmentBindingReduction`,
  `saltedBindingHandler`, `saltedCommitmentBindingReduction`: explicit target-forgery and
  commitment-binding reductions for `detScheme` and `saltedScheme`.

## Main results

* `romTargetForger_callBounded`, `detScheme_verify_isQueryBounded`,
  `saltedScheme_verify_isQueryBounded`: exact query budgets for the target-forgery reduction and
  hash-and-sign verifiers.
* `romExtractedConservationExperiment_succProbability_le`, `romBindingExperiment_detScheme_eq`,
  `romBindingExperiment_saltedScheme_eq`,
  `romExtractedConservationExperiment_detScheme_succProbability_le`,
  `romExtractedConservationExperiment_saltedScheme_succProbability_le`: generic and end-to-end
  extracted+ROM credit-conservation bounds for `detScheme` and `saltedScheme`.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Parameters / Tag and Spending.
* [Baum et al., *PoMFRIT*, USENIX prepublication, Definition 3.1][PoMFRIT2026].
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols AnonymousToken.Conservation
open scoped ENNReal NNReal

section ROMConservation

variable {Nullifier Context Opening Commitment PK SK Sig Query Digest : Type}

/-- An adaptive adversary in the extracted single-issuer VOLE-ACT credit-conservation game in the
lazy random-oracle model: given the issuer's public key `pk`, it queries the extracted issuer
oracle (`Request → Option Sig`) and the random oracle (`Query → Digest`), and outputs the target
context `ctx*` it claims is overspent. -/
abbrev ROMExtractedAdversary
    (Nullifier Context Opening Commitment PK Sig Query Digest : Type) :=
  PK → ProbOracleComp
    ((fun _ : Request Nullifier Context Opening Commitment Sig => Option Sig) ⊕ₒ
      (fun _ : Query => Digest))
    Context

/-- Cost function counting issuer requests (`.inl`) of a `ROMExtractedAdversary`. -/
@[expose] def romRequestCost {Nullifier Context Opening Commitment Sig Query : Type} :
    Request Nullifier Context Opening Commitment Sig ⊕ Query → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Cost function counting direct random-oracle queries (`.inr`) of a `ROMExtractedAdversary`. -/
@[expose] def romDirectHashCost {Nullifier Context Opening Commitment Sig Query : Type} :
    Request Nullifier Context Opening Commitment Sig ⊕ Query → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Separate issuer-request (`q_R`) and direct random-oracle (`q_H`) call budgets for a
`ROMExtractedAdversary`. -/
@[expose] def ROMExtractedCallBounded
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest)
    (q_R q_H : ℕ) : Prop :=
  ∀ pk,
    IsCostBounded (Sum.elim (fun _ => 0) romRequestCost) (A pk) q_R ∧
    IsCostBounded (Sum.elim (fun _ => 0) romDirectHashCost) (A pk) q_H

/-- Lazy-ROM extracted single-issuer VOLE-ACT handler at `tag = Prod.mk`:
- On an issuance request, checks `com nf ctx T r = c`; if valid, signs `(c, 0)` using the shared
  lazy random oracle and appends the request to the accepted log.
- On a spend request, checks `(V2)` change commitment opening, `(V3)` natural-number balance
  `t + x = t' + d`, nullifier freshness, and `(V1)` `scheme.verify` against the shared lazy random
  oracle; if all hold, signs `(c', x')` and appends the request to the accepted log.
- On a direct random-oracle query, answers via `ROMSignature.oracle Digest`. -/
@[expose] noncomputable def romExtractedIssuerHandler
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (keys : PK × SK) :
    (q : Request Nullifier Context Opening Commitment Sig ⊕ Query) →
      StateT (List (Query × Digest) × List (Request Nullifier Context Opening Commitment Sig)) PMF
        (((fun _ : Request Nullifier Context Opening Commitment Sig => Option Sig) ⊕ₒ
          (fun _ : Query => Digest)) q)
  | .inl (.issue ir) => fun (cache, accepted) =>
      if decide (com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let coins ← scheme.signCoins keys.2 (ir.commitment, 0)
        let (sig, cache') ← (interpret (ROMSignature.oracle Digest)
          (scheme.sign keys.2 (ir.commitment, 0) coins)).run cache
        return (some sig, (cache', accepted ++ [.issue ir]))
      else
        return (none, (cache, accepted))
  | .inl (.spend sr) => fun (cache, accepted) =>
      if decide (com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let (ok, cache₁) ← (interpret (ROMSignature.oracle Digest)
          (scheme.verify keys.1
            (AnonymousToken.Credit.target com Prod.mk sr.inputNote sr.oldOpening)
            sr.signature)).run cache
        if ok then do
          let coins ← scheme.signCoins keys.2 (sr.changeCommitment, sr.refund)
          let (sig, cache₂) ← (interpret (ROMSignature.oracle Digest)
            (scheme.sign keys.2 (sr.changeCommitment, sr.refund) coins)).run cache₁
          return (some sig, (cache₂, accepted ++ [.spend sr]))
        else
          return (none, (cache₁, accepted))
      else
        return (none, (cache, accepted))
  | .inr x => fun (cache, accepted) => do
      let (d, cache') ← (ROMSignature.oracle Digest x).run cache
      return (d, (cache', accepted))

/-- Execute `A` in the lazy-ROM extracted VOLE-ACT credit-conservation game at `tag = Prod.mk`,
returning the target context, final RO cache, and oldest-first list of accepted requests. -/
@[expose] noncomputable def runROMExtractedConservation
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest) :
    PMF (Context × List (Query × Digest) ×
      List (Request Nullifier Context Opening Commitment Sig)) := do
  let keys ← scheme.keyGen
  ProbOracleComp.runWith (romExtractedIssuerHandler com scheme keys) (A keys.1) ([], [])

/-- Extracted-model single-issuer VOLE-ACT credit-conservation experiment in the lazy classical
ROM at `tag = Prod.mk`, original to this library: the adversary wins if, in its chosen context
`targetCtx`, total accepted spend debits strictly exceed total accepted issued credit plus granted
refunds. As in `AnonymousToken.Conservation`, VOLEitH witness extraction error and `(V4)` range
checks are outside this extracted-model game. -/
@[expose] noncomputable def romExtractedConservationExperiment
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest) :
    PMF Bool :=
  (runROMExtractedConservation com scheme A).map fun (targetCtx, _, accepted) =>
    decide (issuedAmount accepted targetCtx + grantedRefund accepted targetCtx <
      spentDebit accepted targetCtx)

/-- Stateful handler used by `romTargetForger`: simulates the lazy-ROM extracted issuer using an
external `ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest` oracle, forwarding `(V1)`
verification hash calls and direct hash queries to `.inr` and accepted `(c, x)` signing calls to
`.inl`. -/
@[expose] def romTargetForgerHandler
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest) (pk : PK) :
    (q : Request Nullifier Context Opening Commitment Sig ⊕ Query) →
      StateT (List (Request Nullifier Context Opening Commitment Sig))
        (ProbOracleComp (ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest))
        (((fun _ : Request Nullifier Context Opening Commitment Sig => Option Sig) ⊕ₒ
          (fun _ : Query => Digest)) q)
  | .inl (.issue ir) => fun accepted =>
      if decide (com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let sig ← ProbOracleComp.query
          (spec := ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest)
          (.inl (ir.commitment, 0))
        return (some sig, accepted ++ [.issue ir])
      else
        return (none, accepted)
  | .inl (.spend sr) => fun accepted =>
      if decide (com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let ok ← interpret
          (fun x => ProbOracleComp.query
            (spec := ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest) (.inr x))
          (scheme.verify pk
            (AnonymousToken.Credit.target com Prod.mk sr.inputNote sr.oldOpening) sr.signature)
        if ok then do
          let sig ← ProbOracleComp.query
            (spec := ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest)
            (.inl (sr.changeCommitment, sr.refund))
          return (some sig, accepted ++ [.spend sr])
        else
          return (none, accepted)
      else
        return (none, accepted)
  | .inr x => fun accepted => do
      let d ← ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest) (.inr x)
      return (d, accepted)

/-- Explicit target-forgery reduction from `ROMExtractedAdversary` to a `ProbOracleComp` forger
against `ROMSignature.worldGame scheme _ eufCmaAccept` on messages `Commitment × ℕ`. -/
@[expose] def romTargetForger
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [Inhabited Commitment] [Inhabited Sig]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest) :
    PK → ProbOracleComp (ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest)
      ((Commitment × ℕ) × Sig) := fun pk => do
  let (_, accepted) ← (interpret
    (sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (romTargetForgerHandler com scheme pk))
    (A pk)).run []
  match findNoteForgery accepted with
  | some tok =>
      return (AnonymousToken.Credit.target com Prod.mk tok.payload.message tok.payload.opening,
        tok.signature)
  | none => return ((default, 0), default)

private theorem isCostBounded_interpret_verify_cost
    {c : ℕ} (cost : (Commitment × ℕ) ⊕ Query → ℕ) (hcost : ∀ x, cost (.inr x) ≤ c)
    {vQ : ℕ} (prog : OracleComp (fun _ : Query => Digest) Bool) (hprog : prog.IsQueryBounded vQ) :
    IsCostBounded (Sum.elim (fun _ => 0) cost)
      (interpret
        (fun x => ProbOracleComp.query
          (spec := ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest) (.inr x))
        prog)
      (vQ * c) :=
  (hprog.mul_of_le (c := c) fun _ => le_rfl).interpret fun x =>
    (ProbOracleComp.isCostBounded_query cost (.inr x)).mono (by simpa using hcost x)

/-- Query bound for `romTargetForger`: if `A` makes at most `q_R` issuer requests and `q_H` direct
random-oracle queries, and `scheme.verify` makes at most `vQ` random-oracle queries per call, then
`romTargetForger` makes at most `q_R` signing calls and `q_H + q_R * vQ` random-oracle calls. -/
theorem romTargetForger_callBounded
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [Inhabited Commitment] [Inhabited Sig]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest)
    {q_R q_H vQ : ℕ}
    (hA : ROMExtractedCallBounded A q_R q_H)
    (hver : ∀ pk m sig, (scheme.verify pk m sig).IsQueryBounded vQ) :
    ProbForgerCallBounded (romTargetForger com scheme A) q_R (q_H + q_R * vQ) := by
  intro pk
  refine ⟨?_, ?_⟩
  · refine (ProbOracleComp.IsCostBounded.run_interpret (fun q accepted => ?_) (hA pk).1
      []).bind_zero_right fun ⟨_, accepted⟩ => by
      dsimp only
      cases findNoteForgery accepted <;> exact .pure _ 0
    rcases q with (ir | sr) | x <;>
      simp only [StateT.run, romTargetForgerHandler, romRequestCost]
    · split_ifs
      · exact (ProbOracleComp.isCostBounded_query _ _).bind_pure
      · exact .pure _ 1
    · split_ifs
      · refine ((isCostBounded_interpret_verify_cost (Commitment := Commitment) (Sig := Sig)
            (c := 0) ROMSignature.signingCost (fun _ => le_rfl) _ (hver pk _ _)).mono
            (by simp)).bind_zero_left fun ok => ?_
        split_ifs
        · exact (ProbOracleComp.isCostBounded_query _ _).bind_pure
        · exact .pure _ 1
      · exact .pure _ 1
    · exact (ProbOracleComp.isCostBounded_query _ _).bind_pure
  · have hcomb :
        IsCostBounded
          (Sum.elim (fun _ => 0) (fun q => romDirectHashCost q + romRequestCost q * vQ))
          (A pk) (q_H + q_R * vQ) :=
      ((hA pk).2.add ((hA pk).1.mul_of_le (c := vQ) fun _ => le_rfl)).of_le fun q => by
        cases q <;> simp
    refine (ProbOracleComp.IsCostBounded.run_interpret (fun q accepted => ?_) hcomb
      []).bind_zero_right fun ⟨_, accepted⟩ => by
      dsimp only
      cases findNoteForgery accepted <;> exact .pure _ 0
    rcases q with (ir | sr) | x <;>
      simp only [StateT.run, romTargetForgerHandler, romDirectHashCost, romRequestCost,
        zero_add, one_mul, zero_mul, add_zero]
    · split_ifs
      · exact (ProbOracleComp.isCostBounded_query _ _).bind_pure.mono
          (by simp [ROMSignature.hashCost])
      · exact .pure _ vQ
    · split_ifs
      · refine ((isCostBounded_interpret_verify_cost (Commitment := Commitment) (Sig := Sig)
            (c := 1) ROMSignature.hashCost (fun _ => le_rfl) _ (hver pk _ _)).mono
            (by simp)).bind_zero_right fun ok => ?_
        split_ifs
        · exact (ProbOracleComp.isCostBounded_query _ _).bind_pure
        · exact .pure _ 0
      · exact .pure _ vQ
    · exact (ProbOracleComp.isCostBounded_query _ _).bind_pure

/-- Extract a commitment-binding collision over `(nullifier, context, credit)` from an accepted
VOLE-ACT transcript `accepted` when the first uncertified spend shares its `(c, x)` target with an
accepted request; returns a trivial non-collision otherwise. -/
@[expose] def romFindBindingCollision
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (accepted : List (Request Nullifier Context Opening Commitment Sig)) :
    Crypto.Commitment.BindingCollision (Nullifier × Context × ℕ) Commitment Opening :=
  noteBindingCollisionOrTrivial com
    ((findNoteForgery accepted).bind fun tok =>
      let tgt := AnonymousToken.Credit.target com Prod.mk tok.payload.message tok.payload.opening
      (accepted.find? fun r => decide (r.signedMessage Prod.mk = tgt)).map
        fun r => ⟨tok.payload, r.outputPayload⟩)

/-- Generic ROM commitment-binding experiment induced by `runROMExtractedConservation` against a
keyless commitment scheme `CS`. -/
@[expose] noncomputable def romBindingExperiment
    {K : Type} [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest) :
    PMF Bool := do
  let k ← ProbComp.eval CS.keyGen
  let (_, _, accepted) ← runROMExtractedConservation com scheme A
  return CS.isBindingCollision k (romFindBindingCollision com accepted)

private def ROMAcceptedInv
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest) (pk : PK)
    (st : List (Query × Digest) × List (Request Nullifier Context Opening Commitment Sig)) :
    Prop :=
  let (cache, accepted) := st
  (∀ r ∈ accepted, match r with
    | .issue ir => com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment
    | .spend sr =>
      com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment ∧
      sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit ∧
      (interpret (ROMSignature.oracle Digest)
        (scheme.verify pk
          (AnonymousToken.Credit.target com Prod.mk sr.inputNote sr.oldOpening)
          sr.signature)).run cache = PMF.pure (true, cache)) ∧
  ((spends accepted).map fun s => (s.ctx, s.nullifier)).Nodup

private theorem romAcceptedInv_replay
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    {com : Nullifier → Context → ℕ → Opening → Commitment}
    {scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest} {pk : PK}
    {c c' : List (Query × Digest)}
    {accepted : List (Request Nullifier Context Opening Commitment Sig)}
    (hinv : ROMAcceptedInv com scheme pk (c, accepted))
    (hext : ∀ q d, c.lookup q = some d → c'.lookup q = some d) :
    ROMAcceptedInv com scheme pk (c', accepted) := by
  refine ⟨fun r hr => ?_, hinv.2⟩
  cases r with
  | issue ir => exact hinv.1 _ hr
  | spend sr =>
    obtain ⟨hcom, hbal, hrep⟩ := hinv.1 _ hr
    have hsupp : (true, c) ∈ ((interpret (ROMSignature.oracle Digest)
        (scheme.verify pk (AnonymousToken.Credit.target com Prod.mk sr.inputNote sr.oldOpening)
          sr.signature)).run c).support := by simp [hrep]
    exact ⟨hcom, hbal, (RandomOracle.mem_support_run_memoize_lookup _ _ hsupp).2.2.2 c' hext⟩

@[local simp]
private theorem spends_append
    (xs ys : List (Request Nullifier Context Opening Commitment Sig)) :
    spends (xs ++ ys) = spends xs ++ spends ys := by
  simp [spends, List.filterMap_append]

private theorem romExtractedIssuerHandler_invariant
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest) (keys : PK × SK)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest)
    {ctx : Context} {cache : List (Query × Digest)}
    {accepted : List (Request Nullifier Context Opening Commitment Sig)}
    (hsupp : (ctx, (cache, accepted)) ∈
      (ProbOracleComp.runWith (romExtractedIssuerHandler com scheme keys) (A keys.1)
        ([], [])).support) :
    ROMAcceptedInv com scheme keys.1 (cache, accepted) := by
  refine ProbOracleComp.runWith_invariant (romExtractedIssuerHandler com scheme keys)
    (ROMAcceptedInv com scheme keys.1) ?_ (A keys.1) ([], [])
    ⟨by simp, by simp [spends]⟩ ctx (cache, accepted) hsupp
  rintro ((ir | sr) | x) ⟨c, acc⟩ hinv a ⟨c', acc'⟩ hstep
  · supp_cases hstep [romExtractedIssuerHandler] with
      ⟨hcom, coins, -, ⟨sig, c₁⟩, hsign, rfl, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
    · have hprev := romAcceptedInv_replay hinv
        (RandomOracle.mem_support_run_memoize_lookup _ _ hsign).1
      refine ⟨fun r hr => ?_, by simpa [spends] using hprev.2⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact hprev.1 r hr
      · exact List.mem_singleton.mp hr ▸ of_decide_eq_true hcom
    · exact hinv
  · supp_cases hstep [romExtractedIssuerHandler] with
      ⟨hpre, ⟨ok, c₁⟩, hver, hcont⟩ | ⟨-, -, rfl, rfl⟩
    · have hext₁ := (RandomOracle.mem_support_run_memoize_lookup _ _ hver).1
      rcases hcont with ⟨rfl, coins, -, ⟨sig, c₂⟩, hsign, rfl, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
      · have hext₂ := (RandomOracle.mem_support_run_memoize_lookup _ _ hsign).1
        have hprev := romAcceptedInv_replay hinv fun q' d' hq' => hext₂ q' d' (hext₁ q' d' hq')
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hpre
        obtain ⟨⟨hcom, hbal⟩, hfresh⟩ := hpre
        refine ⟨fun r hr => ?_, ?_⟩
        · rcases List.mem_append.mp hr with hr | hr
          · exact hprev.1 r hr
          · exact List.mem_singleton.mp hr ▸
              ⟨hcom, hbal, (RandomOracle.mem_support_run_memoize_lookup _ _ hver).2.2.2 c' hext₂⟩
        · simp only [spends_append, List.map_append]
          rw [List.nodup_append]
          refine ⟨hprev.2, List.nodup_singleton _, fun p hp₁ p' hp₂ heq => ?_⟩
          obtain rfl := List.mem_singleton.mp hp₂
          subst heq
          obtain ⟨s, hs, hsp⟩ := List.mem_map.mp hp₁
          have hhas : hasSpentNullifier acc sr.ctx sr.nullifier = true :=
            List.any_eq_true.mpr
              ⟨.spend s, mem_reqs_of_mem_spends hs, decide_eq_true (Prod.mk.inj hsp)⟩
          simp [hhas] at hfresh
      · exact romAcceptedInv_replay hinv hext₁
    · exact hinv
  · supp_cases hstep [romExtractedIssuerHandler, ROMSignature.oracle] with
      ⟨⟨d, c₁⟩, h₁, rfl, rfl, rfl⟩
    exact romAcceptedInv_replay hinv (RandomOracle.mem_support_memoize_lookup _ _ h₁).2.1

private theorem rom_worldGame_targetForger_eq
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Inhabited Commitment] [Inhabited Sig]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest)
    (pk : PK) (sk : SK) :
    Interactive.World.eval (ROMSignature.world scheme sk)
      (ROMSignature.worldRealize scheme pk (romTargetForger com scheme A pk) eufCmaAccept) =
    (ProbOracleComp.runWith (romExtractedIssuerHandler com scheme (pk, sk)) (A pk) ([], [])).bind
      fun (_, cache, accepted) =>
        let msig : (Commitment × ℕ) × Sig :=
          match findNoteForgery accepted with
          | some tok =>
              (AnonymousToken.Credit.target com Prod.mk tok.payload.message tok.payload.opening,
                tok.signature)
          | none => ((default, 0), default)
        ((interpret (ROMSignature.oracle Digest) (scheme.verify pk msig.1 msig.2)).run cache).map
          fun (ok, _) =>
            ok && !(accepted.map (fun r => r.signedMessage Prod.mk)).contains msig.1 := by
  rw [eval_world_eufCmaAccept]
  let signed (acc : List (Request Nullifier Context Opening Commitment Sig)) :=
    (acc.map (fun r => r.signedMessage Prod.mk)).reverse
  have hver (prog : OracleComp (fun _ : Query => Digest) Bool) (cache : List (Query × Digest))
      (msgs : List (Commitment × ℕ)) :
      ProbOracleComp.runWith (ROMSignature.handler scheme sk)
        (interpret (fun x => ProbOracleComp.query
          (spec := ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest) (.inr x)) prog)
        (cache, msgs) = ((interpret (ROMSignature.oracle Digest) prog).run cache).map
          (fun (ok, c) => (ok, (c, msgs))) := by
    rw [ProbOracleComp.runWith_interpret, OracleComp.runWith_eq_run_interpret]
    symm
    refine OracleComp.run_interpret_map_state _ _ (·, msgs) (fun x c => ?_) prog cache
    simp [ProbOracleComp.runWith_query, ROMSignature.handler, PMF.map, Function.comp_def]
  have hrun := ProbOracleComp.runWith_run_interpret_map (romTargetForgerHandler com scheme pk)
    (ROMSignature.handler scheme sk) (romExtractedIssuerHandler com scheme (pk, sk))
    Prod.snd (fun (c, acc) => (c, signed acc)) (prog := A pk) (s₁ := ([], [])) (by
      rintro ((ir | sr) | q) ⟨cache, acc⟩
      · dsimp only [romTargetForgerHandler, romExtractedIssuerHandler, StateT.run]
        split_ifs <;> simp [runWith_norm, pmf_norm, ROMSignature.handler, signed,
          Request.signedMessage, PMF.map, StateT.run]
      · dsimp only [romTargetForgerHandler, romExtractedIssuerHandler, StateT.run]
        split_ifs
        · rw [ProbOracleComp.runWith_bind, hver]
          simp only [pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨ok, c⟩ _ => ?_
          cases ok <;> simp [runWith_norm, pmf_norm, ROMSignature.handler, signed,
            Request.signedMessage, PMF.map, StateT.run]
        · simp [runWith_norm, pmf_norm]
      · simp [romTargetForgerHandler, romExtractedIssuerHandler, runWith_norm, pmf_norm,
          ROMSignature.handler, StateT.run, PMF.map])
  change ProbOracleComp.runWith _ _ ([], []) = _ at hrun
  rw [romTargetForger, ProbOracleComp.runWith_bind, hrun]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ctx, cache, acc⟩ _ => ?_
  cases findNoteForgery acc <;> simp [runWith_norm, pmf_norm, signed, List.contains_eq_mem]

/-- **Generic lazy-ROM extracted credit-conservation reduction** at `tag = Prod.mk`, original to
this library: for any ROM signature scheme
`scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest`, any keyless commitment
scheme `CS` whose verifier checks `com nf ctx t o = c` under every key, and any
`ROMExtractedAdversary A`, overspending in `romExtractedConservationExperiment` is bounded by the
ROM EUF-CMA success of `romTargetForger com scheme A` plus the commitment-binding probability
`romBindingExperiment com CS scheme A`. -/
theorem romExtractedConservationExperiment_succProbability_le
    {K : Type} [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Commitment]
    [Inhabited Sig]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hverify : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest) :
    Game.succProbability (romExtractedConservationExperiment com scheme A) ≤
      Game.succProbability
        (ROMSignature.worldGame scheme (romTargetForger com scheme A) eufCmaAccept) +
      Game.succProbability (romBindingExperiment com CS scheme A) := by
  rw [← PMF.bind_const (ProbComp.eval CS.keyGen) (romExtractedConservationExperiment com scheme A),
    ← PMF.bind_const (ProbComp.eval CS.keyGen)
      (ROMSignature.worldGame scheme (romTargetForger com scheme A) eufCmaAccept)]
  simp only [romExtractedConservationExperiment, runROMExtractedConservation,
    ROMSignature.worldGame, romBindingExperiment, pmf_norm]
  refine Game.succProbability_bind_le_add_on_support (ProbComp.eval CS.keyGen) fun k _ =>
    Game.succProbability_bind_le_add_on_support scheme.keyGen fun ⟨pk, sk⟩ _ => ?_
  rw [rom_worldGame_targetForger_eq]
  refine Game.succProbability_bind_le_add_on_support _ fun ⟨ctx, cache, accepted⟩ hsupp => ?_
  by_cases hwin :
      decide (issuedAmount accepted ctx + grantedRefund accepted ctx <
        spentDebit accepted ctx) = true
  · dsimp only [Function.comp_def]
    simp only [hwin]
    have hinv := romExtractedIssuerHandler_invariant com scheme (pk, sk) A hsupp
    have hbal : ∀ s ∈ spends accepted, s.oldCredit + s.oldRefund = s.newCredit + s.debit :=
      fun s hs => (hinv.1 (.spend s) (mem_reqs_of_mem_spends hs)).2.1
    cases hfn : findNoteForgery accepted with
    | none =>
      exfalso
      exact (Nat.not_le.mpr (of_decide_eq_true hwin))
        (spentDebit_le_of_certified accepted hbal hinv.2
          ((findNoteForgery_eq_none_iff accepted).mp hfn) ctx)
    | some tok =>
      obtain ⟨s, hs, rfl, hnotmem⟩ := findNoteForgery_eq_some hfn
      let tgt := AnonymousToken.Credit.target com Prod.mk s.inputNote s.oldOpening
      by_cases hmem_tgt : (accepted.map (fun r => r.signedMessage Prod.mk)).contains tgt
      · obtain ⟨r₀, hr₀, hr₀_eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem_tgt)
        obtain ⟨r, hr_find⟩ := Option.isSome_iff_exists.mp
          (List.find?_isSome (p := fun r' => decide (r'.signedMessage Prod.mk = tgt)).mpr
            ⟨r₀, hr₀, decide_eq_true hr₀_eq⟩)
        have hr_mem := List.mem_of_find?_eq_some hr_find
        have hr_eq : r.signedMessage Prod.mk = tgt :=
          of_decide_eq_true (List.find?_eq_some_iff_append.mp hr_find).1
        have hr_tgt :
            AnonymousToken.Credit.target com Prod.mk r.outputPayload.message
              r.outputPayload.opening = r.signedMessage Prod.mk := by
          have hloc := hinv.1 r hr_mem
          cases r <;> simp only [AnonymousToken.Credit.target, Request.outputPayload,
            Request.signedMessage, hloc]
        have ⟨_, hne, hcom_eq⟩ :=
          (checkBindingWitness_prod_mk_iff com ⟨s.inputPayload, r.outputPayload⟩).mp <| by
            simp only [AnonymousToken.checkBindingWitness, decide_eq_true_eq]
            exact ⟨fun heq => hnotmem (List.mem_map.mpr ⟨r, hr_mem, heq.symm⟩),
              (hr_tgt.trans hr_eq).symm⟩
        have hcoll : CS.isBindingCollision k (romFindBindingCollision com accepted) = true := by
          dsimp only [tgt] at hr_find
          simp only [romFindBindingCollision, hfn, Option.bind_some, hr_find, Option.map_some,
            noteBindingCollisionOrTrivial, noteBindingCollision, SpendRequest.inputPayload,
            Crypto.Commitment.Scheme.isBindingCollision, Bool.and_eq_true, decide_eq_true_eq,
            hverify]
          exact ⟨⟨hne, trivial⟩, hcom_eq.symm⟩
        rw [hcoll]
        exact le_add_self
      · obtain ⟨_, _, hrep⟩ := hinv.1 (.spend s) (mem_reqs_of_mem_spends hs)
        dsimp only [SpendRequest.inputPayload] at hrep ⊢
        rw [hrep, PMF.pure_map, Bool.eq_false_iff.mpr hmem_tgt, Bool.not_false, Bool.and_self]
        exact le_self_add
  · simp [Game.succProbability, Bool.eq_false_iff.mpr hwin]

/-! ### Concrete `ProbComp` commitment-binding reductions and end-to-end UOV conservation -/

/-- Verification of `detScheme` makes at most `1` random-oracle query. -/
theorem detScheme_verify_isQueryBounded
    {Target Preimage : Type} [DecidableEq Target] [Fintype Target] [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (pk : PK) (m : Commitment × ℕ) (sig : Option Preimage) :
    ((detScheme (M := Commitment × ℕ) sys).verify pk m sig).IsQueryBounded 1 :=
  OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Verification of `saltedScheme` makes at most `1` random-oracle query. -/
theorem saltedScheme_verify_isQueryBounded
    {Salt Target Preimage : Type} [DecidableEq Target]
    [Fintype Salt] [Nonempty Salt] [Fintype Target] [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (pk : PK) (m : Commitment × ℕ) (sig : Salt × Option Preimage) :
    ((saltedScheme (M := Commitment × ℕ) sys Salt).verify pk m sig).IsQueryBounded 1 :=
  OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Stateful handler for `detCommitmentBindingReduction`: simulates `romExtractedIssuerHandler` for
`detScheme sys` by sampling uniform RO digests lazily and querying an external
`Target → Option Preimage` inversion oracle. -/
@[expose] noncomputable def detBindingProgHandler
    {Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Target] [Fintype Target] [Nonempty Target]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) :
    (q : Request Nullifier Context Opening Commitment (Option Preimage) ⊕ (Commitment × ℕ)) →
      StateT
        (List ((Commitment × ℕ) × Target) ×
          List (Request Nullifier Context Opening Commitment (Option Preimage)))
        (ProbOracleComp (fun _ : Target => Option Preimage))
        (((fun _ : Request Nullifier Context Opening Commitment (Option Preimage) =>
            Option (Option Preimage)) ⊕ₒ
          (fun _ : Commitment × ℕ => Target)) q)
  | .inl (.issue ir) => fun (cache, accepted) =>
      if decide (com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let (y, cache') ← ProbOracleComp.sample (lookupOrSampleTarget (ir.commitment, 0) cache)
        let sig ← ProbOracleComp.query (spec := fun _ : Target => Option Preimage) y
        return (some sig, (cache', accepted ++ [.issue ir]))
      else
        return (none, (cache, accepted))
  | .inl (.spend sr) => fun (cache, accepted) =>
      if decide (com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let tgt := AnonymousToken.Credit.target com Prod.mk sr.inputNote sr.oldOpening
        let (y₁, cache₁) ← ProbOracleComp.sample (lookupOrSampleTarget tgt cache)
        if sys.check pk y₁ sr.signature then do
          let (y₂, cache₂) ←
            ProbOracleComp.sample (lookupOrSampleTarget (sr.changeCommitment, sr.refund) cache₁)
          let sig ← ProbOracleComp.query (spec := fun _ : Target => Option Preimage) y₂
          return (some sig, (cache₂, accepted ++ [.spend sr]))
        else
          return (none, (cache₁, accepted))
      else
        return (none, (cache, accepted))
  | .inr m => fun (cache, accepted) => do
      let (y, cache') ← ProbOracleComp.sample (lookupOrSampleTarget m cache)
      return (y, (cache', accepted))

/-- Oracle program used by `detCommitmentBindingReduction` to simulate `runROMExtractedConservation`
for `detScheme sys` with a `Target → Option Preimage` oracle. -/
@[expose] noncomputable def detBindingProg
    {Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Target] [Fintype Target] [Nonempty Target]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK (Option Preimage)
      (Commitment × ℕ) Target) :
    ProbOracleComp (fun _ : Target => Option Preimage)
      (List (Request Nullifier Context Opening Commitment (Option Preimage))) := do
  let (_, _, accepted) ← (interpret
    (sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (detBindingProgHandler com sys pk))
    (A pk)).run ([], [])
  return accepted

/-- Explicit `ProbComp` commitment-binding reduction for `detScheme sys`: simulates the lazy-ROM
extracted issuer with a lazy memoization table for `sys.invert sk` (matching upfront `PMF.pi`
derandomization identically) and returns `romFindBindingCollision com accepted`. -/
@[expose] noncomputable def detCommitmentBindingReduction
    {K Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Target] [Fintype Target] [Nonempty Target]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK (Option Preimage)
      (Commitment × ℕ) Target) :
    K → ProbComp
      (Crypto.Commitment.BindingCollision (Nullifier × Context × ℕ) Commitment Opening) :=
  fun _ => do
    let (pk, sk) ← sys.keyGen
    let (accepted, _) ← ((detBindingProg com sys pk A).runState
      (fun (y : Target) (invCache : List (Target × Option Preimage)) =>
        match invCache.lookup y with
        | some x => pure (x, invCache)
        | none => do
            let x ← sys.invert sk y
            return (x, (y, x) :: invCache))).run []
    return romFindBindingCollision com accepted

private theorem romBindingExperiment_eq_of_collision_map
    {K : Type} [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest)
    (red : K → ProbComp
      (Crypto.Commitment.BindingCollision (Nullifier × Context × ℕ) Commitment Opening))
    (hcoll : ∀ k ∈ (ProbComp.eval CS.keyGen).support,
      (runROMExtractedConservation com scheme A).map
          (fun (_, _, acc) => romFindBindingCollision com acc) =
        ProbComp.eval (red k)) :
    romBindingExperiment com CS scheme A = ProbComp.eval (CS.bindingExperiment red) := by
  simp only [romBindingExperiment, Crypto.Commitment.Scheme.bindingExperiment, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [← hcoll k hk, PMF.bind_map]
  rfl

/-- Exact law equality between `romBindingExperiment` for `detScheme sys` and
`CS.bindingExperiment (detCommitmentBindingReduction com sys A)`. -/
theorem romBindingExperiment_detScheme_eq
    {K Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Target] [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK (Option Preimage)
      (Commitment × ℕ) Target) :
    romBindingExperiment com CS (detScheme (M := Commitment × ℕ) sys) A =
      ProbComp.eval (CS.bindingExperiment (detCommitmentBindingReduction com sys A)) := by
  refine romBindingExperiment_eq_of_collision_map com CS (detScheme sys) A _ fun _ _ => ?_
  simp only [runROMExtractedConservation, detCommitmentBindingReduction, pmf_norm]
  conv_lhs =>
    arg 1
    arg 1
    dsimp only [detScheme]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  have heager (invTable : Target → Option Preimage) :
      (ProbOracleComp.runWith
        (romExtractedIssuerHandler com (detScheme sys) (pk, (sk, invTable))) (A pk) ([], [])).map
        (fun (_, _, accepted) => accepted) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun y => PMF.pure (invTable y))
        (detBindingProg com sys pk A) := by
    rw [← OracleComp.evalWith_eq_interpret]
    simp only [detBindingProg, runWith_norm, pmf_norm]
    congr 2
    funext q ⟨cache, accepted⟩
    rcases q with req | m
    · rcases req with ir | sr <;>
        dsimp only [detBindingProgHandler, romExtractedIssuerHandler] <;>
        simp only [detScheme, interp_norm] <;>
        dsimp only [StateT.run]
      · split_ifs
        · simp only [runWith_norm, pmf_norm, eval_lookupOrSampleTarget]
          rfl
        · simp only [runWith_norm, pmf_norm]
      · split_ifs
        · simp only [runWith_norm, pmf_norm, eval_lookupOrSampleTarget]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, c₁⟩ _ => ?_
          split_ifs
          · simp only [runWith_norm, pmf_norm, eval_lookupOrSampleTarget]
            rfl
          · simp only [runWith_norm, pmf_norm]
        · simp only [runWith_norm, pmf_norm]
    · simp only [detBindingProgHandler, romExtractedIssuerHandler, StateT.run,
        runWith_norm, pmf_norm, eval_lookupOrSampleTarget]
  have h2 := congrArg (PMF.map (romFindBindingCollision com))
    ((PMF.bind_congr_on_support _ _ _ fun invTable _ => heager invTable).trans
      (RandomOracle.interpret_prob_eq_memoize
        (fun y => ProbComp.eval (sys.invert sk y)) (detBindingProg com sys pk A)))
  simp only [PMF.map, pmf_norm] at h2 ⊢
  rw [h2, ProbOracleComp.eval_runState]
  congr 2
  funext y invCache
  cases hlu : invCache.lookup y with
  | some _ => simp [memoize_of_some _ _ _ _ hlu, pmf_norm]
  | none => simp only [memoize_of_none _ _ _ hlu, pmf_norm]

/-- Stateful `ProbComp` handler for `saltedCommitmentBindingReduction`: simulates
`romExtractedIssuerHandler` for `saltedScheme sys Salt` directly in `ProbComp`. -/
@[expose] noncomputable def saltedBindingHandler
    {Salt Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Salt] [DecidableEq Target]
    [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (keys : PK × SK) :
    (q : Request Nullifier Context Opening Commitment (Salt × Option Preimage) ⊕
        ((Commitment × ℕ) × Salt)) →
      StateT
        (List (((Commitment × ℕ) × Salt) × Target) ×
          List (Request Nullifier Context Opening Commitment (Salt × Option Preimage)))
        ProbComp
        (((fun _ : Request Nullifier Context Opening Commitment (Salt × Option Preimage) =>
            Option (Salt × Option Preimage)) ⊕ₒ
          (fun _ : (Commitment × ℕ) × Salt => Target)) q)
  | .inl (.issue ir) => fun (cache, accepted) =>
      if decide (com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let s ← ProbComp.uniform Salt
        let (y, cache') ← lookupOrSampleTarget ((ir.commitment, 0), s) cache
        let xOpt ← sys.invert keys.2 y
        return (some (s, xOpt), (cache', accepted ++ [.issue ir]))
      else
        return (none, (cache, accepted))
  | .inl (.spend sr) => fun (cache, accepted) =>
      if decide (com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let tgt := AnonymousToken.Credit.target com Prod.mk sr.inputNote sr.oldOpening
        let (y₁, cache₁) ← lookupOrSampleTarget (tgt, sr.signature.1) cache
        if sys.check keys.1 y₁ sr.signature.2 then do
          let s ← ProbComp.uniform Salt
          let (y₂, cache₂) ← lookupOrSampleTarget ((sr.changeCommitment, sr.refund), s) cache₁
          let xOpt ← sys.invert keys.2 y₂
          return (some (s, xOpt), (cache₂, accepted ++ [.spend sr]))
        else
          return (none, (cache₁, accepted))
      else
        return (none, (cache, accepted))
  | .inr ms => fun (cache, accepted) => do
      let (y, cache') ← lookupOrSampleTarget ms cache
      return (y, (cache', accepted))

/-- Explicit `ProbComp` commitment-binding reduction for `saltedScheme sys Salt`: simulates the
lazy-ROM extracted issuer directly in `ProbComp` and returns `romFindBindingCollision com accepted`.
-/
@[expose] noncomputable def saltedCommitmentBindingReduction
    {K Salt Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Salt] [DecidableEq Target]
    [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK
      (Salt × Option Preimage) ((Commitment × ℕ) × Salt) Target) :
    K → ProbComp
      (Crypto.Commitment.BindingCollision (Nullifier × Context × ℕ) Commitment Opening) :=
  fun _ => do
    let keys ← sys.keyGen
    let (_, _, accepted) ← ((A keys.1).runState (saltedBindingHandler com sys keys)).run ([], [])
    return romFindBindingCollision com accepted

/-- Exact law equality between `romBindingExperiment` for `saltedScheme sys Salt` and
`CS.bindingExperiment (saltedCommitmentBindingReduction com sys A)`. -/
theorem romBindingExperiment_saltedScheme_eq
    {K Salt Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Salt] [DecidableEq Target]
    [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK
      (Salt × Option Preimage) ((Commitment × ℕ) × Salt) Target) :
    romBindingExperiment com CS (saltedScheme (M := Commitment × ℕ) sys Salt) A =
      ProbComp.eval
        (CS.bindingExperiment (saltedCommitmentBindingReduction (Salt := Salt) com sys A)) := by
  refine romBindingExperiment_eq_of_collision_map com CS (saltedScheme sys Salt) A _ fun _ _ => ?_
  simp only [runROMExtractedConservation, saltedCommitmentBindingReduction, saltedScheme,
    ProbOracleComp.eval_runState, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  congr 2
  funext q ⟨cache, accepted⟩
  have hsign_eq (m : Commitment × ℕ) (c : List (((Commitment × ℕ) × Salt) × Target))
      (req : Request Nullifier Context Opening Commitment (Salt × Option Preimage)) :
      ((PMF.uniformOfFintype Salt).bind fun s =>
        (PMF.pi fun y => ProbComp.eval (sys.invert sk y)).bind fun f =>
          ((ROMSignature.oracle Target (m, s)).run c).bind fun x =>
            PMF.pure (some (s, f x.1), x.2, accepted ++ [req])) =
      (PMF.uniformOfFintype Salt).bind fun s =>
        ((ROMSignature.oracle Target (m, s)).run c).bind fun x =>
          (ProbComp.eval (sys.invert sk x.1)).bind fun xOpt =>
            PMF.pure (some (s, xOpt), x.2, accepted ++ [req]) := by
    pmf_swap with s x
    rw [← PMF.pi_map_eval (fun y => ProbComp.eval (sys.invert sk y)) x.1, PMF.bind_map]
    rfl
  rcases q with (ir | sr) | ms <;>
    dsimp only [romExtractedIssuerHandler, saltedBindingHandler]
  · split_ifs
    · simp only [interp_norm, StateT.run_bind, StateT.run_pure, pmf_norm,
        ProbComp.eval_uniform, eval_lookupOrSampleTarget]
      exact hsign_eq (ir.commitment, 0) cache (.issue ir)
    · simp only [pmf_norm]
  · split_ifs
    · simp only [interp_norm, StateT.run_bind, StateT.run_pure, pmf_norm,
        eval_lookupOrSampleTarget]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, c₁⟩ _ => ?_
      split_ifs
      · simp only [pmf_norm, ProbComp.eval_uniform, eval_lookupOrSampleTarget]
        exact hsign_eq (sr.changeCommitment, sr.refund) c₁ (.spend sr)
      · simp only [pmf_norm]
    · simp only [pmf_norm]
  · simp only [pmf_norm, eval_lookupOrSampleTarget]

/-- **End-to-end extracted+ROM credit conservation for deterministic unsalted hash-and-sign
(`detScheme sys`)**, original to this library: combines
`romExtractedConservationExperiment_succProbability_le` with `detRomWorldEufCma_succProbability_le`
and `detCommitmentBindingReduction` for any `TrapdoorPreimageSystem` (including `idealUOVSystem`)
and keyless commitment scheme `CS`, substituting `q_S ↦ q_R` and `q_H ↦ q_H + q_R` to obtain loss
`(q_H + q_R + 1)` on `INV + PS_1`, `(q_H + 2 * q_R)`-query `PS` advantage,
`(q_R + (q_H + q_R)).choose 2 / |Target|` birthday slack, and `CS` binding error. -/
theorem romExtractedConservationExperiment_detScheme_succProbability_le
    {K Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Target] [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hverify : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK (Option Preimage)
      (Commitment × ℕ) Target)
    {q_R q_H : ℕ} (hA : ROMExtractedCallBounded A q_R q_H) :
    Game.succProbability (romExtractedConservationExperiment com (detScheme sys) A) ≤
      (q_H + q_R + 1 : ℝ≥0) *
        (Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (detInverter sys (q_H + q_R) (romTargetForger com (detScheme sys) A))) +
        Experiment.advantage
          (psExperimentReal sys
            (detPSOneDistinguisher sys (q_H + q_R) (romTargetForger com (detScheme sys) A)))
          (psExperimentSim sys
            (detPSOneDistinguisher sys (q_H + q_R) (romTargetForger com (detScheme sys) A)))) +
      Experiment.advantage
        (psExperimentReal sys (detPSDistinguisher sys (romTargetForger com (detScheme sys) A)))
        (psExperimentSim sys (detPSDistinguisher sys (romTargetForger com (detScheme sys) A))) +
      ((q_R + (q_H + q_R)).choose 2 : ℝ≥0) * (Fintype.card Target : ℝ≥0)⁻¹ +
      Experiment.succProbability
        (CS.bindingExperiment (detCommitmentBindingReduction com sys A)) := by
  have hcb : ProbForgerCallBounded (romTargetForger com (detScheme sys) A) q_R (q_H + q_R) := by
    simpa [mul_one] using
      romTargetForger_callBounded com (detScheme sys) A hA (detScheme_verify_isQueryBounded sys)
  have hcons := romExtractedConservationExperiment_succProbability_le com CS hverify
    (detScheme sys) A
  have heuf := detRomWorldEufCma_succProbability_le sys (romTargetForger com (detScheme sys) A) hcb
  push_cast at heuf
  rw [romBindingExperiment_detScheme_eq com CS sys A] at hcons
  exact hcons.trans (add_le_add heuf le_rfl)

/-- **End-to-end extracted+ROM credit conservation for salted hash-and-sign
(`saltedScheme sys Salt`)**, original to this library: combines
`romExtractedConservationExperiment_succProbability_le` with
`saltedRomWorldEufCma_succProbability_le` and `saltedCommitmentBindingReduction` for any
`TrapdoorPreimageSystem` (including `idealUOVSystem`) and keyless commitment scheme `CS`,
substituting `q_S ↦ q_R` and `q_H ↦ q_H + q_R` to obtain `(q_H + q_R + 1)` `INV` loss, `q_R`-query
`PS` advantage, `(q_R * (q_H + q_R) + q_R.choose 2) / |Salt|` salt-collision slack, and `CS`
binding error. -/
theorem romExtractedConservationExperiment_saltedScheme_succProbability_le
    {K Salt Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Salt] [DecidableEq Target]
    [Fintype Salt] [Inhabited Salt]
    [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hverify : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK
      (Salt × Option Preimage) ((Commitment × ℕ) × Salt) Target)
    {q_R q_H : ℕ} (hA : ROMExtractedCallBounded A q_R q_H) :
    Game.succProbability
        (romExtractedConservationExperiment com (saltedScheme sys Salt) A) ≤
      (q_H + q_R + 1 : ℝ≥0) *
        Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (saltedInverter (Salt := Salt) sys (q_H + q_R)
              (romTargetForger com (saltedScheme sys Salt) A))) +
      Experiment.advantage
        (psExperimentReal sys
          (saltedPSDistinguisher (Salt := Salt) sys
            (romTargetForger com (saltedScheme sys Salt) A)))
        (psExperimentSim sys
          (saltedPSDistinguisher (Salt := Salt) sys
            (romTargetForger com (saltedScheme sys Salt) A))) +
      ((q_R * (q_H + q_R) + q_R.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ +
      Experiment.succProbability
        (CS.bindingExperiment (saltedCommitmentBindingReduction (Salt := Salt) com sys A)) := by
  have hcb :
      ProbForgerCallBounded
        (romTargetForger com (saltedScheme sys Salt) A) q_R (q_H + q_R) := by
    simpa [mul_one] using
      romTargetForger_callBounded com (saltedScheme sys Salt) A hA
        (saltedScheme_verify_isQueryBounded (Salt := Salt) sys)
  have hcons := romExtractedConservationExperiment_succProbability_le com CS hverify
    (saltedScheme sys Salt) A
  have heuf := saltedRomWorldEufCma_succProbability_le (Salt := Salt) sys
    (romTargetForger com (saltedScheme sys Salt) A) hcb
  rw [Nat.cast_add (m := q_H) (n := q_R)] at heuf
  rw [romBindingExperiment_saltedScheme_eq (Salt := Salt) com CS sys A] at hcons
  exact hcons.trans (add_le_add heuf le_rfl)

end ROMConservation

end Cslib.Crypto.UOV.HashAndSign
