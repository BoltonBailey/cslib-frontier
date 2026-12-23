/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.Run

/-!
# Protocol types and multi-instance ZK games for VOLE-ACT unlinkability

This module defines the core protocol objects underlying the finite query-bounded
malicious-issuer unlinkability formalization for VOLE-ACT (`[VOLEACT2026]`, Protocol
Specification / Initial Issuance `#issuance` and Spending `#spending`):

* deterministic-evaluation opening commitments (`OpeningCommitment`),
* note messages (`CommitMsg`, `CommitMsg.bumpBal`),
* issuance and spend proof statements, witnesses, and the `(V1)`–`(V4)` validity relation
  (`IssueStmt`, `IssueWit`, `SpendStmt`, `SpendWit`, `ProofStatement`, `ProofWitness`,
  `ProofQuery`, `ProofSpec`, `validStatement`), and
* the prover/simulator interface and multi-instance zero-knowledge distinguishing games
  (`ProverSystem`, `realProofOracle`, `simProofOracle`, `multiProofZKRealGame`,
  `multiProofZKSimGame`).

## Main definitions

* `OpeningCommitment`: deterministic-evaluation opening commitment.
* `CommitMsg`, `CommitMsg.bumpBal`: committed note message and balance-increment helper.
* `IssueStmt`, `IssueWit`, `SpendStmt`, `SpendWit`, `ProofStatement`, `ProofWitness`,
  `ProofQuery`, `ProofSpec`, `validStatement`: issuance/spend statement-witness relation enforcing
  `(V1)`–`(V4)` and issuance range `0 < T < bound`.
* `ProverSystem`, `realProofOracle`, `simProofOracle`, `multiProofZKRealGame`,
  `multiProofZKSimGame`: real and simulated multi-instance ZK proof oracles and games.

## Main results

* `CommitMsg.bumpBal_ne`: incrementing `bal` always yields a distinct message.

## Implementation notes

`CommitMsg.bumpBal`, `validStatement`, `realProofOracle`, `simProofOracle`,
`multiProofZKRealGame`, and `multiProofZKSimGame` are marked `@[expose]` so sibling submodules and
downstream certified word-level equivalence proofs (in `UnlinkabilityPolyTime`) can unfold them
directly without `import all`.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Initial Issuance (`#issuance`) and Spending
  (`#spending`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability

section OpeningCommitments

/-- A commitment scheme whose evaluation algorithm `eval ck m r` is a deterministic function of
the commitment key, message, and sampled opening randomness `r ← openSample`. -/
structure OpeningCommitment (CommitKey Message Commitment Opening : Type) where
  /-- Key generation algorithm outputting a public commitment key. -/
  keyGen : ProbComp CommitKey
  /-- Opening-randomness sampler. -/
  openSample : ProbComp Opening
  /-- Deterministic commitment evaluation from key, message, and opening. -/
  eval : CommitKey → Message → Opening → Commitment

end OpeningCommitments

section StatementsAndWitnesses

/-- Message committed inside a VOLE-ACT note commitment `Com(nf, ctx, t, r)`. -/
structure CommitMsg (Nullifier Context : Type) where
  /-- Note nullifier `nf`. -/
  nf : Nullifier
  /-- Issuance context `ctx`. -/
  ctx : Context
  /-- Note credit balance `t`. -/
  bal : ℕ
  deriving DecidableEq

/-- Distinct message obtained by incrementing the note balance by `1`, used in binding
reductions where two distinct messages must be committed to check collisions. -/
@[expose] def CommitMsg.bumpBal {Nullifier Context : Type} (m : CommitMsg Nullifier Context) :
    CommitMsg Nullifier Context :=
  ⟨m.nf, m.ctx, m.bal + 1⟩

/-- `CommitMsg.bumpBal` is always distinct from the original message. -/
theorem CommitMsg.bumpBal_ne {Nullifier Context : Type} (m : CommitMsg Nullifier Context) :
    m.bumpBal ≠ m :=
  fun h => Nat.succ_ne_self m.bal (congrArg CommitMsg.bal h)

instance {Nullifier Context : Type} [Nonempty Nullifier] [Nonempty Context] :
    Nontrivial (CommitMsg Nullifier Context) :=
  let ⟨nf⟩ := ‹Nonempty Nullifier›
  let ⟨ctx⟩ := ‹Nonempty Context›
  ⟨⟨⟨nf, ctx, 0⟩, ⟨nf, ctx, 1⟩, (CommitMsg.bumpBal_ne ⟨nf, ctx, 0⟩).symm⟩⟩

/-- Public statement for a VOLE-ACT initial issuance proof ([VOLEACT2026], `#issuance`). -/
structure IssueStmt (C Context : Type) where
  /-- Issuance context `ctx`. -/
  ctx : Context
  /-- Token commitment `c`. -/
  c : C
  /-- Agreed initial balance `T`. -/
  t : ℕ
  deriving DecidableEq

/-- Secret witness for initial issuance `(nf, r)` ([VOLEACT2026], `#issuance`). -/
structure IssueWit (Nullifier O : Type) where
  /-- Note nullifier `nf`. -/
  nf : Nullifier
  /-- Commitment opening randomness `r`. -/
  r : O

/-- Public statement for a VOLE-ACT spend proof ([VOLEACT2026], `#spending`). -/
structure SpendStmt (PK C Context Nullifier : Type) where
  /-- Issuer verification key `pk`. -/
  pk : PK
  /-- Context `ctx`. -/
  ctx : Context
  /-- Revealed nullifier `nf` of the spent token. -/
  nf : Nullifier
  /-- Public debit amount `d`. -/
  d : ℕ
  /-- Change token commitment `c'`. -/
  cPrime : C
  deriving DecidableEq

/-- Secret witness for spending `(t, r, x, s, nf', t', r')` ([VOLEACT2026], `#spending`). -/
structure SpendWit (O Sig Nullifier : Type) where
  /-- Input token balance `t`. -/
  t : ℕ
  /-- Input commitment opening `r`. -/
  r : O
  /-- Input prior refund `x` (`0` after initial issuance). -/
  x : ℕ
  /-- Issuer signature `s` on `Tag(Com(nf, ctx, t, r), x)`. -/
  s : Sig
  /-- Fresh change nullifier `nf'`. -/
  nfPrime : Nullifier
  /-- Updated change balance `t'`. -/
  tPrime : ℕ
  /-- Change commitment opening `r'`. -/
  rPrime : O

/-- Combined proof statement for either initial issuance or spending. -/
inductive ProofStatement (PK C Context Nullifier : Type) where
  /-- Initial issuance statement. -/
  | issue (st : IssueStmt C Context)
  /-- Spend statement. -/
  | spend (st : SpendStmt PK C Context Nullifier)

/-- Combined proof witness for either initial issuance or spending. -/
inductive ProofWitness (O Sig Nullifier : Type) where
  /-- Initial issuance witness. -/
  | issue (w : IssueWit Nullifier O)
  /-- Spend witness. -/
  | spend (w : SpendWit O Sig Nullifier)

/-- Query passed to the multi-instance ZK proof oracle. -/
structure ProofQuery (PK C Context Nullifier O Sig : Type) where
  /-- Public proof statement. -/
  stmt : ProofStatement PK C Context Nullifier
  /-- Prover's private witness. -/
  wit : ProofWitness O Sig Nullifier

/-- Oracle specification returning `some π` on valid statements and `none` otherwise. -/
abbrev ProofSpec (PK C Context Nullifier O Sig Proof : Type) :
    OracleSpec (ProofQuery PK C Context Nullifier O Sig) :=
  fun _ => Option Proof

/-- Boolean statement-witness relation enforcing `(V1)`–`(V4)` and issuance range `0 < T < bound`
([VOLEACT2026], `#issuance` and `#spending`). -/
@[expose] def validStatement {CommitKey PK C Context Nullifier O Sig Target SK : Type}
    [DecidableEq C]
    (Com : OpeningCommitment CommitKey (CommitMsg Nullifier Context) C O)
    (tag : C → ℕ → Target) (S : Signature.Scheme PK SK Target Sig) (bound : ℕ)
    (ck : CommitKey) :
    ProofStatement PK C Context Nullifier → ProofWitness O Sig Nullifier → Bool
  | .issue st, .issue w =>
    decide (0 < st.t ∧ st.t < bound ∧ Com.eval ck ⟨w.nf, st.ctx, st.t⟩ w.r = st.c)
  | .spend st, .spend w =>
    let oldCom := Com.eval ck ⟨st.nf, st.ctx, w.t⟩ w.r
    let newCom := Com.eval ck ⟨w.nfPrime, st.ctx, w.tPrime⟩ w.rPrime
    S.verify st.pk (tag oldCom w.x) w.s &&
      decide (newCom = st.cPrime ∧ st.d ≤ w.t + w.x ∧ w.tPrime = w.t + w.x - st.d ∧
        w.t < bound ∧ w.x < bound ∧ w.tPrime < bound ∧ st.d < bound)
  | _, _ => false

/-- Prover and simulator pair for the VOLE-ACT issuance/spend ZK proof system. -/
structure ProverSystem (CommitKey PK C Context Nullifier O Sig Proof : Type) where
  /-- Real prover algorithm taking commitment key, statement, and witness. -/
  prove : CommitKey → ProofStatement PK C Context Nullifier →
    ProofWitness O Sig Nullifier → ProbComp Proof
  /-- Zero-knowledge simulator taking only commitment key and public statement. -/
  simulate : CommitKey → ProofStatement PK C Context Nullifier → ProbComp Proof

end StatementsAndWitnesses

section MultiZK

variable {CommitKey PK C Context Nullifier O Sig Target SK Proof : Type}
variable [DecidableEq C]
variable (Com : OpeningCommitment CommitKey (CommitMsg Nullifier Context) C O)
variable (tag : C → ℕ → Target) (S : Signature.Scheme PK SK Target Sig) (bound : ℕ)
variable (sys : ProverSystem CommitKey PK C Context Nullifier O Sig Proof)

/-- Real multi-instance ZK oracle returning `none` when `validStatement = false` and running
`sys.prove` otherwise. -/
@[expose] def realProofOracle (ck : CommitKey)
    (q : ProofQuery PK C Context Nullifier O Sig) : ProbComp (Option Proof) :=
  if validStatement Com tag S bound ck q.stmt q.wit then
    some <$> sys.prove ck q.stmt q.wit
  else
    pure none

/-- Simulated multi-instance ZK oracle returning `none` when `validStatement = false` and running
`sys.simulate` on the statement alone otherwise. -/
@[expose] def simProofOracle (ck : CommitKey)
    (q : ProofQuery PK C Context Nullifier O Sig) : ProbComp (Option Proof) :=
  if validStatement Com tag S bound ck q.stmt q.wit then
    some <$> sys.simulate ck q.stmt
  else
    pure none

/-- Real multi-instance ZK distinguishing game. -/
@[expose] noncomputable def multiProofZKRealGame
    (dist : CommitKey → ProbOracleComp (ProofSpec PK C Context Nullifier O Sig Proof) Bool) :
    Game :=
  ProbComp.eval do
    let ck ← Com.keyGen
    (dist ck).run (realProofOracle Com tag S bound sys ck)

/-- Simulated multi-instance ZK distinguishing game. -/
@[expose] noncomputable def multiProofZKSimGame
    (dist : CommitKey → ProbOracleComp (ProofSpec PK C Context Nullifier O Sig Proof) Bool) :
    Game :=
  ProbComp.eval do
    let ck ← Com.keyGen
    (dist ck).run (simProofOracle Com tag S bound sys ck)

end MultiZK

end Cslib.Crypto.AnonymousToken.Unlinkability
