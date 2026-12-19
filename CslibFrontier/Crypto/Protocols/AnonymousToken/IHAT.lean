/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Abstract syntax and game-based security for Issuer-Hiding Anonymous Tokens (IHAT)

This module defines a scheme-agnostic syntax for 1-RTT, multishow, unbounded-anchor-set
Issuer-Hiding Anonymous Tokens (`IHAT.Types`, `IHAT.Scheme`) together with modular correctness
predicates and three game-based security and privacy experiments built on
`Cslib.Crypto.Experiment` and `Cslib.ProbOracleComp.runState`:

* **Modular correctness (`Scheme.IssueCorrect`, `Scheme.RedeemCorrect`, `Scheme.Correct`,
  `Scheme.NullifierDeterministic`)**: decomposes end-to-end correctness into issuance and
  redemption phases connected via `Scheme.HonestIssue`, over bundled public redemption parameters
  `RedeemParams`.
* **Multishow one-more unforgeability (`omufExperiment`, `OneMoreUnforgeable`)**: across `N`
  honest Anchors, a corrupt-Client adversary wins if it produces `m` redemptions verifying with
  pairwise distinct nullifiers under an honest Anchor Set `A*`, contexts `(ctxIss*, ctxRed*)`, and
  show limit `M* ≥ 1` such that `m > M* * ∑_{k ∈ A*} q_iss[k, ctxIss*]`.
* **Redemption challenge binding (`chalBindExperiment`, `ChallengeBinding`)**: even with access to
  its own Anchor issuance oracle (colluding Clients), a network adversary cannot produce an
  accepting redemption reusing an honest Client's nullifier under any `RedeemParams` configuration
  (comparing `anchors` up to `List.Perm`) that the honest Client never redeemed.
* **Unified unlinkability and issuer-hiding (`unlinkExperiment`, `Unlinkable`)**: a malicious
  Anchor/Moderator adversary chooses all Anchor keys, answers all issuance requests, and adaptively
  queries normal and left-or-right challenge redemptions across arbitrary Clients, Anchor Sets,
  redemption contexts, and show indices.

Single-issuer, single-show anonymous tokens (such as `VOLE-AT`) correspond to the restriction
`|anchors| = 1`, `maxShows = 1`, `showIndex = 0`. These definitions are original abstract game
specifications for the MOLE protocol family (tracked under #7068); concrete reductions from
`VOLE-IHAT` to VOLEitH zero-knowledge, commitment binding, and UOV/one-more-UOV remain open.

## Main definitions

* `Cslib.Crypto.AnonymousToken.IHAT.Scheme.MultishowCorrect`: correctness across distinct show
  indices; the first concrete multishow proof is tracked in [#17934](https://github.com/cslib-community/cslib-frontier/issues/17934).
* `Cslib.Crypto.AnonymousToken.IHAT.Types`, `Cslib.Crypto.AnonymousToken.IHAT.KeyPair`,
  `Cslib.Crypto.AnonymousToken.IHAT.RedeemParams`, `Cslib.Crypto.AnonymousToken.IHAT.Scheme`:
  bundled carrier types, public redemption parameters, and abstract 6-operation IHAT syntax.
* `Cslib.Crypto.AnonymousToken.IHAT.Scheme.HonestIssue`,
  `Cslib.Crypto.AnonymousToken.IHAT.Scheme.IssueCorrect`,
  `Cslib.Crypto.AnonymousToken.IHAT.Scheme.RedeemCorrect`,
  `Cslib.Crypto.AnonymousToken.IHAT.Scheme.Correct`,
  `Cslib.Crypto.AnonymousToken.IHAT.Scheme.NullifierDeterministic`: modular correctness and
  nullifier determinism.
* `Cslib.Crypto.AnonymousToken.IHAT.omufExperiment`,
  `Cslib.Crypto.AnonymousToken.IHAT.OneMoreUnforgeable`: multishow one-more unforgeability game.
* `Cslib.Crypto.AnonymousToken.IHAT.chalBindExperiment`,
  `Cslib.Crypto.AnonymousToken.IHAT.ChallengeBinding`: redemption challenge-binding game.
* `Cslib.Crypto.AnonymousToken.IHAT.unlinkExperiment`,
  `Cslib.Crypto.AnonymousToken.IHAT.Unlinkable`: unified malicious-Anchor/Moderator unlinkability
  and issuer-hiding game.

## Main results

* `Cslib.Crypto.AnonymousToken.IHAT.Scheme.Correct.honestRedeem_verifies`: composing
  `IssueCorrect` and `RedeemCorrect` yields end-to-end verification for any honest execution.
* `Cslib.Crypto.AnonymousToken.IHAT.omufState_issuedLog_length_le`: a `q`-query-bounded OMUF
  adversary records at most `q` successful issuances in its final oracle state.
* `Cslib.Crypto.AnonymousToken.IHAT.succProbability_omufExperiment_eq_zero_of_no_verify`: if
  redemption verification never accepts, the OMUF success probability is zero.
* `Cslib.Crypto.AnonymousToken.IHAT.chalBindState_logged_validAnchorSet`: every honest redemption
  logged by `chalBindOracle` carries a valid (non-empty, duplicate-free) Anchor Set.
* `Cslib.Crypto.AnonymousToken.IHAT.RedeemDistIndep.nullifier_eq`: a nullifier-deterministic scheme
  whose request law ignores the token and show index gives all accepted redemptions under the same
  `RedeemParams` one nullifier.

No unlinkability theorem for a working multishow scheme is proved in this module.
`Cslib.Crypto.AnonymousToken.IHAT.advantage_unlinkExperiment_eq_zero_of_redeemDistIndep` is only a
check of `unlinkExperiment` on schemes with such a constant request law, and those cannot give two
shows under the same `RedeemParams` different nullifiers.

## Implementation notes

* Carrier types are bundled into `Types : Type 1`, while `Scheme (T : Types)` lives in `Type 0`.
  Separating carrier types from algorithms avoids repeating 10 positional type parameters on every
  declaration while letting hybrid or modified schemes over the same `T : Types` share identical
  adversary and oracle types. Define concrete `Types` instances with `abbrev` so typeclass search
  reduces carrier projections transparently.
* Public redemption inputs `(anchors, ctxIss, ctxRed, chal, maxShows)` are bundled into
  `RedeemParams T` so `redeemReq`, `verifyRedeem`, `ChalBindEntry`, and `ChalBindOutput` cannot
  accidentally transpose `ctxIss`/`ctxRed` or `showIndex`/`maxShows`.

## References

* [*VOLE-IHAT*][VOLEIHAT2026], Protocol / Issuance and Redemption (`#redemption`).
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.IHAT

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Abstract syntax -/

/-- Carrier types for an IHAT scheme, bundled separately from algorithms so hybrid schemes over the
same wire interface share identical oracle and adversary types. -/
structure Types : Type 1 where
  /-- Public Anchor key included in Moderator Anchor Sets. -/
  PK : Type
  /-- Secret Anchor signing key used during issuance. -/
  SK : Type
  /-- Issuance or redemption context (for example, epoch or Moderator domain). -/
  Context : Type
  /-- Per-redemption challenge bound into the proof. -/
  Challenge : Type
  /-- Deterministic per-`(token, ctxIss, ctxRed, showIndex)` nullifier. -/
  Nullifier : Type
  /-- Client's one-shot issuance state awaiting an Anchor response. -/
  PendingToken : Type
  /-- Immutable, reusable finalized client token. -/
  Token : Type
  /-- Blinded issuance request sent from Client to Anchor. -/
  IssueRequest : Type
  /-- Signed issuance response returned by an Anchor. -/
  IssueResponse : Type
  /-- Redemption proof submitted to a Moderator / verifier. -/
  RedeemRequest : Type

/-- An Anchor key pair consisting of a public verification key and a secret signing key. -/
structure KeyPair (PK SK : Type) where
  /-- Public Anchor key included in Moderator Anchor Sets. -/
  pk : PK
  /-- Secret Anchor signing key used during issuance. -/
  sk : SK
  deriving DecidableEq

/-- A non-empty, duplicate-free Anchor Set. -/
def validAnchorSet {PK : Type} [DecidableEq PK] (anchors : List PK) : Bool :=
  !anchors.isEmpty && decide anchors.Nodup

/-- Public redemption parameters shared between `redeemReq` and `verifyRedeem`. -/
structure RedeemParams (T : Types) where
  /-- Moderator Anchor Set against which the token is redeemed (represented as a duplicate-free
  list; `chalBindAccept` compares Anchor Sets up to `List.Perm`). -/
  anchors : List T.PK
  /-- Issuance context under which the token was issued. -/
  ctxIss : T.Context
  /-- Redemption context separating Moderators or actions. -/
  ctxRed : T.Context
  /-- Per-redemption challenge bound into the redemption proof. -/
  chal : T.Challenge
  /-- Per-context show limit `M ≥ 1`. -/
  maxShows : ℕ

instance {T : Types} [DecidableEq T.PK] [DecidableEq T.Context] [DecidableEq T.Challenge] :
    DecidableEq (RedeemParams T) := fun p₁ p₂ =>
  match p₁, p₂ with
  | ⟨a₁, ci₁, cr₁, ch₁, m₁⟩, ⟨a₂, ci₂, cr₂, ch₂, m₂⟩ =>
    if h : a₁ = a₂ ∧ ci₁ = ci₂ ∧ cr₁ = cr₂ ∧ ch₁ = ch₂ ∧ m₁ = m₂ then
      isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl)
    else
      isFalse (by rintro ⟨⟩; exact h ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- Validity predicate for redeeming a token issued by `pk` under `ctxIss` with public parameters
`params` at `showIndex`. -/
structure RedeemParams.Valid {T : Types} [DecidableEq T.PK]
    (params : RedeemParams T) (pk : T.PK) (ctxIss : T.Context) (showIndex : ℕ) : Prop where
  /-- The Anchor Set is non-empty and duplicate-free. -/
  validAnchors : validAnchorSet params.anchors = true
  /-- The token's issuing Anchor appears in `params.anchors`. -/
  issuer_mem : pk ∈ params.anchors
  /-- The redemption parameters match the token's issuance context. -/
  ctxIss_eq : params.ctxIss = ctxIss
  /-- The show index lies strictly below the show limit `maxShows`. -/
  showIndex_lt : showIndex < params.maxShows

/-- Abstract 1-RTT, multishow, unbounded-anchor-set IHAT scheme over carrier types `T`. -/
structure Scheme (T : Types) where
  /-- Generate an Anchor key pair. -/
  keyGen : ProbComp (KeyPair T.PK T.SK)
  /-- Client generates a one-shot issuance state and blinded request for `ctxIss`. -/
  issueReq : T.Context → ProbComp (T.PendingToken × T.IssueRequest)
  /-- Stateless Anchor signs a valid issuance request under `ctxIss`. -/
  issueResp : T.SK → T.IssueRequest → T.Context → ProbComp (Option T.IssueResponse)
  /-- Client verifies the Anchor response and produces an immutable, reusable token. -/
  finalizeIssue : T.PendingToken → T.PK → T.Context → T.IssueResponse → Option T.Token
  /-- Client proves possession of `tok` under `params` at `showIndex < params.maxShows`. -/
  redeemReq : T.Token → RedeemParams T → ℕ → ProbComp (Option T.RedeemRequest)
  /-- Public verification of a redemption request returning its nullifier on acceptance. -/
  verifyRedeem : RedeemParams T → T.RedeemRequest → Option T.Nullifier

/-! ### Modular correctness and nullifier determinism -/

namespace Scheme

variable {T : Types}

/-- `S.HonestIssue kp ctxIss tok` witnesses that `tok` can be produced by an honest issuance run
under Anchor key pair `kp` and issuance context `ctxIss`. -/
inductive HonestIssue (S : Scheme T) :
    KeyPair T.PK T.SK → T.Context → T.Token → Prop where
  | intro {kp : KeyPair T.PK T.SK} {ctxIss : T.Context}
      {pending : T.PendingToken} {req : T.IssueRequest} {resp : T.IssueResponse} {tok : T.Token}
      (hkey : kp ∈ (ProbComp.eval S.keyGen).support)
      (hreq : (pending, req) ∈ (ProbComp.eval (S.issueReq ctxIss)).support)
      (hresp : some resp ∈ (ProbComp.eval (S.issueResp kp.sk req ctxIss)).support)
      (hfin : S.finalizeIssue pending kp.pk ctxIss resp = some tok) :
      HonestIssue S kp ctxIss tok

/-- Issuance-phase correctness: every honest Anchor response and client finalization succeeds. -/
structure IssueCorrect (S : Scheme T) : Prop where
  /-- `issueResp` never rejects an honestly generated request under an honest key pair. -/
  issueResp_isSome :
    ∀ {kp ctxIss pending req resp?},
      kp ∈ (ProbComp.eval S.keyGen).support →
      (pending, req) ∈ (ProbComp.eval (S.issueReq ctxIss)).support →
      resp? ∈ (ProbComp.eval (S.issueResp kp.sk req ctxIss)).support →
      ∃ resp, resp? = some resp
  /-- `finalizeIssue` accepts every honest issuance response. -/
  finalizeIssue_isSome :
    ∀ {kp ctxIss pending req resp},
      kp ∈ (ProbComp.eval S.keyGen).support →
      (pending, req) ∈ (ProbComp.eval (S.issueReq ctxIss)).support →
      some resp ∈ (ProbComp.eval (S.issueResp kp.sk req ctxIss)).support →
      ∃ tok, S.finalizeIssue pending kp.pk ctxIss resp = some tok

/-- Redemption-phase correctness: any honestly issued token redeems and verifies under any valid
`RedeemParams` and show index. -/
structure RedeemCorrect [DecidableEq T.PK] (S : Scheme T) : Prop where
  /-- `redeemReq` succeeds for every honestly issued token and valid redemption parameters. -/
  redeemReq_isSome :
    ∀ {kp ctxIss tok params showIndex rreq?},
      S.HonestIssue kp ctxIss tok →
      params.Valid kp.pk ctxIss showIndex →
      rreq? ∈ (ProbComp.eval (S.redeemReq tok params showIndex)).support →
      ∃ rreq, rreq? = some rreq
  /-- `verifyRedeem` accepts every redemption proof generated by `redeemReq`. -/
  verifyRedeem_isSome :
    ∀ {kp ctxIss tok params showIndex rreq},
      S.HonestIssue kp ctxIss tok →
      params.Valid kp.pk ctxIss showIndex →
      some rreq ∈ (ProbComp.eval (S.redeemReq tok params showIndex)).support →
      ∃ nf, S.verifyRedeem params rreq = some nf

/-- Local IHAT correctness, prior to checking the replay database. See `MultishowCorrect`
for distinct-index collisions. -/
structure Correct [DecidableEq T.PK] (S : Scheme T) : Prop
    extends IssueCorrect S, RedeemCorrect S

/-- Composing `IssueCorrect` and `RedeemCorrect` gives end-to-end verification along any supported
honest issuance and redemption trace. -/
theorem Correct.honestRedeem_verifies [DecidableEq T.PK] {S : Scheme T} (hC : S.Correct)
    {kp : KeyPair T.PK T.SK} {ctxIss : T.Context} {pending : T.PendingToken}
    {req : T.IssueRequest} {resp? : Option T.IssueResponse}
    {params : RedeemParams T} {showIndex : ℕ}
    (hkey : kp ∈ (ProbComp.eval S.keyGen).support)
    (hreq : (pending, req) ∈ (ProbComp.eval (S.issueReq ctxIss)).support)
    (hresp : resp? ∈ (ProbComp.eval (S.issueResp kp.sk req ctxIss)).support)
    (hval : params.Valid kp.pk ctxIss showIndex) :
    ∃ resp tok,
      resp? = some resp ∧
      S.finalizeIssue pending kp.pk ctxIss resp = some tok ∧
      ∀ rreq? ∈ (ProbComp.eval (S.redeemReq tok params showIndex)).support,
        ∃ rreq nf, rreq? = some rreq ∧ S.verifyRedeem params rreq = some nf := by
  -- Issuance succeeds and produces an `HonestIssue` token.
  obtain ⟨resp, rfl⟩ := hC.issueResp_isSome hkey hreq hresp
  obtain ⟨tok, hfin⟩ := hC.finalizeIssue_isSome hkey hreq hresp
  have hiss : S.HonestIssue kp ctxIss tok := .intro hkey hreq hresp hfin
  -- Any redemption of `tok` under valid `params` succeeds and verifies.
  refine ⟨resp, tok, rfl, hfin, fun rreq? hrreq => ?_⟩
  obtain ⟨rreq, rfl⟩ := hC.redeemReq_isSome hiss hval hrreq
  obtain ⟨nf, hver⟩ := hC.verifyRedeem_isSome hiss hval hrreq
  exact ⟨rreq, nf, rfl, hver⟩

/-- Two accepting redemptions of the same token under matching `(ctxIss, ctxRed, showIndex)` yield
the same nullifier, regardless of Anchor Set, challenge, or `maxShows` bound. -/
def NullifierDeterministic (S : Scheme T) : Prop :=
  ∀ (tok : T.Token) (p₁ p₂ : RedeemParams T) (showIndex : ℕ)
    (rreq₁ rreq₂ : T.RedeemRequest) (nf₁ nf₂ : T.Nullifier),
    p₁.ctxIss = p₂.ctxIss →
    p₁.ctxRed = p₂.ctxRed →
    some rreq₁ ∈ (ProbComp.eval (S.redeemReq tok p₁ showIndex)).support →
    some rreq₂ ∈ (ProbComp.eval (S.redeemReq tok p₂ showIndex)).support →
    S.verifyRedeem p₁ rreq₁ = some nf₁ →
    S.verifyRedeem p₂ rreq₂ = some nf₂ →
    nf₁ = nf₂

/-- Two honest shows of one token. A rejected request or repeated nullifier is a failure. -/
def showPairFailure [DecidableEq T.Nullifier] (S : Scheme T) (tok : T.Token)
    (p q : RedeemParams T) (i j : ℕ) : Experiment := do
  let some ri ← S.redeemReq tok p i | return true
  let some ni := S.verifyRedeem p ri | return true
  let some rj ← S.redeemReq tok q j | return true
  let some nj := S.verifyRedeem q rj | return true
  return decide (ni = nj)

/-- Local verification, repeatability at a given index, and a pairwise collision bound at
distinct valid indices of the same honest token and redemption context. -/
def MultishowCorrect [DecidableEq T.PK] [DecidableEq T.Nullifier]
    (S : Scheme T) (ε : ℝ≥0) : Prop :=
  S.Correct ∧ S.NullifierDeterministic ∧
    ∀ {kp ctx tok} (p q : RedeemParams T) (i j : ℕ),
      S.HonestIssue kp ctx tok → p.Valid kp.pk ctx i → q.Valid kp.pk ctx j →
      p.ctxRed = q.ctxRed → i ≠ j →
      (S.showPairFailure tok p q i j).succProbability ≤ ε

end Scheme

/-! ### Game 1: Multishow One-More Unforgeability (`IHAT-OMUF`) -/

section OMUF

variable {T : Types}

/-- Issuance oracle query in `IHAT-OMUF`, targeting one of `N` honest Anchors. -/
structure OmufQuery (T : Types) (N : ℕ) where
  /-- Index of the honest Anchor queried. -/
  anchor : Fin N
  /-- Blinded issuance request. -/
  req : T.IssueRequest
  /-- Issuance context (for example, epoch). -/
  ctxIss : T.Context

/-- A single redemption request paired with the challenge under which it is verified. -/
structure OmufRedemption (T : Types) where
  /-- Redemption request submitted to `verifyRedeem`. -/
  req : T.RedeemRequest
  /-- Challenge bound into the redemption proof. -/
  chal : T.Challenge

/-- Final output of an `IHAT-OMUF` adversary: a target configuration and candidate redemptions. -/
structure OmufOutput (T : Types) where
  /-- Target Anchor Set (must consist entirely of honest Anchor public keys). -/
  anchors : List T.PK
  /-- Target issuance context. -/
  ctxIss : T.Context
  /-- Target redemption context. -/
  ctxRed : T.Context
  /-- Target per-context show limit `M* ≥ 1`. -/
  maxShows : ℕ
  /-- Candidate `(req, chal)` pairs whose verified nullifiers must be pairwise distinct. -/
  redemptions : List (OmufRedemption T)

/-- Construct `RedeemParams` for a specific redemption challenge inside an `OmufOutput`. -/
def OmufOutput.redeemParams (out : OmufOutput T) (chal : T.Challenge) : RedeemParams T :=
  ⟨out.anchors, out.ctxIss, out.ctxRed, chal, out.maxShows⟩

/-- Oracle specification for `IHAT-OMUF`: issuance responses from the `N` honest Anchors. -/
abbrev OmufSpec (T : Types) (N : ℕ) : OracleSpec (OmufQuery T N) :=
  fun _ => Option T.IssueResponse

/-- An adaptive `IHAT-OMUF` adversary receiving the `N` honest Anchor public keys. -/
abbrev OmufAdversary (T : Types) (N : ℕ) :=
  (Fin N → T.PK) → ProbOracleComp (OmufSpec T N) (OmufOutput T)

/-- Challenger state tracking every successful issuance `(anchor, ctxIss)`. -/
structure OmufState (T : Types) (N : ℕ) where
  /-- Log of `(anchor, ctxIss)` pairs for which `issueResp` returned `some _`. -/
  issuedLog : List (Fin N × T.Context)

/-- Count of successful issuances by honest Anchor `k` under issuance context `ctxIss`. -/
def OmufState.issuedCount {N : ℕ} [DecidableEq T.Context]
    (st : OmufState T N) (k : Fin N) (ctxIss : T.Context) : ℕ :=
  st.issuedLog.count (k, ctxIss)

/-- Total honest issuances under `ctxIss` across all honest Anchors whose public key lies in
`anchors`. -/
def OmufState.budgetOn {N : ℕ} [DecidableEq T.PK] [DecidableEq T.Context]
    (st : OmufState T N) (pks : Fin N → T.PK) (anchors : List T.PK) (ctxIss : T.Context) : ℕ :=
  (((List.finRange N).filter fun k => decide (pks k ∈ anchors)).map
    fun k => st.issuedCount k ctxIss).sum

/-- Stateful issuance oracle for `IHAT-OMUF`. -/
def omufOracle (S : Scheme T) {N : ℕ} (keys : Fin N → KeyPair T.PK T.SK)
    (q : OmufQuery T N) : StateT (OmufState T N) ProbComp (Option T.IssueResponse) := fun st => do
  let resp? ← S.issueResp (keys q.anchor).sk q.req q.ctxIss
  match resp? with
  | none => return (none, st)
  | some resp => return (some resp, { st with issuedLog := (q.anchor, q.ctxIss) :: st.issuedLog })

/-- Whether every public key in `anchors` belongs to one of the `N` honest Anchors `pks`. -/
def allHonestAnchors {PK : Type} [DecidableEq PK] {N : ℕ}
    (pks : Fin N → PK) (anchors : List PK) : Bool :=
  anchors.all fun pk => (List.finRange N).any fun k => decide (pks k = pk)

/-- Winning predicate for `IHAT-OMUF`: all Anchors in `out.anchors` are honest, `out.maxShows ≥ 1`,
every redemption verifies with a distinct nullifier, and the count exceeds
`out.maxShows * budgetOn`. -/
def omufAccept [DecidableEq T.PK] [DecidableEq T.Context] [DecidableEq T.Nullifier]
    (S : Scheme T) {N : ℕ} (pks : Fin N → T.PK) (st : OmufState T N)
    (out : OmufOutput T) : Bool :=
  if !(validAnchorSet out.anchors && allHonestAnchors pks out.anchors &&
      decide (1 ≤ out.maxShows)) then
    false
  else
    match out.redemptions.mapM fun r => S.verifyRedeem (out.redeemParams r.chal) r.req with
    | none => false
    | some nfs =>
      decide (nfs.Nodup ∧
        out.maxShows * st.budgetOn pks out.anchors out.ctxIss < out.redemptions.length)

/-- The `IHAT-OMUF` security experiment against `N` honest Anchors. -/
def omufExperiment [DecidableEq T.PK] [DecidableEq T.Context] [DecidableEq T.Nullifier]
    (S : Scheme T) (N : ℕ) (A : OmufAdversary T N) : Experiment := do
  let keys ← OracleComp.replicateFin N S.keyGen
  let pks : Fin N → T.PK := fun k => (keys k).pk
  let (out, st) ← ((A pks).runState (omufOracle S keys)).run ⟨[]⟩
  return omufAccept S pks st out

/-- Asymptotic `IHAT-OMUF` security over a family of schemes indexed by security parameter `n`.

The class must contain an admissible adversary. An adversary family outputs issuance and redemption
contexts at every `n`, so a single `n` with empty `(T n).Context` leaves no adversary families; the
property then fails instead of holding for every scheme family. -/
def OneMoreUnforgeable {T : ℕ → Types}
    [∀ n, DecidableEq (T n).PK] [∀ n, DecidableEq (T n).Context]
    [∀ n, DecidableEq (T n).Nullifier]
    (F : ∀ n, Scheme (T n)) (N : ℕ → ℕ)
    {Adversary : Type*}
    (toAdv : Adversary → ∀ n, OmufAdversary (T n) (N n))
    (Admissible : Adversary → Prop) : Prop :=
  (∃ A, Admissible A) ∧ Game.Indistinguishable
    (fun A n => ProbComp.eval (omufExperiment (F n) (N n) (toAdv A n)))
    (fun _ _ => PMF.pure false)
    Admissible

/-- Every query to `omufOracle` increases `issuedLog.length` by at most `1`, so a `q`-query-bounded
adversary leaves at most `q` recorded issuances in every supported execution. -/
theorem omufState_issuedLog_length_le (S : Scheme T) {N : ℕ} (keys : Fin N → KeyPair T.PK T.SK)
    (A : OmufAdversary T N) {q : ℕ} (hA : (A fun k => (keys k).pk).IsQueryBounded q)
    {out : OmufOutput T} {st : OmufState T N}
    (hmem : (out, st) ∈ (ProbComp.eval
      (((A fun k => (keys k).pk).runState (omufOracle S keys)).run ⟨[]⟩)).support) :
    st.issuedLog.length ≤ q := by
  -- Each single oracle query appends at most one entry to `issuedLog`.
  have hstep :
      ∀ (query : OmufQuery T N) (s : OmufState T N) (z : Option T.IssueResponse × OmufState T N),
        z ∈ (ProbComp.eval ((omufOracle S keys query).run s)).support →
        z.2.issuedLog.length ≤ s.issuedLog.length + 1 := by
    intro query s z hsupp
    change z ∈ (ProbComp.eval (omufOracle S keys query s)).support at hsupp
    simp only [omufOracle, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsupp
    rcases hsupp with ⟨resp?, _, hpost⟩
    cases resp? with
    | none =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpost
      subst hpost
      dsimp only
      omega
    | some resp =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpost
      subst hpost
      simp only [List.length_cons]
      omega
  have hbound := ProbOracleComp.measure_runState_le hA (omufOracle S keys)
    (fun s : OmufState T N => s.issuedLog.length) hstep ⟨[]⟩ (out, st) hmem
  simpa using hbound

/-- If `verifyRedeem` never accepts, no adversary can win `omufExperiment`. -/
theorem succProbability_omufExperiment_eq_zero_of_no_verify
    [DecidableEq T.PK] [DecidableEq T.Context] [DecidableEq T.Nullifier]
    (S : Scheme T) (hnone : ∀ params req, S.verifyRedeem params req = none)
    (N : ℕ) (A : OmufAdversary T N) :
    Experiment.succProbability (omufExperiment S N A) = 0 := by
  have hacc : ∀ (pks : Fin N → T.PK) (st : OmufState T N) (out : OmufOutput T),
      omufAccept S pks st out = false := by
    intro pks st out
    unfold omufAccept
    split_ifs with hpre
    · rfl
    · cases hred : out.redemptions with
      | nil =>
        simp only [List.mapM_nil, Option.pure_def, decide_eq_false_iff_not, not_and, not_lt]
        intro _
        exact Nat.zero_le _
      | cons r rs =>
        simp [hnone]
  have hfalse : ProbComp.eval (omufExperiment S N A) = PMF.pure false := by
    ext b
    simp only [omufExperiment, hacc, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_const, PMF.pure_apply]
  simp [Experiment.succProbability, Game.succProbability, hfalse]

end OMUF

/-! ### Game 2: Redemption Challenge Binding (`IHAT-ChalBind`) -/

section ChalBind

variable {T : Types}

/-- An honest client's finalized IHAT token together with its issuer key and issuance context. -/
structure HonestToken (T : Types) where
  /-- Public key of the Anchor that issued the token. -/
  pk : T.PK
  /-- Issuance context bound into the token. -/
  ctxIss : T.Context
  /-- Client's finalized token. -/
  token : T.Token

/-- A logged honest-client redemption pairing a verified nullifier with its `RedeemParams`. -/
structure ChalBindEntry (T : Types) where
  /-- Verified nullifier emitted by the honest redemption. -/
  nf : T.Nullifier
  /-- Public redemption parameters under which the honest client redeemed. -/
  params : RedeemParams T

instance [DecidableEq T.PK] [DecidableEq T.Context] [DecidableEq T.Challenge]
    [DecidableEq T.Nullifier] : DecidableEq (ChalBindEntry T) := fun e₁ e₂ =>
  match e₁, e₂ with
  | ⟨nf₁, p₁⟩, ⟨nf₂, p₂⟩ =>
    if h : nf₁ = nf₂ ∧ p₁ = p₂ then
      isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
    else
      isFalse (by rintro ⟨⟩; exact h ⟨rfl, rfl⟩)

/-- Queries available to the `IHAT-ChalBind` adversary: colluding-client issuance plus honest
client issuance and redemption. -/
inductive ChalBindQuery (T : Types) (N : ℕ) where
  /-- Adversary obtains an issuance response for its own request from honest Anchor `anchor`. -/
  | issue (anchor : Fin N) (req : T.IssueRequest) (ctxIss : T.Context)
  /-- Trigger an honest client to issue a token from honest Anchor `anchor` under `ctxIss`. -/
  | clientIssue (anchor : Fin N) (ctxIss : T.Context)
  /-- Trigger honest client token `tid` to redeem under `(anchors, ctxRed, chal, showIndex,
  maxShows)`. -/
  | clientRedeem (tid : ℕ) (anchors : List T.PK) (ctxRed : T.Context) (chal : T.Challenge)
      (showIndex maxShows : ℕ)

/-- Reply to `ChalBindQuery.clientIssue`, returning the newly issued honest client token handle
and issuance transcript `(req, resp)`. -/
structure ClientIssueReply (T : Types) where
  /-- Handle (`tid`) assigned to the newly issued honest client token. -/
  tid : ℕ
  /-- Blinded issuance request sent by the honest client. -/
  req : T.IssueRequest
  /-- Issuance response returned by the honest Anchor. -/
  resp : T.IssueResponse

/-- Oracle reply type for `ChalBindQuery`. -/
abbrev chalBindReply (T : Types) {N : ℕ} : ChalBindQuery T N → Type
  | .issue _ _ _ => Option T.IssueResponse
  | .clientIssue _ _ => Option (ClientIssueReply T)
  | .clientRedeem _ _ _ _ _ _ => Option T.RedeemRequest

/-- Final output of an `IHAT-ChalBind` adversary attempting to hijack an honest nullifier under a
fresh configuration or challenge. -/
structure ChalBindOutput (T : Types) where
  /-- Target public redemption parameters (must use honest Anchors and `maxShows ≥ 1`). -/
  params : RedeemParams T
  /-- Candidate redemption request. -/
  req : T.RedeemRequest

/-- An adaptive `IHAT-ChalBind` adversary. -/
abbrev ChalBindAdversary (T : Types) (N : ℕ) :=
  (Fin N → T.PK) → ProbOracleComp (chalBindReply T (N := N)) (ChalBindOutput T)

/-- Challenger state for `IHAT-ChalBind`. -/
structure ChalBindState (T : Types) where
  /-- Finalized honest client tokens indexed by position (`tid`). -/
  tokens : List (HonestToken T)
  /-- Nullifiers observed from honest client redemptions. -/
  honestNullifiers : List T.Nullifier
  /-- Honest client redemption entries `(nf, params)` (matched up to `List.Perm` on `anchors` in
  `chalBindAccept`). -/
  logged : List (ChalBindEntry T)

/-- Stateful challenger oracle for `IHAT-ChalBind`. Rejects `.clientRedeem` queries whose Anchor
Set fails `validAnchorSet` (empty or containing duplicates) so every logged entry carries a
duplicate-free Anchor Set consistent with `chalBindAccept`'s `List.Perm` comparison. -/
def chalBindOracle [DecidableEq T.PK] (S : Scheme T) {N : ℕ} (keys : Fin N → KeyPair T.PK T.SK)
    (q : ChalBindQuery T N) :
    StateT (ChalBindState T) ProbComp (chalBindReply T q) :=
  match q with
  | .issue anchor req ctxIss =>
    StateT.lift (S.issueResp (keys anchor).sk req ctxIss)
  | .clientIssue anchor ctxIss => do
    let kp := keys anchor
    let (pending, req) ← StateT.lift (S.issueReq ctxIss)
    let some resp ← StateT.lift (S.issueResp kp.sk req ctxIss) | return none
    let some tok := S.finalizeIssue pending kp.pk ctxIss resp | return none
    let st ← get
    let tid := st.tokens.length
    set { st with tokens := st.tokens ++ [HonestToken.mk kp.pk ctxIss tok] }
    return some ⟨tid, req, resp⟩
  | .clientRedeem tid anchors ctxRed chal showIndex maxShows => do
    if !validAnchorSet anchors then
      return none
    let st ← get
    let some ht := st.tokens[tid]? | return none
    let params : RedeemParams T := ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
    let some rreq ← StateT.lift (S.redeemReq ht.token params showIndex) | return none
    match S.verifyRedeem params rreq with
    | none => return some rreq
    | some nf =>
      set { st with
        honestNullifiers := nf :: st.honestNullifiers
        logged := ⟨nf, params⟩ :: st.logged }
      return some rreq

/-- Winning predicate for `IHAT-ChalBind`: the candidate verifies under honest Anchors and
`maxShows ≥ 1`, its nullifier belongs to an honest client redemption, and no logged honest
redemption matches `(nf, out.params)` up to reordering of the Anchor Set `anchors` (`List.Perm`).
Comparing `anchors` up to `List.Perm` treats the Anchor Set as an unordered set so
set-canonicalizing verifiers are not falsely broken by list permutations. -/
def chalBindAccept [DecidableEq T.PK] [DecidableEq T.Context] [DecidableEq T.Challenge]
    [DecidableEq T.Nullifier] (S : Scheme T) {N : ℕ} (pks : Fin N → T.PK)
    (st : ChalBindState T) (out : ChalBindOutput T) : Bool :=
  if !(validAnchorSet out.params.anchors && allHonestAnchors pks out.params.anchors &&
      decide (1 ≤ out.params.maxShows)) then
    false
  else
    match S.verifyRedeem out.params out.req with
    | none => false
    | some nf =>
      decide (nf ∈ st.honestNullifiers) &&
        !(st.logged.any fun e =>
          decide (e.nf = nf ∧ e.params.anchors.Perm out.params.anchors ∧
            e.params.ctxIss = out.params.ctxIss ∧ e.params.ctxRed = out.params.ctxRed ∧
            e.params.chal = out.params.chal ∧ e.params.maxShows = out.params.maxShows))

/-- The `IHAT-ChalBind` experiment against `N` honest Anchors. -/
def chalBindExperiment [DecidableEq T.PK] [DecidableEq T.Context] [DecidableEq T.Challenge]
    [DecidableEq T.Nullifier] (S : Scheme T) (N : ℕ) (A : ChalBindAdversary T N) :
    Experiment := do
  let keys ← OracleComp.replicateFin N S.keyGen
  let pks : Fin N → T.PK := fun k => (keys k).pk
  let (out, st) ← ((A pks).runState (chalBindOracle S keys)).run ⟨[], [], []⟩
  return chalBindAccept S pks st out

/-- Asymptotic `IHAT-ChalBind` security over a family of schemes.

The class must contain an admissible adversary. An adversary family outputs a context, a challenge
and a redemption request at every `n`, so a single `n` where one of these types is empty leaves no
adversary families; the property then fails instead of holding for every scheme family. -/
def ChallengeBinding {T : ℕ → Types}
    [∀ n, DecidableEq (T n).PK] [∀ n, DecidableEq (T n).Context]
    [∀ n, DecidableEq (T n).Challenge] [∀ n, DecidableEq (T n).Nullifier]
    (F : ∀ n, Scheme (T n)) (N : ℕ → ℕ)
    {Adversary : Type*}
    (toAdv : Adversary → ∀ n, ChalBindAdversary (T n) (N n))
    (Admissible : Adversary → Prop) : Prop :=
  (∃ A, Admissible A) ∧ Game.Indistinguishable
    (fun A n => ProbComp.eval (chalBindExperiment (F n) (N n) (toAdv A n)))
    (fun _ _ => PMF.pure false)
    Admissible

/-- Every honest redemption logged by `chalBindOracle` carries a valid (non-empty, duplicate-free)
Anchor Set in every supported execution. -/
theorem chalBindState_logged_validAnchorSet [DecidableEq T.PK]
    (S : Scheme T) {N : ℕ} (keys : Fin N → KeyPair T.PK T.SK)
    (A : ChalBindAdversary T N) {out : ChalBindOutput T} {st : ChalBindState T}
    (hmem : (out, st) ∈ (ProbComp.eval
      (((A fun k => (keys k).pk).runState (chalBindOracle S keys)).run ⟨[], [], []⟩)).support) :
    ∀ e ∈ st.logged, validAnchorSet e.params.anchors = true := by
  rw [ProbOracleComp.eval_runState] at hmem
  refine ProbOracleComp.runWith_invariant
    (fun q s => ProbComp.eval ((chalBindOracle S keys q).run s))
    (fun s : ChalBindState T => ∀ e ∈ s.logged, validAnchorSet e.params.anchors = true)
    ?_ (A fun k => (keys k).pk) ⟨[], [], []⟩ (by simp) out st hmem
  intro q s hs a s' hstep
  cases q with
  | issue anchor req ctxIss =>
    supp_cases hstep [chalBindOracle, StateT.run_lift]
    exact hs
  | clientIssue anchor ctxIss =>
    supp_cases hstep [chalBindOracle, StateT.run_bind_lift] with
      ⟨⟨pending, req⟩, -, resp?, -, hstep⟩
    cases resp? with
    | none =>
      supp_cases hstep [StateT.run_pure]
      exact hs
    | some resp =>
      cases hfin : S.finalizeIssue pending (keys anchor).pk ctxIss resp with
      | none =>
        supp_cases hstep [hfin, StateT.run_pure]
        exact hs
      | some tok =>
        supp_cases hstep [hfin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure]
        exact hs
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    by_cases hval : validAnchorSet anchors = true
    · simp only [chalBindOracle, hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_get, pure_bind] at hstep
      cases htok : s.tokens[tid]? with
      | none =>
        supp_cases hstep [htok, StateT.run_pure]
        exact hs
      | some ht =>
        supp_cases hstep [htok, StateT.run_bind_lift] with ⟨rreq?, -, hstep⟩
        cases rreq? with
        | none =>
          supp_cases hstep [StateT.run_pure]
          exact hs
        | some rreq =>
          cases hver : S.verifyRedeem ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ rreq with
          | none =>
            supp_cases hstep [hver, StateT.run_pure]
            exact hs
          | some nf =>
            supp_cases hstep [hver, StateT.run_bind, StateT.run_set, StateT.run_pure]
            intro e he
            cases he with
            | head => exact hval
            | tail _ he => exact hs e he
    · supp_cases hstep [chalBindOracle, Bool.eq_false_iff.mpr hval, Bool.not_false,
        StateT.run_pure]
      exact hs

end ChalBind

/-! ### Game 3: Unified Malicious-Anchor/Moderator Unlinkability & Issuer-Hiding (`IHAT-UNLINK`) -/

section Unlink

variable {T : Types}

/-- Pending one-shot client issuance record awaiting an Anchor response. -/
structure UnlinkPending (T : Types) where
  /-- Anchor public key chosen by the adversary. -/
  pk : T.PK
  /-- Issuance context chosen by the adversary. -/
  ctxIss : T.Context
  /-- Client's one-shot pending issuance state. -/
  pending : T.PendingToken

/-- Record of an admitted left-or-right challenge query, tracking both worlds' `(tid, ctxRed,
showIndex)` tuples so later queries maintain matching nullifier-equality structure. -/
structure UnlinkChalRecord (T : Types) where
  /-- Left-world token handle. -/
  tid0 : ℕ
  /-- Right-world token handle. -/
  tid1 : ℕ
  /-- Redemption context of the challenge query. -/
  ctxRed : T.Context
  /-- Left-world show index. -/
  showIndex0 : ℕ
  /-- Right-world show index. -/
  showIndex1 : ℕ

/-- Record of a normal `redeem` query `(tid, ctxRed, showIndex)`, tracked so later challenge
queries cannot collide with a previously observed normal nullifier. -/
structure UnlinkNormRecord (T : Types) where
  /-- Token handle redeemed. -/
  tid : ℕ
  /-- Redemption context of the normal redemption. -/
  ctxRed : T.Context
  /-- Show index used in the normal redemption. -/
  showIndex : ℕ

instance [DecidableEq T.Context] : DecidableEq (UnlinkNormRecord T) := fun r₁ r₂ =>
  match r₁, r₂ with
  | ⟨t₁, c₁, i₁⟩, ⟨t₂, c₂, i₂⟩ =>
    if h : t₁ = t₂ ∧ c₁ = c₂ ∧ i₁ = i₂ then
      isTrue (by rcases h with ⟨rfl, rfl, rfl⟩; rfl)
    else
      isFalse (by rintro ⟨⟩; exact h ⟨rfl, rfl, rfl⟩)

/-- Challenger state for `IHAT-UNLINK`. -/
structure UnlinkState (T : Types) where
  /-- Pending one-shot issuance handles (`none` once consumed by `issueFinish`). -/
  pending : List (Option (UnlinkPending T))
  /-- Finalized honest client tokens indexed by `tid`. -/
  tokens : List (HonestToken T)
  /-- Normal `redeem` queries `(tid, ctxRed, showIndex)` already executed. -/
  normQueries : List (UnlinkNormRecord T)
  /-- Admitted challenge queries in order. -/
  chalQueries : List (UnlinkChalRecord T)

/-- Queries available to the malicious-Anchor/Moderator `IHAT-UNLINK` adversary. -/
inductive UnlinkQuery (T : Types) where
  /-- Start an honest client issuance against adversary-chosen `(pk, ctxIss)`. -/
  | issueStart (pk : T.PK) (ctxIss : T.Context)
  /-- Deliver Anchor response `resp` to one-shot pending issuance `pid`. -/
  | issueFinish (pid : ℕ) (resp : T.IssueResponse)
  /-- Trigger a normal redemption of token `tid`. -/
  | redeem (tid : ℕ) (anchors : List T.PK) (ctxRed : T.Context) (chal : T.Challenge)
      (showIndex maxShows : ℕ)
  /-- Left-or-right challenge redemption choosing `tid0` (`b = false`) or `tid1` (`b = true`). -/
  | challenge (tid0 tid1 : ℕ) (anchors : List T.PK) (ctxRed : T.Context) (chal : T.Challenge)
      (showIndex0 showIndex1 maxShows : ℕ)

/-- Oracle reply type for `UnlinkQuery`. -/
abbrev unlinkReply (T : Types) : UnlinkQuery T → Type
  | .issueStart _ _ => ℕ × T.IssueRequest
  | .issueFinish _ _ => Option ℕ
  | .redeem _ _ _ _ _ _ => Option T.RedeemRequest
  | .challenge _ _ _ _ _ _ _ _ => Option T.RedeemRequest

/-- An adaptive `IHAT-UNLINK` adversary outputting a Boolean guess `b'`. -/
abbrev UnlinkAdversary (T : Types) := ProbOracleComp (unlinkReply T) Bool

/-- Whether `(tid, ctxRed, showIndex)` collides with either world of any prior challenge query. -/
def collidesWithChallenge [DecidableEq T.Context]
    (chalQueries : List (UnlinkChalRecord T))
    (tid : ℕ) (ctxRed : T.Context) (showIndex : ℕ) : Bool :=
  chalQueries.any fun r =>
    decide ((tid = r.tid0 ∧ ctxRed = r.ctxRed ∧ showIndex = r.showIndex0) ∨
      (tid = r.tid1 ∧ ctxRed = r.ctxRed ∧ showIndex = r.showIndex1))

/-- Whether a new challenge pair preserves identical nullifier-equality structure across all prior
challenge queries in both worlds. -/
def preservesChallengePattern [DecidableEq T.Context]
    (chalQueries : List (UnlinkChalRecord T))
    (tid0 tid1 : ℕ) (ctxRed : T.Context) (showIndex0 showIndex1 : ℕ) : Bool :=
  chalQueries.all fun r =>
    decide (
      (tid0 = r.tid0 ∧ ctxRed = r.ctxRed ∧ showIndex0 = r.showIndex0) ↔
      (tid1 = r.tid1 ∧ ctxRed = r.ctxRed ∧ showIndex1 = r.showIndex1))

/-- Admissibility check for a left-or-right `IHAT-UNLINK` challenge query: equal `ctxIss`, valid
Anchor Set containing both issuers, both show indices `< maxShows`, neither world already used in
`normQueries`, and matching nullifier-repetition pattern across prior challenge queries. -/
def challengeAdmissible [DecidableEq T.PK] [DecidableEq T.Context]
    (st : UnlinkState T) (ht0 ht1 : HonestToken T)
    (tid0 tid1 : ℕ) (anchors : List T.PK) (ctxRed : T.Context)
    (showIndex0 showIndex1 maxShows : ℕ) : Bool :=
  decide (ht0.ctxIss = ht1.ctxIss) &&
  validAnchorSet anchors &&
  decide (ht0.pk ∈ anchors ∧ ht1.pk ∈ anchors) &&
  decide (showIndex0 < maxShows) &&
  decide (showIndex1 < maxShows) &&
  decide (⟨tid0, ctxRed, showIndex0⟩ ∉ st.normQueries) &&
  decide (⟨tid1, ctxRed, showIndex1⟩ ∉ st.normQueries) &&
  preservesChallengePattern st.chalQueries tid0 tid1 ctxRed showIndex0 showIndex1

/-- Stateful oracle for `IHAT-UNLINK` parameterized by challenge bit `b`. -/
def unlinkOracle [DecidableEq T.PK] [DecidableEq T.Context]
    (S : Scheme T) (b : Bool) (q : UnlinkQuery T) :
    StateT (UnlinkState T) ProbComp (unlinkReply T q) := fun st =>
  match q with
  | .issueStart pk ctxIss => do
    let (pending, req) ← S.issueReq ctxIss
    let pid := st.pending.length
    return ((pid, req), { st with pending := st.pending ++ [some ⟨pk, ctxIss, pending⟩] })
  | .issueFinish pid resp =>
    match st.pending[pid]? with
    | some (some pend) =>
      let pending' := st.pending.set pid none
      match S.finalizeIssue pend.pending pend.pk pend.ctxIss resp with
      | none => pure (none, { st with pending := pending' })
      | some tok =>
        let tid := st.tokens.length
        pure (some tid, { st with
          pending := pending'
          tokens := st.tokens ++ [⟨pend.pk, pend.ctxIss, tok⟩] })
    | _ => pure (none, st)
  | .redeem tid anchors ctxRed chal showIndex maxShows =>
    match st.tokens[tid]? with
    | none => pure (none, st)
    | some ht =>
      if collidesWithChallenge st.chalQueries tid ctxRed showIndex then
        pure (none, st)
      else do
        let params : RedeemParams T := ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
        match ← S.redeemReq ht.token params showIndex with
        | none => return (none, st)
        | some rreq =>
          return (some rreq,
            { st with normQueries := ⟨tid, ctxRed, showIndex⟩ :: st.normQueries })
  | .challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    match st.tokens[tid0]?, st.tokens[tid1]? with
    | some ht0, some ht1 =>
      if !challengeAdmissible st ht0 ht1 tid0 tid1 anchors ctxRed
          showIndex0 showIndex1 maxShows then
        pure (none, st)
      else do
        let st' := { st with
          chalQueries := ⟨tid0, tid1, ctxRed, showIndex0, showIndex1⟩ :: st.chalQueries }
        let params : RedeemParams T := ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩
        let tok := if b then ht1.token else ht0.token
        let showIdx := if b then showIndex1 else showIndex0
        let rreq? ← S.redeemReq tok params showIdx
        return (rreq?, st')
    | _, _ => pure (none, st)

/-- The `IHAT-UNLINK` distinguishing experiment for challenge bit `b`. -/
def unlinkExperiment [DecidableEq T.PK] [DecidableEq T.Context]
    (S : Scheme T) (A : UnlinkAdversary T) (b : Bool) : Experiment :=
  Prod.fst <$> ((A.runState (unlinkOracle S b)).run ⟨[], [], [], []⟩)

/-- Asymptotic `IHAT-UNLINK` privacy (simultaneously capturing Grant↔Redeem unlinkability,
issuer-hiding, and cross-moderator / multishow unlinkability). -/
def Unlinkable {T : ℕ → Types}
    [∀ n, DecidableEq (T n).PK] [∀ n, DecidableEq (T n).Context]
    (F : ∀ n, Scheme (T n))
    {Adversary : Type*}
    (toAdv : Adversary → ∀ n, UnlinkAdversary (T n))
    (Admissible : Adversary → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (unlinkExperiment (F n) (toAdv A n) false))
    (fun A n => ProbComp.eval (unlinkExperiment (F n) (toAdv A n) true))
    Admissible

/-- Constant request law: under identical `RedeemParams`, `redeemReq` has the same output
distribution for any two tokens and valid show indices. This is not zero-knowledge, which hides the
token *given* the nullifier: here the nullifier carried by the request is independent of the token
and show index too, so working multishow schemes do not satisfy it
(`RedeemDistIndep.nullifier_eq`). -/
def RedeemDistIndep (S : Scheme T) : Prop :=
  ∀ (tok₀ tok₁ : T.Token) (params : RedeemParams T) (i₀ i₁ : ℕ),
    i₀ < params.maxShows →
    i₁ < params.maxShows →
    ProbComp.eval (S.redeemReq tok₀ params i₀) = ProbComp.eval (S.redeemReq tok₁ params i₁)

/-- Under `RedeemDistIndep`, a nullifier-deterministic scheme assigns the same nullifier to all
accepted redemptions under the same `RedeemParams`, whatever the tokens and show indices. A verifier
that rejects repeated nullifiers then accepts at most one of them. -/
theorem RedeemDistIndep.nullifier_eq {S : Scheme T} (hind : RedeemDistIndep S)
    (hdet : S.NullifierDeterministic) {tok₀ tok₁ : T.Token} {params : RedeemParams T} {i₀ i₁ : ℕ}
    (hi₀ : i₀ < params.maxShows) (hi₁ : i₁ < params.maxShows)
    {rreq₀ rreq₁ : T.RedeemRequest} {nf₀ nf₁ : T.Nullifier}
    (hr₀ : some rreq₀ ∈ (ProbComp.eval (S.redeemReq tok₀ params i₀)).support)
    (hr₁ : some rreq₁ ∈ (ProbComp.eval (S.redeemReq tok₁ params i₁)).support)
    (hv₀ : S.verifyRedeem params rreq₀ = some nf₀)
    (hv₁ : S.verifyRedeem params rreq₁ = some nf₁) : nf₀ = nf₁ := by
  rw [← hind tok₀ tok₁ params i₀ i₁ hi₀ hi₁] at hr₁
  exact hdet tok₀ params params i₀ rreq₀ rreq₁ nf₀ nf₁ rfl rfl hr₀ hr₁ hv₀ hv₁

private theorem eval_unlinkOracle_eq_of_redeemDistIndep [DecidableEq T.PK] [DecidableEq T.Context]
    (S : Scheme T) (hind : RedeemDistIndep S) (q : UnlinkQuery T) (st : UnlinkState T) :
    ProbComp.eval (unlinkOracle S false q st) = ProbComp.eval (unlinkOracle S true q st) := by
  cases q with
  | issueStart _ _ | issueFinish _ _ | redeem _ _ _ _ _ _ => rfl
  | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
    simp only [unlinkOracle]
    cases st.tokens[tid0]? with
    | none => rfl
    | some ht0 =>
      cases st.tokens[tid1]? with
      | none => rfl
      | some ht1 =>
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hnot
        · rfl
        · have hadm : challengeAdmissible st ht0 ht1 tid0 tid1 anchors ctxRed
              showIndex0 showIndex1 maxShows = true := by
            simpa using hnot
          simp only [challengeAdmissible, Bool.and_eq_true, decide_eq_true_eq] at hadm
          rcases hadm with ⟨⟨⟨⟨⟨_, hi₀⟩, hi₁⟩, _⟩, _⟩, _⟩
          simp only [ProbComp.eval_bind]
          rw [hind ht0.token ht1.token ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩
            showIndex0 showIndex1 hi₀ hi₁]

/-- A check of the game, not an unlinkability theorem for working multishow schemes: if the law of
`redeemReq` is the same for all tokens and valid show indices (`RedeemDistIndep`), every adversary
has zero distinguishing advantage in `unlinkExperiment`. By `RedeemDistIndep.nullifier_eq`, the
hypothesis excludes nullifier-deterministic schemes that give two shows under the same
`RedeemParams` different nullifiers. -/
theorem advantage_unlinkExperiment_eq_zero_of_redeemDistIndep
    [DecidableEq T.PK] [DecidableEq T.Context]
    (S : Scheme T) (hind : RedeemDistIndep S) (A : UnlinkAdversary T) :
    Experiment.advantage (unlinkExperiment S A false) (unlinkExperiment S A true) = 0 := by
  have hexp :
      ProbComp.eval (unlinkExperiment S A false) = ProbComp.eval (unlinkExperiment S A true) := by
    simp only [unlinkExperiment, ProbComp.eval_map, ProbOracleComp.eval_runState]
    congr 2
    funext q st
    exact eval_unlinkOracle_eq_of_redeemDistIndep S hind q st
  simp [Experiment.advantage, hexp]

end Unlink

end Cslib.Crypto.AnonymousToken.IHAT
