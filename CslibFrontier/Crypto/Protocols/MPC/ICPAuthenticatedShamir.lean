/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.ICSignature
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear

import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel

/-!
# Honest-Dealer ICP-Authenticated Robust Shamir Secret Sharing: intermediate step toward #10426

This module is an intermediate building block toward `#10426` (full Rabin–Ben-Or honest-majority
weak secret sharing and active MPC multiplication, `[RabinBenOr1989]`): it formalizes **only**
honest-dealer information-checking-authenticated `(t, n)` Shamir secret sharing and robust
reconstruction under an honest majority (`2 * t + 1 ≤ n`) over arbitrary finite fields `[Field F]`
`[Fintype F]`, built on `Cslib.Crypto.Protocols.MPC.ICSignature`. **It is not** Rabin–Ben-Or
Verifiable Secret Sharing (WSS/VSS) and **does not** formalize a corrupt dealer, sharing-phase
consistency/complaint/disqualification rounds, dealer commitment/binding, or active MPC
multiplication (all tracked under `#10426`).

1. **Authenticated sharing (`icAuthShare`, `icAuthVectors`):**
   Given a secret `s : F`, an unconditionally honest dealer samples degree-`t` Shamir shares
   `Shamir.share params r s` (`[Shamir1979]`) and equips each party `i` with an `n`-vector
   `ICSignature.BatchSignature F n` (`sh i`, masks `y i : Fin n → F`) and each verifier `j` with
   check vectors `checks i j : ICSignature.CheckVec F` using uniform nonzero multipliers
   `b (i, j) : Fˣ`.
2. **Threshold-`t + 1` robust reconstruction
   (`icAuthOpenSigs`, `icAuthVotes`, `icAuthReconstruct`):**
   Honest verifiers `j ∉ C` accept party `i`'s opening via `ICSignature.CheckVec.Verify`; parties
   with at least `t + 1` accepting votes enter `icAuthAcceptedSet`, and Lagrange interpolation over
   that set recovers the secret.
   - **Honest-party acceptance (`icAuth_honest_always_accepted`):** under `2 * t + 1 ≤ n` and
     `|C| ≤ t`, every honest party `i ∉ C` is accepted despite arbitrary corrupt verification votes.
   - **Reconstruction soundness against two-round rushing active coalitions
     (`icAuthProbAuth_reconstruct_sound_le`, `icAuthProb_reconstruct_sound_le`):** even against a
     stateful randomized (`ProbComp`) two-round rushing adversary whose round-1 corrupt openings
     depend on coalition `C`'s sharing-phase view and all honest round-1 broadcast openings, and
     whose round-2 corrupt verification votes additionally depend on all honest round-2 broadcast
     verification votes, reconstruction fails with probability at most
     `t * (n - t) / (|F| - 1)`.
   - **Exact sharing-phase privacy (`icAuth_view_eq_sim`, `icAuth_privacy`):** coalition `C`'s
     full sharing-phase view (`sigs` for `i ∈ C` and `checks` for `j ∈ C`) is identically
     distributed across all secrets `s₁, s₂ : F`.

## Scope

- **Honest dealer only:** `icAuthShare` deals a genuine degree-`t` Shamir polynomial with honest
  `ICSignature` check vectors. Malicious-dealer consistency checks, dispute resolution, unique
  committed-secret binding, and active multiplication are out of scope here (`#10426`).
- **Synchronous two-round broadcast reconstruction model:** in round 1, honest parties broadcast
  their `BatchSignature` values and corrupt openings may rush on `C`'s sharing-phase view together
  with all honest round-1 broadcast openings; in round 2, honest verifiers broadcast their
  `CheckVec.Verify` votes and corrupt votes may rush on `C`'s state/view, all round-1 broadcast
  openings, and all honest round-2 broadcast votes. Both deterministic strategies
  (`ICAuthAdversary`) and stateful randomized `ProbComp` strategies (`ICAuthProbAdversary`,
  including `ICAuthProbAdversary.ofStateful`) are covered under static corruption (`C ⊆ Fin n`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.ICAuthShareState`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.ICAuthCoalitionView`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.ICAuthAdversary`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.ICAuthProbAdversary`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.ICAuthProbAdversary.ofStateful`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.ICAuthAdversary.toProbAdversary`: state,
  coalition view, and deterministic or stateful randomized (`ProbComp`) two-round rushing
  reconstruction adversary types using `BatchSignature` and `CheckVec`.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthStateOf`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthViewOf`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthVectors`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthShare`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthViewSim`: honest-dealer
  ICP-authenticated Shamir sharing distribution and secret-independent coalition view simulator.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthOpenSigsWith`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthHonestVotes`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthVotesWith`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthOpenSigs`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthVotes`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthAccepted`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthAcceptedSet`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthReconstruct`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthProbTranscript`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthProbAuthRun`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthProbRun`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthRun`: threshold-`t + 1` verification
  and deterministic or `ProbComp` reconstruction experiments.

## Main results

* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_acceptedSet_authorized`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_accepted_forgery_with_of_ne`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_corrupt_forgery_of_ne`:
  accepted-set authorization and corrupt forgery extraction lemmas.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_honest_always_accepted`: every honest
  party is accepted whenever `2 * t + 1 ≤ n` and `|C| ≤ t`.
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthProbAuthRun_ne_le_of_honestKeyEvent`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthProbAuth_reconstruct_sound_le`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuthProb_reconstruct_sound_le`:
  `t * (n - t) / (|F| - 1)` active reconstruction soundness against stateful randomized
  (`ProbComp`) two-round rushing coalitions (covering deterministic `ICAuthAdversary` strategies
  via `ICAuthAdversary.toProbAdversary`).
* `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_view_eq_sim`,
  `Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir.icAuth_privacy`: exact `t`-privacy of
  `icAuthShare`.

## References

* T. Rabin and M. Ben-Or, *Verifiable Secret Sharing and Multiparty Protocols with Honest
  Majority*, Proc. 21st Annual ACM Symposium on Theory of Computing (STOC '89), pp. 73–85, 1989,
  `doi:10.1145/73007.73014`, `[RabinBenOr1989]` (background motivation; cited at paper level from
  verified bibliographic metadata; ACM full-text PDF not locally inspected).
* A. Shamir, *How to Share a Secret*, Communications of the ACM 22(11), pp. 612–613, 1979,
  `doi:10.1145/359168.359176`, `[Shamir1979]`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir

open Cslib.Crypto.Protocols.MPC.ICSignature
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal

private lemma mul_sub_le_threshold {c t n : ℕ} (hct : c ≤ t) (h2t : 2 * t + 1 ≤ n) :
    c * (n - c) ≤ t * (n - t) := by
  zify [show c ≤ n by omega, show t ≤ n by omega]
  nlinarith

/-- Complete honest-dealer state of an `n`-party ICP-authenticated Shamir instance:
each party `i` holds a `BatchSignature F n` (`sigs i` with share `.val` and verifier masks
`.masks`), while each verifier `j` holds check vector `checks i j : CheckVec F` authenticating party
`i`'s share. -/
@[ext] structure ICAuthShareState (F : Type) (n : ℕ) where
  /-- Party `i`'s Shamir share and `n` verifier masks. -/
  sigs : Fin n → BatchSignature F n
  /-- Verifier `j`'s IC check vector for party `i`. -/
  checks : Fin n → Fin n → CheckVec F

/-- Coalition view of a static corrupt set `C ⊆ Fin n` after honest-dealer sharing. -/
@[ext] structure ICAuthCoalitionView (F : Type) (n : ℕ) (C : Finset (Fin n)) where
  /-- Authenticated share records held by corrupt parties `i ∈ C`. -/
  sigs : (i : C) → BatchSignature F n
  /-- IC check vectors held by corrupt verifiers `j ∈ C` for all parties `k`. -/
  checks : Fin n → (j : C) → CheckVec F

/-- Deterministic two-round rushing adversary controlling static coalition `C ⊆ Fin n` during
ICP-authenticated reconstruction: chooses corrupt round-1 broadcast openings `forgeSigs` from
`C`'s sharing-phase view together with all honest parties' round-1 broadcast openings `(k ∉ C)`,
and chooses corrupt round-2 verification votes `forgeVotes` from `C`'s view, all round-1 broadcast
openings, and all honest verifiers' round-2 broadcast verification votes `(k ∉ C)`. For stateful
randomized `ProbComp` two-round rushing strategies, see `ICAuthProbAdversary`. -/
structure ICAuthAdversary (F : Type) (n : ℕ) (C : Finset (Fin n)) where
  /-- Forged round-1 signature openings broadcast by corrupt parties `i ∈ C`. -/
  forgeSigs :
    ICAuthCoalitionView F n C → ((k : {k : Fin n // k ∉ C}) → BatchSignature F n) →
      (i : C) → BatchSignature F n
  /-- Arbitrary round-2 verification votes cast by corrupt verifiers `j ∈ C` after observing honest
  verifiers' round-2 votes. -/
  forgeVotes :
    ICAuthCoalitionView F n C → (Fin n → BatchSignature F n) →
      ((k : {k : Fin n // k ∉ C}) → Fin n → Bool) → (j : C) → Fin n → Bool

/-- Stateful randomized (`ProbComp`) two-round rushing adversary controlling static coalition
`C ⊆ Fin n` during ICP-authenticated reconstruction: in round 1, observes `C`'s sharing-phase view
and all honest parties' round-1 broadcast openings and runs a `ProbComp` computation returning
corrupt round-1 broadcast openings paired with a stateful round-2 continuation; in round 2, that
continuation observes all honest verifiers' round-2 broadcast votes and runs a `ProbComp`
computation returning corrupt verification votes. -/
@[ext] structure ICAuthProbAdversary (F : Type) (n : ℕ) (C : Finset (Fin n)) where
  /-- Two-round randomized rushing execution returning round-1 corrupt openings paired with the
  stateful round-2 voting continuation. -/
  run :
    ICAuthCoalitionView F n C → ((k : {k : Fin n // k ∉ C}) → BatchSignature F n) →
      ProbComp (((i : C) → BatchSignature F n) ×
        (((k : {k : Fin n // k ∉ C}) → Fin n → Bool) →
          ProbComp ((j : C) → Fin n → Bool)))

/-- Construct an `ICAuthProbAdversary` from explicit round-1 (`forgeSigs`) and round-2
(`forgeVotes`) `ProbComp` stages sharing arbitrary internal adversary state `State`. -/
@[expose] def ICAuthProbAdversary.ofStateful {F : Type} {n : ℕ} {C : Finset (Fin n)}
    {State : Type}
    (forgeSigs :
      ICAuthCoalitionView F n C → ((k : {k : Fin n // k ∉ C}) → BatchSignature F n) →
        ProbComp (((i : C) → BatchSignature F n) × State))
    (forgeVotes :
      State → ICAuthCoalitionView F n C → (Fin n → BatchSignature F n) →
        ((k : {k : Fin n // k ∉ C}) → Fin n → Bool) →
        ProbComp ((j : C) → Fin n → Bool)) :
    ICAuthProbAdversary F n C where
  run view honestSigs := do
    let p ← forgeSigs view honestSigs
    let oS : Fin n → BatchSignature F n := fun i =>
      if hi : i ∈ C then p.1 ⟨i, hi⟩ else honestSigs ⟨i, hi⟩
    return (p.1, fun hV => forgeVotes p.2 view oS hV)

/-- Embed a deterministic two-round rushing `ICAuthAdversary` as an `ICAuthProbAdversary`. -/
@[expose] def ICAuthAdversary.toProbAdversary {F : Type} {n : ℕ} {C : Finset (Fin n)}
    (adv : ICAuthAdversary F n C) : ICAuthProbAdversary F n C where
  run view honestSigs :=
    let cSigs := adv.forgeSigs view honestSigs
    let oS : Fin n → BatchSignature F n := fun i =>
      if hi : i ∈ C then cSigs ⟨i, hi⟩ else honestSigs ⟨i, hi⟩
    pure (cSigs, fun hV => pure (adv.forgeVotes view oS hV))

/-- Assemble an `ICAuthShareState` from share vector `sh`, masks `y`, and unit multipliers `b`. -/
@[expose] def icAuthStateOf {F : Type} [Field F] {n : ℕ} (sh : Fin n → F)
    (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ) : ICAuthShareState F n where
  sigs i := ⟨sh i, y i⟩
  checks i j := ⟨(b (i, j) : F), sh i + y i j * (b (i, j) : F)⟩

/-- Extract the sharing-phase view of coalition `C` from an `ICAuthShareState`. -/
@[expose] def icAuthViewOf {F : Type} {n : ℕ} (C : Finset (Fin n))
    (st : ICAuthShareState F n) : ICAuthCoalitionView F n C where
  sigs i := st.sigs i.val
  checks k j := st.checks k j.val

/-- Authenticate an arbitrary share vector `sh : Fin n → F` with independent uniform masks `y` and
unit check keys `b : Fin n × Fin n → Fˣ`. -/
@[expose] noncomputable def icAuthVectors {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (sh : Fin n → F) : PMF (ICAuthShareState F n) :=
  (PMF.uniformOfFintype ((Fin n → Fin n → F) × (Fin n × Fin n → Fˣ))).map fun p =>
    icAuthStateOf sh p.1 p.2

/-- Honest-dealer ICP-authenticated `(t, n)` Shamir sharing phase: samples uniform degree-`t`
Shamir randomness `r : Shamir.Randomness params` and authenticates `Shamir.share params r s` with
`icAuthVectors`. -/
@[expose] noncomputable def icAuthShare {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (s : F) : PMF (ICAuthShareState F n) :=
  (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
    icAuthVectors (Shamir.share params r s)

/-- Assemble all parties' round-1 broadcast openings from honest state `st` and corrupt openings
`cSigs`. -/
@[expose] def icAuthOpenSigsWith {F : Type} {n : ℕ} (C : Finset (Fin n))
    (st : ICAuthShareState F n) (cSigs : (i : C) → BatchSignature F n) :
    Fin n → BatchSignature F n := fun i =>
  if hi : i ∈ C then cSigs ⟨i, hi⟩ else st.sigs i

/-- Honest round-2 verification votes cast by verifiers `k ∉ C` on all round-1 broadcast openings
`oS`. -/
@[expose] def icAuthHonestVotes {F : Type} [Add F] [Mul F] [DecidableEq F] {n : ℕ}
    (C : Finset (Fin n)) (st : ICAuthShareState F n) (oS : Fin n → BatchSignature F n)
    (k : {k : Fin n // k ∉ C}) (i : Fin n) : Bool :=
  decide ((st.checks i k.val).Verify ⟨(oS i).val, (oS i).masks k.val⟩)

/-- Assemble all round-2 verification votes from honest verification on `oS` and corrupt votes
`cVotes`. -/
@[expose] def icAuthVotesWith {F : Type} [Add F] [Mul F] [DecidableEq F] {n : ℕ}
    (C : Finset (Fin n)) (st : ICAuthShareState F n) (oS : Fin n → BatchSignature F n)
    (cVotes : (j : C) → Fin n → Bool) : Fin n → Fin n → Bool := fun j i =>
  if hj : j ∈ C then cVotes ⟨j, hj⟩ i else icAuthHonestVotes C st oS ⟨j, hj⟩ i

/-- Broadcast opened `BatchSignature`s when honest parties `i ∉ C` broadcast `st.sigs i` and
corrupt parties `i ∈ C` broadcast `adv.forgeSigs (icAuthViewOf C st) honestSigs ⟨i, hi⟩`. -/
@[expose] def icAuthOpenSigs {F : Type} {n : ℕ} (C : Finset (Fin n))
    (adv : ICAuthAdversary F n C) (st : ICAuthShareState F n) :
    Fin n → BatchSignature F n :=
  icAuthOpenSigsWith C st (adv.forgeSigs (icAuthViewOf C st) (fun k => st.sigs k.val))

/-- Verification votes `votes j i` (verifier `j` voting on party `i`'s broadcast signature): honest
verifiers `j ∉ C` compute `icAuthHonestVotes` via `CheckVec.Verify`, while corrupt verifiers
`j ∈ C` rush on honest round-2 votes via `adv.forgeVotes`. -/
@[expose] def icAuthVotes {F : Type} [Add F] [Mul F] [DecidableEq F] {n : ℕ}
    (C : Finset (Fin n)) (adv : ICAuthAdversary F n C) (st : ICAuthShareState F n) :
    Fin n → Fin n → Bool :=
  let oS := icAuthOpenSigs C adv st
  let hV := icAuthHonestVotes C st oS
  icAuthVotesWith C st oS (adv.forgeVotes (icAuthViewOf C st) oS hV)

/-- Party `i` is accepted iff at least `params.threshold + 1` verifiers vote `true`. -/
@[expose] def icAuthAccepted {F : Type} [Field F] {n : ℕ} (params : Shamir.Params F (Fin n))
    (votes : Fin n → Fin n → Bool) (i : Fin n) : Bool :=
  decide (params.threshold + 1 ≤ (Finset.univ.filter fun j => votes j i = true).card)

/-- Finset of parties accepted by at least `params.threshold + 1` verifiers. -/
@[expose] def icAuthAcceptedSet {F : Type} [Field F] {n : ℕ} (params : Shamir.Params F (Fin n))
    (votes : Fin n → Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => icAuthAccepted params votes i = true

/-- Lagrange-interpolate the secret over the accepted set `icAuthAcceptedSet params votes`. -/
@[expose] noncomputable def icAuthReconstruct {F : Type} [Field F] {n : ℕ}
    (params : Shamir.Params F (Fin n))
    (votes : Fin n → Fin n → Bool) (openedSigs : Fin n → BatchSignature F n) : F :=
  Shamir.reconstruct params (icAuthAcceptedSet params votes) fun i => (openedSigs i.val).val

/-- Two-round randomized rushing transcript `(openedSigs, votes)` produced by `adv` on honest-dealer
state `st`. -/
@[expose] noncomputable def icAuthProbTranscript {F : Type} [Add F] [Mul F] [DecidableEq F]
    {n : ℕ} (C : Finset (Fin n)) (adv : ICAuthProbAdversary F n C)
    (st : ICAuthShareState F n) :
    ProbComp ((Fin n → BatchSignature F n) × (Fin n → Fin n → Bool)) := do
  let p ← adv.run (icAuthViewOf C st) (fun k => st.sigs k.val)
  let oS := icAuthOpenSigsWith C st p.1
  let cVotes ← p.2 (icAuthHonestVotes C st oS)
  return (oS, icAuthVotesWith C st oS cVotes)

/-- Active reconstruction experiment against a stateful randomized (`ProbComp`) two-round rushing
adversary on fixed Shamir randomness `r` and secret `s`. -/
@[expose] noncomputable def icAuthProbAuthRun {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (adv : ICAuthProbAdversary F n C)
    (r : Shamir.Randomness params) (s : F) : PMF F :=
  (icAuthVectors (Shamir.share params r s)).bind fun st =>
    ((icAuthProbTranscript C adv st).eval).map fun tv =>
      icAuthReconstruct params tv.2 tv.1

/-- Honest-dealer ICP-authenticated Shamir sharing + active reconstruction experiment against a
stateful randomized (`ProbComp`) two-round rushing adversary. -/
@[expose] noncomputable def icAuthProbRun {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (adv : ICAuthProbAdversary F n C) (s : F) : PMF F :=
  (icAuthShare params s).bind fun st =>
    ((icAuthProbTranscript C adv st).eval).map fun tv =>
      icAuthReconstruct params tv.2 tv.1

/-- Honest-dealer ICP-authenticated Shamir sharing + deterministic active reconstruction
experiment. -/
@[expose] noncomputable def icAuthRun {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (adv : ICAuthAdversary F n C) (s : F) : PMF F :=
  (icAuthShare params s).map fun st =>
    icAuthReconstruct params (icAuthVotes C adv st) (icAuthOpenSigs C adv st)

/-- Evaluating `icAuthProbTranscript` on an embedded deterministic `ICAuthAdversary` yields the
pure transcript `(icAuthOpenSigs C adv st, icAuthVotes C adv st)`. -/
@[simp] theorem eval_icAuthProbTranscript_toProbAdversary
    {F : Type} [Add F] [Mul F] [DecidableEq F] {n : ℕ}
    (C : Finset (Fin n)) (adv : ICAuthAdversary F n C) (st : ICAuthShareState F n) :
    (icAuthProbTranscript C adv.toProbAdversary st).eval =
      PMF.pure (icAuthOpenSigs C adv st, icAuthVotes C adv st) := by
  simp only [icAuthProbTranscript, ICAuthAdversary.toProbAdversary, pure_bind, ProbComp.eval_pure]
  rfl

/-- Running `icAuthProbRun` on an embedded deterministic `ICAuthAdversary` agrees with
`icAuthRun`. -/
@[simp] theorem icAuthProbRun_toProbAdversary
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (params : Shamir.Params F (Fin n)) (C : Finset (Fin n)) (adv : ICAuthAdversary F n C)
    (s : F) :
    icAuthProbRun params C adv.toProbAdversary s = icAuthRun params C adv s := by
  simp [icAuthProbRun, icAuthRun, PMF.map, Function.comp_def]

private theorem icAuth_honest_always_accepted_with {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (sh : Fin n → F) (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ)
    (cSigs : (i : C) → BatchSignature F n) (cVotes : (j : C) → Fin n → Bool)
    {i : Fin n} (hi : i ∉ C) :
    let st := icAuthStateOf sh y b
    let oS := icAuthOpenSigsWith C st cSigs
    icAuthAccepted params (icAuthVotesWith C st oS cVotes) i = true := by
  intro st oS
  simp only [icAuthAccepted, decide_eq_true_eq]
  have hsub : Cᶜ ⊆ Finset.univ.filter
      (fun j => icAuthVotesWith C st oS cVotes j i = true) := by
    intro j hj
    have hjC : j ∉ C := Finset.mem_compl.mp hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [icAuthVotesWith, icAuthHonestVotes, oS, icAuthOpenSigsWith, st, icAuthStateOf,
      CheckVec.Verify, hjC, hi]
  have hcard : params.threshold + 1 ≤ Cᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  exact hcard.trans (Finset.card_le_card hsub)

/-- **Honest-party acceptance (`t < n / 2`)**: under honest majority `2 * t + 1 ≤ n` and
`|C| ≤ t`, every honest party `i ∉ C` is accepted by all `n - |C| ≥ t + 1` honest verifiers,
regardless of corrupt parties' malicious openings and votes. -/
theorem icAuth_honest_always_accepted {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthAdversary F n C)
    (sh : Fin n → F) (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ)
    {i : Fin n} (hi : i ∉ C) :
    icAuthAccepted params (icAuthVotes C adv (icAuthStateOf sh y b)) i = true :=
  icAuth_honest_always_accepted_with params h2t C hC sh y b _ _ hi

private theorem icAuth_acceptedSet_authorized_with {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (sh : Fin n → F) (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ)
    (cSigs : (i : C) → BatchSignature F n) (cVotes : (j : C) → Fin n → Bool) :
    let st := icAuthStateOf sh y b
    let oS := icAuthOpenSigsWith C st cSigs
    Shamir.authorized params (icAuthAcceptedSet params (icAuthVotesWith C st oS cVotes)) := by
  intro st oS
  have hsub : Cᶜ ⊆ icAuthAcceptedSet params (icAuthVotesWith C st oS cVotes) := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      icAuth_honest_always_accepted_with params h2t C hC sh y b cSigs cVotes
        (Finset.mem_compl.mp hi)⟩
  have hcard : params.threshold + 1 ≤ Cᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  exact hcard.trans (Finset.card_le_card hsub)

/-- Under honest majority `2 * t + 1 ≤ n` and `|C| ≤ t`, `icAuthAcceptedSet` always contains `Cᶜ`
and is therefore `Shamir.authorized`. -/
theorem icAuth_acceptedSet_authorized {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthAdversary F n C)
    (sh : Fin n → F) (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ) :
    Shamir.authorized params
      (icAuthAcceptedSet params (icAuthVotes C adv (icAuthStateOf sh y b))) :=
  icAuth_acceptedSet_authorized_with params h2t C hC sh y b _ _

/-- Whenever active reconstruction fails (`≠ s`) under honest majority and `|C| ≤ t` for arbitrary
corrupt openings `cSigs` and corrupt votes `cVotes`, some corrupt party `i ∈ C` is accepted
(`i ∈ icAuthAcceptedSet`) with an altered opened share `(oS i).val ≠ Shamir.share params r s i`. -/
theorem icAuth_accepted_forgery_with_of_ne {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (r : Shamir.Randomness params) (s : F)
    (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ)
    (cSigs : (i : C) → BatchSignature F n) (cVotes : (j : C) → Fin n → Bool)
    (hne :
      let st := icAuthStateOf (Shamir.share params r s) y b
      let oS := icAuthOpenSigsWith C st cSigs
      icAuthReconstruct params (icAuthVotesWith C st oS cVotes) oS ≠ s) :
    let st := icAuthStateOf (Shamir.share params r s) y b
    let oS := icAuthOpenSigsWith C st cSigs
    ∃ i ∈ icAuthAcceptedSet params (icAuthVotesWith C st oS cVotes),
      i ∈ C ∧ (oS i).val ≠ Shamir.share params r s i := by
  let st := icAuthStateOf (Shamir.share params r s) y b
  let oS := icAuthOpenSigsWith C st cSigs
  let votes := icAuthVotesWith C st oS cVotes
  have hauth :=
    icAuth_acceptedSet_authorized_with params h2t C hC (Shamir.share params r s) y b cSigs cVotes
  obtain ⟨i, hiA, hiNe⟩ : ∃ i ∈ icAuthAcceptedSet params votes,
      (oS i).val ≠ Shamir.share params r s i := by
    by_contra! hall
    refine hne ?_
    rw [icAuthReconstruct, show (fun x : icAuthAcceptedSet params votes => (oS x.val).val) =
        fun x => Shamir.share params r s x.val from funext fun x => hall x.val x.property]
    exact Shamir.reconstruct_share_eq_secret params r s hauth
  have hiC : i ∈ C := by
    by_contra h
    exact hiNe (by simp [oS, icAuthOpenSigsWith, st, icAuthStateOf, h])
  exact ⟨i, hiA, hiC, hiNe⟩

private theorem icAuth_corrupt_forgery_with_of_ne {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (r : Shamir.Randomness params) (s : F)
    (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ)
    (cSigs : (i : C) → BatchSignature F n) (cVotes : (j : C) → Fin n → Bool)
    (hne :
      let st := icAuthStateOf (Shamir.share params r s) y b
      let oS := icAuthOpenSigsWith C st cSigs
      icAuthReconstruct params (icAuthVotesWith C st oS cVotes) oS ≠ s) :
    let st := icAuthStateOf (Shamir.share params r s) y b
    let oS := icAuthOpenSigsWith C st cSigs
    ∃ i ∈ C, ∃ j ∈ Cᶜ,
      (oS i).val ≠ Shamir.share params r s i ∧
        (st.checks i j).Verify ⟨(oS i).val, (oS i).masks j⟩ := by
  let st := icAuthStateOf (Shamir.share params r s) y b
  let oS := icAuthOpenSigsWith C st cSigs
  let votes := icAuthVotesWith C st oS cVotes
  obtain ⟨i, hiA, hiC, hiNe⟩ :=
    icAuth_accepted_forgery_with_of_ne params h2t C hC r s y b cSigs cVotes hne
  obtain ⟨j, hjF, hjNotC⟩ : ∃ j ∈ Finset.univ.filter (fun j => votes j i = true), j ∉ C := by
    by_contra! hallJ
    have hle := Finset.card_le_card hallJ
    have hacc : params.threshold + 1 ≤ (Finset.univ.filter fun j => votes j i = true).card := by
      simpa [icAuthAccepted] using (Finset.mem_filter.mp hiA).2
    omega
  exact ⟨i, hiC, j, Finset.mem_compl.mpr hjNotC, hiNe,
    by simpa [votes, icAuthVotesWith, icAuthHonestVotes, hjNotC] using
      (Finset.mem_filter.mp hjF).2⟩

/-- Whenever active reconstruction fails (`≠ s`) under honest majority and `|C| ≤ t`, some
corrupt party `i ∈ C` broadcasts a modified share verified by some honest verifier `j ∈ Cᶜ`. -/
theorem icAuth_corrupt_forgery_of_ne {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthAdversary F n C) (r : Shamir.Randomness params) (s : F)
    (y : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ)
    (hne : icAuthReconstruct params
        (icAuthVotes C adv (icAuthStateOf (Shamir.share params r s) y b))
        (icAuthOpenSigs C adv (icAuthStateOf (Shamir.share params r s) y b)) ≠ s) :
    ∃ i ∈ C, ∃ j ∈ Cᶜ,
      let st := icAuthStateOf (Shamir.share params r s) y b
      let oS := icAuthOpenSigs C adv st
      (oS i).val ≠ Shamir.share params r s i ∧
        (st.checks i j).Verify ⟨(oS i).val, (oS i).masks j⟩ :=
  icAuth_corrupt_forgery_with_of_ne params h2t C hC r s y b _ _ hne

private lemma icAuthViewOf_eq_of_eq_on_corrupt {F : Type} [Field F] {n : ℕ}
    (C : Finset (Fin n)) (sh : Fin n → F) (y : Fin n → Fin n → F)
    {b₁ b₂ : Fin n × Fin n → Fˣ} (hEq : ∀ k, ∀ j ∈ C, b₁ (k, j) = b₂ (k, j)) :
    icAuthViewOf C (icAuthStateOf sh y b₁) = icAuthViewOf C (icAuthStateOf sh y b₂) := by
  refine ICAuthCoalitionView.ext rfl (funext fun k => funext fun ⟨j, hj⟩ => ?_)
  simp [icAuthViewOf, icAuthStateOf, hEq k j hj]

/-- Honest-verifier key conditioning bound for `icAuthProbAuthRun`: because coalition `C`'s
sharing-phase view and all honest round-1 broadcast openings are independent of honest-verifier
unit keys `{p : Fin n × Fin n // p.2 ∉ C}`, conditioning on `(y, b_C)` and round-1 corrupt
openings fixes all broadcast openings `oS` before honest-verifier keys are sampled. Thus, if every
reconstruction failure (`≠ s`) implies a bad event `Bad y oS` depending only on honest-verifier
keys and holding with probability at most `q` under uniform `b : Fin n × Fin n → Fˣ`,
then `icAuthProbAuthRun params C adv r s` fails with probability at most `q`. -/
theorem icAuthProbAuthRun_ne_le_of_honestKeyEvent
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (C : Finset (Fin n))
    (adv : ICAuthProbAdversary F n C) (r : Shamir.Randomness params) (s : F)
    (Bad : (Fin n → Fin n → F) → (Fin n → BatchSignature F n) → Set (Fin n × Fin n → Fˣ))
    {q : ℝ}
    (hIndep : ∀ y oS {b₁ b₂ : Fin n × Fin n → Fˣ},
      (∀ p : Fin n × Fin n, p.2 ∉ C → b₁ p = b₂ p) → (b₁ ∈ Bad y oS ↔ b₂ ∈ Bad y oS))
    (hFail : ∀ y b (cSigs : (i : C) → BatchSignature F n) (cVotes : (j : C) → Fin n → Bool),
      let st := icAuthStateOf (Shamir.share params r s) y b
      let oS := icAuthOpenSigsWith C st cSigs
      icAuthReconstruct params (icAuthVotesWith C st oS cVotes) oS ≠ s → b ∈ Bad y oS)
    (hBound : ∀ y oS,
      ((PMF.uniformOfFintype (Fin n × Fin n → Fˣ)).toOuterMeasure (Bad y oS)).toReal ≤ q) :
    ((icAuthProbAuthRun params C adv r s).toOuterMeasure {s' | s' ≠ s}).toReal ≤ q := by
  let sh := Shamir.share params r s
  let eC := Equiv.piEquivPiSubtypeProd (fun p : Fin n × Fin n => p.2 ∈ C) (fun _ => Fˣ)
  have hq : 0 ≤ q := ENNReal.toReal_nonneg.trans (hBound 0 fun _ => ⟨0, 0⟩)
  refine (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hq).mp ?_
  rw [icAuthProbAuthRun, icAuthVectors, PMF.bind_map, ← PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun y => ?_
  rw [PMF.bind_map, ← PMF.uniformOfFintype_map_equiv eC.symm, PMF.bind_map,
    ← PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun bIn => ?_
  rw [PMF.bind_map]
  dsimp only [Function.comp_def]
  let st₀ := icAuthStateOf sh y (eC.symm (bIn, fun _ => 1))
  have hstep : (fun bOut : {p : Fin n × Fin n // p.2 ∉ C} → Fˣ =>
      ((icAuthProbTranscript C adv (icAuthStateOf sh y (eC.symm (bIn, bOut)))).eval).map
        fun tv => icAuthReconstruct params tv.2 tv.1) =
      fun bOut =>
        ((adv.run (icAuthViewOf C st₀) (fun k => st₀.sigs k.val)).eval).bind fun p =>
          let st := icAuthStateOf sh y (eC.symm (bIn, bOut))
          let oS := icAuthOpenSigsWith C st₀ p.1
          ((p.2 (icAuthHonestVotes C st oS)).eval).map fun cVotes =>
            icAuthReconstruct params (icAuthVotesWith C st oS cVotes) oS := by
    funext bOut
    have hv : icAuthViewOf C (icAuthStateOf sh y (eC.symm (bIn, bOut))) = icAuthViewOf C st₀ :=
      icAuthViewOf_eq_of_eq_on_corrupt C sh y fun k j hj => by
        simp [eC, Equiv.piEquivPiSubtypeProd, hj]
    simp only [icAuthProbTranscript, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map, hv]
    rfl
  rw [hstep, PMF.bind_comm]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun p => ?_
  let oS := icAuthOpenSigsWith C st₀ p.1
  refine (PMF.toOuterMeasure_bind_le_mul_ennreal _ _
    {bOut | eC.symm (bIn, bOut) ∈ Bad y oS} {s' | s' ≠ s}
    (q₁ := ENNReal.ofReal q) (q₂ := 1) ?_ (fun _ _ _ => PMF.toOuterMeasure_le_one _ _)
    fun bOut _ hbNot => ?_).trans_eq (mul_one _)
  · have hfst := PMF.toOuterMeasure_uniformOfFintype_fst (eC.trans (Equiv.prodComm _ _))
      (fun bOut => eC.symm (bIn, bOut) ∈ Bad y oS)
    have hset : {b : Fin n × Fin n → Fˣ |
        eC.symm (bIn, ((eC.trans (Equiv.prodComm _ _)) b).1) ∈ Bad y oS} = Bad y oS :=
      Set.ext fun b => hIndep y oS fun ij hij => by simp [eC, Equiv.piEquivPiSubtypeProd, hij]
    rw [← hfst, hset]
    exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hq).mpr (hBound y oS)
  · have hconst : (fun cVotes : (j : C) → Fin n → Bool =>
        icAuthReconstruct params
          (icAuthVotesWith C (icAuthStateOf sh y (eC.symm (bIn, bOut))) oS cVotes) oS) =
        Function.const _ s := funext fun cVotes => by
      by_contra hne
      exact hbNot (hFail y (eC.symm (bIn, bOut)) p.1 cVotes hne)
    let st := icAuthStateOf sh y (eC.symm (bIn, bOut))
    change (PMF.map (fun cVotes => icAuthReconstruct params (icAuthVotesWith C st oS cVotes) oS)
      _).toOuterMeasure {s' | s' ≠ s} = 0
    rw [hconst, PMF.map_const]
    simp

/-- **Fixed-Randomness Robust Reconstruction Soundness (`ProbComp` two-round rushing,
`t < n / 2`)**: for any fixed degree-`t` Shamir randomness `r` and secret `s`, authenticating
`Shamir.share params r s` with honest-dealer `ICSignature` check vectors recovers `s` except with
probability at most `t * (n - t) / (|F| - 1)` against any stateful randomized (`ProbComp`)
two-round rushing active coalition `|C| ≤ t` (`2 * t + 1 ≤ n`). -/
theorem icAuthProbAuth_reconstruct_sound_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthProbAdversary F n C) (r : Shamir.Randomness params) (s : F) :
    ((icAuthProbAuthRun params C adv r s).toOuterMeasure {s' | s' ≠ s}).toReal ≤
      ((params.threshold * (n - params.threshold) : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  let sh := Shamir.share params r s
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hne : Fintype.card F - 1 ≠ 0 := by omega
  let badPair (y : Fin n → Fin n → F) (oS : Fin n → BatchSignature F n)
      (ij : Fin n × Fin n) : Set (Fin n × Fin n → Fˣ) :=
    {b | (oS ij.1).val ≠ sh ij.1 ∧
      ((icAuthStateOf sh y b).checks ij.1 ij.2).Verify ⟨(oS ij.1).val, (oS ij.1).masks ij.2⟩}
  let Bad (y : Fin n → Fin n → F) (oS : Fin n → BatchSignature F n) :
      Set (Fin n × Fin n → Fˣ) :=
    ⋃ ij ∈ C ×ˢ Cᶜ, badPair y oS ij
  refine icAuthProbAuthRun_ne_le_of_honestKeyEvent params C adv r s Bad
    (fun y oS {b₁ b₂} hEq => by
      simp only [Bad, Set.mem_iUnion₂, Finset.mem_product, Finset.mem_compl]
      exact exists_congr fun ij => exists_congr fun hij => by
        simp [badPair, icAuthStateOf, hEq ij hij.2])
    (fun y b cSigs cVotes hfail =>
      let ⟨i, hiC, j, hjCc, h1', h2'⟩ :=
        icAuth_corrupt_forgery_with_of_ne params h2t C hC r s y b cSigs cVotes hfail
      Set.mem_biUnion (x := (i, j)) (Finset.mem_product.mpr ⟨hiC, hjCc⟩) ⟨h1', h2'⟩)
    fun y oS => ?_
  have hle : (PMF.uniformOfFintype (Fin n × Fin n → Fˣ)).toOuterMeasure (Bad y oS) ≤
      ((params.threshold * (n - params.threshold) : ℕ) : ℝ≥0∞) *
        ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    refine (MeasureTheory.measure_biUnion_finset_le
      (μ := (PMF.uniformOfFintype (Fin n × Fin n → Fˣ)).toOuterMeasure)
      (C ×ˢ Cᶜ) (badPair y oS)).trans
      ((Finset.sum_le_card_nsmul _ _ (((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹)
        fun ij _ => ?_).trans ?_)
    · refine PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update ij (badPair y oS ij)
        (q := ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹) fun b => ?_
      refine (PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton ?_).trans_eq
        (by rw [Fintype.card_units])
      intro u₁ hu₁ u₂ hu₂
      exact verify_forge_subsingleton ⟨sh ij.1, y ij.1 ij.2⟩
        ⟨(oS ij.1).val, (oS ij.1).masks ij.2⟩ hu₁.1
        (by simpa [badPair, icAuthStateOf] using hu₁.2)
        (by simpa [badPair, icAuthStateOf] using hu₂.2)
    · rw [nsmul_eq_mul, Finset.card_product, Finset.card_compl, Fintype.card_fin]
      exact mul_le_mul' (Nat.cast_le.mpr (mul_sub_le_threshold hC h2t)) le_rfl
  rw [div_eq_mul_inv, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (le_of_lt h1)]
  ennreal_to_real using hle

/-- **Honest-Dealer ICP-Authenticated Shamir Reconstruction Soundness (`ProbComp` two-round
rushing, `t < n / 2`)**: under honest majority `2 * t + 1 ≤ n`, against any stateful randomized
(`ProbComp`) two-round rushing active coalition `C` of size `≤ t`, `icAuthProbRun` recovers the
exact secret `s` except with probability at most `t * (n - t) / (|F| - 1)`. -/
theorem icAuthProb_reconstruct_sound_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : ICAuthProbAdversary F n C) (s : F) :
    ((icAuthProbRun params C adv s).toOuterMeasure {s' | s' ≠ s}).toReal ≤
      ((params.threshold * (n - params.threshold) : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  have h1R : (1 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨(0 : F), 1, zero_ne_one⟩
  have hq : 0 ≤ ((params.threshold * (n - params.threshold) : ℕ) : ℝ) /
      ((Fintype.card F : ℝ) - 1) :=
    div_nonneg (Nat.cast_nonneg _) (by linarith)
  rw [icAuthProbRun, icAuthShare, PMF.bind_bind]
  exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hq).mp
    (PMF.toOuterMeasure_bind_le _ _ _ fun r =>
      (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hq).mpr
        (icAuthProbAuth_reconstruct_sound_le params h2t C hC adv r s))

/-- Bijection masking all honest-party check vectors held by corrupt verifiers `j ∈ C`. -/
private def icAuthMaskEquiv {F : Type} [Field F] {n : ℕ} (C : Finset (Fin n)) (sh : Fin n → F) :
    ((Fin n → Fin n → F) × (Fin n × Fin n → Fˣ)) ≃
      ((Fin n → Fin n → F) × (Fin n × Fin n → Fˣ)) where
  toFun p :=
    (fun k j => if k ∉ C ∧ j ∈ C then sh k + p.1 k j * (p.2 (k, j) : F) else p.1 k j, p.2)
  invFun q :=
    (fun k j =>
      if k ∉ C ∧ j ∈ C then (q.1 k j - sh k) * (((q.2 (k, j))⁻¹ : Fˣ) : F) else q.1 k j, q.2)
  left_inv p := by
    rcases p with ⟨y, b⟩
    refine Prod.ext (funext fun k => funext fun j => ?_) rfl
    by_cases h : k ∉ C ∧ j ∈ C <;> simp [h]
  right_inv q := by
    rcases q with ⟨z, b⟩
    refine Prod.ext (funext fun k => funext fun j => ?_) rfl
    by_cases h : k ∉ C ∧ j ∈ C <;> simp [h]

/-- Reconstructs a coalition view from coalition shares `shC : C → F` and masked randomness
`(z, b)` without accessing any honest party's share. -/
private def icAuthSimViewOf {F : Type} [Field F] {n : ℕ} (C : Finset (Fin n)) (shC : C → F)
    (z : Fin n → Fin n → F) (b : Fin n × Fin n → Fˣ) : ICAuthCoalitionView F n C where
  sigs i := ⟨shC i, z i.val⟩
  checks k j :=
    if hk : k ∈ C then ⟨(b (k, j.val) : F), shC ⟨k, hk⟩ + z k j.val * (b (k, j.val) : F)⟩
    else ⟨(b (k, j.val) : F), z k j.val⟩

/-- Secret-independent coalition view simulator for `icAuthShare`. -/
noncomputable def icAuthViewSim {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Finset (Fin n)) : PMF (ICAuthCoalitionView F n C) :=
  (PMF.uniformOfFintype (C → F)).bind fun shC =>
    (PMF.uniformOfFintype ((Fin n → Fin n → F) × (Fin n × Fin n → Fˣ))).map fun p =>
      icAuthSimViewOf C shC p.1 p.2

/-- For every secret `s` and coalition `C` of size `≤ t`, the exact marginal distribution of `C`'s
sharing-phase view equals the secret-independent simulator `icAuthViewSim C`. -/
theorem icAuth_view_eq_sim {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold) (s : F) :
    (icAuthShare params s).map (icAuthViewOf C) = icAuthViewSim C := by
  have hinner : ∀ r : Shamir.Randomness params,
      (icAuthVectors (Shamir.share params r s)).map (icAuthViewOf C) =
        (PMF.uniformOfFintype ((Fin n → Fin n → F) × (Fin n × Fin n → Fˣ))).map fun p =>
          icAuthSimViewOf C (fun i : C => Shamir.share params r s i.val) p.1 p.2 := by
    intro r
    rw [icAuthVectors, PMF.map_comp]
    relabel_uniform (icAuthMaskEquiv C (Shamir.share params r s))
    dsimp only [Function.comp_def, icAuthViewOf, icAuthStateOf, icAuthSimViewOf, icAuthMaskEquiv,
      Equiv.coe_fn_mk]
    congr 1
    · funext ⟨i, hi⟩
      ext <;> simp [hi]
    · funext k ⟨j, hj⟩
      by_cases hk : k ∈ C <;> simp [hk, hj]
  rw [icAuthShare, PMF.map_bind]
  simp_rw [hinner]
  rw [icAuthViewSim, ← Shamir.uniformOfFintype_map_restrict_share params C hC s, PMF.bind_map]
  rfl

/-- **Honest-Dealer ICP-Authenticated Shamir Perfect Privacy**: for any coalition `C` with
`C.card ≤ t`, the full sharing-phase view of `C` (Shamir shares, IC masks, and all check
vectors held by `C`) has the exact same distribution for any two secrets `s₁, s₂ : F`. -/
theorem icAuth_privacy {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold) (s₁ s₂ : F) :
    (icAuthShare params s₁).map (icAuthViewOf C) =
      (icAuthShare params s₂).map (icAuthViewOf C) := by
  rw [icAuth_view_eq_sim params C hC s₁, icAuth_view_eq_sim params C hC s₂]

end Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir
