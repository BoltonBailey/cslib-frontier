/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.ElGamalMixnet
public import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Idealized Verifiable Voting and Homomorphic ElGamal Election Steps

This module formalizes end-to-end (E2E) verifiable election domain records, static game-based
security experiments, and algebraic / exact-`PMF` intermediate steps motivated by homomorphic
ElGamal voting ([CramerGennaroSchoenmakers1997]; [Adida2008]), game-based ballot privacy
([BernhardEtAl2015]), and receipt-freeness ([Benaloh2006]), built directly on
`Cslib.Crypto.Protocols.ElGamalMixnet`.

## Model and scope

All voting-scheme theorems in this module are **idealized algebraic or exact-`PMF` steps** rather
than the full cryptographic endpoints of the cited papers:

* **Idealized-ZK Helios model (`idealHeliosScheme`)**: `idealHeliosScheme n g` carries no plaintext
  vote or randomness on the bulletin board (`Proof := Unit`, `TallyProof := Unit`) and does not
  hardwire `sk` into `verifyTally`. Instead, `verifyBallot` checks the idealized existential
  `{0, 1}` ciphertext membership relation `∃ v r, b.payload = enc g pk (voteScalar v • g) r`, and
  `verifyTally` checks the idealized existential Chaum–Pedersen decryption relation
  `∃ sk', pk = sk' • g ∧ res.tally = dec sk' (boardCiphertextSum board)`. Random-oracle
  Fiat–Shamir NIZK soundness/extraction and small-range discrete-log tally extraction are out of
  scope.
* **Static full-profile ballot privacy (`BallotPrivacyGame`)**: `BallotPrivacyGame` casts each
  voter's ballot independently via `scheme.cast` (`castProfile`), passes the resulting board through
  a post-processing channel `mixBoard` (such as `mixHeliosBoard`, or `PMF.pure` for direct posting),
  tallies via `scheme.tally`, and hands `(board, tally)` to `distinguisher`. It is a static
  left-or-right full-profile game rather than adaptive `BPRIV` from [BernhardEtAl2015] (which
  includes corrupt voters, ballot-casting oracles, and a tally simulator).
* **Static two-ciphertext computational swap (`swappedBallotPairGame`)**:
  `swappedBallotPair_indistinguishable_of_indcpa` and `elGamalTwoVoterSwap_indistinguishable_of_ddh`
  prove uniform strict-PPT indistinguishability of two-ciphertext swapped-bit pairs under
  `Encryption.INDCPA` and `PrimeOrderGroupFamily.DDH`, via certified `IsPPT` hybrid reductions
  (`swappedBallotHop₀`, `swappedBallotHop₁`). They do not include `idealHeliosScheme`, tallying, or
  ballot/tally proofs.
* **Boundary witnesses**: general negative witnesses
  (`unvalidatedIdealHelios_ballotStuffing_succProbability_one`,
  `mixedIdealHelios_ballotPrivacy_advantage_one_of_ne_tally`,
  `receiptRevealingIdealHelios_breaks_receiptFreeness`,
  `swappedBallotPairGame_plaintext_advantage_one`) and inline `private example` non-vacuity checks
  over `ZMod 5` exercise each game's boundaries without cluttering the public API.

## Main definitions

* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.Ballot`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.Receipt`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.BulletinBoard`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.TallyResult`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.VotingScheme`: core E2E verifiable voting
  domain structures.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.castProfile`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.BallotPrivacyGame`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.UniversalVerifiabilityGame`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.ReceiptFreenessGame`: independent voter casting
  and canonical `Game`-based security experiments.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.voteScalar`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.tallyBool`: binary vote embedding and exact yes
  count.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.idealHeliosScheme`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.unvalidatedIdealHeliosScheme`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.mixHeliosBoard`: idealized-ZK Helios homomorphic
  ElGamal voting scheme, unvalidated ballot-stuffing variant, and mix-rerandomization channel.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.swappedBallotPairGame`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.swappedBallotHop₀`,
  `Cslib.Crypto.Protocols.Voting.VerifiableVoting.swappedBallotHop₁`: static two-ciphertext
  swapped-bit experiment and certified PPT hybrid reductions.

## Main results

* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.exists_perm_of_tallyBool_eq`: two binary vote
  profiles have equal tally iff they agree up to a voter permutation.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.idealHelios_tally_correct`: algebraic
  homomorphic ElGamal tallying step decrypting the sum of encrypted binary votes to
  `(tallyBool v : ZMod q) • g`.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.idealHelios_universalVerifiability_sound`,
  `idealHelios_universalVerifiability_succProbability_zero`: idealized-ZK universal-verifiability
  soundness step (`Game.succProbability = 0`).
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.mixedIdealHelios_ballotPrivacy_advantage_zero`,
  `mixedIdealHelios_ballotPrivacy_indistinguishableWithin`: exact `0`-advantage static ballot
  privacy step for equal-tally binary profiles cast through `idealHeliosScheme.cast` and
  `mixHeliosBoard`.
* `Cslib.Crypto.Protocols.Voting.VerifiableVoting.swappedBallotPair_indistinguishable_of_indcpa`,
  `elGamalTwoVoterSwap_indistinguishable_of_ddh`: computational two-ciphertext swapped-bit
  indistinguishability under `Encryption.INDCPA` and `PrimeOrderGroupFamily.DDH`.
* `receiptRevealingIdealHelios_breaks_receiptFreeness`,
  `reEncryptedIdealHelios_coercer_check_prob`: receipt-freeness impossibility (`Game.advantage = 1`)
  for randomness-revealing `idealHeliosScheme` and exact re-encryption unbinding probability
  `(q : ℝ)⁻¹`.

## References

* [R. Cramer, R. Gennaro, B. Schoenmakers, *A Secure and Optimally Efficient Multi-Authority
  Election Scheme*, EUROCRYPT 1997][CramerGennaroSchoenmakers1997].
* [J. Benaloh, *Simple Verifiable Elections*, EVT 2006][Benaloh2006].
* [B. Adida, *Helios: Web-based Open-Audit Voting*, USENIX Security 2008][Adida2008].
* [D. Bernhard, V. Cortier, D. Galindo, O. Pereira, B. Warinschi, *SoK: A Comprehensive Analysis
  of Game-Based Ballot Privacy Definitions*, IEEE S&P 2015][BernhardEtAl2015].
-/

public section

namespace Cslib.Crypto.Protocols.Voting.VerifiableVoting

open Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.ElGamalMixnet
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Core E2E verifiable voting domain structures -/

/-- A cast ballot pairing an encrypted vote `payload` with a ballot-validity `validityProof`. -/
@[ext]
structure Ballot (Payload Proof : Type*) where
  /-- Encrypted vote payload published on the bulletin board. -/
  payload : Payload
  /-- Validity witness or proof certifying that `payload` encodes an admissible vote. -/
  validityProof : Proof

/-- Decidable equality on `Ballot` when payload and proof equality are decidable. -/
instance Ballot.instDecidableEq {Payload Proof : Type*} [DecidableEq Payload] [DecidableEq Proof] :
    DecidableEq (Ballot Payload Proof)
  | ⟨p₁, w₁⟩, ⟨p₂, w₂⟩ =>
    if hp : p₁ = p₂ then
      if hw : w₁ = w₂ then isTrue (by subst hp hw; rfl)
      else isFalse fun h => hw (by cases h; rfl)
    else isFalse fun h => hp (by cases h; rfl)

/-- Voter-held audit receipt carrying a verification `token`. -/
@[ext]
structure Receipt (Token : Type*) where
  /-- Receipt artifact returned to the voter upon casting (e.g., encryption randomness). -/
  token : Token

/-- Decidable equality on `Receipt` when token equality is decidable. -/
instance Receipt.instDecidableEq {Token : Type*} [DecidableEq Token] :
    DecidableEq (Receipt Token)
  | ⟨t₁⟩, ⟨t₂⟩ =>
    if ht : t₁ = t₂ then isTrue (by subst ht; rfl)
    else isFalse fun h => ht (by cases h; rfl)

/-- Public append-only election bulletin board indexing each voter's published ballot. -/
@[ext]
structure BulletinBoard (Voter Payload Proof : Type*) where
  /-- Published ballot recorded for each voter index. -/
  entries : Voter → Ballot Payload Proof

/-- Published election tally paired with its universal-verifiability proof artifact. -/
@[ext]
structure TallyResult (Tally TallyProof : Type*) where
  /-- Announced election outcome. -/
  tally : Tally
  /-- Publicly checkable proof certifying consistency of `tally` with the bulletin board. -/
  tallyProof : TallyProof

/-- Decidable equality on `TallyResult` when tally and tally-proof equality are decidable. -/
instance TallyResult.instDecidableEq {Tally TallyProof : Type*} [DecidableEq Tally]
    [DecidableEq TallyProof] : DecidableEq (TallyResult Tally TallyProof)
  | ⟨t₁, p₁⟩, ⟨t₂, p₂⟩ =>
    if ht : t₁ = t₂ then
      if hp : p₁ = p₂ then isTrue (by subst ht hp; rfl)
      else isFalse fun h => hp (by cases h; rfl)
    else isFalse fun h => ht (by cases h; rfl)

/-- An abstract end-to-end verifiable voting scheme with probabilistic ballot casting, public
ballot and tally verification, tally computation, and receipt verification. -/
structure VotingScheme (Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*) where
  /-- Probabilistically cast a vote under election public key `pk`, outputting a published
  ballot and a voter receipt. -/
  cast : PK → Vote → PMF (Ballot Payload Proof × Receipt Token)
  /-- Publicly verify that a published ballot encodes an admissible vote under `pk`. -/
  verifyBallot : PK → Ballot Payload Proof → Bool
  /-- Compute the election tally and tally verification proof from the bulletin board using
  `sk`. -/
  tally : PK → SK → BulletinBoard Voter Payload Proof → TallyResult Tally TallyProof
  /-- Publicly verify that an announced `TallyResult` is consistent with the bulletin board. -/
  verifyTally : PK → BulletinBoard Voter Payload Proof → TallyResult Tally TallyProof → Bool
  /-- Check whether a voter receipt opens `ballot` to `vote` under `pk`. -/
  verifyReceipt : PK → Vote → Ballot Payload Proof → Receipt Token → Bool

/-! ### Canonical `Game`-based security experiments -/

/-- Independently cast each voter's ballot in a `Fin n` vote profile using `cast`, discarding voter
receipts to form the initial `BulletinBoard` distribution. -/
@[expose] noncomputable def castProfile {Vote PK Payload Proof Token : Type*}
    (cast : PK → Vote → PMF (Ballot Payload Proof × Receipt Token)) (pk : PK) :
    ∀ {n : ℕ}, (Fin n → Vote) → PMF (BulletinBoard (Fin n) Payload Proof)
  | 0, _ => PMF.pure ⟨Fin.elim0⟩
  | _ + 1, v =>
    (cast pk (v 0)).bind fun ⟨b, _⟩ =>
      (castProfile cast pk (Fin.tail v)).map fun rest =>
        ⟨Fin.cons b rest.entries⟩

/-- Every board in the support of `castProfile` has each voter's ballot drawn from the support of
`cast pk (v i)`. -/
private theorem forall_mem_support_of_mem_support_castProfile
    {Vote PK Payload Proof Token : Type*}
    (cast : PK → Vote → PMF (Ballot Payload Proof × Receipt Token)) (pk : PK) :
    ∀ {n : ℕ} {v : Fin n → Vote} {board : BulletinBoard (Fin n) Payload Proof},
    board ∈ (castProfile cast pk v).support →
    ∀ i : Fin n, ∃ rcpt : Receipt Token, (board.entries i, rcpt) ∈ (cast pk (v i)).support
  | 0, _, _, _, i => Fin.elim0 i
  | _ + 1, _, _, hmem, i => by
    unfold castProfile at hmem
    supp_cases hmem with ⟨⟨b, r⟩, hbr, rest, hrest, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨r, hbr⟩
    · exact forall_mem_support_of_mem_support_castProfile cast pk hrest j

/-- Static left-or-right full-profile ballot-privacy game (an idealized step motivated by
[BernhardEtAl2015], without adaptive ballot-casting oracles, corrupt voters, or tally simulators):
casts each voter's ballot independently via `scheme.cast` (`castProfile`), passes the assembled
board through `mixBoard` (e.g., an ElGamal mixnet, or `PMF.pure` for direct posting), tallies via
`scheme.tally`, and hands `(board, tally)` to `distinguisher`. -/
structure BallotPrivacyGame (n : ℕ) (Vote PK SK Payload Proof Token Tally TallyProof : Type*) where
  /-- Voting scheme under evaluation. -/
  scheme : VotingScheme (Fin n) Vote PK SK Payload Proof Token Tally TallyProof
  /-- Election public key. -/
  pk : PK
  /-- Election secret key used to compute the announced tally. -/
  sk : SK
  /-- Left challenge vote profile (`bit = false`). -/
  profile₀ : Fin n → Vote
  /-- Right challenge vote profile (`bit = true`). -/
  profile₁ : Fin n → Vote
  /-- Board post-processing channel applied to the cast bulletin board (e.g., a mixnet or
  `PMF.pure`). -/
  mixBoard : BulletinBoard (Fin n) Payload Proof → PMF (BulletinBoard (Fin n) Payload Proof)
  /-- Distinguisher observing the published bulletin board and announced tally result. -/
  distinguisher : BulletinBoard (Fin n) Payload Proof → TallyResult Tally TallyProof → Game

namespace BallotPrivacyGame

/-- The left (`bit = false`) or right (`bit = true`) static ballot-privacy experiment as a
`Game`. -/
@[expose] noncomputable def world
    {n : ℕ} {Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : BallotPrivacyGame n Vote PK SK Payload Proof Token Tally TallyProof)
    (bit : Bool) : Game :=
  (castProfile G.scheme.cast G.pk (if bit then G.profile₁ else G.profile₀)).bind fun rawBoard =>
    (G.mixBoard rawBoard).bind fun board =>
      G.distinguisher board (G.scheme.tally G.pk G.sk board)

/-- Left world (`bit = false`) simplifies to casting `profile₀` via `scheme.cast`. -/
@[simp, scoped grind =]
theorem world_false {n : ℕ} {Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : BallotPrivacyGame n Vote PK SK Payload Proof Token Tally TallyProof) :
    G.world false = (castProfile G.scheme.cast G.pk G.profile₀).bind fun rawBoard =>
      (G.mixBoard rawBoard).bind fun board =>
        G.distinguisher board (G.scheme.tally G.pk G.sk board) := rfl

/-- Right world (`bit = true`) simplifies to casting `profile₁` via `scheme.cast`. -/
@[simp, scoped grind =]
theorem world_true {n : ℕ} {Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : BallotPrivacyGame n Vote PK SK Payload Proof Token Tally TallyProof) :
    G.world true = (castProfile G.scheme.cast G.pk G.profile₁).bind fun rawBoard =>
      (G.mixBoard rawBoard).bind fun board =>
        G.distinguisher board (G.scheme.tally G.pk G.sk board) := rfl

end BallotPrivacyGame

/-- Universal verifiability / tally-integrity soundness game: an adversary outputs a candidate
`(board, result)` pair and wins iff every ballot verifies, `verifyTally` accepts, and the
ground-truth validity predicate `validTally board result` fails. -/
structure UniversalVerifiabilityGame
    (Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*) [Fintype Voter] where
  /-- Voting scheme under evaluation. -/
  scheme : VotingScheme Voter Vote PK SK Payload Proof Token Tally TallyProof
  /-- Election public key. -/
  pk : PK
  /-- Ground-truth valid-tally predicate certifying that all ballots decode to valid votes and
  `result.tally` equals their exact tally. -/
  validTally : BulletinBoard Voter Payload Proof → TallyResult Tally TallyProof → Prop
  /-- Decidability of `validTally` so the game outputs a Boolean event. -/
  decValid : DecidablePred
    (fun p : BulletinBoard Voter Payload Proof × TallyResult Tally TallyProof =>
      validTally p.1 p.2)
  /-- Forgery adversary producing a candidate bulletin board and tally result. -/
  adversary : PMF (BulletinBoard Voter Payload Proof × TallyResult Tally TallyProof)

namespace UniversalVerifiabilityGame

/-- Boolean check whether every voter entry on `board` passes `scheme.verifyBallot pk`. -/
@[expose] def allBallotsValid {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    [Fintype Voter]
    (G : UniversalVerifiabilityGame Voter Vote PK SK Payload Proof Token Tally TallyProof)
    (board : BulletinBoard Voter Payload Proof) : Bool :=
  @decide (∀ i : Voter, G.scheme.verifyBallot G.pk (board.entries i) = true)
    (Fintype.decidableForallFintype)

/-- The universal-verifiability soundness experiment as a `Game`: succeeds iff all ballots verify,
the tally verifies, and the ground-truth validity predicate fails. -/
@[expose] noncomputable def run
    {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*} [Fintype Voter]
    (G : UniversalVerifiabilityGame Voter Vote PK SK Payload Proof Token Tally TallyProof) : Game :=
  G.adversary.map fun ⟨board, res⟩ =>
    G.allBallotsValid board && G.scheme.verifyTally G.pk board res &&
      !(@decide (G.validTally board res) (G.decValid (board, res)))

/-- Characterization of when `allBallotsValid` evaluates to `true`. -/
@[simp, scoped grind =]
theorem allBallotsValid_eq_true_iff
    {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*} [Fintype Voter]
    (G : UniversalVerifiabilityGame Voter Vote PK SK Payload Proof Token Tally TallyProof)
    (board : BulletinBoard Voter Payload Proof) :
    G.allBallotsValid board = true ↔
      ∀ i : Voter, G.scheme.verifyBallot G.pk (board.entries i) = true := by
  simp only [allBallotsValid, decide_eq_true_eq]

end UniversalVerifiabilityGame

/-- Single-voter receipt-freeness game (omitting the bulletin board and election tally): compares an
honest coerced voter casting `vFake` (`bit = false`) against an evasive voter casting `vReal` and
running `fakeReceipt` to forge a coercer-facing receipt (`bit = true`). -/
structure ReceiptFreenessGame (Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*) where
  /-- Voting scheme under evaluation. -/
  scheme : VotingScheme Voter Vote PK SK Payload Proof Token Tally TallyProof
  /-- Election public key. -/
  pk : PK
  /-- Voter's genuinely intended vote (`bit = true`). -/
  vReal : Vote
  /-- Coercer's demanded vote (`bit = false`). -/
  vFake : Vote
  /-- Fake-receipt simulator invoked by an evasive voter who cast `vReal`. -/
  fakeReceipt : PK → Vote → Vote → Ballot Payload Proof → Receipt Token → PMF (Receipt Token)
  /-- Coercer distinguisher inspecting the voter's published ballot and presented receipt. -/
  coercer : Ballot Payload Proof → Receipt Token → Game

namespace ReceiptFreenessGame

/-- The honest-coerced (`bit = false`) or evasive-voter (`bit = true`) receipt-freeness
experiment as a `Game`. -/
@[expose] noncomputable def world
    {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : ReceiptFreenessGame Voter Vote PK SK Payload Proof Token Tally TallyProof)
    (bit : Bool) : Game :=
  if bit then
    (G.scheme.cast G.pk G.vReal).bind fun ⟨ballot, rcptReal⟩ =>
      (G.fakeReceipt G.pk G.vReal G.vFake ballot rcptReal).bind fun rcptFake =>
        G.coercer ballot rcptFake
  else
    (G.scheme.cast G.pk G.vFake).bind fun ⟨ballot, rcpt⟩ =>
      G.coercer ballot rcpt

/-- World `false` runs honest casting of `vFake`. -/
@[simp, scoped grind =]
theorem world_false {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : ReceiptFreenessGame Voter Vote PK SK Payload Proof Token Tally TallyProof) :
    G.world false = (G.scheme.cast G.pk G.vFake).bind fun ⟨ballot, rcpt⟩ =>
      G.coercer ballot rcpt := rfl

/-- World `true` runs casting of `vReal` followed by `fakeReceipt`. -/
@[simp, scoped grind =]
theorem world_true {Voter Vote PK SK Payload Proof Token Tally TallyProof : Type*}
    (G : ReceiptFreenessGame Voter Vote PK SK Payload Proof Token Tally TallyProof) :
    G.world true = (G.scheme.cast G.pk G.vReal).bind fun ⟨ballot, rcptReal⟩ =>
      (G.fakeReceipt G.pk G.vReal G.vFake ballot rcptReal).bind fun rcptFake =>
        G.coercer ballot rcptFake := rfl

end ReceiptFreenessGame

/-! ### Binary vote embedding and permutation equivalence of equal tallies -/

/-- Embed a binary vote `Bool` into `ZMod q`: `false ↦ 0` and `true ↦ 1`. -/
@[expose] def voteScalar {q : ℕ} (v : Bool) : ZMod q :=
  if v then 1 else 0

/-- `voteScalar false = 0`. -/
@[simp, scoped grind =]
theorem voteScalar_false {q : ℕ} : voteScalar (q := q) false = 0 := rfl

/-- `voteScalar true = 1`. -/
@[simp, scoped grind =]
theorem voteScalar_true {q : ℕ} : voteScalar (q := q) true = 1 := rfl

/-- Exact integer count of `true` votes in a binary voter profile `v : Fin n → Bool`. -/
@[expose] def tallyBool {n : ℕ} (v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => v i = true).card

/-- The tally of `n` binary votes is at most `n`. -/
theorem tallyBool_le {n : ℕ} (v : Fin n → Bool) : tallyBool v ≤ n := by
  simpa only [tallyBool, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => v i = true)

scoped grind_pattern tallyBool_le => tallyBool v

/-- Summing `voteScalar (v i)` over all voters equals the cast of `tallyBool v` in `ZMod q`. -/
theorem sum_voteScalar_eq_tallyBool {q n : ℕ} (v : Fin n → Bool) :
    (∑ i : Fin n, voteScalar (q := q) (v i)) = (tallyBool v : ZMod q) := by
  simp only [voteScalar, tallyBool, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
    mul_zero, add_zero]

/-- **Equal binary tallies iff voter-permuted profiles**: two binary vote profiles
`v₀, v₁ : Fin n → Bool` have identical `tallyBool` if and only if they differ by a permutation
`σ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_of_tallyBool_eq {n : ℕ} (v₀ v₁ : Fin n → Bool) :
    tallyBool v₀ = tallyBool v₁ ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, v₀ i = v₁ (σ i) := by
  constructor
  · intro hEq
    have hCardT :
        Fintype.card {i : Fin n // v₀ i = true} = Fintype.card {i : Fin n // v₁ i = true} := by
      simpa only [Fintype.card_subtype, tallyBool] using hEq
    have hCardF :
        Fintype.card {i : Fin n // ¬ v₀ i = true} = Fintype.card {i : Fin n // ¬ v₁ i = true} := by
      have h0 := Fintype.card_subtype_compl (fun i : Fin n => v₀ i = true)
      have h1 := Fintype.card_subtype_compl (fun i : Fin n => v₁ i = true)
      omega
    let eT := Fintype.equivOfCardEq hCardT
    let eF := Fintype.equivOfCardEq hCardF
    let σ : Equiv.Perm (Fin n) :=
      (Equiv.sumCompl fun i : Fin n => v₀ i = true).symm.trans
        ((Equiv.sumCongr eT eF).trans (Equiv.sumCompl fun i : Fin n => v₁ i = true))
    refine ⟨σ, fun i => ?_⟩
    by_cases h : v₀ i = true
    · have hσ : σ i = (eT ⟨i, h⟩).val := by
        dsimp only [σ, Equiv.trans_apply]
        rw [Equiv.sumCompl_symm_apply_of_pos (p := fun j => v₀ j = true) h]
        rfl
      rw [h, hσ, (eT ⟨i, h⟩).property]
    · have hσ : σ i = (eF ⟨i, h⟩).val := by
        dsimp only [σ, Equiv.trans_apply]
        rw [Equiv.sumCompl_symm_apply_of_neg (p := fun j => v₀ j = true) h]
        rfl
      rw [Bool.eq_false_iff.mpr h, hσ, Bool.eq_false_iff.mpr (eF ⟨i, h⟩).property]
  · rintro ⟨σ, hσ⟩
    refine Finset.card_equiv σ fun i => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσ]

/-! ### Idealized-ZK Helios homomorphic ElGamal voting model -/

section HeliosAlgebra

variable {q : ℕ} [NeZero q] {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Homomorphic sum of all encrypted ballot payloads on a `Fin n` bulletin board. -/
@[expose] def boardCiphertextSum {n : ℕ} {Proof : Type*}
    (board : BulletinBoard (Fin n) (Ciphertext G) Proof) : Ciphertext G :=
  ∑ i : Fin n, (board.entries i).payload

/-- Construct a bulletin board of encrypted binary ElGamal ballots (with `Proof := Unit`,
revealing no plaintext votes or randomness on the board) from votes `v` and randomness `r`. -/
@[expose] def mkIdealHeliosBoard {n : ℕ} (g pk : G) (v : Fin n → Bool) (r : Fin n → ZMod q) :
    BulletinBoard (Fin n) (Ciphertext G) Unit :=
  ⟨fun i => ⟨enc g pk (voteScalar (q := q) (v i) • g) (r i), ()⟩⟩

omit [NeZero q] [DecidableEq G] in
/-- Field projection for `mkIdealHeliosBoard`. -/
@[simp, scoped grind =]
theorem mkIdealHeliosBoard_entries {n : ℕ} (g pk : G) (v : Fin n → Bool) (r : Fin n → ZMod q)
    (i : Fin n) :
    (mkIdealHeliosBoard g pk v r).entries i =
      ⟨enc g pk (voteScalar (q := q) (v i) • g) (r i), ()⟩ := rfl

/-- **Idealized-ZK Helios homomorphic ElGamal voting model** (an algebraic model after
[CramerGennaroSchoenmakers1997] and [Adida2008], replacing Fiat–Shamir NIZKs with idealized
language-membership verifiers):
* `cast` encrypts `voteScalar v • g` with uniform randomness `r`, publishes only the ciphertext
  (`Proof := Unit`), and returns `⟨r⟩` as the voter-held receipt.
* `verifyBallot` checks the idealized existential `{0, 1}` ciphertext membership relation
  `∃ v r, b.payload = enc g pk (voteScalar v • g) r`.
* `tally` homomorphically sums all board ciphertexts and decrypts with `sk`.
* `verifyTally` checks the idealized existential decryption relation
  `∃ sk', pk = sk' • g ∧ res.tally = dec sk' (boardCiphertextSum board)` without hardwiring `sk`.
* `verifyReceipt` checks whether a voter-supplied randomness token opens the ballot ciphertext to
  `v`. -/
@[expose] noncomputable def idealHeliosScheme (n : ℕ) (g : G) :
    VotingScheme (Fin n) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G Unit where
  cast pk v :=
    (PMF.uniformOfFintype (ZMod q)).map fun r =>
      (⟨enc g pk (voteScalar (q := q) v • g) r, ()⟩, ⟨r⟩)
  verifyBallot pk b :=
    open scoped Classical in
    decide (∃ (v : Bool) (r : ZMod q), b.payload = enc g pk (voteScalar (q := q) v • g) r)
  tally _ sk board := ⟨dec sk (boardCiphertextSum board), ()⟩
  verifyTally pk board res :=
    open scoped Classical in
    decide (∃ sk' : ZMod q, pk = sk' • g ∧ res.tally = dec sk' (boardCiphertextSum board))
  verifyReceipt pk v b rcpt :=
    decide (b.payload = enc g pk (voteScalar (q := q) v • g) rcpt.token)

/-- **Unvalidated idealized-ZK Helios variant** differing from `idealHeliosScheme n g` solely by
omitting the `{0, 1}` ballot-validity check (`verifyBallot := fun _ _ => true`) while retaining
idealized-ZK tally verification. -/
@[expose] noncomputable def unvalidatedIdealHeliosScheme (n : ℕ) (g : G) :
    VotingScheme (Fin n) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G Unit :=
  { idealHeliosScheme (q := q) n g with verifyBallot := fun _ _ => true }

/-- Algebraic homomorphic tallying step (after [CramerGennaroSchoenmakers1997]; [Adida2008], not
the full cited election protocol): in `idealHeliosScheme`, decrypting the homomorphic sum of
encrypted binary votes `v : Fin n → Bool` under `pk = sk • g` yields `(tallyBool v : ZMod q) • g`,
independently of all ballot encryption randomness `r`. -/
theorem idealHelios_tally_correct {n : ℕ} (g : G) (sk : ZMod q) (v : Fin n → Bool)
    (r : Fin n → ZMod q) :
    ((idealHeliosScheme (q := q) n g).tally (sk • g) sk (mkIdealHeliosBoard g (sk • g) v r)).tally =
      (tallyBool v : ZMod q) • g := by
  change dec sk (∑ i : Fin n, enc g (sk • g) (voteScalar (q := q) (v i) • g) (r i)) = _
  rw [dec_sum_enc_smul, sum_voteScalar_eq_tallyBool]

/-- An honestly encrypted ballot passes `(idealHeliosScheme n g).verifyBallot`. -/
@[simp, scoped grind =]
theorem idealHelios_verifyBallot_enc {n : ℕ} (g pk : G) (v : Bool) (r : ZMod q) :
    (idealHeliosScheme (q := q) n g).verifyBallot pk
      ⟨enc g pk (voteScalar (q := q) v • g) r, ()⟩ = true := by
  classical
  simp only [idealHeliosScheme, decide_eq_true_eq]
  exact ⟨v, r, rfl⟩

/-- Honestly computed tallies pass `(idealHeliosScheme n g).verifyTally`. -/
@[simp, scoped grind =]
theorem idealHelios_verifyTally_tally {n : ℕ} (g : G) (sk : ZMod q)
    (board : BulletinBoard (Fin n) (Ciphertext G) Unit) :
    (idealHeliosScheme (q := q) n g).verifyTally (sk • g) board
      ((idealHeliosScheme (q := q) n g).tally (sk • g) sk board) = true := by
  classical
  simp only [idealHeliosScheme, decide_eq_true_eq]
  exact ⟨sk, rfl, rfl⟩

/-- Idealized-ZK completeness step for `idealHeliosScheme` (not the full NIZK completeness theorem
of [CramerGennaroSchoenmakers1997]; [Adida2008]): every ballot on
`mkIdealHeliosBoard g (sk • g) v r` passes `verifyBallot`, and the honestly computed tally passes
`verifyTally`. -/
theorem idealHelios_honest_verifies {n : ℕ} (g : G) (sk : ZMod q) (v : Fin n → Bool)
    (r : Fin n → ZMod q) :
    (∀ i : Fin n, (idealHeliosScheme (q := q) n g).verifyBallot (sk • g)
      ((mkIdealHeliosBoard g (sk • g) v r).entries i) = true) ∧
      (idealHeliosScheme (q := q) n g).verifyTally (sk • g) (mkIdealHeliosBoard g (sk • g) v r)
        ((idealHeliosScheme (q := q) n g).tally (sk • g) sk
          (mkIdealHeliosBoard g (sk • g) v r)) = true :=
  ⟨fun i => by simp only [mkIdealHeliosBoard_entries, idealHelios_verifyBallot_enc],
    idealHelios_verifyTally_tally g sk _⟩

/-- Ground-truth valid-tally predicate for an ElGamal bulletin board: there exists a binary vote
profile `v : Fin n → Bool` such that every ballot decrypts to `voteScalar (v i) • g` and the
announced tally equals `(tallyBool v : ZMod q) • g`. -/
@[expose] def ValidElGamalTally {n : ℕ} {Proof TallyProof : Type*} (g : G) (sk : ZMod q)
    (board : BulletinBoard (Fin n) (Ciphertext G) Proof)
    (res : TallyResult G TallyProof) : Prop :=
  ∃ v : Fin n → Bool,
    (∀ i : Fin n, dec sk (board.entries i).payload = voteScalar (q := q) (v i) • g) ∧
    res.tally = (tallyBool v : ZMod q) • g

/-- Idealized-ZK universal-verifiability soundness step (after [CramerGennaroSchoenmakers1997];
[Adida2008], not the cited random-oracle Fiat–Shamir NIZK soundness endpoint): under the idealized
language-membership verifiers of `idealHeliosScheme`, every verified bulletin board and tally
satisfies `ValidElGamalTally g sk board res`. -/
theorem idealHelios_universalVerifiability_sound {n : ℕ} {g : G} (sk : ZMod q)
    (board : BulletinBoard (Fin n) (Ciphertext G) Unit)
    (res : TallyResult G Unit)
    (hBallots : ∀ i : Fin n,
      (idealHeliosScheme (q := q) n g).verifyBallot (sk • g) (board.entries i) = true)
    (hTally : (idealHeliosScheme (q := q) n g).verifyTally (sk • g) board res = true) :
    ValidElGamalTally (q := q) g sk board res := by
  classical
  have hBallotEx : ∀ i : Fin n, ∃ (v : Bool) (r : ZMod q),
      (board.entries i).payload = enc g (sk • g) (voteScalar (q := q) v • g) r := fun i =>
    of_decide_eq_true (hBallots i)
  choose v r hvr using hBallotEx
  obtain ⟨sk', hpk, hres⟩ := of_decide_eq_true hTally
  have hDec : ∀ i : Fin n, dec sk (board.entries i).payload = voteScalar (q := q) (v i) • g := by
    intro i
    rw [hvr i, dec_enc]
  have hDec' : ∀ i : Fin n, dec sk' (board.entries i).payload = voteScalar (q := q) (v i) • g := by
    intro i
    rw [hvr i, hpk, dec_enc]
  refine ⟨v, hDec, ?_⟩
  rw [hres, boardCiphertextSum, dec_sum]
  simp only [hDec', ← Finset.sum_smul, sum_voteScalar_eq_tallyBool]

/-- Idealized-ZK universal-verifiability game soundness step (`Game.succProbability = 0`, not the
cited NIZK soundness endpoint of [CramerGennaroSchoenmakers1997]; [Adida2008]): no adversary can
produce a verified bulletin board and verified tally in `idealHeliosScheme` violating
`ValidElGamalTally`. -/
theorem idealHelios_universalVerifiability_succProbability_zero {n : ℕ} {g : G} (sk : ZMod q)
    (adv : PMF (BulletinBoard (Fin n) (Ciphertext G) Unit × TallyResult G Unit))
    (decV : DecidablePred fun p : BulletinBoard (Fin n) (Ciphertext G) Unit × TallyResult G Unit =>
      ValidElGamalTally (q := q) g sk p.1 p.2) :
    let game : UniversalVerifiabilityGame (Fin n) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G
        Unit :=
      ⟨idealHeliosScheme (q := q) n g, sk • g, ValidElGamalTally (q := q) g sk, decV, adv⟩
    Game.succProbability game.run = 0 := by
  intro game
  rw [Game.succProbability_eq_zero_iff]
  have hfalse : ∀ p : BulletinBoard (Fin n) (Ciphertext G) Unit × TallyResult G Unit,
      (game.allBallotsValid p.1 && game.scheme.verifyTally game.pk p.1 p.2 &&
        !(@decide (game.validTally p.1 p.2) (game.decValid p))) = false := by
    intro ⟨board, res⟩
    by_cases hb : game.allBallotsValid board = true
    · by_cases ht : game.scheme.verifyTally game.pk board res = true
      · have hval : game.validTally board res :=
          idealHelios_universalVerifiability_sound sk board res
            ((UniversalVerifiabilityGame.allBallotsValid_eq_true_iff game board).mp hb) ht
        have hdec : @decide (game.validTally board res) (game.decValid (board, res)) = true :=
          @decide_eq_true _ (game.decValid (board, res)) hval
        simp only [hb, ht, Bool.true_and, hdec, Bool.not_true]
      · simp only [Bool.not_eq_true] at ht
        simp only [hb, ht, Bool.and_false, Bool.false_and]
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_and]
  rw [UniversalVerifiabilityGame.run,
    show (fun p : BulletinBoard (Fin n) (Ciphertext G) Unit × TallyResult G Unit =>
        game.allBallotsValid p.1 && game.scheme.verifyTally game.pk p.1 p.2 &&
          !(@decide (game.validTally p.1 p.2) (game.decValid p))) = Function.const _ false from
      funext hfalse,
    PMF.map_const]

/-! ### Ballot-stuffing boundary witness -/

/-- Single-voter ballot-stuffing board encrypting the invalid vote `2 • g` instead of a `{0, 1}`
vote, paired with its exact decrypted tally `2 • g`. -/
@[expose] def ballotStuffingBoard (g pk : G) :
    BulletinBoard (Fin 1) (Ciphertext G) Unit × TallyResult G Unit :=
  (⟨fun _ => ⟨enc g pk (((2 : ℕ) : ZMod q) • g) (0 : ZMod q), ()⟩⟩,
    ⟨((2 : ℕ) : ZMod q) • g, ()⟩)

omit [NeZero q] [DecidableEq G] in
/-- Helper showing that `ballotStuffingBoard` violates `ValidElGamalTally` whenever `c ↦ c • g` is
injective and `3 ≤ q`. -/
private theorem not_validElGamalTally_ballotStuffingBoard {g : G}
    (hinj : Function.Injective fun c : ZMod q => c • g) (hq3 : 3 ≤ q) (sk : ZMod q) :
    ¬ ValidElGamalTally (q := q) g sk (ballotStuffingBoard (q := q) g (sk • g)).1
      (ballotStuffingBoard (q := q) g (sk • g)).2 := by
  have : Fact (1 < q) := ⟨by omega⟩
  rintro ⟨v, hdec, -⟩
  have h0 := hdec 0
  simp only [ballotStuffingBoard, dec_enc] at h0
  have hscalar : ((2 : ℕ) : ZMod q) = voteScalar (q := q) (v 0) := hinj h0
  have hval := congrArg ZMod.val hscalar
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < q)] at hval
  cases hv : v 0
  · simp only [hv, voteScalar_false, ZMod.val_zero] at hval
    omega
  · simp only [hv, voteScalar_true, ZMod.val_one] at hval
    omega

/-- Boundary attack witness on `unvalidatedIdealHeliosScheme` (`Game.succProbability = 1`): whenever
`c ↦ c • g` is injective and `3 ≤ q`, omitting the `{0, 1}` validity check lets a single malicious
voter cast `2 • g`, passing `verifyBallot` and `verifyTally` while violating `ValidElGamalTally`
with exact success probability `1`. -/
theorem unvalidatedIdealHelios_ballotStuffing_succProbability_one {g : G}
    (hinj : Function.Injective fun c : ZMod q => c • g) (hq3 : 3 ≤ q) (sk : ZMod q)
    (decV : DecidablePred fun p : BulletinBoard (Fin 1) (Ciphertext G) Unit × TallyResult G Unit =>
      ValidElGamalTally (q := q) g sk p.1 p.2) :
    let game : UniversalVerifiabilityGame (Fin 1) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G
        Unit :=
      ⟨unvalidatedIdealHeliosScheme (q := q) 1 g, sk • g, ValidElGamalTally (q := q) g sk, decV,
        PMF.pure (ballotStuffingBoard (q := q) g (sk • g))⟩
    Game.succProbability game.run = 1 := by
  classical
  intro game
  have hnotValid := not_validElGamalTally_ballotStuffingBoard hinj hq3 sk
  have hTally : game.scheme.verifyTally game.pk
      (ballotStuffingBoard (q := q) g (sk • g)).1
      (ballotStuffingBoard (q := q) g (sk • g)).2 = true := by
    simp only [game, unvalidatedIdealHeliosScheme, idealHeliosScheme, ballotStuffingBoard,
      boardCiphertextSum, Fin.sum_univ_one, decide_eq_true_eq]
    exact ⟨sk, rfl, (dec_enc g (((2 : ℕ) : ZMod q) • g) sk (0 : ZMod q)).symm⟩
  have hAll : game.allBallotsValid (ballotStuffingBoard (q := q) g (sk • g)).1 = true := by
    rw [UniversalVerifiabilityGame.allBallotsValid_eq_true_iff]
    intro _
    rfl
  have hDec : @decide (game.validTally (ballotStuffingBoard (q := q) g (sk • g)).1
      (ballotStuffingBoard (q := q) g (sk • g)).2)
      (game.decValid (ballotStuffingBoard (q := q) g (sk • g))) = false :=
    @decide_eq_false _ (game.decValid (ballotStuffingBoard (q := q) g (sk • g))) hnotValid
  rw [Game.succProbability_eq_one_iff, UniversalVerifiabilityGame.run, PMF.pure_map]
  simp only [hAll, hTally, Bool.true_and, hDec, Bool.not_false]

/-! ### Mix-rerandomized static ballot privacy (`Game.advantage = 0`) on `idealHeliosScheme` -/

variable (q) in
/-- Mix-rerandomization board post-processor for `idealHeliosScheme`: passes all published ballot
payloads through `ElGamalMixnet.shuffleDist q g pk` before posting. -/
@[expose] noncomputable def mixHeliosBoard {n : ℕ} (g pk : G)
    (board : BulletinBoard (Fin n) (Ciphertext G) Unit) :
    PMF (BulletinBoard (Fin n) (Ciphertext G) Unit) :=
  (shuffleDist q g pk fun i => (board.entries i).payload).map fun cts =>
    ⟨fun i => ⟨cts i, ()⟩⟩

/-- Every ballot on a board drawn from `castProfile (idealHeliosScheme n g).cast pk v` is an
ElGamal encryption of `voteScalar (v i) • g` under `(g, pk)` for some randomness `r`. -/
private theorem exists_rand_of_mem_support_castProfile_idealHelios {n : ℕ} (g pk : G)
    {v : Fin n → Bool} {board : BulletinBoard (Fin n) (Ciphertext G) Unit}
    (hmem : board ∈ (castProfile (idealHeliosScheme (q := q) n g).cast pk v).support)
    (i : Fin n) :
    ∃ r : ZMod q, (board.entries i).payload = enc g pk (voteScalar (q := q) (v i) • g) r := by
  obtain ⟨rcpt, hcast⟩ := forall_mem_support_of_mem_support_castProfile
    (idealHeliosScheme (q := q) n g).cast pk hmem i
  unfold idealHeliosScheme at hcast
  supp_cases hcast with ⟨r, hb, -⟩
  exact ⟨r, congrArg Ballot.payload hb.symm⟩

/-- Idealized mix-rerandomized board distribution invariance step: whenever `tallyBool v₀ =
tallyBool v₁`, casting via `idealHeliosScheme.cast` under any `(g, pk)` and passing through
`mixHeliosBoard` yields identical published bulletin-board laws for `v₀` and `v₁`. -/
theorem castProfile_bind_mixHeliosBoard_eq {n : ℕ} (g pk : G)
    {v₀ v₁ : Fin n → Bool} (hTally : tallyBool v₀ = tallyBool v₁) :
    (castProfile (idealHeliosScheme (q := q) n g).cast pk v₀).bind
        (mixHeliosBoard q g pk) =
      (castProfile (idealHeliosScheme (q := q) n g).cast pk v₁).bind
        (mixHeliosBoard q g pk) := by
  have hcollapse (v : Fin n → Bool) :
      (castProfile (idealHeliosScheme (q := q) n g).cast pk v).bind
          (mixHeliosBoard q g pk) =
        mixHeliosBoard q g pk (mkIdealHeliosBoard (q := q) g pk v fun _ => 0) := by
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun rawBoard hmem => ?_).trans
      (PMF.bind_const _ _)
    choose r₀ hr₀ using exists_rand_of_mem_support_castProfile_idealHelios g pk hmem
    simp only [mixHeliosBoard, shuffleDist]
    congr 1
    congr 1
    funext π
    have hstep (r : Fin n → ZMod q) :
        shuffle g pk π r (fun i => (rawBoard.entries i).payload) =
          shuffle g pk π ((fun j => r₀ (π j)) + r)
            (fun i => ((mkIdealHeliosBoard (q := q) g pk v fun _ => 0).entries i).payload) := by
      funext i
      simp only [shuffle, hr₀, mkIdealHeliosBoard_entries, Pi.add_apply, reEnc_enc, zero_add]
    simp only [hstep]
    relabel_uniform ((fun j => r₀ (π j)) + ·)
  obtain ⟨σ, hσ⟩ := (exists_perm_of_tallyBool_eq v₀ v₁).mp hTally
  rw [hcollapse v₀, hcollapse v₁]
  simp only [mixHeliosBoard, shuffleDist]
  congr 1
  have hperm (π : Equiv.Perm (Fin n)) (r : Fin n → ZMod q) :
      shuffle g pk π r
          (fun i => ((mkIdealHeliosBoard (q := q) g pk v₀ fun _ => 0).entries i).payload) =
        shuffle g pk (σ * π) r
          (fun i => ((mkIdealHeliosBoard (q := q) g pk v₁ fun _ => 0).entries i).payload) := by
    funext i
    simp only [shuffle, mkIdealHeliosBoard_entries, Equiv.Perm.mul_apply, hσ]
  simp only [hperm]
  relabel_uniform (σ * ·)

/-- Idealized static left-or-right ballot-privacy step (world equality, not adaptive `BPRIV` from
[BernhardEtAl2015]): equal-tally binary profiles cast through `idealHeliosScheme.cast` and mixed via
`mixHeliosBoard` induce identical `(BulletinBoard, TallyResult)` game distributions, even against an
unbounded distinguisher knowing `sk`. -/
theorem mixedIdealHelios_ballotPrivacy_world_eq {n : ℕ} (g pk : G) (sk : ZMod q)
    {v₀ v₁ : Fin n → Bool} (hTally : tallyBool v₀ = tallyBool v₁)
    (D : BulletinBoard (Fin n) (Ciphertext G) Unit → TallyResult G Unit → Game) :
    let game : BallotPrivacyGame n Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G Unit :=
      ⟨idealHeliosScheme (q := q) n g, pk, sk, v₀, v₁, mixHeliosBoard q g pk, D⟩
    game.world false = game.world true := by
  intro game
  simp only [BallotPrivacyGame.world_false, BallotPrivacyGame.world_true, game, ← PMF.bind_bind]
  rw [castProfile_bind_mixHeliosBoard_eq g pk hTally]

/-- Idealized static left-or-right ballot-privacy step (`Game.advantage = 0`, not adaptive `BPRIV`
from [BernhardEtAl2015]): equal-tally binary profiles cast through `idealHeliosScheme.cast` and
mixed via `mixHeliosBoard` have `advantage = 0` against every distinguisher. -/
theorem mixedIdealHelios_ballotPrivacy_advantage_zero {n : ℕ} (g pk : G) (sk : ZMod q)
    {v₀ v₁ : Fin n → Bool} (hTally : tallyBool v₀ = tallyBool v₁)
    (D : BulletinBoard (Fin n) (Ciphertext G) Unit → TallyResult G Unit → Game) :
    let game : BallotPrivacyGame n Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G Unit :=
      ⟨idealHeliosScheme (q := q) n g, pk, sk, v₀, v₁, mixHeliosBoard q g pk, D⟩
    Game.advantage (game.world false) (game.world true) = 0 := by
  intro game
  rw [mixedIdealHelios_ballotPrivacy_world_eq g pk sk hTally D, Game.advantage_self]

/-- Idealized static left-or-right `Game.IndistinguishableWithin` ballot-privacy step (`ε = 0`,
not adaptive `BPRIV` from [BernhardEtAl2015]): lifts `mixedIdealHelios_ballotPrivacy_world_eq` to
any security-parameter-indexed family of groups and equal-tally binary profiles. -/
theorem mixedIdealHelios_ballotPrivacy_indistinguishableWithin (qF : ℕ → ℕ) (GF : ℕ → Type*)
    (nF : ℕ → ℕ) (gF pkF : ∀ k, GF k) (skF : ∀ k, ZMod (qF k))
    (v₀F v₁F : ∀ k, Fin (nF k) → Bool)
    [∀ k, NeZero (qF k)] [∀ k, AddCommGroup (GF k)] [∀ k, Module (ZMod (qF k)) (GF k)]
    [∀ k, DecidableEq (GF k)]
    (hTally : ∀ k, tallyBool (v₀F k) = tallyBool (v₁F k))
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ k, BulletinBoard (Fin (nF k)) (Ciphertext (GF k)) Unit →
      TallyResult (GF k) Unit → Game) :
    Game.IndistinguishableWithin
      (fun A k => (BallotPrivacyGame.mk (idealHeliosScheme (q := qF k) (nF k) (gF k))
        (pkF k) (skF k) (v₀F k) (v₁F k) (mixHeliosBoard (qF k) (gF k) (pkF k))
        (D A k)).world false)
      (fun A k => (BallotPrivacyGame.mk (idealHeliosScheme (q := qF k) (nF k) (gF k))
        (pkF k) (skF k) (v₀F k) (v₁F k) (mixHeliosBoard (qF k) (gF k) (pkF k))
        (D A k)).world true)
      Within (fun _ _ => 0) := by
  intro k _ A _
  dsimp only
  rw [mixedIdealHelios_ballotPrivacy_world_eq (gF k) (pkF k) (skF k) (hTally k) (D A k),
    Game.advantage_self]

/-- Boundary witness showing equal-tally necessity in `BallotPrivacyGame` (`Game.advantage = 1`):
when two binary vote profiles yield distinct group-encoded tallies
`(tallyBool v₀ : ZMod q) • g ≠ (tallyBool v₁ : ZMod q) • g`, a distinguisher reading the announced
tally breaks static ballot privacy with exact advantage `1`. -/
theorem mixedIdealHelios_ballotPrivacy_advantage_one_of_ne_tally {n : ℕ} (g : G) (sk : ZMod q)
    {v₀ v₁ : Fin n → Bool}
    (hne : (tallyBool v₀ : ZMod q) • g ≠ (tallyBool v₁ : ZMod q) • g) :
    let D : BulletinBoard (Fin n) (Ciphertext G) Unit → TallyResult G Unit → Game :=
      fun _ res => PMF.pure (decide (res.tally = (tallyBool v₀ : ZMod q) • g))
    let game : BallotPrivacyGame n Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G Unit :=
      ⟨idealHeliosScheme (q := q) n g, sk • g, sk, v₀, v₁, mixHeliosBoard q g (sk • g), D⟩
    Game.advantage (game.world false) (game.world true) = 1 := by
  intro D game
  have hWorld (v : Fin n → Bool) :
      (castProfile (idealHeliosScheme (q := q) n g).cast (sk • g) v).bind (fun rawBoard =>
        (mixHeliosBoard q g (sk • g) rawBoard).bind fun board =>
          D board ((idealHeliosScheme (q := q) n g).tally (sk • g) sk board)) =
        PMF.pure (decide ((tallyBool v : ZMod q) • g = (tallyBool v₀ : ZMod q) • g)) := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun rawBoard hmem => ?_
    simp only [mixHeliosBoard, shuffleDist, idealHeliosScheme, boardCiphertextSum, D, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun π _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    have hsum : dec sk (∑ i : Fin n, shuffle g (sk • g) π r
        (fun j => (rawBoard.entries j).payload) i) = (tallyBool v : ZMod q) • g := by
      rw [dec_sum]
      simp only [shuffle, dec_reEnc]
      have hdec : ∀ j : Fin n,
          dec sk (rawBoard.entries j).payload = voteScalar (q := q) (v j) • g := fun j => by
        obtain ⟨r₀, hr₀⟩ := exists_rand_of_mem_support_castProfile_idealHelios g (sk • g) hmem j
        rw [hr₀, dec_enc]
      simp only [hdec, Equiv.sum_comp π fun j => voteScalar (q := q) (v j) • g, ← Finset.sum_smul,
        sum_voteScalar_eq_tallyBool]
    rw [hsum]
  rw [BallotPrivacyGame.world_false, BallotPrivacyGame.world_true]
  change Game.advantage
    ((castProfile (idealHeliosScheme (q := q) n g).cast (sk • g) v₀).bind fun rawBoard =>
      (mixHeliosBoard q g (sk • g) rawBoard).bind fun board =>
        D board ((idealHeliosScheme (q := q) n g).tally (sk • g) sk board))
    ((castProfile (idealHeliosScheme (q := q) n g).cast (sk • g) v₁).bind fun rawBoard =>
      (mixHeliosBoard q g (sk • g) rawBoard).bind fun board =>
        D board ((idealHeliosScheme (q := q) n g).tally (sk • g) sk board)) = 1
  rw [hWorld v₀, hWorld v₁, decide_eq_true rfl, decide_eq_false hne.symm]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

/-! ### Receipt-freeness / coercion-resistance boundary theorems -/

/-- Algebraic receipt-freeness impossibility witness for randomness-revealing `idealHeliosScheme`
(`Game.advantage = 1`, after [Benaloh2006]; [Adida2008]): whenever `g ≠ 0` and a voter's encryption
randomness is checkable via `idealHeliosScheme.verifyReceipt`, **no** fake-receipt simulator `sim`
can evade a coercer demanding `vFake ≠ vReal`; the coercer checking
`verifyReceipt pk vFake ballot rcpt` achieves exact `advantage = 1`. -/
theorem receiptRevealingIdealHelios_breaks_receiptFreeness {g : G} (hg : g ≠ 0) (n : ℕ)
    (sk : ZMod q) {vReal vFake : Bool} (hne : vReal ≠ vFake)
    (sim : G → Bool → Bool → Ballot (Ciphertext G) Unit → Receipt (ZMod q) →
      PMF (Receipt (ZMod q))) :
    let scheme := idealHeliosScheme (q := q) n g
    let pk := sk • g
    let coercer : Ballot (Ciphertext G) Unit → Receipt (ZMod q) → Game :=
      fun b rcpt => PMF.pure (scheme.verifyReceipt pk vFake b rcpt)
    let game : ReceiptFreenessGame (Fin n) Bool G (ZMod q) (Ciphertext G) Unit (ZMod q) G Unit :=
      ⟨scheme, pk, vReal, vFake, sim, coercer⟩
    Game.advantage (game.world false) (game.world true) = 1 := by
  intro scheme pk coercer game
  have hFalse : game.world false = PMF.pure true := by
    simp only [ReceiptFreenessGame.world_false, game, scheme, idealHeliosScheme, coercer,
      PMF.bind_map]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    simp only [Function.comp_def, decide_true]
  have hTrue : game.world true = PMF.pure false := by
    simp only [ReceiptFreenessGame.world_true, game, scheme, idealHeliosScheme, coercer,
      PMF.bind_map]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun rcptFake _ => ?_
    have hneq : enc g pk (voteScalar (q := q) vReal • g) r ≠
        enc g pk (voteScalar (q := q) vFake • g) rcptFake.token := by
      intro heq
      have hdec := congrArg (dec sk) heq
      simp only [pk, dec_enc] at hdec
      cases vReal <;> cases vFake
      · exact hne rfl
      · simp only [voteScalar_false, voteScalar_true, zero_smul, one_smul] at hdec
        exact hg hdec.symm
      · simp only [voteScalar_false, voteScalar_true, zero_smul, one_smul] at hdec
        exact hg hdec
      · exact hne rfl
    simp only [decide_eq_false hneq]
  rw [hFalse, hTrue]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

/-- Exact-`PMF` re-encryption receipt-unbinding step: if a voter's ballot
`enc g pk (voteScalar v • g) r₀` is re-randomized by `ElGamalMixnet.reEncDist` before posting and
`c ↦ c • g` is injective, the probability that the posted ciphertext still matches a claimed
randomness `rClaim` drops from `1` to exactly `(q : ℝ)⁻¹`. -/
theorem reEncryptedIdealHelios_coercer_check_prob {g : G}
    (hinj : Function.Injective fun c : ZMod q => c • g) (pk : G) (v : Bool) (r₀ rClaim : ZMod q) :
    Pr[(reEncDist q g pk (enc g pk (voteScalar (q := q) v • g) r₀)).map fun ct =>
        decide (ct = enc g pk (voteScalar (q := q) v • g) rClaim)] = (q : ℝ)⁻¹ := by
  have hEq :
      (reEncDist q g pk (enc g pk (voteScalar (q := q) v • g) r₀)).map
          (fun ct => decide (ct = enc g pk (voteScalar (q := q) v • g) rClaim)) =
        (PMF.uniformOfFintype (ZMod q)).bind fun r' => PMF.pure (decide (rClaim - r₀ = r')) := by
    rw [reEncDist, PMF.map_comp, PMF.map]
    congr 1
    funext r'
    simp only [Function.comp_def, reEnc_enc]
    congr 1
    refine decide_eq_decide.mpr ?_
    constructor
    · intro h
      have hadd : r₀ + r' = rClaim := hinj (congrArg Ciphertext.c₁ h)
      exact (eq_sub_of_add_eq' hadd).symm
    · intro hr
      rw [← hr, add_sub_cancel]
  rw [hEq, Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

end HeliosAlgebra

/-! ### Inline non-vacuity and concrete `ZMod 5` boundary checks -/

section NonVacuityChecks

-- Both sides of `ValidElGamalTally` are satisfiable over `ZMod 5`, and validated
-- `idealHeliosScheme` achieves `Game.succProbability = 0 < 1` on the same stuffed board.
private example :
    let g : ZMod 5 := 1
    let sk : ZMod 5 := 3
    let honestBoard := mkIdealHeliosBoard (q := 5) g (sk • g) ![true] ![2]
    let honestRes := (idealHeliosScheme (q := 5) 1 g).tally (sk • g) sk honestBoard
    let stuffed := ballotStuffingBoard (q := 5) g (sk • g)
    ValidElGamalTally (q := 5) g sk honestBoard honestRes ∧
      ¬ ValidElGamalTally (q := 5) g sk stuffed.1 stuffed.2 ∧
      ∀ (decV : DecidablePred fun p : BulletinBoard (Fin 1) (Ciphertext (ZMod 5)) Unit ×
          TallyResult (ZMod 5) Unit => ValidElGamalTally (q := 5) g sk p.1 p.2),
        let game : UniversalVerifiabilityGame (Fin 1) Bool (ZMod 5) (ZMod 5)
            (Ciphertext (ZMod 5)) Unit (ZMod 5) (ZMod 5) Unit :=
          ⟨idealHeliosScheme (q := 5) 1 g, sk • g, ValidElGamalTally (q := 5) g sk, decV,
            PMF.pure stuffed⟩
        Game.succProbability game.run < 1 := by
  intro g sk honestBoard honestRes stuffed
  have hinj : Function.Injective fun c : ZMod 5 => c • g := fun _ _ h => by
    simpa only [g, smul_eq_mul, mul_one] using h
  refine ⟨⟨![true], fun i => ?_, idealHelios_tally_correct g sk ![true] ![2]⟩,
    not_validElGamalTally_ballotStuffingBoard hinj (by decide) sk, fun decV => ?_⟩
  · fin_cases i
    simp only [honestBoard, mkIdealHeliosBoard_entries, dec_enc]
  · intro game
    rw [idealHelios_universalVerifiability_succProbability_zero sk (PMF.pure stuffed) decV]
    exact zero_lt_one

-- On equal-tally distinct profiles `![false, true]` vs `![true, false]` over `ZMod 5`, unmixed
-- deterministic casting (`r = 0`, `mixBoard := PMF.pure`) has `Game.advantage = 1`, while honest
-- `idealHeliosScheme` with `mixHeliosBoard` achieves `Game.advantage = 0 < 1`.
private example
    (D : BulletinBoard (Fin 2) (Ciphertext (ZMod 5)) Unit → TallyResult (ZMod 5) Unit → Game) :
    let g : ZMod 5 := 1
    let sk : ZMod 5 := 3
    let pk : ZMod 5 := sk • g
    let v₀ : Fin 2 → Bool := ![false, true]
    let v₁ : Fin 2 → Bool := ![true, false]
    let detScheme : VotingScheme (Fin 2) Bool (ZMod 5) (ZMod 5) (Ciphertext (ZMod 5)) Unit
        (ZMod 5) (ZMod 5) Unit :=
      { idealHeliosScheme (q := 5) 2 g with
        cast := fun pk v =>
          PMF.pure (⟨enc g pk (voteScalar (q := 5) v • g) (0 : ZMod 5), ()⟩, ⟨0⟩) }
    let attackD : BulletinBoard (Fin 2) (Ciphertext (ZMod 5)) Unit →
        TallyResult (ZMod 5) Unit → Game :=
      fun board _ => PMF.pure (decide ((board.entries 0).payload = enc g pk (0 • g) (0 : ZMod 5)))
    let brokenGame : BallotPrivacyGame 2 Bool (ZMod 5) (ZMod 5) (Ciphertext (ZMod 5)) Unit
        (ZMod 5) (ZMod 5) Unit :=
      ⟨detScheme, pk, sk, v₀, v₁, PMF.pure, attackD⟩
    let honestGame : BallotPrivacyGame 2 Bool (ZMod 5) (ZMod 5) (Ciphertext (ZMod 5)) Unit
        (ZMod 5) (ZMod 5) Unit :=
      ⟨idealHeliosScheme (q := 5) 2 g, pk, sk, v₀, v₁, mixHeliosBoard 5 g pk, D⟩
    tallyBool v₀ = tallyBool v₁ ∧
      Game.advantage (brokenGame.world false) (brokenGame.world true) = 1 ∧
      Game.advantage (honestGame.world false) (honestGame.world true) < 1 := by
  intro g sk pk v₀ v₁ detScheme attackD brokenGame honestGame
  have hTally : tallyBool v₀ = tallyBool v₁ := by
    refine (exists_perm_of_tallyBool_eq v₀ v₁).mpr ⟨Equiv.swap (0 : Fin 2) 1, fun i => ?_⟩
    fin_cases i <;> rfl
  have hne : enc g pk g (0 : ZMod 5) ≠ enc g pk (0 : ZMod 5) (0 : ZMod 5) := by
    intro h
    have hc₂ : (0 : ZMod 5) • pk + g = (0 : ZMod 5) • pk + (0 : ZMod 5) :=
      congrArg Ciphertext.c₂ h
    have h10 : (1 : ZMod 5) = 0 := by simpa [g] using add_left_cancel hc₂
    exact absurd h10 (by decide)
  have hBroken : Game.advantage (brokenGame.world false) (brokenGame.world true) = 1 := by
    have hL : brokenGame.world false = PMF.pure true := by
      simp [brokenGame, BallotPrivacyGame.world_false, castProfile, detScheme, attackD, v₀]
    have hR : brokenGame.world true = PMF.pure false := by
      simp [brokenGame, BallotPrivacyGame.world_true, castProfile, detScheme, attackD, v₁, hne]
    rw [hL, hR]
    exact Game.advantage_pure_of_ne Bool.false_ne_true.symm
  refine ⟨hTally, hBroken, ?_⟩
  rw [mixedIdealHelios_ballotPrivacy_advantage_zero g pk sk hTally D]
  exact zero_lt_one

-- Non-vacuity check on `ReceiptFreenessGame` alone (not a tallying voting scheme): witnesses that
-- `ReceiptFreenessGame` admits `advantage = 0 < 1` with `vReal = true ≠ false = vFake` and
-- `verifyReceipt = true` on both honest and trapdoor-forged openings over `ZMod 5`.
private example (coercer : Ballot (ZMod 5) Unit → Receipt (ZMod 5) → Game) :
    let t : ZMod 5 := 2
    let dummyScheme : VotingScheme (Fin 1) Bool (ZMod 5) (ZMod 5) (ZMod 5) Unit (ZMod 5) (ZMod 5)
        Unit :=
      { cast := fun pk v =>
          (PMF.uniformOfFintype (ZMod 5)).map fun r => (⟨voteScalar (q := 5) v * pk + r, ()⟩, ⟨r⟩)
        verifyBallot := fun _ _ => true
        tally := fun _ _ _ => ⟨0, ()⟩
        verifyTally := fun _ _ _ => true
        verifyReceipt := fun pk v b rcpt =>
          decide (b.payload = voteScalar (q := 5) v * pk + rcpt.token) }
    let fake : ZMod 5 → Bool → Bool → Ballot (ZMod 5) Unit → Receipt (ZMod 5) →
        PMF (Receipt (ZMod 5)) :=
      fun _ vReal vFake _ rcpt =>
        PMF.pure ⟨rcpt.token + (voteScalar (q := 5) vReal - voteScalar (q := 5) vFake) * t⟩
    let game : ReceiptFreenessGame (Fin 1) Bool (ZMod 5) (ZMod 5) (ZMod 5) Unit (ZMod 5) (ZMod 5)
        Unit :=
      ⟨dummyScheme, t, true, false, fake, coercer⟩
    dummyScheme.verifyReceipt t false ⟨voteScalar (q := 5) false * t + 3, ()⟩ ⟨3⟩ = true ∧
      dummyScheme.verifyReceipt t false ⟨voteScalar (q := 5) true * t + 3, ()⟩ ⟨3 + t⟩ = true ∧
      Game.advantage (game.world false) (game.world true) < 1 := by
  intro t dummyScheme fake game
  have hWorld : game.world false = game.world true := by
    simp only [ReceiptFreenessGame.world_false, ReceiptFreenessGame.world_true, game, dummyScheme,
      fake, pmf_norm, voteScalar_false, voteScalar_true, zero_mul, one_mul, zero_add, sub_zero]
    relabel_uniform ← (· + t) with r
    rw [add_comm t r]
  refine ⟨by decide, by decide, ?_⟩
  rw [hWorld, Game.advantage_self]
  exact zero_lt_one

end NonVacuityChecks

/-! ### Computational two-ciphertext swapped-bit privacy under `Encryption.INDCPA` and `DDH` -/

section ComputationalSwappedBallot

/-- Static two-ciphertext swapped-bit encryption experiment (without tallying, proofs, or adaptive
corruption): samples `(pk, sk) ← keyGen n`, encrypts `(false, true)` when `bit = false` or
`(true, false)` when `bit = true`, and invokes `adversary` on the framed triple `(pk, ct₀, ct₁)`. -/
@[expose] def swappedBallotPairGame
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (adversary : ℕ → List Bool → ProbComp Bool) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let (pk, _) ← keyGen n
  let ct₀ ← encrypt n pk bit
  let ct₁ ← encrypt n pk (!bit)
  adversary n (encProd encBits (encProd encBits encBits) (pk, ct₀, ct₁))

/-- First hybrid IND-CPA reduction swapping slot `0`'s plaintext from `false` to `true` while
holding slot `1` fixed at `true`. -/
@[expose] def swappedBallotHop₀
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (adversary : ℕ → List Bool → ProbComp Bool) : Encryption.Adversary where
  choose _ pk := pure ⟨⟨false, true⟩, pk⟩
  guess n pk ct₀ := do
    let ct₁ ← encrypt n pk true
    adversary n (encProd encBits (encProd encBits encBits) (pk, ct₀, ct₁))

/-- Second hybrid IND-CPA reduction swapping slot `1`'s plaintext from `true` to `false` while
holding slot `0` fixed at `true`. -/
@[expose] def swappedBallotHop₁
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (adversary : ℕ → List Bool → ProbComp Bool) : Encryption.Adversary where
  choose _ pk := pure ⟨⟨true, false⟩, pk⟩
  guess n pk ct₁ := do
    let ct₀ ← encrypt n pk true
    adversary n (encProd encBits (encProd encBits encBits) (pk, ct₀, ct₁))

/-- Efficiency certificate: `swappedBallotHop₀ encrypt adversary` is uniform strict PPT whenever
`encrypt` and `adversary` are PPT. -/
theorem isPPT_swappedBallotHop₀
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {adversary : ℕ → List Bool → ProbComp Bool}
    (henc : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b))
    (hA : Probability.IsPPT encBool adversary) :
    (swappedBallotHop₀ encrypt adversary).IsPPT :=
  ⟨(Encryption.encChoiceOut_mk_polyTime encBool (ComputableInPolyTime.const _)
      (ComputableInPolyTime.snd encUnary encBits)).isPPTOn,
    by realize_ppt [swappedBallotHop₀]⟩

/-- Efficiency certificate: `swappedBallotHop₁ encrypt adversary` is uniform strict PPT whenever
`encrypt` and `adversary` are PPT. -/
theorem isPPT_swappedBallotHop₁
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {adversary : ℕ → List Bool → ProbComp Bool}
    (henc : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b))
    (hA : Probability.IsPPT encBool adversary) :
    (swappedBallotHop₁ encrypt adversary).IsPPT :=
  ⟨(Encryption.encChoiceOut_mk_polyTime encBool (ComputableInPolyTime.const _)
      (ComputableInPolyTime.snd encUnary encBits)).isPPTOn,
    by realize_ppt [swappedBallotHop₁]⟩

/-- Concrete two-step hybrid bound for `swappedBallotPairGame`: distinguishing `(enc false,
enc true)` from `(enc true, enc false)` has advantage at most the sum of the IND-CPA advantages of
`swappedBallotHop₀` and `swappedBallotHop₁`. -/
theorem advantage_swappedBallotPairGame_le
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (adversary : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (swappedBallotPairGame keyGen encrypt adversary false n))
        (ProbComp.eval (swappedBallotPairGame keyGen encrypt adversary true n)) ≤
      Encryption.advantage
          (Encryption.game keyGen encrypt (swappedBallotHop₀ encrypt adversary)) n +
        Encryption.advantage
          (Encryption.game keyGen encrypt (swappedBallotHop₁ encrypt adversary)) n := by
  have h0 :
      ProbComp.eval (swappedBallotPairGame keyGen encrypt adversary false n) =
        ProbComp.eval (Encryption.game keyGen encrypt (swappedBallotHop₀ encrypt adversary)
          false n) := by
    simp only [swappedBallotPairGame, Encryption.game, Encryption.gameOn, swappedBallotHop₀,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, pmf_norm]
  have hMid :
      ProbComp.eval (Encryption.game keyGen encrypt (swappedBallotHop₀ encrypt adversary)
          true n) =
        ProbComp.eval (Encryption.game keyGen encrypt (swappedBallotHop₁ encrypt adversary)
          false n) := by
    simp only [Encryption.game, Encryption.gameOn, swappedBallotHop₀, swappedBallotHop₁,
      Bool.false_eq_true, ↓reduceIte, pmf_norm]
    pmf_swap
  have h1 :
      ProbComp.eval (swappedBallotPairGame keyGen encrypt adversary true n) =
        ProbComp.eval (Encryption.game keyGen encrypt (swappedBallotHop₁ encrypt adversary)
          true n) := by
    simp only [swappedBallotPairGame, Encryption.game, Encryption.gameOn, swappedBallotHop₁,
      Bool.not_true, ↓reduceIte, pmf_norm]
    pmf_swap
  rw [h0, h1]
  refine (Game.advantage_triangle _
    (ProbComp.eval (Encryption.game keyGen encrypt (swappedBallotHop₀ encrypt adversary) true n))
    _).trans ?_
  exact add_le_add le_rfl (by rw [hMid])

/-- Static two-ciphertext swapped-bit privacy step from `Encryption.INDCPA` (without tallying,
ballot/tally proofs, or adaptive corruption): for any PPT bit encryption scheme satisfying
`Encryption.INDCPA`, `(pk, Enc(pk, false), Enc(pk, true))` is computationally indistinguishable from
`(pk, Enc(pk, true), Enc(pk, false))` against every uniform strict-PPT distinguisher. -/
theorem swappedBallotPair_indistinguishable_of_indcpa
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (hcpa : Encryption.INDCPA keyGen encrypt)
    (henc : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b)) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (swappedBallotPairGame keyGen encrypt A false n))
      (fun A n => ProbComp.eval (swappedBallotPairGame keyGen encrypt A true n))
      (Probability.IsPPT encBool) := by
  intro adversary hA
  have _ := hcpa _ (isPPT_swappedBallotHop₀ henc hA)
  have _ := hcpa _ (isPPT_swappedBallotHop₁ henc hA)
  negligible using advantage_swappedBallotPairGame_le keyGen encrypt adversary

/-- Static two-ciphertext bit-ElGamal swapped-bit indistinguishability under `F.DDH` (computational
ciphertext privacy step without `idealHeliosScheme`, tallying, or ballot/tally proofs): over any
`PrimeOrderGroupFamily` `F` and polynomial-time group schedule `d : ℕ → F.Desc`, `F.DDH` implies
that `(pk, Enc(pk, 0), Enc(pk, 1))` is computationally indistinguishable from
`(pk, Enc(pk, 1), Enc(pk, 0))` against every uniform strict-PPT adversary. -/
theorem elGamalTwoVoterSwap_indistinguishable_of_ddh {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval
        (swappedBallotPairGame (F.elGamalKeyGenProb d) (F.elGamalEncryptProb F.encodeBit d)
          A false n))
      (fun A n => ProbComp.eval
        (swappedBallotPairGame (F.elGamalKeyGenProb d) (F.elGamalEncryptProb F.encodeBit d)
          A true n))
      (Probability.IsPPT encBool) :=
  swappedBallotPair_indistinguishable_of_indcpa
    (PrimeOrderGroupFamily.DDH.indcpa_elGamalBitEncryptProb hDDH)
    (F.isPPTOn_elGamalEncryptProb F.computableInPolyTime_encodeBit hd)

/-- Broken plaintext bit encryption sending `[b]` verbatim. -/
@[expose] def plaintextBitEncrypt : ℕ → List Bool → Bool → ProbComp (List Bool) :=
  fun _ _ b => pure [b]

/-- Uniform strict-PPT distinguisher for `swappedBallotPairGame` that extracts slot `0`'s
ciphertext `ct₀` from `(pk, ct₀, ct₁)` and outputs its leading bit. -/
@[expose] def swappedBallotPlaintextDistinguisher : ℕ → List Bool → ProbComp Bool :=
  fun _ inp => pure ((undelimit (dropDelimited inp)).headD false)

/-- Efficiency certificate: `swappedBallotPlaintextDistinguisher` is uniform strict PPT. -/
theorem isPPT_swappedBallotPlaintextDistinguisher :
    Probability.IsPPT encBool swappedBallotPlaintextDistinguisher := by
  realize_ppt [swappedBallotPlaintextDistinguisher]

/-- Boundary attack witness for `swappedBallotPairGame` (`Game.advantage = 1`): under
`plaintextBitEncrypt`, `swappedBallotPlaintextDistinguisher` distinguishes `(0, 1)` from `(1, 0)`
with exact advantage `1` at every security parameter `n`. -/
theorem swappedBallotPairGame_plaintext_advantage_one
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (swappedBallotPairGame keyGen plaintextBitEncrypt
          swappedBallotPlaintextDistinguisher false n))
      (ProbComp.eval
        (swappedBallotPairGame keyGen plaintextBitEncrypt
          swappedBallotPlaintextDistinguisher true n)) = 1 := by
  have hEval (b : Bool) :
      ProbComp.eval
        (swappedBallotPairGame keyGen plaintextBitEncrypt
          swappedBallotPlaintextDistinguisher b n) = PMF.pure b := by
    simp only [swappedBallotPairGame, plaintextBitEncrypt, swappedBallotPlaintextDistinguisher,
      pmf_norm, dropDelimited_encProd, undelimit_encProd_encBits, List.headD_cons, PMF.bind_const]
  rw [hEval false, hEval true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

end ComputationalSwappedBallot

end Cslib.Crypto.Protocols.Voting.VerifiableVoting
