/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.ElGamal.Decodable
public import CslibFrontier.Crypto.Computational.ElGamal.KDF
public import CslibFrontier.Crypto.Computational.ElGamal.KDFControl
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid.ControlConcrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete security and sharpness witnesses for ElGamal

Provides resource-indexed finite-control concrete security bounds (`Game.IndistinguishableWithin`)
and matching concrete refutation witnesses for multiplicative ElGamal and Hashed ElGamal over a
`PrimeOrderGroupFamily` (`CslibFrontier.Crypto.Computational.ElGamal`,
`CslibFrontier.Crypto.Computational.ElGamal.ProbComp`,
`CslibFrontier.Crypto.Computational.ElGamal.Decodable`, and
`CslibFrontier.Crypto.Computational.ElGamal.KDF`, `#4088`, `#5285`, `#11120`), building on
`ControlTime` preparation infrastructure
(`CslibFrontier/Computability/Probabilistic/ControlTime/Composition.lean`) and generic
finite-control KEM–DEM hybrid composition
(`CslibFrontier/Crypto/Computational/Encryption/Hybrid/ControlConcrete.lean`):

* **Finite-control KDF predicate (`WithinKDFControl`, `kdf_of_controlWithin`)**: tracks fixed finite
  work-tape counts, control-state cardinalities, and step schedules (`ControlProfile`) for
  `KDFDistinguisher`s and recovers uniform strict-PPT `SecureKDF`.
* **Multiplicative and bit ElGamal IND-CPA (`indcpaControlWithin_elGamalMsgCPAGameOn_ideal`,
  `indcpaControlWithin_elGamalEncryptProb`, `indcpaControlWithin_upTo_elGamalEncryptProb`,
  `indcpaControlWithin_elGamalBitEncryptProb`, `indcpaControlWithin_elGamalGroupEncryptProb`)**:
  finite-control reductions from the ideal-exponent step `elGamalMsgCPAGameOn` and native
  `Encryption.gameOn (elGamalKeyGenProb, elGamalEncryptProb)` to `WithinDDHControl` over a
  deterministic group schedule `desc : ℕ → F.Desc` and `(valid, encodeMsg)` parameterization, with
  explicit two-stage wrapper overheads `(kGlue, sGlue, c, d)` independent of the adversary, factor
  `2` on `εDDH`, and `4 / 2 ^ n` fair-coin sampling error, plus asymptotic recovery
  (`indcpaOn_elGamalEncryptProb_of_controlWithin`, formal adaptation of [BonehShoup2023],
  Exercise 11.5(a), p. 459).
* **Leftover Hash Lemma KDF, Hashed ElGamal KEM, and Hybrid IND-CPA
  (`kdfControlWithin_linearHashKDF`, `kemControlWithin_hashedElGamalEncapsProb`,
  `indcpaControlWithin_hybrid_hashedElGamal`)**: unconditional Leftover Hash Lemma concrete KDF
  bound `sqrt (2 ^ msgLen n / qMin n) / 2`, finite-control Hashed ElGamal KEM bound
  `εDDH + εKDF + 4 / 2 ^ n`, and finite-control KEM–DEM hybrid IND-CPA bound
  `2 * εDDH + 2 * εKDF + εDEM + 8 / 2 ^ n` for the $\mathcal{E}'_{\mathrm{EG}}$ variant of
  [BonehShoup2023], Remark 11.1, Theorem 11.5, and corrected Exercise 11.9 (hashing `w = b • u`
  alone, giving KEM distinguishers `pk` via `kemRealGame`/`kemIdealGame`, over deterministic `desc`
  and unrestricted challenge pairs over `encMsg`).
* **Sharpness and refutation witnesses (`elGamalZeroExponentAdversary`,
  `constKdfKEMDistinguisher`, `constKdfHybridAdversary`)**:
  - `elGamalZeroExponentAdversary` detects zero key or ephemeral exponents (`u = 0` or `v = 0`)
    against bit ElGamal at any group `desc n`, achieving ideal advantage at least
    `(F.order (desc n))⁻¹` and native `gameOn` advantage at least
    `(F.order (desc n))⁻¹ - 2 / 2 ^ n`, refuting every tighter concrete IND-CPA bound (for any
    schedule `desc`, including constant-group families) via
    `Game.IndistinguishableWithin.not_of_lt`.
  - Under a constant KDF `fun _ => List.replicate k false` (`1 ≤ k`), `constKdfKEMDistinguisher k`
    breaks Hashed ElGamal KEM with advantage `1 - 2⁻ᵏ` and `constKdfHybridAdversary k` breaks its
    one-time-pad hybrid with exact IND-CPA advantage `1`, refuting every concrete bound below `1`
    even when `DDH` holds.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinKDFControl`: finite-control concrete predicate on
  `KDFDistinguisher`s.
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalZeroExponentAdversary`: zero-exponent bit-ElGamal
  distinguisher witnessing `(F.order (desc n))⁻¹` order-floor and schedule refutations.
* `Cslib.Crypto.PrimeOrderGroupFamily.constKdfKEMDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.constKdfHybridAdversary`: constant-KDF KEM and OTP-hybrid
  distinguishers.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.kdf_of_controlWithin`: recover `SecureKDF` from negligible
  `WithinKDFControl` bounds.
* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinControlProfile_elGamalMsgToDDHDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_elGamalMsgCPAGameOn_ideal`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_elGamalEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_upTo_elGamalEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_elGamalBitEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_elGamalGroupEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaOn_elGamalEncryptProb_of_controlWithin`: ideal-exponent
  step, concrete finite-control IND-CPA transfers for multiplicative and bit ElGamal, and
  asymptotic recovery.
* `Cslib.Crypto.PrimeOrderGroupFamily.kdfControlWithin_linearHashKDF`,
  `Cslib.Crypto.PrimeOrderGroupFamily.kemControlWithin_hashedElGamalEncapsProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_hybrid_hashedElGamal`: concrete LHL KDF,
  Hashed ElGamal KEM, and Hashed ElGamal hybrid IND-CPA transfers.
* `Cslib.Crypto.PrimeOrderGroupFamily.not_indcpaControlWithin_elGamalBitEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_kemControlWithin_constKdf`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_indcpaControlWithin_hybrid_constKdf`: concrete
  `Game.IndistinguishableWithin.not_of_lt` refutations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.10.4 (Theorem 8.11, p. 334), Section 11.5.2 (Remark 11.1, Attack Game 11.3,
  Definition 11.5, Theorem 11.5, pp. 446–451), Exercise 11.5 (p. 459), Exercise 11.9 (pp. 460–461).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Encryption Game Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Finite-control IND-CPA transfers for multiplicative and bit ElGamal -/

section MultiplicativeElGamal

private def elGamalPrepChoose (F : PrimeOrderGroupFamily) : F.DDHInput → ℕ × List Bool :=
  fun x => (x.secParam, encProd F.encDesc encBits
    (x.groupParameters, F.encode x.groupParameters x.leftPublic))

private def elGamalPrepGuess (F : PrimeOrderGroupFamily) {Msg : Type}
    (encodeMsg : F.Desc → Msg → List Bool) (bit : Bool) :
    (F.DDHInput × ChoiceOut Msg) × Unit → ℕ × List Bool × List Bool :=
  fun ⟨⟨x, choice⟩, _⟩ =>
    (x.secParam, choice.state,
      encProd encBits encBits
        (F.encode x.groupParameters x.rightPublic,
          F.add (x.groupParameters, F.encode x.groupParameters x.candidateShared,
            encodeMsg x.groupParameters (if bit then choice.msg₁ else choice.msg₀))))

private def elGamalPost (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) :
    ((F.DDHInput × ChoiceOut Msg) × Unit) × Bool → Bool :=
  fun ⟨⟨⟨x, choice⟩, _⟩, b⟩ =>
    valid x.secParam
      (encProd F.encDesc encBits (x.groupParameters, F.encode x.groupParameters x.leftPublic))
      choice.msg₀ choice.msg₁ && b

/-- Explicit finite-control bound for `F.elGamalMsgToDDHDistinguisher valid encodeMsg`: fixed
reduction overheads `(kGlue, sGlue, c, d)` independent of `adversary`, `n`, and `bit` lift any
`WithinStageControl` adversary to `WithinDDHControl F`. -/
theorem exists_withinControlProfile_elGamalMsgToDDHDistinguisher {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : AdversaryOf Msg) (B : StageControlProfile) (bit : Bool),
        WithinStageControl encMsg n B adversary →
        WithinDDHControl F n (twoStageWrapperControlProfile kGlue sGlue c d B)
          (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_twoStageWrapper_bool_controlTime
    (encMsg := encMsg) (encΓ := encFinEnum Unit)
    (post := elGamalPost F valid) (hpost := by realize_ppt [elGamalPost])
    (prepChoose := elGamalPrepChoose F) (glue := fun _ _ => (pure () : ProbComp Unit))
    (prepGuess := fun bit => elGamalPrepGuess F encodeMsg bit)
    (by realize_ppt [elGamalPrepChoose]) (fun _ => by realize_ppt)
    (fun bit => by cases bit <;> realize_ppt [elGamalPrepGuess])
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n adversary B bit hA =>
    (hwrap n adversary B bit hA).congr fun x => ?_⟩
  simp only [elGamalMsgToDDHDistinguisher, elGamalPrepChoose, elGamalPrepGuess, elGamalPost,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg _ (funext fun choice => ?_)
  cases valid x.secParam
      (encProd F.encDesc encBits (x.groupParameters, F.encode x.groupParameters x.leftPublic))
      choice.msg₀ choice.msg₁ <;>
    simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.bind_pure,
      PMF.bind_const, ProbComp.eval_pure]

/-- Ideal-exponent intermediate step toward [BonehShoup2023], Exercise 11.5(a) (p. 459), not the
cited strict-PPT result: finite-control concrete IND-CPA transfer for `F.elGamalMsgCPAGameOn`
(whose exponents are sampled at the exact `PMF` level) under `WithinDDHControl F`, parameterized by
group schedule `setup` and `(valid, encodeMsg)`. -/
theorem indcpaControlWithin_elGamalMsgCPAGameOn_ideal {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHControl F) ε)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : F.AdmitsGroupElementsOn setup encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n => F.elGamalMsgCPAGameOn valid encodeMsg setup adversary false n)
      (fun adversary n => F.elGamalMsgCPAGameOn valid encodeMsg setup adversary true n)
      (WithinStageControl encMsg)
      fun n B => 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ :=
    exists_withinControlProfile_elGamalMsgToDDHDistinguisher hvalid hencMsg
  exact ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    (F.advantage_elGamalMsgCPAGameOn_le_ideal valid encodeMsg setup adversary n (hsound n)).trans
      ((add_le_add (hDDH n _ _ (htime n adversary B false hA))
        (hDDH n _ _ (htime n adversary B true hA))).trans_eq (two_mul _).symm)⟩

private theorem advantage_gameOn_elGamal_le_of_ddh {F : PrimeOrderGroupFamily} {Msg : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {desc : ℕ → F.Desc}
    (hsound : F.AdmitsGroupElementsOn (fun n => PMF.pure (desc n)) encodeMsg valid)
    (adversary : AdversaryOf Msg) (n : ℕ) {ε : ℝ≥0}
    (h : ∀ bit, Game.advantage
      (F.ddhRealGame (fun m => PMF.pure (desc m))
        (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit) n)
      (F.ddhRandomGame (fun m => PMF.pure (desc m))
        (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit) n) ≤ ε) :
    Game.advantage
      (ProbComp.eval (gameOn valid (F.elGamalKeyGenProb desc)
        (F.elGamalEncryptProb encodeMsg desc) adversary false n))
      (ProbComp.eval (gameOn valid (F.elGamalKeyGenProb desc)
        (F.elGamalEncryptProb encodeMsg desc) adversary true n)) ≤ 2 * ε + 4 / 2 ^ n :=
  ((Game.advantage_four_hop_le
    (F.advantage_gameOn_elGamalMsgCPAGameOn_le valid encodeMsg desc adversary false n)
    (F.advantage_gameOn_elGamalMsgCPAGameOn_le valid encodeMsg desc adversary true n)).trans
    (add_le_add (add_le_add le_rfl ((F.advantage_elGamalMsgCPAGameOn_le_ideal valid encodeMsg _
      adversary n (hsound n)).trans (add_le_add (h false) (h true)))) le_rfl)).trans_eq (by ring)

/-- **Finite-control concrete `(k, s, t, ε)` IND-CPA transfer for native multiplicative ElGamal**
(`F.elGamalKeyGenProb desc`, `F.elGamalEncryptProb encodeMsg desc`; formal adaptation of
[BonehShoup2023], Exercise 11.5(a), p. 459). Differs from the printed exercise by using concrete
finite-control bounds (`WithinStageControl`, `WithinDDHControl`) with explicit `4 / 2 ^ n` fair-coin
sampling error, a deterministic group-description schedule `desc : ℕ → F.Desc` (`PMF.pure (desc n)`
in place of randomized system parameterization), and an arbitrary `(Msg, encMsg, valid, encodeMsg)`
parameterization restricted to group elements (`hsound`). -/
theorem indcpaControlWithin_elGamalEncryptProb {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {desc : ℕ → F.Desc} {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n)) (WithinDDHControl F) ε)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : F.AdmitsGroupElementsOn (fun n => PMF.pure (desc n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (gameOn valid (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb encodeMsg desc)
            adversary false n))
      (fun adversary n =>
        ProbComp.eval
          (gameOn valid (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb encodeMsg desc)
            adversary true n))
      (WithinStageControl encMsg)
      fun n B => 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 4 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ :=
    exists_withinControlProfile_elGamalMsgToDDHDistinguisher hvalid hencMsg
  exact ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    advantage_gameOn_elGamal_le_of_ddh hsound adversary n fun bit =>
      hDDH n _ _ (htime n adversary B bit hA)⟩

/-- Scalar finite-control concrete IND-CPA transfer for native multiplicative ElGamal
(`WithinStageControlUpTo` and `StageControlBudgets`), under `WithinControlProfileUpTo` DDH
security up to length cap `maxLen n`, over deterministic `desc` and `(valid, encodeMsg)`. -/
theorem indcpaControlWithin_upTo_elGamalEncryptProb {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {desc : ℕ → F.Desc} {maxLen : ℕ → ℕ} {ε : ℕ → StageControlBudget → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n))
      (fun n b D => WithinControlProfileUpTo F.encDDHInput encBool maxLen n b fun x =>
        D x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) ε)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : F.AdmitsGroupElementsOn (fun n => PMF.pure (desc n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (gameOn valid (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb encodeMsg desc)
            adversary false n))
      (fun adversary n =>
        ProbComp.eval
          (gameOn valid (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb encodeMsg desc)
            adversary true n))
      (WithinStageControlUpTo encMsg
        (fun n => gluePoly c d (maxLen n))
        (fun n tChoose => stageGuessControlLen c d tChoose (maxLen n)))
      fun n B =>
        2 * ε n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) + 4 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ :=
    exists_withinControlProfile_elGamalMsgToDDHDistinguisher hvalid hencMsg
  exact ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    advantage_gameOn_elGamal_le_of_ddh hsound adversary n fun bit =>
      hDDH n _ _ (withinControlProfileUpTo_of_twoStageWrapperControl
        (fun B' hB' => htime n adversary B' bit hB') hA)⟩

/-- Finite-control concrete IND-CPA transfer for bit ElGamal (`F.encodeBit`) over deterministic
`desc : ℕ → F.Desc` (cf. [BonehShoup2023], Exercise 11.5(a), p. 459). -/
theorem indcpaControlWithin_elGamalBitEncryptProb {F : PrimeOrderGroupFamily}
    {desc : ℕ → F.Desc} {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n)) (WithinDDHControl F) ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)
            adversary false n))
      (fun adversary n =>
        ProbComp.eval
          (game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)
            adversary true n))
      (WithinStageControl encBool)
      fun n B => 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 4 / 2 ^ n :=
  indcpaControlWithin_elGamalEncryptProb hDDH (ComputableInPolyTime.const true)
    F.admitsGroupElements_encodeBit.on F.computableInPolyTime_encodeBit

/-- Finite-control concrete IND-CPA transfer for group-element ElGamal over a
`DecodablePrimeOrderGroupFamily`, using `F.elGamalGroupValid desc` and deterministic
`desc : ℕ → F.Desc` (cf. [BonehShoup2023], Exercise 11.5(a), p. 459). -/
theorem indcpaControlWithin_elGamalGroupEncryptProb {F : DecodablePrimeOrderGroupFamily}
    {desc : ℕ → F.Desc} {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => PMF.pure (desc n))
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => PMF.pure (desc n))
      (WithinDDHControl F.toPrimeOrderGroupFamily) ε)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (gameOn (F.elGamalGroupValid desc) (F.elGamalKeyGenProb desc)
            (F.elGamalEncryptProb (fun _ m => m) desc) adversary false n))
      (fun adversary n =>
        ProbComp.eval
          (gameOn (F.elGamalGroupValid desc) (F.elGamalKeyGenProb desc)
            (F.elGamalEncryptProb (fun _ m => m) desc) adversary true n))
      (WithinStageControl encBits)
      fun n B => 2 * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) + 4 / 2 ^ n :=
  indcpaControlWithin_elGamalEncryptProb hDDH (F.computableInPolyTime_elGamalGroupValid hdesc)
    (F.admitsGroupElementsOn_elGamalGroupValid desc) (by fun_prop)

/-- Recover uniform strict-PPT `Encryption.INDCPAOn` for multiplicative ElGamal directly from
finite-control concrete DDH security `hDDH` and negligibility along polynomially bounded
`ControlProfile`s, over deterministic `desc` and `(valid, encodeMsg)`. -/
theorem indcpaOn_elGamalEncryptProb_of_controlWithin {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {desc : ℕ → F.Desc} {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n)) (WithinDDHControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : F.AdmitsGroupElementsOn (fun n => PMF.pure (desc n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    INDCPAOn valid encMsg (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb encodeMsg desc) := by
  obtain ⟨kGlue, sGlue, c, d, hconc⟩ :=
    indcpaControlWithin_elGamalEncryptProb hDDH hvalid hsound hencMsg
  intro adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinStageControl
  have _ := hneg (twoStageWrapperControlProfile kGlue sGlue c d B)
    (polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂)
  negligible using fun n => hconc n B adversary (hwB n)

end MultiplicativeElGamal

/-! ### Concrete KDF, Hashed ElGamal KEM, and Hybrid IND-CPA bounds -/

section HashedElGamal

/-- Unconditional concrete Leftover Hash Lemma bound for `F.withSeed.linearHashKDF`, holding
against arbitrary `(Resource, Within)` distinguishers ([BonehShoup2023], Section 8.10.4,
Theorem 8.11, p. 334). -/
theorem kdfControlWithin_linearHashKDF {F : PrimeOrderGroupFamily}
    {Resource : Type*} (Within : ℕ → Resource → F.withSeed.KDFDistinguisher → Prop)
    (setup : ℕ → PMF F.Desc) (keyLen bound : F.Desc → ℕ) (msgLen qMin : ℕ → ℕ)
    (hq0 : ∀ n, 0 < qMin n)
    (hkey : ∀ n, ∀ d ∈ (setup n).support, keyLen d = msgLen n)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq : ∀ n, ∀ d ∈ (setup n).support, qMin n ≤ F.order d) :
    Game.IndistinguishableWithin
      (F.withSeed.kdfRealGame (F.seededSetup setup (F.linearHashSeedLen msgLen bound))
        (F.linearHashKDF keyLen bound))
      (F.withSeed.kdfIdealGame (F.seededSetup setup (F.linearHashSeedLen msgLen bound)) msgLen)
      Within
      (fun n _ => NNReal.sqrt ((2 : ℝ≥0) ^ (msgLen n) / (qMin n : ℝ≥0)) / 2) :=
  fun n _ distinguisher _ =>
    F.advantage_kdfGame_linearHashKDF_le setup keyLen bound msgLen distinguisher n (qMin n)
      (hq0 n) (hkey n) (hbound n) (hq n)

/-- **Finite-control concrete KEM IND-CPA transfer for the $\mathcal{E}'_{\mathrm{EG}}$ variant
of Hashed ElGamal** (`elGamalKeyGenProb desc`, `hashedElGamalEncapsProb H desc`; formal adaptation
of [BonehShoup2023], Remark 11.1, p. 446, Section 11.5.2, Theorem 11.5, pp. 449–451, and Exercise
11.9, pp. 460–461). Differs from the printed theorem by (a) hashing the Diffie–Hellman element
`w = b • u` alone (`H (desc n, encode w)`) rather than `(v, w)` (Remark 11.1's
$\mathcal{E}'_{\mathrm{EG}}$), (b) using `Encryption.kemRealGame` / `Encryption.kemIdealGame`,
which pass `pk` to KEM distinguishers (the corrected Exercise 11.9 notion rather than the printed
one omitting `pk`), and (c) using a deterministic group-description schedule `desc : ℕ → F.Desc`
with concrete finite-control bounds (`WithinDistinguisherControl`, `WithinDDHControl`,
`WithinKDFControl`) and `4 / 2 ^ n` fair-coin sampling error. -/
theorem kemControlWithin_hashedElGamalEncapsProb {F : PrimeOrderGroupFamily}
    {keyLen : ℕ → ℕ} {H : F.Desc × List Bool → List Bool} {desc : ℕ → F.Desc}
    {εDDH εKDF : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n)) (WithinDDHControl F) εDDH)
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame (fun n => PMF.pure (desc n)) H)
      (F.kdfIdealGame (fun n => PMF.pure (desc n)) keyLen) (WithinKDFControl F) εKDF)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits) :
    ∃ kD sD cD dD kK sK cK dK : ℕ,
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval
          (kemRealGame (F.elGamalKeyGenProb desc) (F.hashedElGamalEncapsProb H desc) D n))
        (fun D n => ProbComp.eval
          (kemIdealGame keyLen (F.elGamalKeyGenProb desc) (F.hashedElGamalEncapsProb H desc) D n))
        WithinDistinguisherControl
        fun n B =>
          εDDH n (prepareControlProfile kD sD cD dD B) +
            εKDF n (prepareControlProfile kK sK cK dK B) + 4 / 2 ^ n := by
  obtain ⟨kD, sD, cD, dD, -, -, hDdh⟩ := exists_withinControlProfile_prepare (output := encBool)
    (prep := fun x : F.DDHInput => (x.secParam, encProd encBits (encProd encBits encBits)
      (encProd F.encDesc encBits (x.groupParameters, F.encode x.groupParameters x.leftPublic),
        (H (x.groupParameters, F.encode x.groupParameters x.candidateShared),
          F.encode x.groupParameters x.rightPublic))))
    (input := F.encDDHInput) (target := encProd encUnary encBits) (by realize_ppt)
  obtain ⟨kK, sK, cK, dK, -, -, hKdf⟩ := exists_withinControlProfile_prepare (output := encBool)
    (prep := fun x : F.KDFInput => (x.secParam, encProd encBits (encProd encBits encBits)
      (encProd F.encDesc encBits (x.groupParameters, F.encode x.groupParameters x.leftPublic),
        (x.key, F.encode x.groupParameters x.rightPublic))))
    (input := F.encKDFInput) (target := encProd encUnary encBits) (by realize_ppt)
  exact ⟨kD, sD, cD, dD, kK, sK, cK, dK, fun n B D hD =>
    (F.advantage_kemGame_hashedElGamalEncapsProb_le keyLen H desc D n).trans
      (add_le_add (add_le_add (hDDH n _ _ (hDdh n B (fun x => D x.1 x.2) hD))
        (hKDF n _ _ (hKdf n B _ hD))) le_rfl)⟩

/-- **Finite-control concrete IND-CPA transfer for the $\mathcal{E}'_{\mathrm{EG}}$ KEM–DEM hybrid
Hashed ElGamal scheme** (`hybridEncrypt (F.hashedElGamalEncapsProb H desc) encryptSym`; formal
adaptation of [BonehShoup2023], Remark 11.1, p. 446, Section 11.5.2, Theorem 11.5, pp. 449–451,
and Exercise 11.9, pp. 460–461). Relative to the source text, this theorem (a) uses
$\mathcal{E}'_{\mathrm{EG}}$ hashing the Diffie–Hellman element `w = b • u` alone rather than
`(v, w)`, (b) quantifies over unrestricted challenge message pairs over `encMsg` (strictly stronger
at `List Bool` than Theorem 11.5 / Attack Game 11.1's equal-length pairs), (c) uses the corrected
Exercise 11.9(b) KEM assumption giving KEM distinguishers `pk` (`kemRealGame`/`kemIdealGame`), and
(d) uses a deterministic group-description schedule `desc : ℕ → F.Desc`, `demKeyGame` (which passes
`[]` as public key to the DEM adversary), and concrete finite-control bounds (`WithinDDHControl`,
`WithinKDFControl`, `WithinStageControl`) with `8 / 2 ^ n` fair-coin sampling error. -/
theorem indcpaControlWithin_hybrid_hashedElGamal {F : PrimeOrderGroupFamily}
    {keyLen : ℕ → ℕ} {Msg : Type} {encMsg : Msg ↪ List Bool}
    {H : F.Desc × List Bool → List Bool} {desc : ℕ → F.Desc}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {εDDH εKDF : ℕ → ControlProfile → ℝ≥0} {εDEM : ℕ → StageControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (desc n))
      (F.ddhRandomGame fun n => PMF.pure (desc n)) (WithinDDHControl F) εDDH)
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame (fun n => PMF.pure (desc n)) H)
      (F.kdfIdealGame (fun n => PMF.pure (desc n)) keyLen) (WithinKDFControl F) εKDF)
    (hDEM : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (demKeyGame keyLen encryptSym A false n))
      (fun A n => ProbComp.eval (demKeyGame keyLen encryptSym A true n))
      (WithinStageControl encMsg) εDEM)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    ∃ (kD sD cD dD kK sK cK dK kT sT cT dT kC sC cC dC kG sG cG dG : ℕ),
      Game.IndistinguishableWithin
        (fun adversary n =>
          ProbComp.eval
            (game (F.elGamalKeyGenProb desc)
              (hybridEncrypt (F.hashedElGamalEncapsProb H desc) encryptSym) adversary false n))
        (fun adversary n =>
          ProbComp.eval
            (game (F.elGamalKeyGenProb desc)
              (hybridEncrypt (F.hashedElGamalEncapsProb H desc) encryptSym) adversary true n))
        (WithinStageControl encMsg)
        fun n B =>
          2 * εDDH n
              (prepareControlProfile kD sD cD dD (twoStageWrapperControlProfile kT sT cT dT B)) +
            2 * εKDF n
              (prepareControlProfile kK sK cK dK (twoStageWrapperControlProfile kT sT cT dT B)) +
            εDEM n (hybridToDEMControlProfile kC sC cC dC kG sG cG dG B) +
            8 / 2 ^ n := by
  obtain ⟨kD, sD, cD, dD, kK, sK, cK, dK, hkem⟩ :=
    kemControlWithin_hashedElGamalEncapsProb hDDH hKDF hH
  obtain ⟨kT, sT, cT, dT, kC, sC, cC, dC, kG, sG, cG, dG, hhyb⟩ :=
    indcpaControlWithin_hybrid hkem hDEM (F.isPPTOn_elGamalKeyGenProb hdesc)
      (F.isPPTOn_hashedElGamalEncapsProb hH hdesc) hencryptSym
  exact ⟨kD, sD, cD, dD, kK, sK, cK, dK, kT, sT, cT, dT, kC, sC, cC, dC, kG, sG, cG, dG,
    fun n B adversary hA => (hhyb n B adversary hA).trans_eq (by dsimp only; ring)⟩

end HashedElGamal

/-! ### Sharpness and concrete refutation witnesses -/

section Refutations

/-- Explicit bit-ElGamal distinguisher testing whether either the public key `u = α • g` or the
ephemeral element `v = β • g` is the identity `0`: when `u = 0` or `v = 0`, the mask
`(α * β) • g` vanishes and `ct.2 = encode m` directly reveals the challenge bit
`m ∈ {false, true}`. -/
@[expose] def elGamalZeroExponentAdversary (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) :
    Encryption.Adversary where
  choose _ pk := pure ⟨⟨false, true⟩, pk⟩
  guess n state ct := pure <|
    (decide (dropDelimited state = F.encodeBit (desc n) false) ||
      decide (undelimit ct = F.encodeBit (desc n) false)) &&
    decide (dropDelimited ct = F.encodeBit (desc n) true)

/-- `elGamalZeroExponentAdversary F desc` is uniform strict PPT whenever `desc` is polynomial-time
computable. -/
theorem isPPT_elGamalZeroExponentAdversary (F : PrimeOrderGroupFamily) {desc : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    (elGamalZeroExponentAdversary F desc).IsPPT :=
  ⟨by realize_ppt [elGamalZeroExponentAdversary],
   by
     have _ := F.computableInPolyTime_encodeBit
     realize_ppt [elGamalZeroExponentAdversary]⟩

private theorem zeroExp_disj_eq_false (F : PrimeOrderGroupFamily) (d : F.Desc)
    (α β : ZMod (F.order d)) :
    ((decide (α • F.generator d = 0) || decide (β • F.generator d = 0)) &&
      decide ((α * β) • F.generator d = F.generator d)) = false := by
  by_cases hα : α = 0 <;> by_cases hβ : β = 0 <;>
    simp [hα, hβ, F.generator_ne_zero d, (F.generator_ne_zero d).symm]

private theorem prob_elGamalMsgCPAGameOn_zeroExp_false (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (n : ℕ) :
    F.elGamalMsgCPAGameOn (fun _ _ _ _ => true) F.encodeBit (fun k => PMF.pure (desc k))
      (elGamalZeroExponentAdversary F desc) false n = PMF.pure false := by
  simp only [elGamalMsgCPAGameOn, elGamalZeroExponentAdversary, pmf_norm, ↓reduceIte,
    Bool.false_eq_true, dropDelimited_encProd_encBits, undelimit_encProd_encBits,
    F.encodeBit_eq_encode_bitElement, bitElement, add_zero, F.add_encode,
    (F.encode_injective (desc n)).eq_iff, zeroExp_disj_eq_false, PMF.bind_const]

/-- In `elGamalMsgCPAGameOn` for bit ElGamal at any schedule `desc`, `elGamalZeroExponentAdversary`
achieves distinguishing advantage at least `(F.order (desc n) : ℝ≥0)⁻¹` (witnessing `Ω(1 / q)`
order-floor sharpness). -/
theorem inv_order_le_advantage_elGamalMsgCPAGameOn_zeroExp (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (n : ℕ) :
    (F.order (desc n) : ℝ≥0)⁻¹ ≤
      Game.advantage
        (F.elGamalMsgCPAGameOn (fun _ _ _ _ => true) F.encodeBit (fun k => PMF.pure (desc k))
          (elGamalZeroExponentAdversary F desc) false n)
        (F.elGamalMsgCPAGameOn (fun _ _ _ _ => true) F.encodeBit (fun k => PMF.pure (desc k))
          (elGamalZeroExponentAdversary F desc) true n) := by
  rw [prob_elGamalMsgCPAGameOn_zeroExp_false, Game.advantage_comm, Game.advantage_pure_false]
  simp only [Game.succProbability, elGamalMsgCPAGameOn, elGamalZeroExponentAdversary, pmf_norm,
    Bool.false_eq_true, ↓reduceIte, dropDelimited_encProd_encBits, undelimit_encProd_encBits,
    F.encodeBit_eq_encode_bitElement, bitElement, F.add_encode,
    (F.encode_injective (desc n)).eq_iff, smul_eq_zero, F.generator_ne_zero, or_false,
    add_eq_right, mul_eq_zero, ← Bool.decide_or, Bool.and_self]
  rw [Probability.PMF.uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal, ZMod.card]
  have hqN := (F.prime_order (desc n)).two_le
  have hq : (2 : ℝ) ≤ F.order (desc n) := by exact_mod_cast hqN
  rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_sub (by exact_mod_cast (by omega : 1 ≤ 2 * F.order (desc n)))]
  push_cast
  field_simp
  nlinarith

private theorem prob_gameOn_elGamalBit_zeroExp_false (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (n : ℕ) :
    ProbComp.eval
      (game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)
        (elGamalZeroExponentAdversary F desc) false n) = PMF.pure false := by
  simp only [game, gameOn, elGamalKeyGenProb, elGamalEncryptProb, elGamalZeroExponentAdversary,
    pmf_norm, ↓reduceIte, Bool.false_eq_true, encodeElGamalPublicKey_eq_encode,
    dropDelimited_encProd_encBits, undelimit_encProd_encBits, F.encodeBit_eq_encode_bitElement,
    bitElement, encodeElGamalEncrypt, F.smul_encode, F.add_encode, add_zero, smul_smul,
    (F.encode_injective (desc n)).eq_iff]
  simp_rw [mul_comm (_ : ZMod (F.order (desc n))) _, zeroExp_disj_eq_false, PMF.bind_const]

/-- In native `game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)`,
`elGamalZeroExponentAdversary` achieves advantage at least
`(F.order (desc n) : ℝ≥0)⁻¹ - 2 / 2 ^ n`. -/
theorem inv_order_sub_le_advantage_gameOn_elGamalBit_zeroExp (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (n : ℕ) :
    (F.order (desc n) : ℝ≥0)⁻¹ - 2 / 2 ^ n ≤
      Encryption.advantage
        (game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)
          (elGamalZeroExponentAdversary F desc)) n := by
  refine tsub_le_iff_right.mpr
    ((F.inv_order_le_advantage_elGamalMsgCPAGameOn_zeroExp desc n).trans ?_)
  rw [Encryption.advantage, prob_elGamalMsgCPAGameOn_zeroExp_false,
    ← prob_gameOn_elGamalBit_zeroExp_false]
  exact (Game.advantage_triangle _ _ _).trans
    (add_le_add le_rfl (F.advantage_gameOn_elGamalMsgCPAGameOn_le _ F.encodeBit desc _ true n))

/-- Concrete refutation for bit ElGamal (`Game.IndistinguishableWithin.not_of_lt`): for any group
schedule `desc : ℕ → F.Desc` and parameter `n`, no finite-control IND-CPA bound strictly below
`(F.order (desc n) : ℝ≥0)⁻¹ - 2 / 2 ^ n` can hold on any budget `B` covering
`elGamalZeroExponentAdversary F desc` (including constant-group schedules). -/
theorem not_indcpaControlWithin_elGamalBitEncryptProb (F : PrimeOrderGroupFamily)
    {desc : ℕ → F.Desc} {ε : ℕ → StageControlProfile → ℝ≥0}
    (n : ℕ) (B : StageControlProfile)
    (hw : WithinStageControl encBool n B (elGamalZeroExponentAdversary F desc))
    (hlt : ε n B < (F.order (desc n) : ℝ≥0)⁻¹ - 2 / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
        (fun adversary k =>
          ProbComp.eval
            (game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)
              adversary false k))
        (fun adversary k =>
          ProbComp.eval
            (game (F.elGamalKeyGenProb desc) (F.elGamalEncryptProb F.encodeBit desc)
              adversary true k))
        (WithinStageControl encBool) ε :=
  Game.IndistinguishableWithin.not_of_lt n B (elGamalZeroExponentAdversary F desc) hw
    (hlt.trans_le (inv_order_sub_le_advantage_gameOn_elGamalBit_zeroExp F desc n))

/-- Under the constant KDF `fun _ => List.replicate k false`, `constKdfKEMDistinguisher k` breaks
Hashed ElGamal KEM with exact advantage `1 - (1 : ℝ≥0) / 2 ^ k`, witnessing that `SecureKDF` is
essential even when `DDH` holds and the KDF outputs `k` bits. -/
theorem advantage_kemGame_constKdf (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (k n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (kemRealGame (F.elGamalKeyGenProb desc)
          (F.hashedElGamalEncapsProb (fun _ => List.replicate k false) desc)
          (constKdfKEMDistinguisher k) n))
      (ProbComp.eval
        (kemIdealGame (fun _ => k) (F.elGamalKeyGenProb desc)
          (F.hashedElGamalEncapsProb (fun _ => List.replicate k false) desc)
          (constKdfKEMDistinguisher k) n)) =
      1 - (1 : ℝ≥0) / 2 ^ k := by
  simp only [kemRealGame, kemRealGameWith, kemIdealGame, kemIdealGameWith, hashedElGamalEncapsProb,
    constKdfKEMDistinguisher, encKEMChallenge, dropDelimited_encProd, undelimit_encProd,
    encBits_apply, Cslib.BitString.eval_sampleList, pmf_norm, PMF.bind_const, decide_true,
    Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability,
    Probability.PMF.bind_pure_decide_eq_apply_true', Cslib.BitString.uniformList_apply,
    List.length_replicate, ↓reduceIte]
  ennreal_to_nnreal [one_div]

/-- Refute any concrete KEM bound strictly below `1 - 2⁻ᵏ` under constant KDF. -/
theorem not_kemControlWithin_constKdf (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    {k n : ℕ} {ε : ℕ → ControlProfile → ℝ≥0} (B : ControlProfile)
    (hw : WithinDistinguisherControl n B (constKdfKEMDistinguisher k))
    (hlt : ε n B < 1 - (1 : ℝ≥0) / 2 ^ k) :
    ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval
          (kemRealGame (F.elGamalKeyGenProb desc)
            (F.hashedElGamalEncapsProb (fun _ => List.replicate k false) desc) D m))
        (fun D m => ProbComp.eval
          (kemIdealGame (fun _ => k) (F.elGamalKeyGenProb desc)
            (F.hashedElGamalEncapsProb (fun _ => List.replicate k false) desc) D m))
        WithinDistinguisherControl ε :=
  Game.IndistinguishableWithin.not_of_lt n B (constKdfKEMDistinguisher k) hw
    (hlt.trans_eq (advantage_kemGame_constKdf F desc k n).symm)

/-- Constant-KDF hybrid adversary choosing distinct `(k + 1)`-bit plaintexts and checking whether
the DEM ciphertext equals `msg₁`. -/
@[expose] def constKdfHybridAdversary (k : ℕ) : WordAdversary where
  choose _ _ := pure ⟨⟨List.replicate (k + 1) false, true :: List.replicate k false⟩, []⟩
  guess _ _ ct := pure (decide (dropDelimited ct = true :: List.replicate k false))

/-- `constKdfHybridAdversary k` is uniform strict PPT. -/
theorem isPPT_constKdfHybridAdversary (k : ℕ) :
    (constKdfHybridAdversary k).IsPPT :=
  ⟨by realize_ppt [constKdfHybridAdversary], by realize_ppt [constKdfHybridAdversary]⟩

/-- Under constant KDF `fun _ => List.replicate (k + 1) false`, coupling Hashed ElGamal KEM with
`otpKeyWordEncrypt (fun _ => k + 1)` gives `constKdfHybridAdversary k` exact IND-CPA advantage
`1`. -/
theorem advantage_hybrid_constKdf_eq_one (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (k n : ℕ) :
    Encryption.advantage
      (game (F.elGamalKeyGenProb desc)
        (hybridEncrypt (F.hashedElGamalEncapsProb (fun _ => List.replicate (k + 1) false) desc)
          (otpKeyWordEncrypt (fun _ => k + 1)))
        (constKdfHybridAdversary k)) n = 1 := by
  have hzero (m : List Bool) (hm : m.length = k + 1) :
      Cslib.BitString.listXor (k + 1) [List.replicate (k + 1) false, m] = m := by
    rw [Cslib.BitString.listXor_pair, show Cslib.BitString.ofList (k + 1)
        (List.replicate (k + 1) false) = 0 from funext fun i => by
      simp [Cslib.BitString.ofList, Bool.zero_eq_false, i.isLt],
      zero_add, Cslib.BitString.ofFn_ofList hm]
  simp only [Encryption.advantage, game, gameOn, hybridEncrypt, hashedElGamalEncapsProb,
    otpKeyWordEncrypt, constKdfHybridAdversary, pmf_norm, ↓reduceIte, Bool.false_eq_true,
    dropDelimited_encProd_encBits, hzero (List.replicate (k + 1) false) List.length_replicate,
    hzero (true :: List.replicate k false) (by simp), PMF.bind_const]
  simp [Game.succProbability, List.replicate_succ]

/-- Refute every concrete hybrid IND-CPA bound strictly below `1` under a constant KDF. -/
theorem not_indcpaControlWithin_hybrid_constKdf (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    {k n : ℕ} {ε : ℕ → StageControlProfile → ℝ≥0} (B : StageControlProfile)
    (hw : WithinStageControl encBits n B (constKdfHybridAdversary k))
    (hlt : ε n B < 1) :
    ¬ Game.IndistinguishableWithin
        (fun adversary m =>
          ProbComp.eval
            (game (F.elGamalKeyGenProb desc)
              (hybridEncrypt
                (F.hashedElGamalEncapsProb (fun _ => List.replicate (k + 1) false) desc)
                (otpKeyWordEncrypt (fun _ => k + 1)))
              adversary false m))
        (fun adversary m =>
          ProbComp.eval
            (game (F.elGamalKeyGenProb desc)
              (hybridEncrypt
                (F.hashedElGamalEncapsProb (fun _ => List.replicate (k + 1) false) desc)
                (otpKeyWordEncrypt (fun _ => k + 1)))
              adversary true m))
        (WithinStageControl encBits) ε :=
  Game.IndistinguishableWithin.not_of_lt n B (constKdfHybridAdversary k) hw
    (hlt.trans_eq (advantage_hybrid_constKdf_eq_one F desc k n).symm)

end Refutations

end Cslib.Crypto.PrimeOrderGroupFamily
