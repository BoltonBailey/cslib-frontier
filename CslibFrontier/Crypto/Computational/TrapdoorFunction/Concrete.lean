/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.KeyExchange.Concrete
public import CslibFrontier.Crypto.Computational.RSAUnitInversion.Concrete
public import CslibFrontier.Crypto.Computational.TrapdoorFunction.RSA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control security bounds and refutations for trapdoor functions

Lifts `Cslib.Crypto.TrapdoorFunction` and its RSA instantiation
(`CslibFrontier/Crypto/Computational/TrapdoorFunction.lean`,
`CslibFrontier/Crypto/Computational/TrapdoorFunction/RSA.lean`; `[BonehShoup2023]`, §§10.2–10.3,
pp. 400–405) to concrete finite-control (`ControlTime.ControlProfile`) `Game.SuccWithin` transfers,
asymptotic recovery, and concrete refutations (`#4088`, `#5285`):

1. **Finite-control predicate and asymptotic recovery (`WithinTrapdoorControl`):** specializes
   `ControlTime.WithinControlProfile` to `TrapdoorFunction.Inverter` (complementing
   `KeyExchange.WithinKeyGuessControl` and `KeyExchange.anonKESecure_of_controlWithin` in
   `CslibFrontier/Crypto/Computational/KeyExchange/Concrete.lean`), and recovers asymptotic
   `TrapdoorFunction.OneWay` (`TrapdoorFunction.oneWay_of_controlWithin`) from per-parameter
   correctness, an inhabited PPT inverter class, and negligible finite-control `Game.SuccWithin`
   error surfaces.
2. **Exact two-way concrete equivalence for `TrapdoorFunction.keyExchange`:** because
   `encTranscript` aligns with the `Transcript` input of `keGuesserToInverter` and
   `inverterToKEGuesser`, `TrapdoorFunction.succWithin_keyExchange_iff_oneWay` transfers concrete
   `Game.SuccWithin` security in both directions with zero `ControlProfile` overhead and zero
   probability loss whenever every `T n` is `Correct`.
3. **Necessity of `Correct` (`hidingTrapdoor`):** exhibits a concrete `TrapdoorFunction` family
   whose `owGame` satisfies `((2 : ℝ≥0) ^ n)⁻¹` `WithinTrapdoorControl` security (`< 1` for
   `1 ≤ n`) while `(keyExchange hidingTrapdoor).anonKEGame` achieves success probability `1` under a
   constant finite-control key guesser, refuting every `ε n B < 1`.
4. **Domain-guessing floor and RSA concrete transfers/refutations:** proves an exact inverse
   domain-size guessing floor via `TrapdoorFunction.constInverter`, lifts
   `WithinRSAInversionControl` and `WithinTrapdoorControl` / `WithinKeyGuessControl` across
   `prepareControlProfile` for `rsaTrapdoor` and `rsaKeyExchange`, and certifies three concrete
   RSA `keyExchange` breaks:
   * `rsaZeroInverter`: `(M : ℝ≥0)⁻¹` floor whenever `desc.modulus ≤ M`;
   * `rsaIdentityInverter`: probability `= 1` break whenever `desc.e = 1`;
   * `rsaBoundedSearchInverter M`: probability `= 1` bounded preimage search whenever
     `desc.modulus ≤ M`.

## Main definitions

* `Cslib.Crypto.TrapdoorFunction.WithinTrapdoorControl`: finite-control `ControlProfile`
  admissibility for `TrapdoorFunction.Inverter`.
* `Cslib.Crypto.TrapdoorFunction.constInverter`: domain-guessing `Inverter` returning a
  polynomial-time choice `x₀ pk y`.
* `Cslib.Crypto.TrapdoorFunction.hidingTrapdoor`: constant-range `Fin (2 ^ n)` trapdoor family
  witnessing necessity of `Correct`.
* `Cslib.Crypto.rsaZeroInverter`, `Cslib.Crypto.rsaIdentityInverter`,
  `Cslib.Crypto.rsaBoundedRoot`, `Cslib.Crypto.rsaBoundedSearchInverter`: concrete RSA inverters
  witnessing the `(M : ℝ≥0)⁻¹` modulus floor, `e = 1` identity collapse, and `= 1` bounded
  small-modulus inversion.

## Main results

* `Cslib.Crypto.TrapdoorFunction.oneWay_of_controlWithin`: asymptotic recovery from finite-control
  `Game.SuccWithin` bounds, correctness, and an inhabited PPT inverter class.
* `Cslib.Crypto.TrapdoorFunction.succWithin_keyExchange_of_oneWay`,
  `Cslib.Crypto.TrapdoorFunction.succWithin_oneWay_of_keyExchange`,
  `Cslib.Crypto.TrapdoorFunction.succWithin_keyExchange_iff_oneWay`: zero-overhead two-way
  concrete `Game.SuccWithin` equivalence between `owGame` and `keyExchange.anonKEGame`.
* `Cslib.Crypto.TrapdoorFunction.succProbability_owGame_constInverter_ge`,
  `Cslib.Crypto.TrapdoorFunction.not_oneWay_controlWithin_of_card_le`,
  `Cslib.Crypto.TrapdoorFunction.not_keyExchange_controlWithin_of_card_le`: general `(M : ℝ≥0)⁻¹`
  domain-guessing refutations.
* `Cslib.Crypto.TrapdoorFunction.succWithin_owGame_hidingTrapdoor`,
  `Cslib.Crypto.TrapdoorFunction.not_keyExchange_controlWithin_hidingTrapdoor`: concrete `Correct`
  necessity separation.
* `Cslib.Crypto.rsaKeyExchange_succWithin_of_rsaOneWay`,
  `Cslib.Crypto.rsaOneWay_succWithin_of_rsaKeyExchange`,
  `Cslib.Crypto.rsaKeyExchange_anonKESecure_of_rsaControlWithin`,
  `Cslib.Crypto.rsaOneWay_of_rsaKeyExchange_controlWithin`: finite-control `prepareControlProfile`
  transfers and asymptotic recovery for `rsaKeyExchange` and `RSAOneWay`.
* `Cslib.Crypto.not_rsaKeyExchange_controlWithin_of_modulus_le`,
  `Cslib.Crypto.not_anonKESecure_rsaKeyExchange_of_nonnegl_modulus_inv`,
  `Cslib.Crypto.not_rsaKeyExchange_controlWithin_of_e_eq_one`,
  `Cslib.Crypto.not_rsaKeyExchange_boundedSearch_controlWithin_of_modulus_le`: concrete RSA
  anonymous key-exchange refutations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §§10.2–10.3 (pp. 400–405).
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace TrapdoorFunction

/-! ### Finite-control predicate and two-way concrete equivalence -/

/-- A trapdoor-function `Inverter` runs within finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on `encProd encUnary (encTranscript encPK encY) (n, ⟨pk, y⟩)`. -/
@[expose] def WithinTrapdoorControl {PK : Type} {X Y : PK → Type} (encPK : PK ↪ List Bool)
    (encX : (pk : PK) → X pk ↪ List Bool) (encY : (pk : PK) → Y pk ↪ List Bool)
    (n : ℕ) (B : ControlProfile) (inverter : Inverter PK X Y) : Prop :=
  WithinControlProfile (encProd encUnary (encTranscript encPK encY)) encBits n B fun input =>
    encX input.2.publicKey <$> inverter input.1 input.2.publicKey input.2.ciphertext

/-- Recover asymptotic `TrapdoorFunction.OneWay` from per-parameter correctness, an inhabited
PPT inverter class, and finite-control `WithinTrapdoorControl` `Game.SuccWithin` bounds whose
error surface is negligible for every polynomially bounded step profile. -/
theorem oneWay_of_controlWithin {PK SK : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    {T : ℕ → TrapdoorFunction PK SK X Y} (hcorr : ∀ n, (T n).Correct)
    {encPK : PK ↪ List Bool} {encX : (pk : PK) → X pk ↪ List Bool}
    {encY : (pk : PK) → Y pk ↪ List Bool} {ε : ℕ → ControlProfile → ℝ≥0}
    (hex : ∃ inverter : Inverter PK X Y, inverter.IsPPT encPK encX encY)
    (hconc : Game.SuccWithin (fun inv n => (T n).owGame (inv n))
      (WithinTrapdoorControl encPK encX encY) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    OneWay T encPK encX encY := by
  refine ⟨hcorr, hex, fun inverter hinv => ?_⟩
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hinv
  exact negligible_of_le (hneg B hB) fun n => hconc n B inverter (hw n)

/-- `keGuesserToInverter` preserves `WithinControlProfile` with exact zero overhead. -/
theorem withinTrapdoorControl_keGuesserToInverter_iff {PK : Type} {X Y : PK → Type}
    {encPK : PK ↪ List Bool} {encX : (pk : PK) → X pk ↪ List Bool}
    {encY : (pk : PK) → Y pk ↪ List Bool} {n : ℕ} {B : ControlProfile}
    {adversary : KeyExchange.KeyGuesser (Transcript PK Y) (fun t => X t.publicKey)} :
    WithinTrapdoorControl encPK encX encY n B (keGuesserToInverter adversary) ↔
      KeyExchange.WithinKeyGuessControl (encTranscript encPK encY) (fun t => encX t.publicKey)
        n B adversary :=
  Iff.rfl

/-- `inverterToKEGuesser` preserves `WithinControlProfile` with exact zero overhead. -/
theorem withinKeyGuessControl_inverterToKEGuesser_iff {PK : Type} {X Y : PK → Type}
    {encPK : PK ↪ List Bool} {encX : (pk : PK) → X pk ↪ List Bool}
    {encY : (pk : PK) → Y pk ↪ List Bool} {n : ℕ} {B : ControlProfile}
    {inverter : Inverter PK X Y} :
    KeyExchange.WithinKeyGuessControl (encTranscript encPK encY) (fun t => encX t.publicKey)
        n B (inverterToKEGuesser inverter) ↔
      WithinTrapdoorControl encPK encX encY n B inverter :=
  Iff.rfl

/-- **Concrete `OneWay → AnonKESecure` for `TrapdoorFunction.keyExchange`:** when every `T n` is
`Correct`, any concrete `Game.SuccWithin` bound under `WithinTrapdoorControl` transfers verbatim
(with zero `ControlProfile` overhead and zero error loss) to `keyExchange T`. -/
theorem succWithin_keyExchange_of_oneWay {PK SK : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    {T : ℕ → TrapdoorFunction PK SK X Y} (hcorr : ∀ n, (T n).Correct)
    {encPK : PK ↪ List Bool} {encX : (pk : PK) → X pk ↪ List Bool}
    {encY : (pk : PK) → Y pk ↪ List Bool} {ε : ℕ → ControlProfile → ℝ≥0}
    (how : Game.SuccWithin (fun inv n => (T n).owGame (inv n))
      (WithinTrapdoorControl encPK encX encY) ε) :
    Game.SuccWithin (keyExchange T).anonKEGame
      (KeyExchange.WithinKeyGuessControl (encTranscript encPK encY) (fun t => encX t.publicKey))
      ε := by
  intro n B adversary hw
  rw [(hcorr n).anonKEGame_keyExchange adversary]
  exact how n B (keGuesserToInverter adversary)
    (withinTrapdoorControl_keGuesserToInverter_iff.mpr hw)

/-- **Converse concrete reduction (`AnonKESecure → OneWay`):** when every `T n` is `Correct`,
any concrete `Game.SuccWithin` bound on `(keyExchange T).anonKEGame` transfers verbatim to
`owGame`. -/
theorem succWithin_oneWay_of_keyExchange {PK SK : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    {T : ℕ → TrapdoorFunction PK SK X Y} (hcorr : ∀ n, (T n).Correct)
    {encPK : PK ↪ List Bool} {encX : (pk : PK) → X pk ↪ List Bool}
    {encY : (pk : PK) → Y pk ↪ List Bool} {ε : ℕ → ControlProfile → ℝ≥0}
    (hke : Game.SuccWithin (keyExchange T).anonKEGame
      (KeyExchange.WithinKeyGuessControl (encTranscript encPK encY) (fun t => encX t.publicKey))
      ε) :
    Game.SuccWithin (fun inv n => (T n).owGame (inv n))
      (WithinTrapdoorControl encPK encX encY) ε := by
  intro n B inverter hw
  have hgame : (T n).owGame (inverter n) =
      (keyExchange T).anonKEGame (inverterToKEGuesser inverter) n :=
    ((hcorr n).anonKEGame_keyExchange (inverterToKEGuesser inverter)).symm
  dsimp only
  rw [hgame]
  exact hke n B (inverterToKEGuesser inverter)
    (withinKeyGuessControl_inverterToKEGuesser_iff.mpr hw)

/-- **Two-way concrete `Game.SuccWithin` equivalence:** for a `Correct` trapdoor-function family,
finite-control key-guessing security of `keyExchange T` is equivalent to finite-control one-wayness
with the exact same `ControlProfile` budget and error surface `ε`. -/
theorem succWithin_keyExchange_iff_oneWay {PK SK : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    {T : ℕ → TrapdoorFunction PK SK X Y} (hcorr : ∀ n, (T n).Correct)
    (encPK : PK ↪ List Bool) (encX : (pk : PK) → X pk ↪ List Bool)
    (encY : (pk : PK) → Y pk ↪ List Bool) (ε : ℕ → ControlProfile → ℝ≥0) :
    Game.SuccWithin (keyExchange T).anonKEGame
        (KeyExchange.WithinKeyGuessControl (encTranscript encPK encY) (fun t => encX t.publicKey))
        ε ↔
      Game.SuccWithin (fun inv n => (T n).owGame (inv n))
        (WithinTrapdoorControl encPK encX encY) ε :=
  ⟨succWithin_oneWay_of_keyExchange hcorr, succWithin_keyExchange_of_oneWay hcorr⟩

/-! ### Domain-guessing floor and concrete `Correct`-necessity separation -/

/-- Domain-guessing `Inverter` returning `x₀ pk y : X pk` on input `(pk, y)`. -/
@[expose] def constInverter {PK : Type} {X Y : PK → Type}
    (x₀ : (pk : PK) → Y pk → X pk) : Inverter PK X Y :=
  fun _ pk y => pure (x₀ pk y)

/-- Whenever `(pk, y) ↦ encX pk (x₀ pk y)` is polynomial-time computable on `encTranscript`,
`constInverter x₀` admits a single polynomially bounded `ControlProfile` across all `n`. -/
theorem exists_withinTrapdoorControl_constInverter {PK : Type} {X Y : PK → Type}
    {encPK : PK ↪ List Bool} {encX : (pk : PK) → X pk ↪ List Bool}
    {encY : (pk : PK) → Y pk ↪ List Bool} {x₀ : (pk : PK) → Y pk → X pk}
    (hcmp : ComputableInPolyTime
      (fun input : ℕ × Transcript PK Y => encX input.2.publicKey (x₀ input.2.publicKey
        input.2.ciphertext))
      (encProd encUnary (encTranscript encPK encY)) encBits) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinTrapdoorControl encPK encX encY n B (constInverter x₀) := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hcmp.isPPTOn
  exact ⟨B, hB, fun n => (hw n).congr fun input => by
    simp only [constInverter, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]⟩

private theorem owGame_constInverter_apply_true {PK SK : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    (T : TrapdoorFunction PK SK X Y) (x₀ : (pk : PK) → Y pk → X pk)
    (hconst : ∀ sk ∈ T.keyGen.support, ∃ d₀, ∀ y, x₀ (T.publicKey sk) y = d₀) (n : ℕ) :
    T.owGame (constInverter x₀ n) true =
      ∑' sk : SK, T.keyGen sk * (Fintype.card (X (T.publicKey sk)) : ℝ≥0∞)⁻¹ := by
  simp only [owGame, constInverter, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.pure_bind]
  rw [PMF.bind_apply]
  refine Probability.PMF.tsum_mul_congr_support T.keyGen fun sk hsk => ?_
  obtain ⟨d₀, hd₀⟩ := hconst sk hsk
  have := T.domain_nonempty sk
  simp only [hd₀, PMF.uniformOfFintype_bind_decide_eq_apply_true]

/-- Exact domain-guessing success probability of `constInverter x₀` whenever `x₀ (T.publicKey sk)`
is independent of the challenge `y` for each `sk ∈ T.keyGen.support`. -/
theorem succProbability_owGame_constInverter {PK SK : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    (T : TrapdoorFunction PK SK X Y) (x₀ : (pk : PK) → Y pk → X pk)
    (hconst : ∀ sk ∈ T.keyGen.support, ∃ d₀, ∀ y, x₀ (T.publicKey sk) y = d₀) (n : ℕ) :
    Game.succProbability (T.owGame (constInverter x₀ n)) =
      (∑' sk : SK, T.keyGen sk * (Fintype.card (X (T.publicKey sk)) : ℝ≥0∞)⁻¹).toNNReal := by
  rw [Game.succProbability, owGame_constInverter_apply_true T x₀ hconst n]

/-- Whenever every supported public key in `T.keyGen.support` has domain cardinality at most
`M`, `constInverter x₀` succeeds in `T.owGame` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem succProbability_owGame_constInverter_ge {PK SK : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    (T : TrapdoorFunction PK SK X Y) (x₀ : (pk : PK) → Y pk → X pk)
    (hconst : ∀ sk ∈ T.keyGen.support, ∃ d₀, ∀ y, x₀ (T.publicKey sk) y = d₀)
    (M : ℕ) (hle : ∀ sk ∈ T.keyGen.support, Fintype.card (X (T.publicKey sk)) ≤ M) (n : ℕ) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (T.owGame (constInverter x₀ n)) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [owGame_constInverter_apply_true T x₀ hconst n, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM),
    ENNReal.coe_natCast]
  exact Probability.PMF.le_tsum_mul_of_support T.keyGen fun sk hsk =>
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hle sk hsk))

/-- Universal concrete `WithinTrapdoorControl` refutation via `constInverter x₀` whenever every
supported domain at security parameter `n` has size at most `M`. -/
theorem not_oneWay_controlWithin_of_card_le {PK SK : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    {encPK : PK ↪ List Bool} {encX : (pk : PK) → X pk ↪ List Bool}
    {encY : (pk : PK) → Y pk ↪ List Bool} (x₀ : (pk : PK) → Y pk → X pk)
    (hcmp : ComputableInPolyTime
      (fun input : ℕ × Transcript PK Y => encX input.2.publicKey (x₀ input.2.publicKey
        input.2.ciphertext))
      (encProd encUnary (encTranscript encPK encY)) encBits) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinTrapdoorControl encPK encX encY m B (constInverter x₀)) ∧
      ∀ (T : ℕ → TrapdoorFunction PK SK X Y) {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ),
        (∀ sk ∈ (T n).keyGen.support, ∃ d₀, ∀ y, x₀ ((T n).publicKey sk) y = d₀) →
        (∀ sk ∈ (T n).keyGen.support, Fintype.card (X ((T n).publicKey sk)) ≤ M) →
        ε n B < (M : ℝ≥0)⁻¹ →
        ¬ Game.SuccWithin (fun inv k => (T k).owGame (inv k))
            (WithinTrapdoorControl encPK encX encY) ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinTrapdoorControl_constInverter hcmp
  refine ⟨B, hB, hw, fun T ε n M hconst hle hε =>
    Game.SuccWithin.not_of_lt n B _ (hw n) ?_⟩
  exact lt_of_lt_of_le hε (succProbability_owGame_constInverter_ge (T n) x₀ hconst M hle n)

/-- Universal concrete `WithinKeyGuessControl` refutation for `TrapdoorFunction.keyExchange` when
`T n` is `Correct` and every supported domain at `n` has size at most `M`. -/
theorem not_keyExchange_controlWithin_of_card_le {PK SK : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    {encPK : PK ↪ List Bool} {encX : (pk : PK) → X pk ↪ List Bool}
    {encY : (pk : PK) → Y pk ↪ List Bool} (x₀ : (pk : PK) → Y pk → X pk)
    (hcmp : ComputableInPolyTime
      (fun input : ℕ × Transcript PK Y => encX input.2.publicKey (x₀ input.2.publicKey
        input.2.ciphertext))
      (encProd encUnary (encTranscript encPK encY)) encBits) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, KeyExchange.WithinKeyGuessControl (encTranscript encPK encY)
        (fun t => encX t.publicKey) m B (inverterToKEGuesser (constInverter x₀))) ∧
      ∀ (T : ℕ → TrapdoorFunction PK SK X Y) {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ),
        (T n).Correct →
        (∀ sk ∈ (T n).keyGen.support, ∃ d₀, ∀ y, x₀ ((T n).publicKey sk) y = d₀) →
        (∀ sk ∈ (T n).keyGen.support, Fintype.card (X ((T n).publicKey sk)) ≤ M) →
        ε n B < (M : ℝ≥0)⁻¹ →
        ¬ Game.SuccWithin (keyExchange T).anonKEGame
            (KeyExchange.WithinKeyGuessControl (encTranscript encPK encY)
              fun t => encX t.publicKey) ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinTrapdoorControl_constInverter hcmp
  refine ⟨B, hB, fun m => withinKeyGuessControl_inverterToKEGuesser_iff.mpr (hw m),
    fun T ε n M hcorr hconst hle hε =>
      Game.SuccWithin.not_of_lt n B _
        (withinKeyGuessControl_inverterToKEGuesser_iff.mpr (hw n)) ?_⟩
  rw [hcorr.anonKEGame_keyExchange (T := T) (inverterToKEGuesser (constInverter x₀))]
  exact lt_of_lt_of_le hε (succProbability_owGame_constInverter_ge (T n) x₀ hconst M hle n)

/-- Constant-range trapdoor function on `Fin (2 ^ k)` ignoring `x`: `(hidingTrapdoor n).owGame`
satisfies concrete `Game.SuccWithin` bound `((2 : ℝ≥0) ^ n)⁻¹` (`< 1` for `1 ≤ n`), yet `Correct`
fails and `invert` always outputs `0`, breaking `(keyExchange hidingTrapdoor).anonKEGame` with
probability `1`. -/
@[expose] noncomputable def hidingTrapdoor (n : ℕ) :
    TrapdoorFunction ℕ ℕ (fun k => Fin (2 ^ k)) (fun _ => Unit) where
  keyGen := PMF.pure n
  publicKey := id
  eval _ _ := ()
  invert k _ := ⟨0, Nat.two_pow_pos k⟩
  domain_nonempty k := ⟨⟨0, Nat.two_pow_pos k⟩⟩

/-- `hidingTrapdoor` satisfies the concrete `Game.SuccWithin` bound `((2 : ℝ≥0) ^ n)⁻¹` on
`owGame` (strictly `< 1` whenever `1 ≤ n`). -/
theorem succWithin_owGame_hidingTrapdoor :
    Game.SuccWithin (fun inv n => (hidingTrapdoor n).owGame (inv n))
      (WithinTrapdoorControl encNat (fun _ => Fin.valEmbedding.trans encNat) (fun _ => encUnit))
      (fun n _ => ((2 : ℝ≥0) ^ n)⁻¹) := by
  intro n _ inv _
  have h : (hidingTrapdoor n).owGame (inv n) =
      (ProbComp.eval (inv n n ())).bind fun x' =>
        (PMF.uniformOfFintype (Fin (2 ^ n))).bind fun x => PMF.pure (decide (x' = x)) := by
    simp only [owGame, hidingTrapdoor, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind]
    exact PMF.bind_comm _ _ _
  dsimp only
  rw [Game.succProbability, h, PMF.bind_apply]
  simp only [PMF.uniformOfFintype_bind_decide_eq_apply_true, ENNReal.tsum_mul_right, PMF.tsum_coe,
    one_mul, Fintype.card_fin]
  rw [show ((2 ^ n : ℕ) : ℝ≥0∞) = (((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) by
      push_cast
      rfl,
    ← ENNReal.coe_inv (pow_ne_zero n two_ne_zero), ENNReal.toNNReal_coe]

/-- **Necessity of `Correct` for concrete `keyExchange`:** despite `hidingTrapdoor` satisfying
`((2 : ℝ≥0) ^ n)⁻¹` `Game.SuccWithin` `owGame` security, `(keyExchange hidingTrapdoor).anonKEGame`
fails every finite-control bound `ε n B < 1`. -/
theorem not_keyExchange_controlWithin_hidingTrapdoor :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (ε : ℕ → ControlProfile → ℝ≥0) (n : ℕ), ε n B < 1 →
        ¬ Game.SuccWithin (keyExchange hidingTrapdoor).anonKEGame
            (KeyExchange.WithinKeyGuessControl
              (encTranscript encNat (fun _ => encUnit))
              (fun _ => Fin.valEmbedding.trans encNat)) ε := by
  let guesser :
      KeyExchange.KeyGuesser (Transcript ℕ fun _ => Unit) (fun t => Fin (2 ^ t.publicKey)) :=
    fun _ t => pure ⟨0, Nat.two_pow_pos t.publicKey⟩
  have hcomp : ComputableInPolyTime
      (fun _ : ℕ × Transcript ℕ (fun _ => Unit) => encNat 0)
      (encProd encUnary (encTranscript encNat fun _ => encUnit)) encBits := by
    realize_ppt
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hcomp.isPPTOn
  refine ⟨B, hB, fun ε n hε => Game.SuccWithin.not_of_lt n B guesser ?_ ?_⟩
  · exact (hw n).congr fun _ => by
      simp only [guesser, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
        Function.Embedding.trans_apply]
      rfl
  · have hgame : (keyExchange hidingTrapdoor).anonKEGame guesser n = PMF.pure true := by
      simp only [KeyExchange.anonKEGame, keyExchange, Game.withSetup, keyExchangeExecution,
        hidingTrapdoor, guesser, ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, eq_self, decide_true, PMF.bind_const]
    simpa only [hgame, Game.succProbability, PMF.pure_apply, ite_true, ENNReal.toNNReal_one]

end TrapdoorFunction

/-! ### Concrete finite-control `rsaTrapdoor` and `rsaKeyExchange` transfers -/

/-- Lift finite-control `WithinTrapdoorControl` for `rsaTrapdoor` to `WithinRSAInversionControl`
with adversary-independent `prepareControlProfile` overheads. -/
theorem exists_withinRSAInversionControl_of_withinTrapdoorControl :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (inverter : RSAInverter),
        TrapdoorFunction.WithinTrapdoorControl encRSAPublicKey RSAPublicKey.encResidue
          RSAPublicKey.encResidue n B inverter →
        WithinRSAInversionControl n (prepareControlProfile kGlue sGlue c d B) inverter := by
  let prep : RSAInput →
      ℕ × TrapdoorFunction.Transcript RSAPublicKey (fun pk => Fin pk.N) :=
    fun x => (x.secParam, ⟨x.publicKey, x.challenge⟩)
  have hprep : ComputableInPolyTime prep encRSAInput
      (encProd encUnary (TrapdoorFunction.encTranscript encRSAPublicKey
        RSAPublicKey.encResidue)) := by
    open scoped TrapdoorFunction in realize_ppt [prep]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinControlProfile_prepare hprep
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B inverter hw => ?_⟩
  rcases hw with ⟨k, State, hfin, machine, hk, hs, hm⟩
  have hw' : WithinControlProfile
      (encProd encUnary (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue))
      encNat n B
      (fun input => Fin.val <$> inverter input.1 input.2.publicKey input.2.ciphertext) :=
    ⟨k, State, hfin, machine, hk, hs, fun input => by
      obtain ⟨hout, hhalt⟩ := hm input
      have hmap : PMF.map encNat
          (ProbComp.eval (Fin.val <$> inverter input.1 input.2.publicKey input.2.ciphertext)) =
          PMF.map encBits (ProbComp.eval (RSAPublicKey.encResidue input.2.publicKey <$>
            inverter input.1 input.2.publicKey input.2.ciphertext)) := by
        simp only [ProbComp.eval_map, PMF.map_comp]
        rfl
      exact ⟨hmap.trans hout, hhalt⟩⟩
  exact hwrap n B _ hw'

/-- Lift finite-control `WithinRSAInversionControl` to `WithinTrapdoorControl` for `rsaTrapdoor`
with adversary-independent `prepareControlProfile` overheads. -/
theorem exists_withinTrapdoorControl_of_withinRSAInversionControl :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (inverter : RSAInverter),
        WithinRSAInversionControl n B inverter →
        TrapdoorFunction.WithinTrapdoorControl encRSAPublicKey RSAPublicKey.encResidue
          RSAPublicKey.encResidue n (prepareControlProfile kGlue sGlue c d B) inverter := by
  let prep : ℕ × TrapdoorFunction.Transcript RSAPublicKey (fun pk => Fin pk.N) → RSAInput :=
    fun p => ⟨p.1, p.2.publicKey, p.2.ciphertext⟩
  have hprep : ComputableInPolyTime prep
      (encProd encUnary (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue))
      encRSAInput := by
    open scoped TrapdoorFunction in realize_ppt [prep]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinControlProfile_prepare hprep
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B inverter hw => ?_⟩
  rcases hwrap n B _ hw with ⟨k, State, hfin, machine, hk, hs, hm⟩
  refine ⟨k, State, hfin, machine, hk, hs, fun input => ?_⟩
  obtain ⟨hout, hhalt⟩ := hm input
  have hmap : PMF.map encBits (ProbComp.eval (RSAPublicKey.encResidue input.2.publicKey <$>
        inverter input.1 input.2.publicKey input.2.ciphertext)) =
      PMF.map encNat
        (ProbComp.eval (Fin.val <$> inverter input.1 input.2.publicKey input.2.ciphertext)) := by
    simp only [ProbComp.eval_map, PMF.map_comp]
    rfl
  exact ⟨hmap.trans hout, hhalt⟩

/-- **Concrete `rsaKeyExchange` key-guessing security from `WithinRSAInversionControl`:**
every concrete `Game.SuccWithin` bound `ε` on `rsaInversionGame gen` transfers to
`(rsaKeyExchange gen).anonKEGame` with adversary-independent `prepareControlProfile` overheads. -/
theorem rsaKeyExchange_succWithin_of_rsaOneWay (gen : RSAGen)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hRSA : Game.SuccWithin (rsaInversionGame gen) WithinRSAInversionControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (rsaKeyExchange gen).anonKEGame
        (KeyExchange.WithinKeyGuessControl
          (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
          (fun t => t.publicKey.encResidue))
        (fun n B => ε n (prepareControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ :=
    exists_withinRSAInversionControl_of_withinTrapdoorControl
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hw => ?_⟩
  have hgame : (rsaKeyExchange gen).anonKEGame adversary n =
      rsaInversionGame gen (TrapdoorFunction.keGuesserToInverter adversary) n := by
    rw [rsaKeyExchange,
      TrapdoorFunction.Correct.anonKEGame_keyExchange
        (T := fun k => rsaTrapdoor (gen k)) (rsaTrapdoor_correct (gen n)),
      rsaInversionGame_eq]
    rfl
  rw [hgame]
  exact hRSA n _ _ (hlift n B _
    (TrapdoorFunction.withinTrapdoorControl_keGuesserToInverter_iff.mpr hw))

/-- **Converse concrete transfer (`rsaKeyExchange → rsaInversionGame`):** any concrete
`WithinKeyGuessControl` bound `ε` on `(rsaKeyExchange gen).anonKEGame` yields a concrete
`WithinRSAInversionControl` bound on `rsaInversionGame gen`. -/
theorem rsaOneWay_succWithin_of_rsaKeyExchange (gen : RSAGen)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hKE : Game.SuccWithin (rsaKeyExchange gen).anonKEGame
      (KeyExchange.WithinKeyGuessControl
        (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
        (fun t => t.publicKey.encResidue)) ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (rsaInversionGame gen) WithinRSAInversionControl
        (fun n B => ε n (prepareControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ :=
    exists_withinTrapdoorControl_of_withinRSAInversionControl
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B inverter hw => ?_⟩
  have hgame : rsaInversionGame gen inverter n =
      (rsaKeyExchange gen).anonKEGame (TrapdoorFunction.inverterToKEGuesser inverter) n := by
    rw [rsaKeyExchange,
      TrapdoorFunction.Correct.anonKEGame_keyExchange
        (T := fun k => rsaTrapdoor (gen k)) (rsaTrapdoor_correct (gen n)),
      rsaInversionGame_eq]
    rfl
  rw [hgame]
  exact hKE n _ _
    (TrapdoorFunction.withinKeyGuessControl_inverterToKEGuesser_iff.mpr (hlift n B _ hw))

/-- Recover asymptotic `(rsaKeyExchange gen).AnonKESecure` directly from finite-control
`WithinRSAInversionControl` bounds on `rsaInversionGame gen`. -/
theorem rsaKeyExchange_anonKESecure_of_rsaControlWithin {gen : RSAGen}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hRSA : Game.SuccWithin (rsaInversionGame gen) WithinRSAInversionControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    (rsaKeyExchange gen).AnonKESecure
      (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
      (fun t => t.publicKey.encResidue) :=
  (rsaKeyExchange_anonKESecure_iff_rsaOneWay gen).mpr (rsaOneWay_of_controlWithin hRSA hneg)

private theorem isPPT_constZeroKeyGuesser :
    KeyExchange.KeyGuesser.IsPPT
      (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
      (fun t => t.publicKey.encResidue)
      (fun _ t => pure ⟨0, t.ciphertext.pos⟩) := by
  refine (ComputableInPolyTime.const (encNat 0)).isPPTOn.congr fun x => ?_
  simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
  rfl

/-- Recover asymptotic `RSAOneWay gen` directly from finite-control `WithinKeyGuessControl` bounds
on `(rsaKeyExchange gen).anonKEGame`. -/
theorem rsaOneWay_of_rsaKeyExchange_controlWithin {gen : RSAGen}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hKE : Game.SuccWithin (rsaKeyExchange gen).anonKEGame
      (KeyExchange.WithinKeyGuessControl
        (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
        (fun t => t.publicKey.encResidue)) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    RSAOneWay gen :=
  (rsaKeyExchange_anonKESecure_iff_rsaOneWay gen).mp
    (KeyExchange.anonKESecure_of_controlWithin ⟨_, isPPT_constZeroKeyGuesser⟩
      keyEncodingRecognizable_rsaKeyExchange hKE hneg)

/-! ### Concrete RSA key-exchange refutations (`0`-guessing, `e = 1`, and bounded modulus) -/

/-- Constant-`0` RSA inverter returning `0 : Fin pk.N`. -/
@[expose] def rsaZeroInverter : RSAInverter :=
  fun _ _ y => pure ⟨0, y.pos⟩

/-- `rsaZeroInverter` is uniformly strict PPT. -/
theorem isPPT_rsaZeroInverter : rsaZeroInverter.IsPPT := by
  refine (ComputableInPolyTime.const 0).isPPTOn.congr fun x => ?_
  simp only [rsaZeroInverter, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

/-- Whenever every supported key in `(gen n).support` has `desc.modulus ≤ M`, `rsaZeroInverter`
guesses Bob's key in `(rsaKeyExchange gen).anonKEGame` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem succProbability_rsaKeyExchange_zero_ge (gen : RSAGen) (n M : ℕ)
    (hle : ∀ desc ∈ (gen n).support, desc.modulus ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability ((rsaKeyExchange gen).anonKEGame
      (TrapdoorFunction.inverterToKEGuesser rsaZeroInverter) n) := by
  rw [rsaKeyExchange,
    TrapdoorFunction.Correct.anonKEGame_keyExchange
      (T := fun k => rsaTrapdoor (gen k)) (rsaTrapdoor_correct (gen n))]
  refine TrapdoorFunction.succProbability_owGame_constInverter_ge (rsaTrapdoor (gen n))
    (fun _ y => ⟨0, y.pos⟩) (fun desc _ => ⟨⟨0, desc.modulus_pos⟩, fun _ => rfl⟩) M ?_ n
  intro desc hdesc
  change Fintype.card (Fin desc.modulus) ≤ M
  rw [Fintype.card_fin]
  exact hle desc hdesc

private theorem exists_withinKeyGuessControl_of_isPPT_rsaInverter (inv : RSAInverter)
    (hinv : inv.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ m, KeyExchange.WithinKeyGuessControl
        (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
        (fun t => t.publicKey.encResidue) m B
        (TrapdoorFunction.inverterToKEGuesser inv) := by
  obtain ⟨B₀, hB₀, hw₀⟩ := exists_withinControlProfile_of_isPPTOn hinv
  obtain ⟨kGlue, sGlue, c, d, -, -, hlift⟩ :=
    exists_withinTrapdoorControl_of_withinRSAInversionControl
  exact ⟨prepareControlProfile kGlue sGlue c d B₀, polynomiallyBounded_prepareSteps hB₀, fun m =>
    TrapdoorFunction.withinKeyGuessControl_inverterToKEGuesser_iff.mpr
      (hlift m B₀ inv (hw₀ m))⟩

private theorem succProbability_rsaKeyExchange_eq_one_of_pure (gen : RSAGen) (n : ℕ)
    (inv : ℕ → (pk : RSAPublicKey) → Fin pk.N → Fin pk.N)
    (hinv : ∀ desc ∈ (gen n).support, ∀ x : Fin desc.modulus,
      inv n desc.publicKey (desc.publicKey.eval x) = x) :
    Game.succProbability ((rsaKeyExchange gen).anonKEGame
      (TrapdoorFunction.inverterToKEGuesser (fun k pk y => pure (inv k pk y))) n) = 1 := by
  have hgame : (rsaKeyExchange gen).anonKEGame
      (TrapdoorFunction.inverterToKEGuesser (fun k pk y => pure (inv k pk y))) n =
      PMF.pure true := by
    rw [rsaKeyExchange,
      TrapdoorFunction.Correct.anonKEGame_keyExchange
        (T := fun k => rsaTrapdoor (gen k)) (rsaTrapdoor_correct (gen n))]
    simp only [TrapdoorFunction.keGuesserToInverter, TrapdoorFunction.inverterToKEGuesser,
      TrapdoorFunction.owGame, rsaTrapdoor, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure]
    rw [← PMF.bind_const (gen n) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun desc hdesc => ?_
    simp only [hinv desc hdesc, eq_self, decide_true, PMF.pure_bind, PMF.bind_const]
  simp only [hgame, Game.succProbability, PMF.pure_apply, ite_true, ENNReal.toNNReal_one]

/-- **Universal concrete RSA modulus floor:** there exists a single polynomially bounded
`ControlProfile` `B` realizing `rsaZeroInverter` in `(rsaKeyExchange gen).anonKEGame`, refuting
any `Game.SuccWithin` bound `ε n B < (M : ℝ≥0)⁻¹` whenever `desc.modulus ≤ M` on `(gen n).support`.
-/
theorem not_rsaKeyExchange_controlWithin_of_modulus_le :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, KeyExchange.WithinKeyGuessControl
        (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
        (fun t => t.publicKey.encResidue) m B
        (TrapdoorFunction.inverterToKEGuesser rsaZeroInverter)) ∧
      ∀ (gen : RSAGen) {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ),
        (∀ desc ∈ (gen n).support, desc.modulus ≤ M) →
        ε n B < (M : ℝ≥0)⁻¹ →
        ¬ Game.SuccWithin (rsaKeyExchange gen).anonKEGame
            (KeyExchange.WithinKeyGuessControl
              (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
              (fun t => t.publicKey.encResidue)) ε := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinKeyGuessControl_of_isPPT_rsaInverter rsaZeroInverter isPPT_rsaZeroInverter
  refine ⟨B, hB, hw, fun gen ε n M hle hε => Game.SuccWithin.not_of_lt n B _ (hw n) ?_⟩
  exact lt_of_lt_of_le hε (succProbability_rsaKeyExchange_zero_ge gen n M hle)

/-- Asymptotic refutation of `(rsaKeyExchange gen).AnonKESecure` whenever `desc.modulus ≤ M n`
eventually on `(gen n).support` with non-negligible `(M n : ℝ≥0)⁻¹` (specializing to constant
generators `fun _ => PMF.pure desc`). -/
theorem not_anonKESecure_rsaKeyExchange_of_nonnegl_modulus_inv {gen : RSAGen} {M : ℕ → ℕ}
    (hle : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, desc.modulus ≤ M n)
    (hnonnegl : ¬ Negligible fun n => (M n : ℝ≥0)⁻¹) :
    ¬ (rsaKeyExchange gen).AnonKESecure
        (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
        (fun t => t.publicKey.encResidue) := by
  intro hKE
  refine hnonnegl (negligible_of_eventually_le
    (hKE.2.2 (TrapdoorFunction.inverterToKEGuesser rsaZeroInverter) isPPT_constZeroKeyGuesser) ?_)
  filter_upwards [hle] with n hn
  exact succProbability_rsaKeyExchange_zero_ge gen n (M n) hn

/-- Identity RSA inverter returning the challenge `y : Fin pk.N`: exact preimage whenever `e = 1`.
-/
@[expose] def rsaIdentityInverter : RSAInverter :=
  fun _ _ y => pure y

/-- `rsaIdentityInverter` is uniformly strict PPT. -/
theorem isPPT_rsaIdentityInverter : rsaIdentityInverter.IsPPT := by
  have h : ComputableInPolyTime (fun x : RSAInput => (x.challenge : ℕ)) encRSAInput encNat := by
    realize_ppt
  refine h.isPPTOn.congr fun x => ?_
  simp only [rsaIdentityInverter, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

/-- Whenever every supported key in `(gen n).support` has `desc.e = 1`, `rsaIdentityInverter`
wins `(rsaKeyExchange gen).anonKEGame` with probability `1`. -/
theorem succProbability_rsaKeyExchange_identity_eq_one (gen : RSAGen) (n : ℕ)
    (he : ∀ desc ∈ (gen n).support, desc.e = 1) :
    Game.succProbability ((rsaKeyExchange gen).anonKEGame
      (TrapdoorFunction.inverterToKEGuesser rsaIdentityInverter) n) = 1 :=
  succProbability_rsaKeyExchange_eq_one_of_pure gen n (fun _ _ y => y) fun desc hdesc x => by
    ext
    simp [RSAPublicKey.val_eval, rsaEval, he desc hdesc, Nat.mod_eq_of_lt x.isLt]

/-- **Concrete `e = 1` RSA key-exchange refutation:** there exists a single polynomially bounded
`ControlProfile` `B` realizing `rsaIdentityInverter` across all `n`, refuting every concrete
`Game.SuccWithin` bound `ε n B < 1` whenever `desc.e = 1` on `(gen n).support`. -/
theorem not_rsaKeyExchange_controlWithin_of_e_eq_one :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, KeyExchange.WithinKeyGuessControl
        (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
        (fun t => t.publicKey.encResidue) m B
        (TrapdoorFunction.inverterToKEGuesser rsaIdentityInverter)) ∧
      ∀ (gen : RSAGen) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ),
        (∀ desc ∈ (gen n).support, desc.e = 1) →
        ε n B < 1 →
        ¬ Game.SuccWithin (rsaKeyExchange gen).anonKEGame
            (KeyExchange.WithinKeyGuessControl
              (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
              (fun t => t.publicKey.encResidue)) ε := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinKeyGuessControl_of_isPPT_rsaInverter rsaIdentityInverter isPPT_rsaIdentityInverter
  refine ⟨B, hB, hw, fun gen ε n he hε => Game.SuccWithin.not_of_lt n B
    (TrapdoorFunction.inverterToKEGuesser rsaIdentityInverter) (hw n) ?_⟩
  rwa [succProbability_rsaKeyExchange_identity_eq_one gen n he]

/-- Bounded-fuel search for a preimage `a < min N M` of `y` under `rsaEval N e`, returning `0` if
none is found below `M`. -/
@[expose] def rsaBoundedRoot (M N e y : ℕ) : ℕ :=
  match M with
  | 0 => 0
  | k + 1 =>
    if k < N ∧ rsaEval N e k = y then k
    else rsaBoundedRoot k N e y

/-- Bounded-modulus brute-force `RSAInverter` searching `0 .. min pk.N M - 1` for the unique
preimage of `y`. -/
@[expose] def rsaBoundedSearchInverter (M : ℕ) : RSAInverter :=
  fun _ pk y => pure ⟨rsaBoundedRoot M pk.N pk.e y % pk.N, Nat.mod_lt _ y.pos⟩

private theorem computableInPolyTime_rsaBoundedRoot (M : ℕ) {α : Type} {enc : α ↪ List Bool}
    {N e y : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hy : ComputableInPolyTime y enc encNat)
    (hpos : ∀ a, 0 < N a) :
    ComputableInPolyTime (fun x => rsaBoundedRoot M (N x) (e x) (y x)) enc encNat := by
  induction M with
  | zero => exact ComputableInPolyTime.const 0
  | succ k ih =>
    have hpow := ComputableInPolyTime.binary_powMod (ComputableInPolyTime.const k) he hN hpos
    change ComputableInPolyTime (fun x =>
      if k < N x ∧ rsaEval (N x) (e x) k = y x then k
      else rsaBoundedRoot k (N x) (e x) (y x)) enc encNat
    realize_ppt [rsaEval]

/-- For every fixed modulus cap `M`, `rsaBoundedSearchInverter M` is uniformly strict PPT. -/
theorem isPPT_rsaBoundedSearchInverter (M : ℕ) : (rsaBoundedSearchInverter M).IsPPT := by
  have hroot : ComputableInPolyTime
      (fun x : RSAInput => rsaBoundedRoot M x.publicKey.N x.publicKey.e x.challenge %
        x.publicKey.N)
      encRSAInput encNat := by
    have h1 := computableInPolyTime_rsaBoundedRoot M
      (N := fun x : RSAInput => x.publicKey.N)
      (e := fun x : RSAInput => x.publicKey.e)
      (y := fun x : RSAInput => (x.challenge : ℕ))
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (fun x => x.challenge.pos)
    exact ComputableInPolyTime.binary_mod' h1
      (by realize_ppt : ComputableInPolyTime (fun x : RSAInput => x.publicKey.N)
        encRSAInput encNat)
  refine hroot.isPPTOn.congr fun x => ?_
  simp only [rsaBoundedSearchInverter, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

private theorem rsaBoundedRoot_spec {M N e y a₀ : ℕ} (ha₀ : a₀ < M) (hlt : a₀ < N)
    (heval : rsaEval N e a₀ = y) :
    rsaBoundedRoot M N e y < N ∧ rsaEval N e (rsaBoundedRoot M N e y) = y := by
  induction M with
  | zero => omega
  | succ k ih =>
    unfold rsaBoundedRoot
    split_ifs with h
    · exact h
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha₀) with hlt' | rfl
      · exact ih hlt'
      · exact absurd ⟨hlt, heval⟩ h

/-- Whenever every supported key in `(gen n).support` has `desc.modulus ≤ M`,
`rsaBoundedSearchInverter M` wins `(rsaKeyExchange gen).anonKEGame` with probability `1`. -/
theorem succProbability_rsaKeyExchange_boundedSearch_eq_one (gen : RSAGen) (n M : ℕ)
    (hle : ∀ desc ∈ (gen n).support, desc.modulus ≤ M) :
    Game.succProbability ((rsaKeyExchange gen).anonKEGame
      (TrapdoorFunction.inverterToKEGuesser (rsaBoundedSearchInverter M)) n) = 1 :=
  succProbability_rsaKeyExchange_eq_one_of_pure gen n
    (fun _ pk y => ⟨rsaBoundedRoot M pk.N pk.e y % pk.N, Nat.mod_lt _ y.pos⟩)
    fun desc hdesc x => by
      obtain ⟨hlt, hev⟩ := rsaBoundedRoot_spec (x.isLt.trans_le (hle desc hdesc)) x.isLt rfl
      have hr : (⟨rsaBoundedRoot M desc.modulus desc.e (desc.publicKey.eval x) % desc.modulus,
          Nat.mod_lt _ desc.modulus_pos⟩ : Fin desc.modulus) =
          ⟨rsaBoundedRoot M desc.modulus desc.e (desc.publicKey.eval x), hlt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hr]
      refine (rsaEval_bijective_fin desc).injective ?_
      ext
      exact hev

/-- **Concrete bounded-modulus RSA break (`= 1`):** for every fixed modulus cap `M`, there exists
a polynomially bounded `ControlProfile` `B` realizing `rsaBoundedSearchInverter M` in
`(rsaKeyExchange gen).anonKEGame`, refuting every concrete `ε n B < 1` whenever `desc.modulus ≤ M`
on `(gen n).support`. -/
theorem not_rsaKeyExchange_boundedSearch_controlWithin_of_modulus_le (M : ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, KeyExchange.WithinKeyGuessControl
        (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
        (fun t => t.publicKey.encResidue) m B
        (TrapdoorFunction.inverterToKEGuesser (rsaBoundedSearchInverter M))) ∧
      ∀ (gen : RSAGen) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ),
        (∀ desc ∈ (gen n).support, desc.modulus ≤ M) →
        ε n B < 1 →
        ¬ Game.SuccWithin (rsaKeyExchange gen).anonKEGame
            (KeyExchange.WithinKeyGuessControl
              (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
              (fun t => t.publicKey.encResidue)) ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinKeyGuessControl_of_isPPT_rsaInverter
    (rsaBoundedSearchInverter M) (isPPT_rsaBoundedSearchInverter M)
  refine ⟨B, hB, hw, fun gen ε n hle hε => Game.SuccWithin.not_of_lt n B
    (TrapdoorFunction.inverterToKEGuesser (rsaBoundedSearchInverter M)) (hw n) ?_⟩
  rwa [succProbability_rsaKeyExchange_boundedSearch_eq_one gen n M hle]

end Cslib.Crypto
