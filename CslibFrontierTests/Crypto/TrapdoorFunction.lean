/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.ElGamal.Unpredictable
import CslibFrontier.Crypto.Computational.TrapdoorFunction.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontierTests.Crypto.StronglyUnpredictable

set_option linter.privateModule false

/-!
# Trapdoor function and unpredictability tests
-/

/-!
## Trapdoor function schemes and RSA key exchange: checked instances

Checks for `CslibFrontier/Crypto/Computational/TrapdoorFunction.lean`,
`CslibFrontier/Crypto/Computational/TrapdoorFunction/RSA.lean`,
`CslibFrontier/Crypto/Computational/TrapdoorFunction/Concrete.lean`, and
`CslibFrontier/Crypto/Computational/KeyExchange/Concrete.lean`:

* `keGuesserToInverter` and `inverterToKEGuesser` are definitionally mutually inverse,
  `encTranscript` has the framed `(pk, y)` bit layout, and `TrapdoorFunction.Inverter` at RSA types
  is definitionally `RSAInverter`.
* `not_oneWay_idScheme`: the identity scheme on `Bool` is `Correct` and fails
  `TrapdoorFunction.OneWay` (and `KeyExchange.AnonKESecure` for its key exchange).
* `not_oneWay_hidingScheme`: guessing the sampled input is hard for
  `TrapdoorFunction.hidingTrapdoor`, yet it fails `TrapdoorFunction.OneWay` because it is
  incorrect. Its games `anonKEGame` and `owGame` disagree and
  `(keyExchange TrapdoorFunction.hidingTrapdoor)` fails `AnonKESecure`.
* `RSAPublicKey` shows why `domain_nonempty` quantifies over secret keys rather than all public
  keys.
* Universal RSA checks: `rsaTrapdoor` evaluates and inverts via `rsaEval` and `rsaInvert`,
  evaluates in polynomial time on encoded transcripts, and for every fixed `desc : RSADesc`,
  `rsaKeyExchange (fun _ => PMF.pure desc)` fails `AnonKESecure` via
  `not_anonKESecure_rsaKeyExchange_of_nonnegl_modulus_inv`.
* Concrete finite-control checks (`TrapdoorFunction/Concrete.lean` and
  `KeyExchange/Concrete.lean`): concrete `idScheme` (`M = 2`) domain-guessing floors via
  `constInverter`, `not_oneWay_controlWithin_of_card_le`,
  `not_keyExchange_controlWithin_of_card_le`, `succWithin_keyExchange_iff_oneWay`,
  `oneWay_of_controlWithin`, and `KeyExchange.anonKESecure_of_controlWithin`; `hidingTrapdoor`
  `Correct`-necessity (`≤ 1 / 2` `owGame` bound at `n = 1` vs `anonKEGame` break); concrete
  `RSADesc` fixtures (`rsaDesc6`, `rsaDesc15`) exercising
  `rsaKeyExchange_succWithin_of_rsaOneWay`, `rsaOneWay_succWithin_of_rsaKeyExchange`,
  `rsaOneWay_of_rsaKeyExchange_controlWithin`, `rsaKeyExchange_anonKESecure_of_rsaControlWithin`,
  and concrete RSA `anonKEGame` refutations (`rsaZeroInverter` at `N = 6 ≤ 8`, `e = 1`, and
  `rsaBoundedSearchInverter 15` at `N = 15`).
-/

-- This regression module checks ordinary imports and exports no test fixtures.
namespace CslibFrontierTests.Crypto.TrapdoorFunction

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Adversary conversions, transcript layout, and RSA inverter type -/

example {PK : Type} {X Y : PK → Type} (inverter : TrapdoorFunction.Inverter PK X Y) :
    TrapdoorFunction.keGuesserToInverter (TrapdoorFunction.inverterToKEGuesser inverter) =
      inverter :=
  rfl

example {PK : Type} {X Y : PK → Type}
    (adversary :
      KeyExchange.KeyGuesser (TrapdoorFunction.Transcript PK Y) (fun t => X t.publicKey)) :
    TrapdoorFunction.inverterToKEGuesser (TrapdoorFunction.keGuesserToInverter adversary) =
      adversary :=
  rfl

example {PK : Type} {Y : PK → Type} (encPK : PK ↪ List Bool)
    (encY : (pk : PK) → Y pk ↪ List Bool) (t : TrapdoorFunction.Transcript PK Y) :
    TrapdoorFunction.encTranscript encPK encY t =
      encProd encPK encBits (t.publicKey, encY t.publicKey t.ciphertext) :=
  rfl

example :
    TrapdoorFunction.Inverter RSAPublicKey (fun pk => Fin pk.N) (fun pk => Fin pk.N) =
      RSAInverter :=
  rfl

/-! ### Nonvacuity: the identity scheme fails `TrapdoorFunction.OneWay` -/

private noncomputable def idScheme :
    TrapdoorFunction Unit Unit (fun _ => Bool) (fun _ => Bool) where
  keyGen := PMF.pure ()
  publicKey := id
  eval _ x := x
  invert _ y := y
  domain_nonempty _ := ⟨false⟩

private theorem idScheme_correct : idScheme.Correct :=
  fun _ _ _ => rfl

private def idInverter : TrapdoorFunction.Inverter Unit (fun _ => Bool) (fun _ => Bool) :=
  fun _ _ y => pure y

private theorem isPPT_idInverter :
    idInverter.IsPPT encUnit (fun _ => encBool) (fun _ => encBool) := by
  have hcmp : ComputableInPolyTime
      (fun input : ℕ × TrapdoorFunction.Transcript Unit (fun _ => Bool) =>
        encBool input.2.ciphertext)
      (encProd encUnary (TrapdoorFunction.encTranscript encUnit fun _ => encBool)) encBits :=
    TrapdoorFunction.encTranscript_ciphertext_polyTime encUnit (fun _ => encBool) (.snd _ _)
  refine hcmp.isPPTOn.congr fun input => ?_
  simp only [idInverter, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

private theorem owGame_idScheme (n : ℕ) :
    idScheme.owGame (idInverter n) = PMF.pure true := by
  simp only [TrapdoorFunction.owGame, idScheme, idInverter, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, eq_self, decide_true,
    PMF.bind_const]

theorem not_oneWay_idScheme :
    ¬ TrapdoorFunction.OneWay (fun _ => idScheme) encUnit (fun _ => encBool)
      (fun _ => encBool) := by
  intro h
  have hneg := h.2.2 idInverter isPPT_idInverter
  simp only [owGame_idScheme, Game.succProbability, PMF.pure_apply, ite_true,
    ENNReal.toNNReal_one] at hneg
  exact not_negligible_const one_ne_zero hneg

example :
    ¬ (TrapdoorFunction.keyExchange fun _ => idScheme).AnonKESecure
      (TrapdoorFunction.encTranscript encUnit fun _ => encBool) (fun _ => encBool) :=
  fun h => not_oneWay_idScheme
    ((TrapdoorFunction.keyExchange_anonKESecure_iff_oneWay (fun _ => idScheme_correct)
      encUnit (fun _ => encBool) (fun _ => encBool) h.2.1).mp h)

/-! ### Necessity of `Correct`: `TrapdoorFunction.hidingTrapdoor` -/

theorem not_oneWay_hidingScheme :
    ¬ TrapdoorFunction.OneWay TrapdoorFunction.hidingTrapdoor encNat
      (fun _ => Fin.valEmbedding.trans encNat) (fun _ => encUnit) := by
  intro hsec
  have h := hsec.1 1
  have h1 := h 1 (by simp [TrapdoorFunction.hidingTrapdoor]) ⟨1, by decide⟩
  exact absurd (congrArg Fin.val h1) (by decide)

private def zeroHidingGuesser :
    KeyExchange.KeyGuesser (TrapdoorFunction.Transcript ℕ fun _ => Unit)
      (fun t => Fin (2 ^ t.publicKey)) :=
  fun _ t => pure ⟨0, Nat.two_pow_pos t.publicKey⟩

private theorem anonKEGame_hidingTrapdoor_zeroHidingGuesser (n : ℕ) :
    (TrapdoorFunction.keyExchange TrapdoorFunction.hidingTrapdoor).anonKEGame
        zeroHidingGuesser n =
      PMF.pure true := by
  simp only [KeyExchange.anonKEGame, TrapdoorFunction.keyExchange, Game.withSetup,
    TrapdoorFunction.keyExchangeExecution, TrapdoorFunction.hidingTrapdoor, zeroHidingGuesser,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind, eq_self, decide_true, PMF.bind_const]

/-- Without `Correct`, `anonKEGame` and `owGame` disagree (`1 ≠ 1 / 2` at `n = 1`). -/
example :
    (TrapdoorFunction.keyExchange TrapdoorFunction.hidingTrapdoor).anonKEGame
        zeroHidingGuesser 1 ≠
      (TrapdoorFunction.hidingTrapdoor 1).owGame
        (TrapdoorFunction.keGuesserToInverter zeroHidingGuesser 1) := by
  intro heq
  have hprob := congrArg Game.succProbability heq
  have how : Game.succProbability ((TrapdoorFunction.hidingTrapdoor 1).owGame
      (TrapdoorFunction.constInverter (fun k _ => ⟨0, Nat.two_pow_pos k⟩) 1)) =
      ((2 : ℝ≥0) ^ 1)⁻¹ := by
    rw [TrapdoorFunction.succProbability_owGame_constInverter (TrapdoorFunction.hidingTrapdoor 1)
      _ (fun _ _ => ⟨⟨0, Nat.two_pow_pos _⟩, fun _ => rfl⟩)]
    simp only [TrapdoorFunction.hidingTrapdoor, id_eq, Fin.mk_zero', PMF.pure_apply, ite_mul,
      one_mul, zero_mul, tsum_ite_eq, Nat.reducePow, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_natCast, pow_one, inv_inj]
    convert (by exact_mod_cast Fintype.card_fin 2 : (Fintype.card (Fin 2) : ℝ≥0) = 2)
    exact Fintype.card_congr (Equiv.refl _)
  change Game.succProbability
      ((TrapdoorFunction.keyExchange TrapdoorFunction.hidingTrapdoor).anonKEGame
        zeroHidingGuesser 1) =
      Game.succProbability ((TrapdoorFunction.hidingTrapdoor 1).owGame
        (TrapdoorFunction.constInverter (fun k _ => ⟨0, Nat.two_pow_pos k⟩) 1)) at hprob
  rw [anonKEGame_hidingTrapdoor_zeroHidingGuesser, how] at hprob
  norm_num [Game.succProbability] at hprob

/-- The hiding scheme fails `AnonKESecure` as well. `zeroHidingGuesser`
guesses Alice's constant-`0` output key with probability `1`. -/
example :
    ¬ (TrapdoorFunction.keyExchange TrapdoorFunction.hidingTrapdoor).AnonKESecure
      (TrapdoorFunction.encTranscript encNat fun _ => encUnit)
      (fun _ => Fin.valEmbedding.trans encNat) := by
  intro h
  have hPPT : zeroHidingGuesser.IsPPT
      (TrapdoorFunction.encTranscript encNat fun _ => encUnit)
      (fun _ => Fin.valEmbedding.trans encNat) := by
    refine (ComputableInPolyTime.const (encNat 0)).isPPTOn.congr fun input => ?_
    simp only [zeroHidingGuesser, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
    rfl
  have hneg := h.2.2 zeroHidingGuesser hPPT
  simp only [anonKEGame_hidingTrapdoor_zeroHidingGuesser, Game.succProbability, PMF.pure_apply,
    ite_true, ENNReal.toNNReal_one] at hneg
  exact not_negligible_const one_ne_zero hneg

/-! ### Why `domain_nonempty` quantifies over secret keys -/

-- An unreachable key with a possible challenge and no typed answer cannot yield security.
example {PK SK : Type} {X Y : PK → Type} [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    (T : ℕ → TrapdoorFunction PK SK X Y) (encPK : PK ↪ List Bool)
    (encX : (pk : PK) → X pk ↪ List Bool) (encY : (pk : PK) → Y pk ↪ List Bool)
    (pk : PK) (y : Y pk) (empty : IsEmpty (X pk)) :
    ¬ TrapdoorFunction.OneWay T encPK encX encY := by
  rintro ⟨_, ⟨I, _⟩, _⟩
  obtain ⟨x, _⟩ := (ProbComp.eval (I 0 pk y)).support_nonempty
  exact empty.false x


example : ¬ ∀ pk : RSAPublicKey, Nonempty (Fin pk.N) :=
  fun h => (h ⟨0, 3⟩).elim Fin.elim0

/-! ### RSA trapdoor permutation and universal fixed-key nonvacuity -/

theorem not_anonKESecure_rsaKeyExchange_const (desc : RSADesc) :
    ¬ (rsaKeyExchange fun _ => PMF.pure desc).AnonKESecure
      (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
      (fun t => t.publicKey.encResidue) :=
  not_anonKESecure_rsaKeyExchange_of_nonnegl_modulus_inv
    (M := fun _ => desc.modulus)
    (Filter.Eventually.of_forall fun _ d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      exact le_rfl)
    (not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr desc.modulus_pos.ne')))

example (gen : PMF RSADesc) (pk : RSAPublicKey) (x : Fin pk.N) :
    ((rsaTrapdoor gen).eval pk x : ℕ) = rsaEval pk.N pk.e x :=
  rfl

example (gen : PMF RSADesc) (desc : RSADesc) (y : Fin desc.publicKey.N) :
    ((rsaTrapdoor gen).invert desc y : ℕ) = rsaInvert desc.modulus desc.d y :=
  rfl

example (gen : PMF RSADesc) :
    ComputableInPolyTime
      (fun t : TrapdoorFunction.Transcript RSAPublicKey (fun pk => Fin pk.N) =>
        ((rsaTrapdoor gen).eval t.publicKey t.ciphertext : ℕ))
      (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue) encNat := by
  open scoped TrapdoorFunction in
  exact computableInPolyTime_rsaEval (by fun_prop) (by fun_prop)
    ((TrapdoorFunction.encTranscript_ciphertext_polyTime encRSAPublicKey
      RSAPublicKey.encResidue (by fun_prop)).of_enc_eq fun _ => rfl)
    fun t => t.ciphertext.pos

/-! ### Concrete finite-control trapdoor transfers and refutations -/

private theorem constFalse_polyTime :
    ComputableInPolyTime
      (fun _ : ℕ × TrapdoorFunction.Transcript Unit (fun _ => Bool) => encBool false)
      (encProd encUnary (TrapdoorFunction.encTranscript encUnit fun _ => encBool)) encBits :=
  ComputableInPolyTime.const (encBool false)

/-- Concrete `idScheme` (`M = 2`) domain-guessing floor (`= 1 / 2`) and two-way concrete
`Game.SuccWithin` refutation (`1 / 4 < 1 / 2`) transferred across
`TrapdoorFunction.succWithin_keyExchange_iff_oneWay`. -/
example :
    Game.succProbability
        (idScheme.owGame (TrapdoorFunction.constInverter (fun _ _ => false) 0)) =
        (2 : ℝ≥0)⁻¹ ∧
      ¬ Game.SuccWithin (fun inv n => idScheme.owGame (inv n))
          (TrapdoorFunction.WithinTrapdoorControl encUnit (fun _ => encBool) fun _ => encBool)
          (fun _ _ => (1 : ℝ≥0) / 4) ∧
      ¬ Game.SuccWithin (TrapdoorFunction.keyExchange fun _ => idScheme).anonKEGame
          (KeyExchange.WithinKeyGuessControl
            (TrapdoorFunction.encTranscript encUnit fun _ => encBool)
            fun _ => encBool)
          (fun _ _ => (1 : ℝ≥0) / 4) := by
  have hprob : Game.succProbability
      (idScheme.owGame (TrapdoorFunction.constInverter (fun _ _ => false) 0)) = (2 : ℝ≥0)⁻¹ := by
    rw [TrapdoorFunction.succProbability_owGame_constInverter idScheme _
      (fun _ _ => ⟨false, fun _ => rfl⟩)]
    simp [idScheme]
    rfl
  obtain ⟨B, _, _, hnot⟩ := TrapdoorFunction.not_oneWay_controlWithin_of_card_le
    (encPK := encUnit) (encX := fun _ => encBool) (encY := fun _ => encBool)
    (fun _ _ => false) constFalse_polyTime
  have hnow : ¬ Game.SuccWithin (fun inv n => idScheme.owGame (inv n))
      (TrapdoorFunction.WithinTrapdoorControl encUnit (fun _ => encBool) fun _ => encBool)
      (fun _ _ => (1 : ℝ≥0) / 4) :=
    hnot (fun _ => idScheme) 0 2 (fun _ _ => ⟨false, fun _ => rfl⟩)
      (fun _ _ => by simp) (by norm_num)
  refine ⟨hprob, hnow, fun hke => hnow ?_⟩
  exact (TrapdoorFunction.succWithin_keyExchange_iff_oneWay (fun _ => idScheme_correct)
    encUnit (fun _ => encBool) (fun _ => encBool) (fun _ _ => (1 : ℝ≥0) / 4)).mp hke

/-- Concrete `B`-dependent `WithinKeyGuessControl` domain-guessing refutation on `idScheme`
(`M = 2`, `(2 : ℝ≥0)⁻¹ * (B.states / (B.states + 1)) < (2 : ℝ≥0)⁻¹`). -/
example :
    ¬ Game.SuccWithin (TrapdoorFunction.keyExchange fun _ => idScheme).anonKEGame
        (KeyExchange.WithinKeyGuessControl
          (TrapdoorFunction.encTranscript encUnit fun _ => encBool)
          fun _ => encBool)
        (fun _ B => (2 : ℝ≥0)⁻¹ * ((B.states : ℝ≥0) / (B.states + 1))) := by
  obtain ⟨B, _, _, hnot⟩ := TrapdoorFunction.not_keyExchange_controlWithin_of_card_le
    (encPK := encUnit) (encX := fun _ => encBool) (encY := fun _ => encBool)
    (fun _ _ => false) constFalse_polyTime
  have hlt : (2 : ℝ≥0)⁻¹ * ((B.states : ℝ≥0) / (B.states + 1)) < (2 : ℝ≥0)⁻¹ := by
    have hfrac : (B.states : ℝ≥0) / (B.states + 1) < 1 :=
      div_lt_one (by positivity) |>.mpr (by exact_mod_cast Nat.lt_succ_self B.states)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hfrac (by positivity)
  exact hnot (fun _ => idScheme) 0 2 idScheme_correct
    (fun _ _ => ⟨false, fun _ => rfl⟩) (fun _ _ => by simp) hlt

/-- Concrete instantiation of the `#17724`-updated `KeyExchange.anonKESecure_of_controlWithin` and
`TrapdoorFunction.oneWay_of_controlWithin` recovery lemmas on `idScheme` (refuting negligible
`((2 : ℝ≥0) ^ n)⁻¹` concrete error). -/
example :
    ¬ Game.SuccWithin (TrapdoorFunction.keyExchange fun _ => idScheme).anonKEGame
        (KeyExchange.WithinKeyGuessControl
          (TrapdoorFunction.encTranscript encUnit fun _ => encBool) fun _ => encBool)
        (fun n _ => ((2 : ℝ≥0) ^ n)⁻¹) ∧
      ¬ Game.SuccWithin (fun inv n => idScheme.owGame (inv n))
        (TrapdoorFunction.WithinTrapdoorControl encUnit (fun _ => encBool) fun _ => encBool)
        (fun n _ => ((2 : ℝ≥0) ^ n)⁻¹) := by
  refine ⟨fun hKE => ?_, fun how => ?_⟩
  · have hAnon : (TrapdoorFunction.keyExchange fun _ => idScheme).AnonKESecure
        (TrapdoorFunction.encTranscript encUnit fun _ => encBool) fun _ => encBool :=
      KeyExchange.anonKESecure_of_controlWithin
        ⟨TrapdoorFunction.inverterToKEGuesser idInverter,
          TrapdoorFunction.isPPT_inverterToKEGuesser isPPT_idInverter⟩
        (KeyExchange.KeyEncodingRecognizable.of_decoder _ Decoder.bool)
        hKE fun _ _ => negligible_inv_two_pow
    exact not_oneWay_idScheme
      ((TrapdoorFunction.keyExchange_anonKESecure_iff_oneWay (fun _ => idScheme_correct)
        encUnit (fun _ => encBool) (fun _ => encBool) hAnon.2.1).mp hAnon)
  · have hOW : TrapdoorFunction.OneWay (fun _ => idScheme) encUnit (fun _ => encBool)
        (fun _ => encBool) :=
      TrapdoorFunction.oneWay_of_controlWithin (fun _ => idScheme_correct)
        ⟨idInverter, isPPT_idInverter⟩ how fun _ _ => negligible_inv_two_pow
    exact not_oneWay_idScheme hOW

/-- Concrete `Correct`-necessity separation: `hidingTrapdoor` satisfies concrete `1 / 2`
`owGame` security at `n = 1`, yet `(keyExchange hidingTrapdoor).anonKEGame` fails every
`((2 : ℝ≥0) ^ n)⁻¹` `WithinKeyGuessControl` bound. -/
example :
    (∀ B inv,
      TrapdoorFunction.WithinTrapdoorControl encNat
          (fun _ => Fin.valEmbedding.trans encNat) (fun _ => encUnit) 1 B inv →
        Game.succProbability ((TrapdoorFunction.hidingTrapdoor 1).owGame (inv 1)) ≤
          (1 : ℝ≥0) / 2) ∧
      ¬ Game.SuccWithin (TrapdoorFunction.keyExchange TrapdoorFunction.hidingTrapdoor).anonKEGame
          (KeyExchange.WithinKeyGuessControl
            (TrapdoorFunction.encTranscript encNat fun _ => encUnit)
            fun _ => Fin.valEmbedding.trans encNat)
          (fun n _ => ((2 : ℝ≥0) ^ n)⁻¹) := by
  obtain ⟨_, _, hnot⟩ := TrapdoorFunction.not_keyExchange_controlWithin_hidingTrapdoor
  refine ⟨fun B inv hw => ?_, hnot _ 1 (by norm_num)⟩
  simpa using TrapdoorFunction.succWithin_owGame_hidingTrapdoor 1 B inv hw

private def rsaDesc6 : RSADesc where
  p := 2
  q := 3
  e := 1
  d := 1
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

private def rsaDesc15 : RSADesc where
  p := 3
  q := 5
  e := 3
  d := 3
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Concrete `rsaZeroInverter` refutation (`1 / 16 < 1 / 8`) on `rsaDesc6` (`N = 6 ≤ 8`). -/
example :
    ¬ Game.SuccWithin (rsaKeyExchange fun _ => PMF.pure rsaDesc6).anonKEGame
        (KeyExchange.WithinKeyGuessControl
          (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
          (fun t => t.publicKey.encResidue))
        (fun _ _ => (1 : ℝ≥0) / 16) := by
  obtain ⟨_, _, _, hnot⟩ := not_rsaKeyExchange_controlWithin_of_modulus_le
  exact hnot _ 0 8 (fun desc hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide) (by norm_num)

/-- Concrete `B`-dependent `rsaZeroInverter` refutation on `rsaDesc6` (`N = 6 ≤ 8`,
`(8 : ℝ≥0)⁻¹ * (B.states / (B.states + 1)) < (8 : ℝ≥0)⁻¹`). -/
example :
    ¬ Game.SuccWithin (rsaKeyExchange fun _ => PMF.pure rsaDesc6).anonKEGame
        (KeyExchange.WithinKeyGuessControl
          (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
          (fun t => t.publicKey.encResidue))
        (fun _ B => (8 : ℝ≥0)⁻¹ * ((B.states : ℝ≥0) / (B.states + 1))) := by
  obtain ⟨B, _, _, hnot⟩ := not_rsaKeyExchange_controlWithin_of_modulus_le
  have hlt : (8 : ℝ≥0)⁻¹ * ((B.states : ℝ≥0) / (B.states + 1)) < (8 : ℝ≥0)⁻¹ := by
    have hfrac : (B.states : ℝ≥0) / (B.states + 1) < 1 :=
      div_lt_one (by positivity) |>.mpr (by exact_mod_cast Nat.lt_succ_self B.states)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hfrac (by positivity)
  exact hnot _ 0 8 (fun desc hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide) hlt

/-- Concrete `e = 1` RSA refutation (`1 / 2 < 1`) on `rsaDesc6` (`e = 1`), transferred back
to `rsaInversionGame` via `rsaKeyExchange_succWithin_of_rsaOneWay`. -/
example :
    ¬ Game.SuccWithin (rsaKeyExchange fun _ => PMF.pure rsaDesc6).anonKEGame
        (KeyExchange.WithinKeyGuessControl
          (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
          (fun t => t.publicKey.encResidue))
        (fun _ _ => (1 : ℝ≥0) / 2) ∧
      ¬ Game.SuccWithin (rsaInversionGame fun _ => PMF.pure rsaDesc6) WithinRSAInversionControl
        (fun _ _ => (1 : ℝ≥0) / 2) := by
  obtain ⟨_, _, _, hnot⟩ := not_rsaKeyExchange_controlWithin_of_e_eq_one
  have hke : ¬ Game.SuccWithin (rsaKeyExchange fun _ => PMF.pure rsaDesc6).anonKEGame
      (KeyExchange.WithinKeyGuessControl
        (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
        (fun t => t.publicKey.encResidue))
      (fun _ _ => (1 : ℝ≥0) / 2) :=
    hnot _ 0 (by simp [rsaDesc6]) (by norm_num)
  refine ⟨hke, fun hRSA => hke ?_⟩
  obtain ⟨_, _, _, _, _, _, htrans⟩ := rsaKeyExchange_succWithin_of_rsaOneWay _ hRSA
  exact htrans

/-- Concrete bounded-search RSA refutation (`1 / 2 < 1`) on `rsaDesc15` (`N = 15 ≤ 15`). -/
example :
    ¬ Game.SuccWithin (rsaKeyExchange fun _ => PMF.pure rsaDesc15).anonKEGame
        (KeyExchange.WithinKeyGuessControl
          (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
          (fun t => t.publicKey.encResidue))
        (fun _ _ => (1 : ℝ≥0) / 2) := by
  obtain ⟨_, _, _, hnot⟩ := not_rsaKeyExchange_boundedSearch_controlWithin_of_modulus_le 15
  exact hnot _ 0 (fun desc hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide) (by norm_num)

/-- Concrete RSA transfers (`rsaOneWay_of_rsaKeyExchange_controlWithin` and
`rsaKeyExchange_anonKESecure_of_rsaControlWithin`) instantiated on `rsaDesc15` against
`not_anonKESecure_rsaKeyExchange_const`. -/
example :
    ¬ Game.SuccWithin (rsaKeyExchange fun _ => PMF.pure rsaDesc15).anonKEGame
        (KeyExchange.WithinKeyGuessControl
          (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
          (fun t => t.publicKey.encResidue))
        (fun n _ => ((2 : ℝ≥0) ^ n)⁻¹) ∧
      ¬ Game.SuccWithin (rsaInversionGame fun _ => PMF.pure rsaDesc15) WithinRSAInversionControl
        (fun n _ => ((2 : ℝ≥0) ^ n)⁻¹) := by
  have hnotKE := not_anonKESecure_rsaKeyExchange_const rsaDesc15
  have hnotRSA : ¬ RSAOneWay (fun _ => PMF.pure rsaDesc15) :=
    fun hrsa => hnotKE ((rsaKeyExchange_anonKESecure_iff_rsaOneWay _).mpr hrsa)
  refine ⟨fun hKE => ?_, fun hRSA => ?_⟩
  · exact hnotRSA (rsaOneWay_of_rsaKeyExchange_controlWithin hKE fun _ _ => negligible_inv_two_pow)
  · exact hnotKE (rsaKeyExchange_anonKESecure_of_rsaControlWithin hRSA fun _ _ =>
      negligible_inv_two_pow)

/-- Concrete `rsaOneWay_succWithin_of_rsaKeyExchange` transfer on `rsaDesc15`, refuted via
`rsaOneWay_of_controlWithin`. -/
example :
    ¬ Game.SuccWithin (rsaKeyExchange fun _ => PMF.pure rsaDesc15).anonKEGame
        (KeyExchange.WithinKeyGuessControl
          (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
          (fun t => t.publicKey.encResidue))
        (fun n _ => ((2 : ℝ≥0) ^ n)⁻¹) := by
  intro hKE
  obtain ⟨_, _, _, _, _, _, hRSA⟩ := rsaOneWay_succWithin_of_rsaKeyExchange _ hKE
  exact not_anonKESecure_rsaKeyExchange_const rsaDesc15
    ((rsaKeyExchange_anonKESecure_iff_rsaOneWay _).mpr
      (rsaOneWay_of_controlWithin hRSA fun _ _ => negligible_inv_two_pow))

end CslibFrontierTests.Crypto.TrapdoorFunction

/-!
## Tests for unpredictable public-key encryption

An ordinary `module` client of `Cslib.Crypto.PKE.EpsilonUnpredictable`,
`Cslib.Crypto.Encryption.Unpredictable` and their ElGamal instance:

* **Both outcomes occur.** Padding each message with `n` fresh random bits gives an unpredictable
  family; deterministic encryption does not.
* **Correctness is needed for the equivalences.** A scheme that rejects every ciphertext is
  `0`-unpredictable, yet it is not `γ`-spread for any `γ > 0`, and it fails the default-message
  form of the definition.
* **Unpredictability is weaker than strong unpredictability.** A scheme that randomizes only under
  its honest key is unpredictable but not strongly unpredictable; conversely, strong
  unpredictability implies unpredictability, and CDH along a fixed schedule of groups makes
  `elGamalEncryptProb` strongly unpredictable through `CDH.negligible_inv_order`.
* **Multiplicative ElGamal.** The `1 / q` bound applies to a concrete group, and fails when
  `β ↦ β • g` is not injective.
-/

section

namespace CslibFrontierTests.Crypto.Unpredictable

open Cslib Cslib.Crypto Cslib.Crypto.PKE Cslib.Crypto.Protocols Cslib.Crypto.Encryption
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open CslibFrontierTests.Crypto.StronglyUnpredictable
  (honestOnlyPKE gammaSpread_honestOnlyPKE not_stronglyUnpredictable_honestOnlyPKE)
open scoped NNReal ENNReal

/-! ### Both outcomes of `Encryption.Unpredictable` -/

/-- A correct scheme that pads each Boolean message with `n` fresh random bits. -/
noncomputable def randomPadPKE (n : ℕ) : PKE Unit Unit Bool (List Bool × Bool) where
  keyGen := pure ((), ())
  encrypt _ m := do
    let r ← BitString.sampleList n
    return (r, m)
  decrypt _ c := some c.2

theorem randomPadPKE_correct (n : ℕ) : (randomPadPKE n).Correct := by
  intro _ _ m _ hc
  simp only [randomPadPKE, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hc
  obtain ⟨r, -, rfl⟩ := hc
  rfl

theorem randomPadPKE_unpredictable : Encryption.Unpredictable randomPadPKE := by
  refine ⟨fun n => 1 / 2 ^ n, negligible_one_div_two_pow, fun n keys _ y m hdec => ?_⟩
  obtain ⟨r, m'⟩ := y
  obtain rfl : m' = m := Option.some.inj hdec
  have heval : ProbComp.eval ((randomPadPKE n).encrypt keys.1 m') =
      (BitString.uniformList n).map (·, m') := by
    simp [randomPadPKE, PMF.map, Function.comp_def]
  rw [heval, PMF.map_apply_of_injective _ (Prod.mk_left_injective m')]
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq (ENNReal.toNNReal_coe _)
  simpa [ENNReal.coe_div, ENNReal.coe_pow] using BitString.uniformList_apply_le n r

/-- Deterministic identity encryption is not unpredictable. -/
def detPKE (_n : ℕ) : PKE Unit Unit Bool Bool where
  keyGen := pure ((), ())
  encrypt _ m := pure m
  decrypt _ c := some c

theorem not_unpredictable_detPKE : ¬ Encryption.Unpredictable detPKE := by
  rintro ⟨ε, hε, hbound⟩
  have hconst : ∀ n, (1 : ℝ≥0) ≤ ε n := fun n => by
    have hkey : ((), ()) ∈ (ProbComp.eval (detPKE n).keyGen).support := by
      simp [detPKE]
    simpa [detPKE] using hbound n ((), ()) hkey true true rfl
  exact not_negligible_const one_ne_zero (negligible_of_le hε hconst)

/-! ### Correctness is needed for the equivalences -/

/-- An explicit-coin scheme whose decryption rejects every ciphertext. It is not correct, and it
is `0`-unpredictable because no ciphertext decrypts. -/
def alwaysRejectPKE : ExplicitCoinPKE Unit Unit Bool Bool Bool where
  keyGen := pure ((), ())
  sampleCoins := pure false
  encDet _ _ _ := false
  dec _ _ := none

theorem alwaysRejectPKE_epsilonUnpredictable_zero :
    EpsilonUnpredictable alwaysRejectPKE.toPKE 0 := by
  intro _ _ _ _ hdec
  simp [ExplicitCoinPKE.toPKE, alwaysRejectPKE] at hdec

/-- `alwaysRejectPKE` is not `γ`-spread for `γ > 0`, so
`gammaSpread_iff_epsilonUnpredictable_of_correct` needs correctness. -/
theorem not_gammaSpread_alwaysRejectPKE {γ : ℝ} (hγ : 0 < γ) :
    ¬ alwaysRejectPKE.GammaSpread γ := by
  intro hspread
  have hle := hspread () () (by simp [alwaysRejectPKE]) false false
  simp only [alwaysRejectPKE, ProbComp.eval_pure, PMF.toOuterMeasure_apply,
    PMF.pure_apply, Set.indicator_apply, Set.mem_ofPred_eq, ↓reduceIte] at hle
  rw [tsum_fintype, Fintype.sum_bool] at hle
  simp only [Bool.true_eq_false, ↓reduceIte, zero_add, ENNReal.toReal_one] at hle
  have hlt : (2 : ℝ) ^ (-γ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hγ)
  linarith

/-- `alwaysRejectPKE` fails the default-message form at bound `0`, so
`epsilonUnpredictable_iff_getD_of_correct` needs correctness. -/
theorem not_getD_bound_alwaysRejectPKE :
    ¬ ∀ keys ∈ (ProbComp.eval alwaysRejectPKE.toPKE.keyGen).support, ∀ y : Bool,
        ((ProbComp.eval (alwaysRejectPKE.toPKE.encrypt keys.1
          ((alwaysRejectPKE.toPKE.decrypt keys.2 y).getD false))) y).toNNReal ≤ 0 := by
  intro h
  have h0 := h ((), ()) (by simp [ExplicitCoinPKE.toPKE, alwaysRejectPKE]) false
  simp [ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt, alwaysRejectPKE] at h0

/-! ### Unpredictability and strong unpredictability -/

/-- `honestOnlyPKE n` randomizes with `n` fresh bits under its honest key, so the family is
unpredictable. -/
theorem unpredictable_honestOnlyPKE :
    Encryption.Unpredictable fun n => (honestOnlyPKE n).toPKE := by
  refine ⟨fun n => 1 / 2 ^ n, negligible_one_div_two_pow, fun n => ?_⟩
  have hpow : (2 : ℝ≥0) ^ (-(n : ℝ)) = 1 / 2 ^ n := by
    rw [NNReal.rpow_neg, NNReal.rpow_natCast, one_div]
  simpa only [hpow] using (gammaSpread_honestOnlyPKE n).epsilonUnpredictable

/-- Unpredictability does not imply strong unpredictability: under a key that key generation never
outputs, `honestOnlyPKE` encrypts deterministically. -/
theorem unpredictable_and_not_stronglyUnpredictable_honestOnlyPKE :
    Encryption.Unpredictable (fun n => (honestOnlyPKE n).toPKE) ∧
      ¬ StronglyUnpredictable fun n pk m => some <$> (honestOnlyPKE n).toPKE.encrypt pk m :=
  ⟨unpredictable_honestOnlyPKE, not_stronglyUnpredictable_honestOnlyPKE⟩

/-- Strong unpredictability implies unpredictability. -/
example {PK SK M C : ℕ → Type} {E : ∀ n, PKE (PK n) (SK n) (M n) (C n)}
    (h : StronglyUnpredictable (fun n pk m => some <$> (E n).encrypt pk m)) :
    Encryption.Unpredictable E :=
  let ⟨ε, hε, hb⟩ := h
  ⟨ε, hε, fun n => ciphertextHitBound_implies_epsilonUnpredictable (hb n)⟩

/-- CDH along a fixed schedule of groups makes `elGamalEncryptProb` strongly unpredictable, through
`CDH.negligible_inv_order`. -/
example {F : PrimeOrderGroupFamily} {Msg : Type} (encodeMsg : F.Desc → Msg → List Bool)
    {d : ℕ → F.Desc} (hCDH : F.CDH (fun n => PMF.pure (d n))) :
    StronglyUnpredictable
      (fun n pk m => some <$> F.elGamalEncryptProb encodeMsg d n pk m) :=
  F.stronglyUnpredictable_elGamalEncryptProb encodeMsg d (CDH.negligible_inv_order hCDH)

/-! ### Multiplicative ElGamal -/

/-- Over `ZMod 5` with generator `1`, multiplicative ElGamal is `1 / 5`-unpredictable. -/
example : EpsilonUnpredictable (elGamalExplicitCoinPKE 5 (1 : ZMod 5)).toPKE (5 : ℝ≥0)⁻¹ := by
  simpa using epsilonUnpredictable_elGamalExplicitCoinPKE 5 (1 : ZMod 5)
    fun β β' h => by simpa using h

/-- CDH along a deterministic group schedule makes fair-coin multiplicative ElGamal
`elGamalProbExplicitCoinPKE` unpredictable (`CDH.elGamal_unpredictable`). -/
example {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc} (hCDH : F.CDH (fun n => PMF.pure (d n))) :
    Encryption.Unpredictable fun n => (F.elGamalProbExplicitCoinPKE n (d n)).toPKE :=
  PrimeOrderGroupFamily.CDH.elGamal_unpredictable hCDH

/-- Injectivity of `β ↦ β • g` is needed: with `g = 0`, the public key `0` encrypts every message
`x` as `(0, x)`, so the scheme is not `ε`-unpredictable for any `ε < 1`. -/
theorem not_epsilonUnpredictable_elGamal_zero_generator {ε : ℝ≥0} (hε : ε < 1) :
    ¬ EpsilonUnpredictable (elGamalExplicitCoinPKE 5 (0 : ZMod 5)).toPKE ε := by
  intro h
  have hkey : ((0 : ZMod 5), (0 : ZMod 5)) ∈
      (ProbComp.eval (elGamalExplicitCoinPKE 5 (0 : ZMod 5)).toPKE.keyGen).support := by
    simp [ExplicitCoinPKE.toPKE, elGamalExplicitCoinPKEWith]
  have heval : ProbComp.eval ((elGamalExplicitCoinPKE 5 (0 : ZMod 5)).toPKE.encrypt 0 0) =
      PMF.pure (0, 0) := by
    simp only [ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      elGamalExplicitCoinPKEWith, smul_zero, add_zero, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_const]
  have hhit := h _ hkey (0, 0) 0
    (by simp [ExplicitCoinPKE.toPKE, elGamalExplicitCoinPKEWith])
  rw [heval] at hhit
  exact hε.not_ge (by simpa using hhit)

end CslibFrontierTests.Crypto.Unpredictable

end
