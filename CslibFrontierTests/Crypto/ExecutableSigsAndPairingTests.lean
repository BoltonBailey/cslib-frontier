/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.BBSPlusSig.Concrete
import CslibFrontier.Crypto.Computational.BBSPlusSig.Credential
import CslibFrontier.Crypto.Computational.BBSSig
import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Primitives.ChameleonSignature
import CslibFrontier.Crypto.Protocols.BlindSchnorr
import CslibFrontier.Crypto.Protocols.ChaumBlindRSA
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.Pairing

/-!
# Executable signature, blind-signature, and chameleon-hash tests

Consolidated executable `decide` checks, concrete `Game.IndistinguishableWithin`/`Game.SuccWithin`
and `ControlProfile` witnesses, and negative boundary separations for Boneh–Boyen, BBS+, BBS,
Camenisch–Lysyanskaya, Blind Schnorr, Chaum Blind RSA, and discrete-log chameleon hash.
-/

set_option linter.privateModule false

/-! ## BonehBoyenSig -/

section BonehBoyenSigSection

namespace CslibFrontierTests.Crypto.BonehBoyenSig

open Cslib.Crypto.BonehBoyenSig

/-- Executable weak Boneh–Boyen tests over `ZMod 7` (`x = 3`), including exhaustive verification
over valid messages, tampered-message failure, and the forbidden message `m = -x`. -/
theorem weakBB_exec_and_boundaries :
    (∀ m : ZMod 7, 3 + m ≠ 0 →
      weakVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7)) m
        (weakSignVal (1 : ZMod 7) 3 m)) ∧
    weakSign (1 : ZMod 7) (3 : ZMod 7) 4 = none ∧
    (∀ σ : ZMod 7,
      ¬ weakVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7)) 4 σ) ∧
    ¬ weakVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7)) 2
        (weakSignVal (q := 7) (1 : ZMod 7) 3 1) := by
  decide +kernel

/-- Executable full Boneh–Boyen tests over `ZMod 7` and `ZMod 11`: completeness across salts,
forbidden-salt rejection, tampered salt/message rejection, colliding-signature `y` recovery, and
zero-pairing degeneracy. -/
theorem fullBB_exec_collision_and_boundaries :
    (∀ m r : ZMod 7, 3 + m + 5 * r ≠ 0 →
      fullVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) m
        (fullSignVal (1 : ZMod 7) 3 5 m r)) ∧
    fullSign (1 : ZMod 7) (3 : ZMod 7) 5 1 2 = none ∧
    (∀ σ : ZMod 7,
      ¬ fullVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) 1
          ⟨σ, 2⟩) ∧
    ¬ fullVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) 1
        ⟨(fullSignVal (q := 7) (1 : ZMod 7) 3 5 1 0).sig, 3⟩ ∧
    (let s₁ := fullSignVal (1 : ZMod 11) 2 4 1 3
     let s₂ := fullSignVal (1 : ZMod 11) 2 4 5 2
     s₁.sig = s₂.sig ∧ s₁.salt ≠ s₂.salt ∧
       recoverY 1 s₁.salt 5 s₂.salt = (4 : ZMod 11)) ∧
    fullVerify (0 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7)
      1 1 (3 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) 1 (fullSignVal (1 : ZMod 7) 3 5 1 2) := by
  decide +kernel

private theorem retargetSig_zero_y_boundary :
    fullVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7))
        ((0 : ZMod 7) • (1 : ZMod 7)) 1 (fullSignVal (1 : ZMod 7) 3 0 1 0) ∧
      ¬ fullVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7))
        ((0 : ZMod 7) • (1 : ZMod 7)) 2
        (retargetSig (0 : ZMod 7) 1 (fullSignVal (1 : ZMod 7) 3 0 1 0) 2) := by
  decide +kernel

end CslibFrontierTests.Crypto.BonehBoyenSig

end BonehBoyenSigSection

/-! ## BBSPlusSig -/

section BBSPlusSigSection

namespace CslibFrontierTests.Crypto.BBSPlusSig

open Cslib.Crypto.BBSPlusSig

/-- Computable multiplication pairing `ZMod q × ZMod q → ZMod q` for `decide` tests. -/
def zmodMulPair (q : ℕ) : ZMod q →ₗ[ZMod q] ZMod q →ₗ[ZMod q] ZMod q :=
  { toFun := fun a =>
      { toFun := fun b => a * b
        map_add' := fun b₁ b₂ => mul_add a b₁ b₂
        map_smul' := fun c b => by
          simp only [smul_eq_mul, RingHom.id_apply]
          ring }
    map_add' := fun a₁ a₂ => LinearMap.ext fun b => add_mul a₁ a₂ b
    map_smul' := fun c a => LinearMap.ext fun b => by
      simp only [smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.smul_apply]
      ring }

/-- Concrete `ZMod 7` (`r = 2`) BBS+ parameters. -/
def params7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 2 :=
  ⟨1, 3, ![2, 5], 2, zmodMulPair 7⟩

/-- Concrete `ZMod 7` secret key `x = 3` and public key `pk7 = 3 • 2`. -/
def pk7 : ZMod 7 := (3 : ZMod 7) • params7.g₂

/-- Concrete `ZMod 7` two-message vector `![2, 5]`. -/
def m7 : Fin 2 → ZMod 7 := ![2, 5]

/-- Concrete `ZMod 7` honest signature on `m7` with `e = 2, s = 1`. -/
def sig7 : Sig (ZMod 7) 7 := signVal params7 3 m7 2 1

/-- Concrete `ZMod 11` (`r = 2`) BBS+ parameters. -/
def params11₂ : Params (ZMod 11) (ZMod 11) (ZMod 11) 11 2 :=
  ⟨2, 3, ![5, 7], 4, zmodMulPair 11⟩

/-- Concrete `ZMod 11` (`r = 1`) BBS+ parameters. -/
def params11₁ : Params (ZMod 11) (ZMod 11) (ZMod 11) 11 1 :=
  ⟨2, 3, ![5], 4, zmodMulPair 11⟩

/-- Concrete `ZMod 11` secret key `x = 5` public key. -/
def pk11 : ZMod 11 := (5 : ZMod 11) • params11₂.g₂

/-- Concrete `ZMod 11` two-message vector `![4, 9]`. -/
def m11₂ : Fin 2 → ZMod 11 := ![4, 9]

/-- Concrete `ZMod 11` single-message vector `![8]`. -/
def m11₁ : Fin 1 → ZMod 11 := ![8]

/-- Degenerate zero-pairing `ZMod 7` parameters for negative uniqueness/nonce tests. -/
def zeroParams7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 2 :=
  ⟨1, 3, ![2, 5], 2, 0⟩

/-- Over `ZMod 7`, `sign params7 3 m7 2 1 = some sig7`, `sig7` verifies, `sig7.A` is the unique
accepting `A`-element, and every `e : ZMod 7` with `3 + e ≠ 0` produces a valid signature. -/
theorem zmod7_sign_verify_and_unique_decide :
    sign params7 3 m7 2 1 = some sig7 ∧
      Verify params7 pk7 m7 sig7 ∧
      (∀ A : ZMod 7, Verify params7 pk7 m7 ⟨A, 2, 1⟩ → A = sig7.A) ∧
      (∀ e : ZMod 7, (3 : ZMod 7) + e = 0 → sign params7 3 m7 e 1 = none) ∧
      (∀ e : ZMod 7, (3 : ZMod 7) + e ≠ 0 →
        sign params7 3 m7 e 1 = some (signVal params7 3 m7 e 1) ∧
          Verify params7 pk7 m7 (signVal params7 3 m7 e 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Blinded commitment fixture over `ZMod 11` (`r = 2`). -/
def comm11₂ : ZMod 11 :=
  (6 : ZMod 11) • params11₂.h₀ + ∑ i : Fin 2, m11₂ i • params11₂.h i

/-- Unblinded signature fixture over `ZMod 11` (`r = 2`). -/
def unblinded11₂ : Sig (ZMod 11) 11 :=
  unblind 6 (blindSignVal params11₂ 5 comm11₂ 3 2)

/-- Blinded commitment fixture over `ZMod 11` (`r = 1`). -/
def comm11₁ : ZMod 11 :=
  (4 : ZMod 11) • params11₁.h₀ + ∑ i : Fin 1, m11₁ i • params11₁.h i

/-- Unblinded signature fixture over `ZMod 11` (`r = 1`). -/
def unblinded11₁ : Sig (ZMod 11) 11 :=
  unblind 4 (blindSignVal params11₁ 5 comm11₁ 3 1)

/-- Over `ZMod 11` (`r = 2` and `r = 1`), blinded Pedersen issuance + unblinding recovers `signVal`
and passes `Verify`, and the split randomized equation `pair_smul_split` holds concretely for
blinding scalar `r₁ = 5`. -/
theorem zmod11_blind_issue_and_split_decide :
    unblinded11₂ = signVal params11₂ 5 m11₂ 3 (2 + 6) ∧
      Verify params11₂ pk11 m11₂ unblinded11₂ ∧
      params11₂.pair ((5 : ZMod 11) • unblinded11₂.A) pk11 =
        params11₂.pair ((5 : ZMod 11) • msgCommit params11₂ unblinded11₂.s m11₂ -
          ((5 : ZMod 11) * unblinded11₂.e) • unblinded11₂.A) params11₂.g₂ ∧
      unblinded11₁ = signVal params11₁ 5 m11₁ 3 (1 + 4) ∧
      Verify params11₁ pk11 m11₁ unblinded11₁ ∧
      params11₁.pair ((5 : ZMod 11) • unblinded11₁.A) pk11 =
        params11₁.pair ((5 : ZMod 11) • msgCommit params11₁ unblinded11₁.s m11₁ -
          ((5 : ZMod 11) * unblinded11₁.e) • unblinded11₁.A) params11₁.g₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Negative boundaries: (1) `e = -x` (`4` mod `7`, `6` mod `11`) gives `sign = none` and fails
`Verify` for every `A`; (2) tampering with a message coordinate, `s`, or `A` breaks `Verify`; and
(3) the degenerate zero pairing `zeroParams7` breaks `A`-uniqueness and accepts `e = -x`. -/
theorem negative_boundary_witnesses_decide :
    sign params7 3 m7 4 1 = none ∧
      (∀ A : ZMod 7, ¬ Verify params7 pk7 m7 ⟨A, 4, 1⟩) ∧
      sign params11₂ 5 m11₂ 6 2 = none ∧
      (∀ A : ZMod 11, ¬ Verify params11₂ pk11 m11₂ ⟨A, 6, 2⟩) ∧
      ¬ Verify params7 pk7 ![2, 6] sig7 ∧
      ¬ Verify params7 pk7 m7 ⟨sig7.A, sig7.e, sig7.s + 1⟩ ∧
      ¬ Verify params7 pk7 m7 ⟨sig7.A + 1, sig7.e, sig7.s⟩ ∧
      Verify zeroParams7 pk7 m7 ⟨0, 2, 1⟩ ∧
      Verify zeroParams7 pk7 m7 ⟨1, 2, 1⟩ ∧
      Verify zeroParams7 pk7 m7 ⟨0, 4, 1⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

section ConcreteExamples

open Cslib Cslib.Crypto Cslib.Crypto.BonehBoyenSig Cslib.Probability
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups
open Turing.MultiTapeTM
open scoped NNReal

example :
    ((10 : ℝ≥0) * (1 / 512 : ℝ≥0) + (9 : ℝ≥0) * (1009 : ℝ≥0)⁻¹ + bbsConcreteSlack 2 1 16) < 1 := by
  norm_num [bbsConcreteSlack]

private def bbsEchoForger : Forger := fun _ inp => pure (inp, inp)

private theorem isPPT_bbsEchoForger : IsOraclePPT (encProd encBits encBits) bbsEchoForger :=
  ((ComputableInPolyTime.snd encUnary encBits).prod
    (ComputableInPolyTime.snd encUnary encBits)).isPPTOn.isOraclePPTOn

private abbrev zmod7DecodableFields : DecodablePrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := 7
  prime_order _ := by decide
  Carrier _ := ZMod 7
  generator _ := 1
  card_carrier _ := Nat.card_zmod 7
  generator_ne_zero _ := by decide
  encode _ x := x.val.bits
  encode_injective _ _ _ h := ZMod.val_injective 7 (encNat.injective h)
  add p := primeAdd (d7, p.2)
  add_encode _ x y := primeFields.add_encode d7 x y
  smul p := primeSMul (d7, p.2)
  smul_encode _ a x := primeFields.smul_encode d7 a x
  decode _ := primeDecode d7
  decode_encode _ x := primeDecode_encode d7 x
  encode_eq_of_decode_eq_some h := primeEncode_eq_of_decode_eq_some h
  computableInPolyTime_order := ComputableInPolyTime.const 7
  computableInPolyTime_generator := ComputableInPolyTime.const ((1 : ZMod 7).val.bits)
  computableInPolyTime_add :=
    primeFields.computableInPolyTime_add.comp
      ((ComputableInPolyTime.const d7).prod (ComputableInPolyTime.snd _ _))
  computableInPolyTime_smul :=
    primeFields.computableInPolyTime_smul.comp
      ((ComputableInPolyTime.const d7).prod (ComputableInPolyTime.snd _ _))
  computableInPolyTime_isElem :=
    primeDecodableFields.computableInPolyTime_isElem.comp
      ((ComputableInPolyTime.const d7).prod (ComputableInPolyTime.snd _ _))

private abbrev zmod7DecodablePairing : DecodablePairingGroupFamily :=
  DecodablePairingGroupFamily.ofDecodable zmod7DecodableFields
    zmod7DecodableFields.self zmod7DecodableFields.self
    (fun _ => LinearMap.mul (ZMod 7) (ZMod 7))
    (fun _ => by simp [zmod7DecodableFields, PrimeOrderGroupFamily.self])
    (fun p => primePairEncoded (d7, p.2))
    (fun _ u v => by
      simp [primePairEncoded, zmod7DecodableFields, PrimeOrderGroupFamily.self,
        ofBits_bits, ZMod.val_mul])
    (primeDecodablePairing.computableInPolyTime_pairEncoded.comp
      ((ComputableInPolyTime.const d7).prod (ComputableInPolyTime.snd _ _)))

private abbrev zmod7BiDecodablePairing : BiDecodablePairingGroupFamily :=
  BiDecodablePairingGroupFamily.ofDecodable zmod7DecodablePairing
    (fun _ => primeDecode d7)
    (fun _ x => primeDecode_encode d7 x)
    (fun h => primeEncode_eq_of_decode_eq_some h)
    (primeDecodableFields.computableInPolyTime_isElem.comp
      ((ComputableInPolyTime.const d7).prod (ComputableInPolyTime.snd _ _)))

example (n : ℕ) :
    let setup : ℕ → PMF Unit := fun _ => PMF.pure ()
    let qMax := Probability.ControlTime.stepEnvelope (fun _ => 0) (bbsPKUpper 3 3 0 0 2 0)
    Game.succProbability (bbsVectorEufCmaGame zmod7BiDecodablePairing setup 2 bbsEchoForger n) ≤
      ((4 * qMax + 6 : ℕ) : ℝ≥0) *
        Game.succProbability (qsdhGame zmod7BiDecodablePairing.toPairingGroupFamily
          (fun _ => qMax + 1) setup
          (bbsToQSDHAdversary zmod7BiDecodablePairing 2 bbsEchoForger) n) +
      ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0) *
        Game.succProbability (qsdhGame zmod7BiDecodablePairing.toPairingGroupFamily (fun _ => 0)
          setup (qsdhGuessGen zmod7BiDecodablePairing.toPairingGroupFamily) n) +
      bbsConcreteSlack 2 qMax n :=
  succProbability_bbsVectorEufCmaGame_le_of_queryBounded zmod7BiDecodablePairing
    (fun _ => PMF.pure ()) 2 n (c₀ := 3) (c₁ := 3) (d₀ := 0) (d₁ := 0) (L := 0)
    (fun _ _ u => by
      simp only [pow_zero, mul_one]
      fin_cases u <;> decide)
    (fun _ _ u => by
      simp only [pow_zero, mul_one]
      fin_cases u <;> decide)
    (fun _ _ => by simp [zmod7BiDecodablePairing, BiDecodablePairingGroupFamily.ofDecodable,
      zmod7DecodablePairing, DecodablePairingGroupFamily.ofDecodable,
      zmod7DecodableFields, encUnit])
    (fun _ => 0) bbsEchoForger fun _ _ => OracleComp.IsCostBounded.pure _ 0

example (n : ℕ) :
    ∃ t : ℕ → ℕ → ℕ, PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t) ∧
      let setup : ℕ → PMF Unit := fun _ => PMF.pure ()
      let qMax := Probability.ControlTime.stepEnvelope (t n) (bbsPKUpper 3 3 0 0 2 0)
      Game.succProbability (bbsVectorEufCmaGame zmod7BiDecodablePairing setup 2 bbsEchoForger n) ≤
        ((4 * qMax + 6 : ℕ) : ℝ≥0) *
          Game.succProbability (qsdhGame zmod7BiDecodablePairing.toPairingGroupFamily
            (fun _ => qMax + 1) setup
            (bbsToQSDHAdversary zmod7BiDecodablePairing 2 bbsEchoForger) n) +
        ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0) *
          Game.succProbability (qsdhGame zmod7BiDecodablePairing.toPairingGroupFamily (fun _ => 0)
            setup (qsdhGuessGen zmod7BiDecodablePairing.toPairingGroupFamily) n) +
        bbsConcreteSlack 2 qMax n := by
  obtain ⟨t, ht, hcomp⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp isPPT_bbsEchoForger
  refine ⟨t, ht, ?_⟩
  exact succProbability_bbsVectorEufCmaGame_le_of_computesOracleInTime zmod7BiDecodablePairing
    (fun _ => PMF.pure ()) 2 n (c₀ := 3) (c₁ := 3) (d₀ := 0) (d₁ := 0) (L := 0)
    (fun _ _ u => by
      simp only [pow_zero, mul_one]
      fin_cases u <;> decide)
    (fun _ _ u => by
      simp only [pow_zero, mul_one]
      fin_cases u <;> decide)
    (fun _ _ => by simp [zmod7BiDecodablePairing, BiDecodablePairingGroupFamily.ofDecodable,
      zmod7DecodablePairing, DecodablePairingGroupFamily.ofDecodable,
      zmod7DecodableFields, encUnit])
    hcomp

example (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (ε : (ℕ → ℕ) → ℕ → Probability.ControlTime.ControlProfile → ℝ≥0)
    (hQSDH : ∀ deg, PolynomiallyBounded deg →
      Game.SuccWithin (qsdhGame P.toPairingGroupFamily deg setup)
        (WithinQSDHControl P.toPairingGroupFamily) (ε deg))
    (hneg : ∀ deg, PolynomiallyBounded deg → ∀ B,
      PolynomiallyBounded B.profile → Negligible fun n => ε deg n B) :
    (∃ B : Probability.ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinQSDHControl P.toPairingGroupFamily n B
        (bbsToQSDHAdversary P r bbsEchoForger)) ∧
    Negligible fun n =>
      Game.succProbability (bbsVectorEufCmaGame P setup r bbsEchoForger n) :=
  ⟨exists_withinQSDHControl_bbsToQSDHAdversary P r bbsEchoForger isPPT_bbsEchoForger,
    bbsVectorEufCma_of_qsdhControlWithin P setup r hdescBound ε hQSDH hneg bbsEchoForger
      isPPT_bbsEchoForger⟩

example :
    (¬ Game.SuccWithin (bbsVectorEufCmaGame biDecodablePrimePairing (fun _ => PMF.pure d7) 2)
      Game.WithinAllQueries (fun _ _ => (1 / 64 : ℝ≥0))) ∧
    (∃ A : Forger, IsOraclePPT (encProd encBits encBits) A ∧
      ¬ Negligible fun n =>
        Game.succProbability
          (bbsVectorEufCmaGame biDecodablePrimePairing (fun _ => PMF.pure d7) 2 A n)) := by
  refine ⟨?_, not_bbsVectorEufCma_of_const_setup biDecodablePrimePairing d7 2⟩
  refine not_bbsVectorEufCma_succWithin_of_zeroKeyGuess biDecodablePrimePairing
    (fun _ => PMF.pure d7) 2 (n₀ := 4) (res₀ := 0)
    (isQueryBounded_bbsZeroKeyGuessForger 2 4) (ε := fun _ _ => (1 / 64 : ℝ≥0)) ?_
  have hguess :
      Game.succProbability (qsdhGame biDecodablePrimePairing.toPairingGroupFamily (fun _ => 0)
        (fun _ => PMF.pure d7) (qsdhGuessGen biDecodablePrimePairing.toPairingGroupFamily) 4) =
        (7 : ℝ≥0)⁻¹ := by
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal,
      qsdhGame_qsdhGuessGen_apply_true, tsum_eq_single d7]
    · simp [biDecodablePrimePairing, BiDecodablePairingGroupFamily.ofDecodable,
        primeDecodablePairing, DecodablePairingGroupFamily.ofDecodable,
        primeDecodableFields, primeFields, d7, ENNReal.coe_inv]
    · intro d' hd'
      simp [hd']
  rw [hguess]
  norm_num

example (setup : ℕ → PMF PrimeDesc) :
    (¬ Game.SuccWithin (bbsVectorEufCmaGame zmod7BiDecodablePairing (fun _ => PMF.pure ()) 2)
      Game.WithinAllQueries (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    IsOraclePPT (encProd encBits encBits)
      (bbsZeroQueryDLogForger zmod7BiDecodablePairing.toPairingGroupFamily PartialDecoder.unit 2
        fun _ w => ofBits w) ∧
    (∃ A : Forger, IsOraclePPT (encProd encBits encBits) A ∧
      ¬ Negligible fun n =>
        Game.succProbability (bbsVectorEufCmaGame biDecodablePrimePairing setup 2 A n)) := by
  let solveU : Unit → List Bool → ℕ := fun _ w => ofBits w
  have hpolyU : ComputableInPolyTime (fun p : Unit × List Bool => solveU p.1 p.2)
      (encProd encUnit encBits) encNat :=
    Decoder.nat.computableInPolyTime.comp (ComputableInPolyTime.snd encUnit encBits)
  have hsolveU : ∀ d ∈ (PMF.pure ()).support,
      ∀ x : ZMod (zmod7BiDecodablePairing.G₀.order d),
        (solveU d (zmod7BiDecodablePairing.G₁.encode d
          (x • zmod7BiDecodablePairing.G₁.generator d)) :
          ZMod (zmod7BiDecodablePairing.G₀.order d)) = x := by
    intro d _ x
    simp [solveU, zmod7BiDecodablePairing, BiDecodablePairingGroupFamily.ofDecodable,
      zmod7DecodablePairing, DecodablePairingGroupFamily.ofDecodable,
      zmod7DecodableFields, PrimeOrderGroupFamily.self, ofBits_bits]
  let solveP : PrimeDesc → List Bool → ℕ := fun _ w => ofBits w
  have hpolyP : ComputableInPolyTime (fun p : PrimeDesc × List Bool => solveP p.1 p.2)
      (encProd encPrime encBits) encNat :=
    Decoder.nat.computableInPolyTime.comp (ComputableInPolyTime.snd encPrime encBits)
  have hsolveP : ∀ n, ∀ d ∈ (setup n).support,
      ∀ x : ZMod (biDecodablePrimePairing.G₀.order d),
        (solveP d (biDecodablePrimePairing.G₁.encode d
          (x • biDecodablePrimePairing.G₁.generator d)) :
          ZMod (biDecodablePrimePairing.G₀.order d)) = x := by
    intro _ d _ x
    have : NeZero d.val := ⟨d.property.ne_zero⟩
    simp [solveP, biDecodablePrimePairing, BiDecodablePairingGroupFamily.ofDecodable,
      primeDecodablePairing, DecodablePairingGroupFamily.ofDecodable,
      primeDecodableFields, primeFields, PrimeOrderGroupFamily.self, ofBits_bits]
  exact ⟨not_bbsVectorEufCma_succWithin_of_zeroQueryDLog zmod7BiDecodablePairing PartialDecoder.unit
      (fun _ => PMF.pure ()) 2 solveU (n₀ := 0) (res₀ := 0)
      (isQueryBounded_bbsZeroQueryDLogForger zmod7BiDecodablePairing.toPairingGroupFamily
        PartialDecoder.unit 2 solveU 0)
      hsolveU (by norm_num),
    isOraclePPT_bbsZeroQueryDLogForger zmod7BiDecodablePairing.toPairingGroupFamily
      PartialDecoder.unit 2 solveU hpolyU,
    not_bbsVectorEufCma_of_zeroQueryDLog biDecodablePrimePairing setup 2 solveP hpolyP hsolveP⟩

end ConcreteExamples

end CslibFrontierTests.Crypto.BBSPlusSig

end BBSPlusSigSection

/-! ## BBSPlusSig.SelectiveDisclosure -/

section BBSPlusSelectiveDisclosureSection

namespace CslibFrontierTests.Crypto.BBSPlusSelectiveDisclosure

open Cslib.Crypto.BBSPlusSig
open Cslib.Crypto.BBSPlusSig.SelectiveDisclosure
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open CslibFrontierTests.Crypto.BBSPlusSig
open scoped NNReal

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

private def D0 : Finset (Fin 2) := {0}
private def D1 : Finset (Fin 2) := {1}

private def stmt7D0 : Statement (ZMod 7) 7 D0 :=
  ⟨pk7, fun i => m7 i.val⟩

private def w7 : Witness (ZMod 7) 7 2 :=
  ⟨sig7, m7⟩

private def params7Zero : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 0 :=
  ⟨1, 3, Fin.elim0, 2, zmodMulPair 7⟩

private def zeroH0Params7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 2 :=
  ⟨1, 0, ![2, 5], 2, zmodMulPair 7⟩

/-- Concrete `decide +kernel` tests for BBS+ selective disclosure over `ZMod 7` and `ZMod 11`:
partial (`D = {0}`, `D = {1}`), empty (`D = ∅`), full (`D = univ`), and zero-message (`r = 0`)
disclosure, exact response verification and two-transcript witness extraction recovering both the
unblinded signature and hidden attributes, blinded-issuance compatibility, and negative checks for
tampered disclosed attributes, forbidden nonces, and invalid signatures. -/
theorem bbsPlusSD_exec_extract_and_boundaries :
    let ι7 := Function.Embedding.refl (ZMod 7)
    let ι11 := Function.Embedding.refl (ZMod 11)
    let r₂7 : ZMod 7 := 4
    let ρ7 : Response 7 D0 := ⟨1, 2, 3, fun _ => 5⟩
    let blindedA7 : ZMod 7 := sig7.A + r₂7 • params7.h₀
    let comm7 : Commitment (ZMod 7) (ZMod 7) :=
      ⟨blindedA7, linearMap params7 pk7 D0 blindedA7 ρ7⟩
    let z1 : Response 7 D0 := ρ7 + (1 : ZMod 7) • witnessToResponse D0 w7 r₂7
    let z4 : Response 7 D0 := ρ7 + (4 : ZMod 7) • witnessToResponse D0 w7 r₂7
    let stmt7Empty : Statement (ZMod 7) 7 (∅ : Finset (Fin 2)) := ⟨pk7, fun i => m7 i.val⟩
    let ρEmpty : Response 7 (∅ : Finset (Fin 2)) := ⟨3, 1, 2, fun _ => 4⟩
    let commEmpty : Commitment (ZMod 7) (ZMod 7) :=
      ⟨blindedA7, linearMap params7 pk7 ∅ blindedA7 ρEmpty⟩
    let zE1 : Response 7 (∅ : Finset (Fin 2)) :=
      ρEmpty + (2 : ZMod 7) • witnessToResponse ∅ w7 r₂7
    let zE2 : Response 7 (∅ : Finset (Fin 2)) :=
      ρEmpty + (5 : ZMod 7) • witnessToResponse ∅ w7 r₂7
    let stmt7Full : Statement (ZMod 7) 7 (Finset.univ : Finset (Fin 2)) :=
      ⟨pk7, fun i => m7 i.val⟩
    let ρFull : Response 7 (Finset.univ : Finset (Fin 2)) := ⟨2, 4, 1, fun i => False.elim (by
      have := i.property
      simp at this)⟩
    let commFull : Commitment (ZMod 7) (ZMod 7) :=
      ⟨blindedA7, linearMap params7 pk7 Finset.univ blindedA7 ρFull⟩
    let zF1 : Response 7 (Finset.univ : Finset (Fin 2)) :=
      ρFull + (1 : ZMod 7) • witnessToResponse Finset.univ w7 r₂7
    let zF2 : Response 7 (Finset.univ : Finset (Fin 2)) :=
      ρFull + (6 : ZMod 7) • witnessToResponse Finset.univ w7 r₂7
    let w11 : Witness (ZMod 11) 11 2 := ⟨unblinded11₂, m11₂⟩
    let stmt11 : Statement (ZMod 11) 11 D1 := ⟨pk11, fun i => m11₂ i.val⟩
    let blindedA11 : ZMod 11 := unblinded11₂.A + (7 : ZMod 11) • params11₂.h₀
    let ρ11 : Response 11 D1 := ⟨2, 5, 1, fun _ => 3⟩
    let comm11 : Commitment (ZMod 11) (ZMod 11) :=
      ⟨blindedA11, linearMap params11₂ pk11 D1 blindedA11 ρ11⟩
    let z11a : Response 11 D1 := ρ11 + (3 : ZMod 11) • witnessToResponse D1 w11 7
    let z11b : Response 11 D1 := ρ11 + (8 : ZMod 11) • witnessToResponse D1 w11 7
    let badStmt : Statement (ZMod 7) 7 D0 := ⟨pk7, fun _ => 3⟩
    Rel params7 D0 w7 stmt7D0 ∧
      linearMap params7 pk7 D0 blindedA7 z1 =
        comm7.comm + (1 : ZMod 7) • target params7 D0 stmt7D0 blindedA7 ∧
      linearMap params7 pk7 D0 blindedA7 z4 =
        comm7.comm + (4 : ZMod 7) • target params7 D0 stmt7D0 blindedA7 ∧
      extract params7 D0 ι7 stmt7D0 comm7 1 z1 4 z4 = w7 ∧
      Rel params7 ∅ w7 stmt7Empty ∧
      extract params7 ∅ ι7 stmt7Empty commEmpty 2 zE1 5 zE2 = w7 ∧
      Rel params7 Finset.univ w7 stmt7Full ∧
      extract params7 Finset.univ ι7 stmt7Full commFull 1 zF1 6 zF2 = w7 ∧
      Rel params7Zero ∅ ⟨signVal params7Zero 3 Fin.elim0 2 1, Fin.elim0⟩
        ⟨pk7, fun i => Fin.elim0 i.val⟩ ∧
      Rel params11₂ D1 w11 stmt11 ∧
      extract params11₂ D1 ι11 stmt11 comm11 3 z11a 8 z11b = w11 ∧
      ¬ Rel params7 D0 w7 badStmt ∧
      linearMap params7 pk7 D0 blindedA7 z1 ≠
        comm7.comm + (1 : ZMod 7) • target params7 D0 badStmt blindedA7 ∧
      ¬ Rel params7 D0 ⟨⟨sig7.A + 1, sig7.e, sig7.s⟩, m7⟩ stmt7D0 ∧
      ¬ Rel params7 D0 ⟨sig7, ![2, 6]⟩ stmt7D0 ∧
      ¬ Rel params7 D0 ⟨⟨sig7.A, 4, sig7.s⟩, m7⟩ stmt7D0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Protocol-level instantiation on `params7` (`h₀ = 3 ≠ 0`, `|ZMod 7| = 7`): two distinct valid
witnesses sharing disclosed attribute `m 0 = 2` (with different signatures and hidden attributes
`5` vs `6`) induce identical honest transcript and conversation distributions via
`sigmaProtocol_specialHVZK`, commitment mass is bounded by `7⁻¹`, and blinded issuance over
`ZMod 11` directly yields a `Rel`-witness via `rel_unblind_blindSignVal`. -/
theorem bbsPlusSD_hvzk_unlinkability_and_unpredictability :
    let ι7 := Function.Embedding.refl (ZMod 7)
    let w₂ : Witness (ZMod 7) 7 2 := ⟨signVal params7 3 ![2, 6] 5 4, ![2, 6]⟩
    w7 ≠ w₂ ∧
      Rel params7 D0 w7 stmt7D0 ∧
      Rel params7 D0 w₂ stmt7D0 ∧
      (∀ c : ZMod 7,
        (sigmaProtocol params7 D0 ι7).transcript w7 stmt7D0 c =
          (sigmaProtocol params7 D0 ι7).transcript w₂ stmt7D0 c) ∧
      (sigmaProtocol params7 D0 ι7).conversation w7 stmt7D0 =
        (sigmaProtocol params7 D0 ι7).conversation w₂ stmt7D0 ∧
      (sigmaProtocol params7 D0 ι7).UnpredictableCommitments (Rel params7 D0) (7 : ℝ≥0)⁻¹ ∧
      Rel params11₂ D1 ⟨unblinded11₂, m11₂⟩ ⟨pk11, fun i => m11₂ i.val⟩ := by
  let ι7 := Function.Embedding.refl (ZMod 7)
  let w₂ : Witness (ZMod 7) 7 2 := ⟨signVal params7 3 ![2, 6] 5 4, ![2, 6]⟩
  have hne : w7 ≠ w₂ := by decide +kernel
  have hrel1 : Rel params7 D0 w7 stmt7D0 := by decide +kernel
  have hrel2 : Rel params7 D0 w₂ stmt7D0 := by decide +kernel
  have hh₀ : params7.h₀ ≠ 0 := by decide
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hzk := sigmaProtocol_specialHVZK params7 D0 ι7 hcard hh₀
  have hunpred := sigmaProtocol_unpredictableCommitments params7 D0 ι7 hh₀
  have hblind := rel_unblind_blindSignVal params11₂ D1 5 m11₂ 3 2 6 (by decide)
  refine ⟨hne, hrel1, hrel2, ?_, ?_, hunpred, ?_⟩
  · intro c
    exact hzk.transcript_eq_of_rel hrel1 hrel2 c
  · exact (hzk.conversation_eq hrel1).trans (hzk.conversation_eq hrel2).symm
  · exact hblind

/-- Necessity of `params.h₀ ≠ 0` for `sigmaProtocol_specialHVZK`: when `h₀ = 0`, two valid
witnesses sharing disclosed attribute `m 0 = 2` produce distinct deterministic `blindedA` values
(`6 ≠ 0` in `ZMod 7`), so their transcripts are distinguishable and no simulator can satisfy
`SpecialHVZK`. -/
theorem bbsPlusSD_zero_h0_breaks_specialHVZK :
    ∀ sim, ¬ (sigmaProtocol zeroH0Params7 D0 (Function.Embedding.refl (ZMod 7))).SpecialHVZK
      (Rel zeroH0Params7 D0) sim := by
  intro sim hzk
  let ι7 := Function.Embedding.refl (ZMod 7)
  let w₁ : Witness (ZMod 7) 7 2 := ⟨signVal zeroH0Params7 3 ![2, 5] 2 1, ![2, 5]⟩
  let w₂ : Witness (ZMod 7) 7 2 := ⟨signVal zeroH0Params7 3 ![2, 6] 2 1, ![2, 6]⟩
  have hrel1 : Rel zeroH0Params7 D0 w₁ stmt7D0 := by decide +kernel
  have hrel2 : Rel zeroH0Params7 D0 w₂ stmt7D0 := by decide +kernel
  have hAne : w₁.sig.A ≠ w₂.sig.A := by decide +kernel
  have heq := hzk.transcript_eq_of_rel hrel1 hrel2 (0 : ZMod 7)
  have hmem :
      (⟨w₁.sig.A, linearMap zeroH0Params7 pk7 D0 w₁.sig.A 0⟩, (0 : Response 7 D0)) ∈
        ((sigmaProtocol zeroH0Params7 D0 ι7).transcript w₁ stmt7D0 0).support := by
    simp only [SigmaProtocol.transcript, sigmaProtocol, PMF.map_comp, Function.comp_def,
      PMF.mem_support_map_iff]
    refine ⟨(0, 0), PMF.mem_support_uniformOfFintype _, ?_⟩
    simp [zeroH0Params7, ι7]
  rw [heq] at hmem
  simp only [SigmaProtocol.transcript, sigmaProtocol, PMF.map_comp, Function.comp_def,
    PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨r₂, ρ⟩, -, hpair⟩
  have hAeq : w₂.sig.A = w₁.sig.A := by
    have := congrArg (fun x => x.1.blindedA) hpair
    simpa [zeroH0Params7] using this
  exact hAne hAeq.symm

section ConcreteExamples

open Cslib Cslib.Crypto

example :
    nizkZKError 2 4 (10007 : ℝ≥0)⁻¹ < 1 := by
  norm_num [nizkZKError]

example :
    let ι7 := Function.Embedding.refl (ZMod 7)
    let w₂ : Witness (ZMod 7) 7 2 := ⟨signVal params7 3 ![2, 6] 5 4, ![2, 6]⟩
    Game.IndistinguishableWithin
      ((sigmaProtocol params7 D0 ι7).interactiveHVZKRealGame (bbsSDSampleCommit params7 D0)
        stmt7D0 w7)
      ((sigmaProtocol params7 D0 ι7).interactiveHVZKSimGame (bbsSDSimComp params7 D0 ι7)
        stmt7D0)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      ((sigmaProtocol params7 D0 ι7).interactiveHVZKRealGame (bbsSDSampleCommit params7 D0)
        stmt7D0 w7)
      ((sigmaProtocol params7 D0 ι7).interactiveHVZKRealGame (bbsSDSampleCommit params7 D0)
        stmt7D0 w₂)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  let ι7 := Function.Embedding.refl (ZMod 7)
  let w₂ : Witness (ZMod 7) 7 2 := ⟨signVal params7 3 ![2, 6] 5 4, ![2, 6]⟩
  ⟨bbsSD_hvzk_indistinguishableWithin params7 D0 ι7 (ZMod.card 7) (by decide)
      (by decide +kernel : Rel params7 D0 w7 stmt7D0) _,
    bbsSD_unlinkable_indistinguishableWithin params7 D0 ι7 (ZMod.card 7) (by decide)
      (by decide +kernel : Rel params7 D0 w7 stmt7D0)
      (by decide +kernel : Rel params7 D0 w₂ stmt7D0) _⟩

example :
    let ι7 := Function.Embedding.refl (ZMod 7)
    let w₁ : Witness (ZMod 7) 7 2 := ⟨signVal zeroH0Params7 3 ![2, 5] 2 1, ![2, 5]⟩
    let w₂ : Witness (ZMod 7) 7 2 := ⟨signVal zeroH0Params7 3 ![2, 6] 2 1, ![2, 6]⟩
    (¬ Game.IndistinguishableWithin
      ((sigmaProtocol zeroH0Params7 D0 ι7).interactiveHVZKRealGame
        (bbsSDSampleCommit zeroH0Params7 D0) stmt7D0 w₁)
      ((sigmaProtocol zeroH0Params7 D0 ι7).interactiveHVZKRealGame
        (bbsSDSampleCommit zeroH0Params7 D0) stmt7D0 w₂)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    ((6 / 7 : ℝ≥0) ≤ Game.advantage
      ((sigmaProtocol zeroH0Params7 D0 ι7).interactiveHVZKRealGame
        (bbsSDSampleCommit zeroH0Params7 D0) stmt7D0 w₁
        (bbsSDZeroH0Distinguisher zeroH0Params7 D0 ι7 w₁.sig.A) 0)
      ((sigmaProtocol zeroH0Params7 D0 ι7).interactiveHVZKSimGame
        (bbsSDSimComp zeroH0Params7 D0 ι7) stmt7D0
        (bbsSDZeroH0Distinguisher zeroH0Params7 D0 ι7 w₁.sig.A) 0)) := by
  let ι7 := Function.Embedding.refl (ZMod 7)
  let w₁ : Witness (ZMod 7) 7 2 := ⟨signVal zeroH0Params7 3 ![2, 5] 2 1, ![2, 5]⟩
  let w₂ : Witness (ZMod 7) 7 2 := ⟨signVal zeroH0Params7 3 ![2, 6] 2 1, ![2, 6]⟩
  have hAne : w₁.sig.A ≠ w₂.sig.A := by decide +kernel
  refine ⟨not_bbsSD_unlinkable_of_h0_eq_zero zeroH0Params7 D0 ι7 rfl stmt7D0 w₁ w₂ hAne
      (n₀ := 0) (res₀ := ()) trivial (by norm_num), ?_⟩
  have hinv := advantage_bbsSDZeroH0Distinguisher_hvzk_eq zeroH0Params7 D0 ι7 rfl stmt7D0 w₁ 0
  have hnum : (6 / 7 : ℝ≥0) ≤ 1 - (Fintype.card (ZMod 7) : ℝ≥0)⁻¹ := by
    rw [ZMod.card, Nat.cast_ofNat, show (1 : ℝ≥0) = 6 / 7 + (7 : ℝ≥0)⁻¹ by norm_num,
      add_tsub_cancel_right]
  exact hnum.trans_eq hinv.symm

private def paramsFake (p : ℕ) : Params (ZMod p) (ZMod p × ZMod p) (ZMod p × ZMod p) p 2 :=
  ⟨1, 0, ![0, 0], (1, 0), LinearMap.lsmul (ZMod p) (ZMod p × ZMod p)⟩

private def stmtFalse (p : ℕ) : Statement (ZMod p × ZMod p) p D0 :=
  ⟨(0, 1), fun _ => 0⟩

example :
    let ι1 : Unit ↪ ZMod 7 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
    Game.succProbability ((sigmaProtocol (paramsFake 7) D0 ι1).soundGame (stmtFalse 7)
      (bbsSDSingleChallengeProver (paramsFake 7) D0 ι1 (stmtFalse 7) ()) 0) = 1 ∧
    ¬ Game.SuccWithin ((sigmaProtocol (paramsFake 7) D0 ι1).soundGame (stmtFalse 7))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let ι1 : Unit ↪ ZMod 7 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hcard : Fintype.card Unit = 1 := Fintype.card_unit
  exact ⟨succProbability_bbsSD_soundGame_singleChallenge_eq_one (paramsFake 7) D0 ι1
      (stmtFalse 7) () hcard 0,
    not_bbsSD_soundGame_succWithin_of_fixed (paramsFake 7) D0 ι1 (stmtFalse 7) () hcard
      (n₀ := 0) (r₀ := ()) trivial (by norm_num)⟩

example :
    let valid7 : Witness (ZMod 7) 7 2 → Statement (ZMod 7) 7 D0 → Bool :=
      fun w s => decide (SelectiveDisclosure.Rel params7 D0 w s)
    let ι7 := Function.Embedding.refl (ZMod 7)
    Game.IndistinguishableWithin
      (fun dist n => (sigmaProtocol params7 D0 ι7).fiatShamirNIZKRealGame valid7 (dist n))
      (fun dist n => fiatShamirNIZKSimGame (simulate params7 D0 ι7) valid7 (dist n))
      (WithinNIZKCalls (fun _ => Witness (ZMod 7) 7 2) (fun _ => Statement (ZMod 7) 7 D0)
        (fun _ => Commitment (ZMod 7) (ZMod 7)) (fun _ => ZMod 7) (fun _ => Response 7 D0))
      (fun _ res => nizkZKError res.1 res.2 (7 : ℝ≥0)⁻¹) :=
  bbsSD_nizk_zk_withinQueries (fun _ => params7) (fun _ => D0)
    (fun _ => Function.Embedding.refl (ZMod 7)) (fun _ => ZMod.card 7) (fun _ => by decide)
    (fun _ w s => decide (SelectiveDisclosure.Rel params7 D0 w s))
    (fun _ _ _ h => of_decide_eq_true h)

example {q : ℕ → ℕ} [∀ n, Fact (Nat.Prime (q n))]
    (C : ℕ → Type) [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]
    (ι : ∀ n, C n ↪ ZMod (q n)) (hq : Negligible fun n => (q n : ℝ≥0)⁻¹) :
    let paramsZ : ∀ n, Params (ZMod (q n)) (ZMod (q n)) (ZMod (q n)) (q n) 2 :=
      fun n => ⟨1, 1, ![0, 0], 1, LinearMap.mul (ZMod (q n)) (ZMod (q n))⟩
    let validZ : ∀ n, Witness (ZMod (q n)) (q n) 2 → Statement (ZMod (q n)) (q n) D0 → Bool :=
      fun n w s => decide (SelectiveDisclosure.Rel (paramsZ n) D0 w s)
    Game.Indistinguishable
      (fun dist n => (sigmaProtocol (paramsZ n) D0 (ι n)).fiatShamirNIZKRealGame (validZ n)
        (dist n))
      (fun dist n => fiatShamirNIZKSimGame (simulate (paramsZ n) D0 (ι n)) (validZ n) (dist n))
      fun dist => ∃ Qp Qro : ℕ → ℕ, PolynomiallyBounded Qp ∧ PolynomiallyBounded Qro ∧
        ∀ n, WithinNIZKCalls (fun m => Witness (ZMod (q m)) (q m) 2)
          (fun m => Statement (ZMod (q m)) (q m) D0)
          (fun m => Commitment (ZMod (q m)) (ZMod (q m))) C (fun m => Response (q m) D0)
          n (Qp n, Qro n) dist :=
  bbsSD_nizk_zk_queryBounded
    (fun n => ⟨1, 1, ![0, 0], 1, LinearMap.mul (ZMod (q n)) (ZMod (q n))⟩)
    (fun _ => D0) ι (fun n => ZMod.card (q n)) (fun _ => one_ne_zero)
    (fun n w s => decide (SelectiveDisclosure.Rel
      ⟨1, 1, ![0, 0], 1, LinearMap.mul (ZMod (q n)) (ZMod (q n))⟩ D0 w s))
    (fun _ _ _ h => of_decide_eq_true h) hq

end ConcreteExamples

end CslibFrontierTests.Crypto.BBSPlusSelectiveDisclosure

end BBSPlusSelectiveDisclosureSection

/-! ## BBSPlusSig.Credential -/

section BBSPlusCredentialSection

namespace CslibFrontierTests.Crypto.BBSPlusCredential

open Cslib Cslib.Crypto Cslib.Crypto.BBSPlusSig Cslib.Crypto.BBSPlusSig.SelectiveDisclosure
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability
open CslibFrontierTests.Crypto.BBSPlusSig CslibFrontierTests.Crypto.Pairing
open CslibFrontierTests.Crypto.PrimeFieldGroups Turing.MultiTapeTM
open scoped NNReal ENNReal

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Multi-presentation unlinkability (`k = 2`, distinct per-presentation disclosed subsets
`D 0 = {0}` and `D 1 = ∅`, `params7.h₀ = 3 ≠ 0`) contrasted with exact advantage-`1` linkability
attacks under both unblinded (`r₂ = 0`) and reused uniform random blinding (`r₂ ← ZMod 7`). -/
example :
    let ι7 := Function.Embedding.refl (ZMod 7)
    let D : Fin 2 → Finset (Fin 2) := ![{0}, ∅]
    let stmt : ∀ j : Fin 2, Statement (ZMod 7) 7 (D j) :=
      fun _ => ⟨pk7, fun i => (![2, 5] : Fin 2 → ZMod 7) i.val⟩
    let w₀ : Witness (ZMod 7) 7 2 := ⟨signVal params7 3 ![2, 5] 2 1, ![2, 5]⟩
    let w₁ : Witness (ZMod 7) 7 2 := ⟨signVal params7 3 ![2, 6] 5 4, ![2, 6]⟩
    w₀.sig.A ≠ w₁.sig.A ∧
      Game.IndistinguishableWithin
        (bbsCredStaticHVMultiUnlinkGame params7 D ι7 stmt ![w₀, w₀])
        (bbsCredStaticHVMultiUnlinkGame params7 D ι7 stmt ![w₀, w₁])
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.advantage
        (bbsCredStaticHVSharedBlindingMultiGame params7 D ι7 stmt ![w₀, w₀] (PMF.pure 0)
          (bbsCredLinkDistinguisher params7 D ι7 0 1) 0)
        (bbsCredStaticHVSharedBlindingMultiGame params7 D ι7 stmt ![w₀, w₁] (PMF.pure 0)
          (bbsCredLinkDistinguisher params7 D ι7 0 1) 0) = 1 ∧
      Game.advantage
        (bbsCredStaticHVSharedBlindingMultiGame params7 D ι7 stmt ![w₀, w₀]
          (PMF.uniformOfFintype (ZMod 7)) (bbsCredLinkDistinguisher params7 D ι7 0 1) 0)
        (bbsCredStaticHVSharedBlindingMultiGame params7 D ι7 stmt ![w₀, w₁]
          (PMF.uniformOfFintype (ZMod 7)) (bbsCredLinkDistinguisher params7 D ι7 0 1) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (bbsCredStaticHVSharedBlindingMultiGame params7 D ι7 stmt ![w₀, w₀]
          (PMF.uniformOfFintype (ZMod 7)))
        (bbsCredStaticHVSharedBlindingMultiGame params7 D ι7 stmt ![w₀, w₁]
          (PMF.uniformOfFintype (ZMod 7)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro ι7 D stmt w₀ w₁
  have hAne : w₀.sig.A ≠ w₁.sig.A := by decide +kernel
  have hrel₀ : ∀ j : Fin 2, Rel params7 (D j) ((![w₀, w₀] : Fin 2 → _) j) (stmt j) := fun j => by
    fin_cases j <;> decide +kernel
  have hrel₁ : ∀ j : Fin 2, Rel params7 (D j) ((![w₀, w₁] : Fin 2 → _) j) (stmt j) := fun j => by
    fin_cases j <;> decide +kernel
  exact ⟨hAne,
    bbsCredStaticHVMultiUnlinkability params7 D ι7 (ZMod.card 7) (by decide) stmt ![w₀, w₀]
      ![w₀, w₁] hrel₀ hrel₁ _,
    advantage_bbsCredLinkDistinguisher_sharedBlinding_eq_one params7 D ι7 stmt ![w₀, w₀] ![w₀, w₁]
      (PMF.pure 0) 0 1 rfl hAne 0,
    advantage_bbsCredLinkDistinguisher_sharedBlinding_eq_one params7 D ι7 stmt ![w₀, w₀] ![w₀, w₁]
      (PMF.uniformOfFintype (ZMod 7)) 0 1 rfl hAne 0,
    not_bbsCredStaticHVSharedBlinding_unlinkable params7 D ι7 stmt ![w₀, w₀] ![w₀, w₁]
      (PMF.uniformOfFintype (ZMod 7)) 0 1 rfl hAne (n₀ := 0) (res₀ := ()) trivial (by norm_num)⟩

private abbrev credTestG₀ : ZMod 7 := 1
private abbrev credTestH₀ : ZMod 7 := 3
private abbrev credTestH : Fin 2 → ZMod 7 := ![2, 5]
private abbrev credTestPK : ZMod 7 := (3 : ZMod 7) • biDecodablePrimePairing.G₁.generator d7
private abbrev credTestD : Finset (Fin 2) := {0}
private abbrev credTestMsg : Fin 2 → ZMod 7 := ![2, 5]

private def credTestPKWord : List Bool :=
  encPKPayloadWord ⟨⟨biDecodablePrimePairing.G₀.encode d7 credTestG₀,
    biDecodablePrimePairing.G₀.encode d7 credTestH₀,
    List.ofFn fun i => biDecodablePrimePairing.G₀.encode d7 (credTestH i)⟩,
    biDecodablePrimePairing.G₁.encode d7 credTestPK⟩

/-- Concrete word-level selective-disclosure verification, freshness, and extraction checks on
`biDecodablePrimePairing` at `d7` (`q = 7`, `r = 2`). -/
example :
    let params := toBBSParams biDecodablePrimePairing.toPairingGroupFamily d7 2
      credTestG₀ credTestH₀ credTestH
    let sig : Sig (ZMod 7) 7 := signVal params 3 credTestMsg 2 1
    let w : Witness (ZMod 7) 7 2 := ⟨sig, credTestMsg⟩
    let disclosed : ↥credTestD → ZMod 7 := fun i => credTestMsg i.val
    let r₂ : ZMod 7 := 4
    let ρ : Response 7 credTestD := ⟨1, 2, 3, fun _ => 5⟩
    let blindedA : ZMod 7 := sig.A + r₂ • credTestH₀
    let comm : Commitment (ZMod 7) (ZMod 7) :=
      ⟨blindedA, linearMap params credTestPK credTestD blindedA ρ⟩
    let z₁ : Response 7 credTestD := ρ + (1 : ZMod 7) • witnessToResponse credTestD w r₂
    let z₂ : Response 7 credTestD := ρ + (4 : ZMod 7) • witnessToResponse credTestD w r₂
    let commW := encodeCredCommitment biDecodablePrimePairing.toPairingGroupFamily d7 comm
    let z₁W := encodeCredResponse credTestD z₁
    let z₂W := encodeCredResponse credTestD z₂
    let forg : CredTwoTranscriptForgeryWord :=
      ⟨finsetToMask credTestD, encodeDisclosedNats credTestD disclosed, commW, 1, z₁W, 4, z₂W⟩
    let qFresh := [encodeMsgVector (q := 7) ![4, 5]]
    let qMatch := [encodeMsgVector (q := 7) ![2, 6]]
    bbsCredPairingCheck biDecodablePrimePairing.toPairingGroupFamily d7 2 credTestPKWord
        forg.disclosedNats commW 1 z₁W = true ∧
      bbsCredVerifyTranscript biDecodablePrimePairing d7 2 credTestPKWord forg.mask
        forg.disclosedNats commW 1 z₁W = true ∧
      bbsCredVerifyTranscript biDecodablePrimePairing d7 2 credTestPKWord forg.mask
        forg.disclosedNats commW 4 z₂W = true ∧
      maskToFinset 2 forg.mask = credTestD ∧
      bbsCredTwoTranscriptUnforgeWin biDecodablePrimePairing d7 2 credTestPKWord forg qFresh =
        true ∧
      bbsCredTwoTranscriptUnforgeWin biDecodablePrimePairing d7 2 credTestPKWord forg qMatch =
        false ∧
      bbsCredFresh 2 [false, false] [0, 0] qFresh = false ∧
      bbsCredFresh 2 [false, false] [0, 0] [] = true ∧
      bbsCredExtractWord biDecodablePrimePairing.toPairingGroupFamily d7 2 credTestPKWord forg =
        (encodeMsgVector credTestMsg,
          encSigPayloadWord ⟨biDecodablePrimePairing.G₀.encode d7 sig.A, sig.e.val, sig.s.val⟩) ∧
      bbsVectorVerify biDecodablePrimePairing d7 2 credTestPKWord
        (bbsCredExtractWord biDecodablePrimePairing.toPairingGroupFamily d7 2
          credTestPKWord forg).1
        (bbsCredExtractWord biDecodablePrimePairing.toPairingGroupFamily d7 2
          credTestPKWord forg).2 = true := by
  intro params sig w disclosed r₂ ρ blindedA comm z₁ z₂ commW z₁W z₂W forg qFresh qMatch
  have hpkNe : credTestPK ≠ 0 := by decide
  have hp1 : bbsCredPairingCheck biDecodablePrimePairing.toPairingGroupFamily d7 2 credTestPKWord
      forg.disclosedNats commW 1 z₁W = true :=
    (bbsCredPairingCheck_encode_iff biDecodablePrimePairing.toPairingGroupFamily d7 2 credTestG₀
      credTestH₀ credTestH credTestPK credTestD disclosed comm (1 : ZMod 7) z₁).mpr
      (by decide +kernel)
  have hv1 : bbsCredVerifyTranscript biDecodablePrimePairing d7 2 credTestPKWord forg.mask
      forg.disclosedNats commW 1 z₁W = true := by
    refine (bbsCredVerifyTranscript_encode_iff biDecodablePrimePairing d7 2 credTestG₀ credTestH₀
      credTestH credTestPK credTestD disclosed comm (1 : ZMod 7) z₁).mpr ⟨hpkNe, ?_⟩
    simp only [Accepts, sigmaProtocol, decide_eq_true_eq]
    decide +kernel
  have hv2 : bbsCredVerifyTranscript biDecodablePrimePairing d7 2 credTestPKWord forg.mask
      forg.disclosedNats commW 4 z₂W = true := by
    refine (bbsCredVerifyTranscript_encode_iff biDecodablePrimePairing d7 2 credTestG₀ credTestH₀
      credTestH credTestPK credTestD disclosed comm (4 : ZMod 7) z₂).mpr ⟨hpkNe, ?_⟩
    simp only [Accepts, sigmaProtocol, decide_eq_true_eq]
    decide +kernel
  have hextrEq : extract params credTestD (Function.Embedding.refl _) ⟨credTestPK, disclosed⟩ comm
      (1 : ZMod 7) z₁ (4 : ZMod 7) z₂ = w := by decide +kernel
  have hextr : bbsCredExtractWord biDecodablePrimePairing.toPairingGroupFamily d7 2 credTestPKWord
      forg = (encodeMsgVector credTestMsg,
        encSigPayloadWord ⟨biDecodablePrimePairing.G₀.encode d7 sig.A, sig.e.val, sig.s.val⟩) := by
    have h := bbsCredExtractWord_encode biDecodablePrimePairing.toPairingGroupFamily d7 2 credTestG₀
      credTestH₀ credTestH credTestPK credTestD disclosed comm (by decide : (1 : ZMod 7) ≠ 4) z₁ z₂
    rw [hextrEq] at h
    exact h
  have hvecV : bbsVectorVerify biDecodablePrimePairing d7 2 credTestPKWord
      (encodeMsgVector credTestMsg) (encSigPayloadWord ⟨biDecodablePrimePairing.G₀.encode d7 sig.A,
        sig.e.val, sig.s.val⟩) = true :=
    (bbsVectorVerify_encode_iff biDecodablePrimePairing d7 2 credTestG₀ credTestH₀ credTestH
      credTestPK credTestMsg sig).mpr ⟨hpkNe, verify_signVal params 3 credTestMsg 2 1 (by decide)⟩
  refine ⟨hp1, hv1, hv2, maskToFinset_finsetToMask credTestD, ?_, ?_, ?_, rfl, hextr, ?_⟩
  · have hfr : bbsCredFresh 2 forg.mask forg.disclosedNats qFresh = true := by
      simp only [bbsCredFresh, qFresh, List.all_cons, List.all_nil, Bool.and_true]
      rw [encodeMsgVector, natListDecoder.decode_enc]
      decide
    simp only [bbsCredTwoTranscriptUnforgeWin, hfr, Bool.and_true]
    rw [show forg.c₁Nat = 1 from rfl, show forg.c₂Nat = 4 from rfl,
      show forg.comm = commW from rfl, show forg.z₁ = z₁W from rfl,
      show forg.z₂ = z₂W from rfl, hv1, hv2]
    rfl
  · have hfr : bbsCredFresh 2 forg.mask forg.disclosedNats qMatch = false := by
      simp only [bbsCredFresh, qMatch, List.all_cons, List.all_nil, Bool.and_true]
      rw [encodeMsgVector, natListDecoder.decode_enc]
      decide
    simp [bbsCredTwoTranscriptUnforgeWin, hfr]
  · simp only [bbsCredFresh, qFresh, List.all_cons, List.all_nil, Bool.and_true]
    rw [encodeMsgVector, natListDecoder.decode_enc]
    decide
  · rw [hextr]
    exact hvecV

/-- Negative boundary checks for word-level selective-disclosure verification on
`biDecodablePrimePairing` at `d7`: tampered `GT` commitment, nonzero undisclosed slot,
non-canonical `G₀` word, and out-of-range challenge `≥ q` are all rejected. -/
example :
    let params := toBBSParams biDecodablePrimePairing.toPairingGroupFamily d7 2
      credTestG₀ credTestH₀ credTestH
    let sig : Sig (ZMod 7) 7 := signVal params 3 credTestMsg 2 1
    let w : Witness (ZMod 7) 7 2 := ⟨sig, credTestMsg⟩
    let disclosed : ↥credTestD → ZMod 7 := fun i => credTestMsg i.val
    let r₂ : ZMod 7 := 4
    let ρ : Response 7 credTestD := ⟨1, 2, 3, fun _ => 5⟩
    let blindedA : ZMod 7 := sig.A + r₂ • credTestH₀
    let comm : Commitment (ZMod 7) (ZMod 7) :=
      ⟨blindedA, linearMap params credTestPK credTestD blindedA ρ⟩
    let z₁ : Response 7 credTestD := ρ + (1 : ZMod 7) • witnessToResponse credTestD w r₂
    let commW := encodeCredCommitment biDecodablePrimePairing.toPairingGroupFamily d7 comm
    let z₁W := encodeCredResponse credTestD z₁
    let mask := finsetToMask credTestD
    let discNats := encodeDisclosedNats credTestD disclosed
    bbsCredVerifyTranscript biDecodablePrimePairing d7 2 credTestPKWord mask discNats
        ⟨commW.blindedAWord, biDecodablePrimePairing.GT.encode d7 (comm.comm + 1)⟩ 1 z₁W = false ∧
      bbsCredVerifyTranscript biDecodablePrimePairing d7 2 credTestPKWord mask [2, 1]
        commW 1 z₁W = false ∧
      bbsCredVerifyTranscript biDecodablePrimePairing d7 2 credTestPKWord mask discNats
        ⟨(7 : ℕ).bits, commW.commWord⟩ 1 z₁W = false ∧
      bbsCredVerifyTranscript biDecodablePrimePairing d7 2 credTestPKWord mask discNats
        commW 7 z₁W = false := by
  intro params sig w disclosed r₂ ρ blindedA comm z₁ commW z₁W mask discNats
  have hpkNe : credTestPK ≠ 0 := by decide
  have hv1 : bbsCredVerifyTranscript biDecodablePrimePairing d7 2 credTestPKWord mask discNats
      commW 1 z₁W = true := by
    refine (bbsCredVerifyTranscript_encode_iff biDecodablePrimePairing d7 2 credTestG₀ credTestH₀
      credTestH credTestPK credTestD disclosed comm (1 : ZMod 7) z₁).mpr ⟨hpkNe, ?_⟩
    simp only [Accepts, sigmaProtocol, decide_eq_true_eq]
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Bool.eq_false_iff.mpr fun htrue => ?_
    have h1 := ((bbsCredVerifyTranscript_encode_iff biDecodablePrimePairing d7 2 credTestG₀
      credTestH₀ credTestH credTestPK credTestD disclosed comm (1 : ZMod 7) z₁).mp hv1).2
    have h2 := ((bbsCredVerifyTranscript_encode_iff biDecodablePrimePairing d7 2 credTestG₀
      credTestH₀ credTestH credTestPK credTestD disclosed ⟨blindedA, comm.comm + 1⟩
      (1 : ZMod 7) z₁).mp htrue).2
    simp only [Accepts, sigmaProtocol, decide_eq_true_eq] at h1 h2
    have heq := add_right_cancel (h1.symm.trans h2)
    simp at heq
  · simp only [bbsCredVerifyTranscript, bbsCredTranscriptWellFormed, credTestPKWord,
      pkPayloadDecoder.decode_enc]
    simp [mask, finsetToMask, maskedZeroCheck]
  · have hno : biDecodablePrimePairing.isElem₀ (d7, (7 : ℕ).bits) = false := by
      change (primeDecode d7 (7 : ℕ).bits).isSome = false
      decide
    simp only [bbsCredVerifyTranscript, bbsCredTranscriptWellFormed, credTestPKWord,
      pkPayloadDecoder.decode_enc]
    simp [hno]
  · simp only [bbsCredVerifyTranscript, bbsCredTranscriptWellFormed, credTestPKWord,
      pkPayloadDecoder.decode_enc]
    simp [biDecodablePrimePairing, BiDecodablePairingGroupFamily.ofDecodable,
      primeDecodablePairing, d7]

private def zmod7CredForgerFromInput (inp : List Bool) : CredTwoTranscriptForgeryWord :=
  match pkPayloadDecoder.decode (dropDelimited inp) with
  | none => ⟨[], [], ⟨[], []⟩, 0, ⟨0, 0, 0, []⟩, 1, ⟨0, 0, 0, []⟩⟩
  | some pk =>
    let eNat := (7 + 1 - ofBits pk.xWord % 7) % 7
    ⟨[true, false], [0, 0], ⟨pk.triple.g₀Word, []⟩,
     0, ⟨0, 0, 0, [0, 0]⟩, 1, ⟨eNat, 0, 0, [0, 0]⟩⟩

/-- Concrete adaptive `1`-query DLog two-transcript credential forger on `zmod7BiDecodablePairing`
(`q = 7`, `r = 2`): queries the credential-issuance oracle on `![1, 1]`, reads `x` from `pkWord`,
and emits two accepting selective-disclosure transcripts (`c₁ = 0`, `c₂ = 1`) disclosing attribute
`0 = 0` for the fresh credential on `![0, 0]`. -/
private def zmod7RealCredForger : CredTwoTranscriptForger := fun _ inp => do
  let _ ← List.take 1 <$> ProbOracleComp.query ((), encodeMsgVector (q := 7) ![1, 1])
  return zmod7CredForgerFromInput inp

private theorem isOraclePPT_zmod7RealCredForger :
    IsOraclePPT encCredTwoTranscriptForgeryWord zmod7RealCredForger := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun _ : ℕ × List Bool =>
        List.take 1 <$> ProbOracleComp.query ((), encodeMsgVector (q := 7) ![1, 1])) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 1)
  have hfrom : ComputableInPolyTime zmod7CredForgerFromInput encBits
      encCredTwoTranscriptForgeryWord := by
    have _ := Internal.DecoderWords.dropDelimited_degree.computableInPolyTime
    have _ := pkPayloadDecoder.computable
    have _ := Decoder.nat.computableInPolyTime
    realize_ppt [zmod7CredForgerFromInput]
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => zmod7CredForgerFromInput (Prod.snd (Prod.fst p)))
      (encProd (encProd encUnary encBits) encBits) encCredTwoTranscriptForgeryWord :=
    hfrom.comp ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _))
  exact (hq.bind_with hpost.isPPTOn.isOraclePPTOn).isOraclePPT

private theorem bbsCredTwoTranscriptUnforgeWin_zmod7RealCredForger (g₀ h₀ : ZMod 7)
    (h : Fin 2 → ZMod 7) (x : ZMod 7) (hx : x ≠ 0) :
    let pkWord := encPKPayloadWord ⟨⟨zmod7BiDecodablePairing.G₀.encode () g₀,
      zmod7BiDecodablePairing.G₀.encode () h₀,
      List.ofFn fun i => zmod7BiDecodablePairing.G₀.encode () (h i)⟩,
      zmod7BiDecodablePairing.G₁.encode () (x • zmod7BiDecodablePairing.G₁.generator ())⟩
    let eNat := (7 + 1 - ofBits (zmod7BiDecodablePairing.G₁.encode ()
      (x • zmod7BiDecodablePairing.G₁.generator ())) % 7) % 7
    let forg : CredTwoTranscriptForgeryWord :=
      ⟨[true, false], [0, 0], ⟨zmod7BiDecodablePairing.G₀.encode () g₀, []⟩,
       0, ⟨0, 0, 0, [0, 0]⟩, 1, ⟨eNat, 0, 0, [0, 0]⟩⟩
    bbsCredTwoTranscriptUnforgeWin zmod7BiDecodablePairing () 2 pkWord forg
      [encodeMsgVector (q := 7) ![1, 1]] = true := by
  intro pkWord eNat forg
  let D : Finset (Fin 2) := {0}
  let params := toBBSParams zmod7BiDecodablePairing.toPairingGroupFamily () 2 g₀ h₀ h
  let pk₁ := x • zmod7BiDecodablePairing.G₁.generator ()
  have hpkNe : pk₁ ≠ 0 := fun h0 =>
    hx (zmod7BiDecodablePairing.G₁.toFamily.smul_generator_injective ()
      (by simpa only [zero_smul] using h0))
  let disclosed : ↥D → ZMod 7 := fun _ => 0
  let comm : Commitment (ZMod 7) (ZMod 7) := ⟨g₀, 0⟩
  let u₀ : Response 7 D := 0
  let u₁ : Response 7 D := ⟨1 - x, 0, 0, 0⟩
  have hmask : ([true, false] : List Bool) = finsetToMask D := by decide
  have hdisc : ([0, 0] : List ℕ) = encodeDisclosedNats D disclosed := by decide
  have hcomm : CredCommitmentWord.mk (zmod7BiDecodablePairing.G₀.encode () g₀) [] =
      encodeCredCommitment zmod7BiDecodablePairing.toPairingGroupFamily () comm := rfl
  have hz₀ : CredResponseWord.mk 0 0 0 [0, 0] = encodeCredResponse D u₀ := by
    simp [encodeCredResponse, u₀, D]
  have heVal : eNat = (1 - x).val := by
    have hxBits : ofBits (zmod7BiDecodablePairing.G₁.encode () pk₁) = x.val := by
      simp [pk₁, ofBits_bits]
    have hlt : x.val < 7 := ZMod.val_lt x
    have hcast : (eNat : ZMod 7) = 1 - x := by
      dsimp only [eNat]
      rw [hxBits, Nat.mod_eq_of_lt hlt, ZMod.natCast_mod, Nat.cast_sub (by omega)]
      simp only [Nat.reduceAdd, Nat.cast_ofNat, ZMod.natCast_val, ZMod.cast_id', id_eq,
        sub_left_inj]
      decide
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hz₁ : CredResponseWord.mk eNat 0 0 [0, 0] = encodeCredResponse D u₁ := by
    rw [heVal]
    simp [encodeCredResponse, u₁, D]
  have hv0 : bbsCredVerifyTranscript zmod7BiDecodablePairing () 2 pkWord forg.mask
      forg.disclosedNats forg.comm forg.c₁Nat forg.z₁ = true := by
    dsimp only [forg]
    rw [hz₀, hmask, hdisc, hcomm]
    refine (bbsCredVerifyTranscript_encode_iff zmod7BiDecodablePairing () 2 g₀ h₀ h pk₁ D disclosed
      comm (0 : ZMod 7) u₀).mpr ⟨hpkNe, ?_⟩
    simp only [Accepts, sigmaProtocol, decide_eq_true_eq, u₀, comm, map_zero,
      Function.Embedding.refl_apply, zero_smul, add_zero]
  have hv1 : bbsCredVerifyTranscript zmod7BiDecodablePairing () 2 pkWord forg.mask
      forg.disclosedNats forg.comm forg.c₂Nat forg.z₂ = true := by
    dsimp only [forg]
    rw [hz₁, hmask, hdisc, hcomm]
    refine (bbsCredVerifyTranscript_encode_iff zmod7BiDecodablePairing () 2 g₀ h₀ h pk₁ D disclosed
      comm (1 : ZMod 7) u₁).mpr ⟨hpkNe, ?_⟩
    simp only [Accepts, sigmaProtocol, decide_eq_true_eq, Function.Embedding.refl_apply, one_smul,
      comm, zero_add]
    refine (linearMap_eq_target_iff params D ⟨pk₁, disclosed⟩ g₀ u₁).mpr ?_
    dsimp only [Verify, msgCommit, params, toBBSParams, pk₁, u₁]
    have hmsg : assembleMsg D disclosed 0 = fun _ => (0 : ZMod 7) := by
      funext i
      by_cases hi : i ∈ D <;> simp [assembleMsg, disclosed, hi]
    rw [hmsg]
    simp only [zero_mul, zero_smul, sub_zero, Finset.sum_const_zero, add_zero, ← add_smul,
      add_sub_cancel, one_smul]
  have hfr : bbsCredFresh 2 forg.mask forg.disclosedNats
      [encodeMsgVector (q := 7) ![1, 1]] = true := by
    simp only [bbsCredFresh, List.all_cons, List.all_nil, Bool.and_true]
    rw [encodeMsgVector, natListDecoder.decode_enc]
    dsimp only [forg]
    decide
  simp only [bbsCredTwoTranscriptUnforgeWin, hfr, hv0, hv1, Bool.and_true]
  rfl

/-- Non-vacuity and pairing-check separation witnesses:
1. Pairing-dropped game `bbsCredTwoTranscriptUnforgeNoPairingGame` is broken with exact
   probability `1` by `bbsCredNoPairingForger 2` (and fails asymptotic unforgeability).
2. The real game `bbsCredTwoTranscriptUnforgeFixed` (with full pairing verification and adaptive
   query logging) is non-vacuous: `zmod7RealCredForger` is `IsOraclePPT` and wins with exact
   probability `1` on `zmod7BiDecodablePairing`, forcing `bbsCredForgerToVectorForger` to win
   `bbsVectorEufCmaFixed` with exact probability `1` via
   `bbsCredTwoTranscriptUnforgeFixed_mass_le`. -/
example (n : ℕ) :
    Game.succProbability (bbsCredTwoTranscriptUnforgeNoPairingGame biDecodablePrimePairing
      (fun _ => PMF.pure d7) 2 (bbsCredNoPairingForger 2) n) = 1 ∧
    (¬ ∀ A : CredTwoTranscriptForger, IsOraclePPT encCredTwoTranscriptForgeryWord A →
      Negligible fun k =>
        Game.succProbability
          (bbsCredTwoTranscriptUnforgeNoPairingGame biDecodablePrimePairing
            (fun _ => PMF.pure d7) 2 A k)) ∧
    IsOraclePPT encCredTwoTranscriptForgeryWord zmod7RealCredForger ∧
    Game.succProbability
      (bbsCredTwoTranscriptUnforgeFixed zmod7BiDecodablePairing () 2 zmod7RealCredForger n) = 1 ∧
    Game.succProbability (bbsVectorEufCmaFixed zmod7BiDecodablePairing () 2
      (bbsCredForgerToVectorForger zmod7BiDecodablePairing.toPairingGroupFamily 2
        zmod7RealCredForger) n) = 1 := by
  have hrealPure : bbsCredTwoTranscriptUnforgeFixed zmod7BiDecodablePairing () 2
      zmod7RealCredForger n = PMF.pure true := by
    dsimp only [bbsCredTwoTranscriptUnforgeFixed]
    rw [bbsVectorKeyGen_eval_eq, PMF.bind_map]
    refine (congrArg (PMF.bind _) (funext fun zs => ?_)).trans (PMF.bind_const _ _)
    dsimp only [Function.comp_def, zmod7RealCredForger]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    have his : isMsgVector 7 2 (encodeMsgVector (q := 7) ![1, 1]) = true := by
      rw [isMsgVector_eq_isSome_decodeMsgVector, decodeMsgVector_encode]; rfl
    simp only [SignatureScheme.signingOracleOn, his, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map,
      ProbOracleComp.runWith_pure, zmod7CredForgerFromInput, dropDelimited_encProd_encBits,
      pkPayloadDecoder.decode_enc]
    refine (congrArg (PMF.bind _) (funext fun _ => ?_)).trans (PMF.bind_const _ _)
    let x : ZMod 7 := if (zs 2 : ZMod 7) = 0 then 1 else (zs 2 : ZMod 7)
    have hx : x ≠ 0 := by
      dsimp only [x]
      split_ifs with h0
      · decide
      · exact h0
    exact congrArg PMF.pure (bbsCredTwoTranscriptUnforgeWin_zmod7RealCredForger
      ((zs 0 : ZMod 7) • zmod7BiDecodablePairing.G₀.generator ())
      ((zs 1 : ZMod 7) • zmod7BiDecodablePairing.G₀.generator ())
      (fun i : Fin 2 => (zs ⟨i.val + 3, by omega⟩ : ZMod 7) •
        zmod7BiDecodablePairing.G₀.generator ())
      x hx)
  have hreal1 : Game.succProbability
      (bbsCredTwoTranscriptUnforgeFixed zmod7BiDecodablePairing () 2 zmod7RealCredForger n) =
        1 := by
    simp [hrealPure, Game.succProbability]
  have hvec1 : Game.succProbability (bbsVectorEufCmaFixed zmod7BiDecodablePairing () 2
      (bbsCredForgerToVectorForger zmod7BiDecodablePairing.toPairingGroupFamily 2
        zmod7RealCredForger) n) = 1 := by
    refine le_antisymm (Game.succProbability_le_one _) ?_
    rw [← hreal1]
    exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
      (bbsCredTwoTranscriptUnforgeFixed_mass_le zmod7BiDecodablePairing () 2 zmod7RealCredForger n)
  exact ⟨succProbability_bbsCredTwoTranscriptUnforgeNoPairingGame_eq_one biDecodablePrimePairing
      (fun _ => PMF.pure d7) 2 n,
    not_bbsCredTwoTranscriptUnforgeNoPairing_negligible biDecodablePrimePairing
      (fun _ => PMF.pure d7) 2,
    isOraclePPT_zmod7RealCredForger, hreal1, hvec1⟩

/-! ### Cofactor-2 `G₁` subgroup and non-identity key validation regressions -/

/-- Positive and negative `G₁` subgroup and non-identity regressions on `cofactor2PairingFamily`
for every odd prime `q > 2`:
1. Honest non-identity public keys pass `bbsVectorVerify` for honest `signVal`.
2. Non-subgroup torsion keys (`cofactor2TorsionWord d`, `≠ encode₁ d 0`), non-subgroup shifted keys
   (`cofactor2ShiftedWord d x`), and the canonical identity key (`encode₁ d 0`) are unconditionally
   rejected by `bbsVectorVerify`, `bbsCredTranscriptWellFormed`, `bbsCredVerifyTranscript`, and
   `bbsCredTwoTranscriptUnforgeWin`. -/
example (d : Cofactor2OddPrime) (r : ℕ) (g₀ h₀ : ZMod d.val) (h : Fin r → ZMod d.val)
    (x : ZMod d.val) (hx : x ≠ 0) (m : Fin r → ZMod d.val) (e s : ZMod d.val)
    (hxe : x + e ≠ 0) (triple : GroupTripleWord) (msgWord sigWord : List Bool)
    (mask : List Bool) (disclosedNats : List ℕ) (comm : CredCommitmentWord)
    (cNat : ℕ) (z : CredResponseWord) (forg : CredTwoTranscriptForgeryWord)
    (queried : List (List Bool)) :
    let params := toBBSParams cofactor2PairingFamily.toPairingGroupFamily d r g₀ h₀ h
    let pkHonest := encPKPayloadWord ⟨⟨cofactor2PairingFamily.G₀.encode d g₀,
      cofactor2PairingFamily.G₀.encode d h₀,
      List.ofFn fun i => cofactor2PairingFamily.G₀.encode d (h i)⟩,
      cofactor2PairingFamily.G₁.encode d (x • cofactor2PairingFamily.G₁.generator d)⟩
    let sig := signVal params x m e s
    let pkTwist := encPKPayloadWord ⟨triple, cofactor2TorsionWord d⟩
    let pkShift := encPKPayloadWord ⟨triple, cofactor2ShiftedWord d x⟩
    let pkZero := encPKPayloadWord ⟨triple, cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val)⟩
    bbsVectorVerify cofactor2PairingFamily d r pkHonest (encodeMsgVector m)
        (encSigPayloadWord ⟨cofactor2PairingFamily.G₀.encode d sig.A, sig.e.val, sig.s.val⟩) =
          true ∧
      bbsVectorVerify cofactor2PairingFamily d r pkTwist msgWord sigWord = false ∧
      bbsVectorVerify cofactor2PairingFamily d r pkShift msgWord sigWord = false ∧
      bbsVectorVerify cofactor2PairingFamily d r pkZero msgWord sigWord = false ∧
      bbsCredTranscriptWellFormed cofactor2PairingFamily d r pkTwist mask disclosedNats comm
        cNat z = false ∧
      bbsCredVerifyTranscript cofactor2PairingFamily d r pkTwist mask disclosedNats comm
        cNat z = false ∧
      bbsCredTwoTranscriptUnforgeWin cofactor2PairingFamily d r pkTwist forg queried = false ∧
      bbsCredVerifyTranscript cofactor2PairingFamily d r pkShift mask disclosedNats comm
        cNat z = false ∧
      bbsCredTranscriptWellFormed cofactor2PairingFamily d r pkZero mask disclosedNats comm
        cNat z = false ∧
      bbsCredVerifyTranscript cofactor2PairingFamily d r pkZero mask disclosedNats comm
        cNat z = false ∧
      bbsCredTwoTranscriptUnforgeWin cofactor2PairingFamily d r pkZero forg queried = false := by
  have : Fact d.val.Prime := ⟨d.property.1⟩
  intro params pkHonest sig pkTwist pkShift pkZero
  have htorFalse := (cofactor2TorsionWord_spec d).2
  have hshiftFalse := (cofactor2ShiftedWord_spec d x).2
  have hpkNe : x • cofactor2PairingFamily.G₁.generator d ≠ 0 := fun h0 =>
    hx (cofactor2PairingFamily.G₁.toFamily.smul_generator_injective d
      (by simpa only [zero_smul] using h0))
  have hpos : bbsVectorVerify cofactor2PairingFamily d r pkHonest (encodeMsgVector m)
      (encSigPayloadWord ⟨cofactor2PairingFamily.G₀.encode d sig.A, sig.e.val, sig.s.val⟩) =
        true :=
    (bbsVectorVerify_encode_iff cofactor2PairingFamily d r g₀ h₀ h
      (x • cofactor2PairingFamily.G₁.generator d) m sig).mpr
      ⟨hpkNe, verify_signVal params x m e s hxe⟩
  have hvecRej : ∀ xW : List Bool,
      (cofactor2PairingFamily.isElem₁ (d, xW) &&
        (xW != cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val))) = false →
      bbsVectorVerify cofactor2PairingFamily d r (encPKPayloadWord ⟨triple, xW⟩)
        msgWord sigWord = false := fun xW hbad =>
    Bool.eq_false_iff.mpr fun htrue => by
      obtain ⟨pk, pk₁, hpkEq, hxW, his₁, hpkNe'⟩ :=
        bbsVectorVerify_xWord_valid cofactor2PairingFamily d r _ _ _ htrue
      obtain rfl := encPKPayloadWord.injective hpkEq
      dsimp only at hxW his₁
      have hneW : (xW != cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val)) = true :=
        bne_iff_ne.mpr (hxW.symm ▸ (cofactor2PairingFamily.G₁.encode_injective d).ne hpkNe')
      rw [his₁, hneW] at hbad
      cases hbad
  have hwfRej : ∀ (xW : List Bool) (mk : List Bool) (dn : List ℕ) (cm : CredCommitmentWord)
      (cN : ℕ) (resp : CredResponseWord),
      (cofactor2PairingFamily.isElem₁ (d, xW) &&
        (xW != cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val))) = false →
      bbsCredTranscriptWellFormed cofactor2PairingFamily d r (encPKPayloadWord ⟨triple, xW⟩)
        mk dn cm cN resp = false := by
    intro xW mk dn cm cN resp hbad
    unfold bbsCredTranscriptWellFormed
    rw [pkPayloadDecoder.decode_enc]
    rcases Bool.and_eq_false_iff.mp hbad with h1 | h2
    · simp only [h1, Bool.and_false, Bool.false_and]
    · simp only [h2, Bool.and_false, Bool.false_and]
  have hbadTor : (cofactor2PairingFamily.isElem₁ (d, cofactor2TorsionWord d) &&
      (cofactor2TorsionWord d != cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val))) = false := by
    simp only [htorFalse, Bool.false_and]
  have hbadShift : (cofactor2PairingFamily.isElem₁ (d, cofactor2ShiftedWord d x) &&
      (cofactor2ShiftedWord d x != cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val))) =
        false := by
    simp only [hshiftFalse, Bool.false_and]
  have hbadZero : (cofactor2PairingFamily.isElem₁
        (d, cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val)) &&
      (cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val) !=
        cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val))) = false := by
    simp only [bne_self_eq_false, Bool.and_false]
  refine ⟨hpos, hvecRej _ hbadTor, hvecRej _ hbadShift, hvecRej _ hbadZero,
    hwfRej _ _ _ _ _ _ hbadTor, ?_, ?_, ?_, hwfRej _ _ _ _ _ _ hbadZero, ?_, ?_⟩
  · simp only [bbsCredVerifyTranscript, pkTwist, hwfRej _ _ _ _ _ _ hbadTor, Bool.false_and]
  · simp only [bbsCredTwoTranscriptUnforgeWin, bbsCredVerifyTranscript, pkTwist,
      hwfRej _ _ _ _ _ _ hbadTor, Bool.false_and, Bool.and_false]
  · simp only [bbsCredVerifyTranscript, pkShift, hwfRej _ _ _ _ _ _ hbadShift, Bool.false_and]
  · simp only [bbsCredVerifyTranscript, pkZero, hwfRej _ _ _ _ _ _ hbadZero, Bool.false_and]
  · simp only [bbsCredTwoTranscriptUnforgeWin, bbsCredVerifyTranscript, pkZero,
      hwfRej _ _ _ _ _ _ hbadZero, Bool.false_and, Bool.and_false]

/-- Positive selective-disclosure presentation on `cofactor2PairingFamily` at `q = 7`: an honest
non-identity key passes `bbsCredVerifyTranscript` and `bbsCredTwoTranscriptUnforgeWin`. -/
example :
    let d7Odd : Cofactor2OddPrime := ⟨7, by decide, by decide⟩
    let params := toBBSParams cofactor2PairingFamily.toPairingGroupFamily d7Odd 2 1 3 ![2, 5]
    let pk : ZMod 7 := (3 : ZMod 7) • cofactor2PairingFamily.G₁.generator d7Odd
    let pkWord := encPKPayloadWord ⟨⟨cofactor2PairingFamily.G₀.encode d7Odd 1,
      cofactor2PairingFamily.G₀.encode d7Odd 3,
      List.ofFn fun i : Fin 2 =>
        cofactor2PairingFamily.G₀.encode d7Odd ((![2, 5] : Fin 2 → ZMod 7) i)⟩,
      cofactor2PairingFamily.G₁.encode d7Odd pk⟩
    let sig : Sig (ZMod 7) 7 := signVal params 3 ![2, 5] 2 1
    let w : Witness (ZMod 7) 7 2 := ⟨sig, ![2, 5]⟩
    let disclosed : ↥credTestD → ZMod 7 := fun i => (![2, 5] : Fin 2 → ZMod 7) i.val
    let r₂ : ZMod 7 := 4
    let ρ : Response 7 credTestD := ⟨1, 2, 3, fun _ => 5⟩
    let blindedA : ZMod 7 := sig.A + r₂ • (3 : ZMod 7)
    let comm : Commitment (ZMod 7) (ZMod 7) :=
      ⟨blindedA, linearMap params pk credTestD blindedA ρ⟩
    let z₁ : Response 7 credTestD := ρ + (1 : ZMod 7) • witnessToResponse credTestD w r₂
    let z₂ : Response 7 credTestD := ρ + (4 : ZMod 7) • witnessToResponse credTestD w r₂
    let commW := encodeCredCommitment cofactor2PairingFamily.toPairingGroupFamily d7Odd comm
    let forg : CredTwoTranscriptForgeryWord :=
      ⟨finsetToMask credTestD, encodeDisclosedNats credTestD disclosed, commW, 1,
       encodeCredResponse credTestD z₁, 4, encodeCredResponse credTestD z₂⟩
    bbsCredVerifyTranscript cofactor2PairingFamily d7Odd 2 pkWord forg.mask forg.disclosedNats
        commW 1 forg.z₁ = true ∧
      bbsCredTwoTranscriptUnforgeWin cofactor2PairingFamily d7Odd 2 pkWord forg [] = true := by
  intro d7Odd params pk pkWord sig w disclosed r₂ ρ blindedA comm z₁ z₂ commW forg
  have hpkNe : pk ≠ 0 := by decide
  have hrel : Rel params credTestD w ⟨pk, disclosed⟩ :=
    ⟨verify_signVal params 3 ![2, 5] 2 1 (by decide), fun _ => rfl⟩
  have hv1 : bbsCredVerifyTranscript cofactor2PairingFamily d7Odd 2 pkWord forg.mask
      forg.disclosedNats commW 1 forg.z₁ = true := by
    refine (bbsCredVerifyTranscript_encode_iff cofactor2PairingFamily d7Odd 2 1 3 ![2, 5] pk
      credTestD disclosed comm (1 : ZMod 7) z₁).mpr ⟨hpkNe, ?_⟩
    have hacc := sigmaProtocol_complete params credTestD (Function.Embedding.refl _) w
      ⟨pk, disclosed⟩ hrel (1 : ZMod 7) (comm, z₁) (by
        simp only [SigmaProtocol.transcript, sigmaProtocol, PMF.map_comp, Function.comp_def,
          PMF.mem_support_map_iff]
        exact ⟨(r₂, ρ), PMF.mem_support_uniformOfFintype _, rfl⟩)
    simpa only [Accepts, sigmaProtocol, decide_eq_true_eq] using hacc
  have hv2 : bbsCredVerifyTranscript cofactor2PairingFamily d7Odd 2 pkWord forg.mask
      forg.disclosedNats commW 4 forg.z₂ = true := by
    refine (bbsCredVerifyTranscript_encode_iff cofactor2PairingFamily d7Odd 2 1 3 ![2, 5] pk
      credTestD disclosed comm (4 : ZMod 7) z₂).mpr ⟨hpkNe, ?_⟩
    have hacc := sigmaProtocol_complete params credTestD (Function.Embedding.refl _) w
      ⟨pk, disclosed⟩ hrel (4 : ZMod 7) (comm, z₂) (by
        simp only [SigmaProtocol.transcript, sigmaProtocol, PMF.map_comp, Function.comp_def,
          PMF.mem_support_map_iff]
        exact ⟨(r₂, ρ), PMF.mem_support_uniformOfFintype _, rfl⟩)
    simpa only [Accepts, sigmaProtocol, decide_eq_true_eq] using hacc
  refine ⟨hv1, ?_⟩
  simp only [bbsCredTwoTranscriptUnforgeWin, bbsCredFresh, List.all_nil, Bool.and_true]
  rw [show forg.c₁Nat = 1 from rfl, show forg.c₂Nat = 4 from rfl,
    show forg.comm = commW from rfl, hv1, hv2]
  rfl

end CslibFrontierTests.Crypto.BBSPlusCredential

end BBSPlusCredentialSection

/-! ## BBSSig -/

section BBSSigSection

namespace CslibFrontierTests.Crypto.BBSSig

open Cslib.Crypto.BBSSig Cslib.Probability
open CslibFrontierTests.Crypto.BBSPlusSig (zmodMulPair)

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete `ZMod 7` (`r = 2`) BBS parameters (no blinding generator `h₀`). -/
private def params7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 2 :=
  ⟨1, ![2, 5], 2, zmodMulPair 7⟩

/-- Concrete `ZMod 7` public key for secret scalar `x = 3`. -/
private def pk7 : ZMod 7 := publicKey params7 3

/-- Concrete `ZMod 7` two-message vector `![2, 5]`. -/
private def m7 : Fin 2 → ZMod 7 := ![2, 5]

/-- Second distinct `ZMod 7` two-message vector `![1, 4]` for cross-message unlinkability. -/
private def m7' : Fin 2 → ZMod 7 := ![1, 4]

/-- Concrete `ZMod 7` message vector with `msgCommit params7 mZero7 = 0` (`1 + 3 * 2 = 0`). -/
private def mZero7 : Fin 2 → ZMod 7 := ![3, 0]

/-- Concrete `ZMod 7` honest BBS signature on `m7` with `e = 2`. -/
private def sig7 : Sig (ZMod 7) 7 := signVal params7 3 m7 2

/-- Concrete `ZMod 7` honest BBS signature on `m7'` with `e = 5`. -/
private def sig7' : Sig (ZMod 7) 7 := signVal params7 3 m7' 5

/-- Concrete `ZMod 11` (`r = 0`) empty-message BBS parameters. -/
private def params11₀ : Params (ZMod 11) (ZMod 11) (ZMod 11) 11 0 :=
  ⟨2, Fin.elim0, 4, zmodMulPair 11⟩

/-- Degenerate zero-pairing `ZMod 7` parameters for negative uniqueness/nonce checks. -/
private def zeroParams7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 2 :=
  ⟨1, ![2, 5], 2, 0⟩

/-- Over `ZMod 7` (`r = 2`) and `ZMod 11` (`r = 0`), deterministic signing, verification,
`A`-uniqueness, and randomized presentation completeness + recovery all hold concretely via
`decide +kernel`. -/
private theorem zmod7_sign_and_presentation_decide :
    sign params7 3 m7 2 = some sig7 ∧
      Verify params7 pk7 m7 sig7 ∧
      sig7.A ≠ 0 ∧
      (∀ A : ZMod 7, Verify params7 pk7 m7 ⟨A, 2⟩ → A = sig7.A) ∧
      (∀ e : ZMod 7, (3 : ZMod 7) + e ≠ 0 →
        sign params7 3 m7 e = some (signVal params7 3 m7 e) ∧
          Verify params7 pk7 m7 (signVal params7 3 m7 e)) ∧
      RandomizedVerify params7 pk7 (randomizeSig params7 m7 sig7 5) ∧
      PresentationRelation params7 ({0} : Finset (Fin 2)) m7
        (randomizeSig params7 m7 sig7 5) (5 : ZMod 7)⁻¹ ((5 : ZMod 7)⁻¹ * sig7.e) m7 ∧
      Verify params11₀ (publicKey params11₀ 5) Fin.elim0
        (signVal params11₀ 5 Fin.elim0 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Negative and degenerate boundaries: (1) `e = -x` (`4` mod `7`) gives `sign = none` and fails
`Verify` for every `A`; (2) tampering with `m`, `A`, or `e` breaks `Verify`; (3) a zero-commitment
message `mZero7` (`msgCommit = 0`) accepts `⟨0, 4⟩` even at `e = -x`, while `RandomizedVerify`
rejects `Abar = 0`; and (4) the zero pairing breaks uniqueness and accepts `e = -x`. -/
private theorem negative_and_zero_commit_boundaries_decide :
    sign params7 3 m7 4 = none ∧
      (∀ A : ZMod 7, ¬ Verify params7 pk7 m7 ⟨A, 4⟩) ∧
      ¬ Verify params7 pk7 ![2, 6] sig7 ∧
      ¬ Verify params7 pk7 m7 ⟨sig7.A + 1, sig7.e⟩ ∧
      ¬ Verify params7 pk7 m7 ⟨sig7.A, sig7.e + 1⟩ ∧
      msgCommit params7 mZero7 = 0 ∧
      Verify params7 pk7 mZero7 ⟨0, 4⟩ ∧
      ¬ RandomizedVerify params7 pk7 (randomizeSig params7 mZero7 ⟨0, 2⟩ 5) ∧
      Verify zeroParams7 pk7 m7 ⟨0, 2⟩ ∧
      Verify zeroParams7 pk7 m7 ⟨1, 2⟩ ∧
      Verify zeroParams7 pk7 m7 ⟨0, 4⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- External-`module` witness instantiating `scheme_correct`, `verify_recoverSig_of_randomized`,
and cross-message unlinkability (`map_randomizeSig_eq_map_randomizeSig` on distinct `m7 ≠ m7'`). -/
private theorem zmod7_scheme_recovery_and_unlinkability :
    (scheme params7).Correct ∧
      (∃ mFull sigRec, sigRec.A ≠ 0 ∧ Verify params7 pk7 mFull sigRec ∧ mFull 0 = m7 0) ∧
      m7 ≠ m7' ∧
      (PMF.uniformOfFintype (ZMod 7)ˣ).map
          (fun r₁ : (ZMod 7)ˣ => randomizeSig params7 m7 sig7 (r₁ : ZMod 7)) =
        (PMF.uniformOfFintype (ZMod 7)ˣ).map
          (fun r₁ : (ZMod 7)ˣ => randomizeSig params7 m7' sig7' (r₁ : ZMod 7)) := by
  have hnd : ∀ a : ZMod 7, params7.pair a params7.g₂ = 0 → a = 0 := by decide
  have hgen : ∀ a : ZMod 7, ∃ u : ZMod 7, a = u • params7.g₁ := fun a => ⟨a, by simp [params7]⟩
  have h1 : Verify params7 (publicKey params7 3) m7 sig7 := by decide +kernel
  have hA1 : sig7.A ≠ 0 := by decide +kernel
  have h2 : Verify params7 (publicKey params7 3) m7' sig7' := by decide +kernel
  have hA2 : sig7'.A ≠ 0 := by decide +kernel
  have hrv : RandomizedVerify params7 pk7 (randomizeSig params7 m7 sig7 5) := by decide +kernel
  have hrel : PresentationRelation params7 ({0} : Finset (Fin 2)) m7
      (randomizeSig params7 m7 sig7 5) (5 : ZMod 7)⁻¹ ((5 : ZMod 7)⁻¹ * sig7.e) m7 := by
    decide +kernel
  have hrec := verify_recoverSig_of_randomized params7 pk7 ({0} : Finset (Fin 2)) m7
    (randomizeSig params7 m7 sig7 5) hrv (inv_ne_zero (by decide)) hrel
  exact ⟨scheme_correct params7,
    ⟨_, _, hrec.1, hrec.2.1, hrec.2.2 0 (by decide)⟩,
    by decide,
    map_randomizeSig_eq_map_randomizeSig params7 hnd hgen 3 h1 hA1 h2 hA2⟩

end CslibFrontierTests.Crypto.BBSSig

end BBSSigSection

/-! ## CamenischLysyanskayaSig -/

section CamenischLysyanskayaSigSection

namespace CslibFrontierTests.Crypto.CamenischLysyanskayaSig

open Cslib.Crypto.CamenischLysyanskayaSig Cslib.Probability

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Positive Prime-Order Regime (`ZMod 7`) -/

/-- Pairing parameters over `ZMod 7` with `g₁ = 1`, `g₂ = 3`, and multiplication as pairing. -/
def cl7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₁ := 1
  g₂ := 3
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- Concrete secret key `(2, 5)` over `ZMod 7`. -/
def sk7 : SecretKey 7 := ⟨2, 5⟩

/-- Honest signature on `m = 3` with base `a = 4`. -/
def sig4 : Sig (ZMod 7) := sign sk7 3 (4 : ZMod 7)

/-- Distinct honest signature on `m = 3` with base `a = 2`. -/
def sig2 : Sig (ZMod 7) := sign sk7 3 (2 : ZMod 7)

/-- Concrete `sign` outputs (`DecidableEq` on `Sig`) and `Verify` completeness across all
messages and nonzero bases. -/
example :
    sig4 = ⟨4, 6, 2⟩ ∧ sig2 = ⟨2, 3, 1⟩ ∧ sig4 ≠ sig2 ∧
      ∀ m a : ZMod 7, a ≠ 0 → cl7.Verify (cl7.publicKey sk7) m (sign sk7 m a) := by
  decide

/-- Re-randomization matches scaling `a`, composes multiplicatively (`5 * 3 = 1` in `ZMod 7`),
and preserves acceptance for all nonzero scalars. -/
example :
    rerand (3 : ZMod 7) sig4 = sign sk7 3 ((3 : ZMod 7) • 4) ∧
      rerand (5 : ZMod 7) (rerand (3 : ZMod 7) sig4) = sig4 ∧
      ∀ t : ZMod 7, t ≠ 0 → cl7.Verify (cl7.publicKey sk7) 3 (rerand t sig4) := by
  decide

/-- Exhaustive characterization of accepted signatures on `m = 3` and message binding. -/
example :
    (∀ a b c : ZMod 7,
        cl7.Verify (cl7.publicKey sk7) 3 ⟨a, b, c⟩ ↔ a ≠ 0 ∧ b = 5 * a ∧ c = 4 * a) ∧
      (∀ m' : ZMod 7, cl7.Verify (cl7.publicKey sk7) m' sig4 → m' = 3) := by
  decide

/-! ### 2. Negative and Degenerate Boundaries -/

/-- The all-zero triple `(0, 0, 0)` satisfies both pairing equations for every message `m` yet
fails `Verify`. -/
example :
    ∀ m : ZMod 7,
      cl7.pair 0 (cl7.publicKey sk7).Y = cl7.pair 0 cl7.g₂ ∧
        cl7.pair (0 + m • 0) (cl7.publicKey sk7).X = cl7.pair 0 cl7.g₂ ∧
        ¬ cl7.Verify (cl7.publicKey sk7) m ⟨0, 0, 0⟩ := by
  decide

/-- `rerand 0`, tampered message `4`, tampered `b`/`c` components, wrong key `⟨3, 5⟩`, and
non-binding `x = 0` / `y = 0` boundaries. -/
example :
    ¬ cl7.Verify (cl7.publicKey sk7) 3 (rerand (0 : ZMod 7) sig4) ∧
      ¬ cl7.Verify (cl7.publicKey sk7) 4 sig4 ∧
      ¬ cl7.Verify (cl7.publicKey sk7) 3 ⟨4, 5, 2⟩ ∧
      ¬ cl7.Verify (cl7.publicKey sk7) 3 ⟨4, 6, 3⟩ ∧
      ¬ cl7.Verify (cl7.publicKey ⟨3, 5⟩) 3 sig4 ∧
      ¬ (∀ m' : ZMod 7,
          cl7.Verify (cl7.publicKey ⟨0, 5⟩) m' (sign (⟨0, 5⟩ : SecretKey 7) 3 4) → m' = 3) ∧
      ¬ (∀ m' : ZMod 7,
          cl7.Verify (cl7.publicKey ⟨2, 0⟩) m' (sign (⟨2, 0⟩ : SecretKey 7) 3 4) → m' = 3) := by
  decide

/-- `cl7` with the zero pairing. -/
private def zeroPairing7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  { cl7 with pair := 0 }

/-- With the zero pairing, nondegeneracy at `g₂` fails and `(a, 0, 0)` is accepted for every
message and every nonzero `a`. -/
example :
    (∀ m a : ZMod 7, a ≠ 0 →
        zeroPairing7.Verify (zeroPairing7.publicKey sk7) m ⟨a, 0, 0⟩) ∧
      ¬ (∀ u : ZMod 7, zeroPairing7.pair u zeroPairing7.g₂ = 0 → u = 0) := by
  decide

/-! ### 3. Unlinkability Witness on `ZMod 7` -/

/-- `sig4 ≠ sig2` are two distinct accepted signatures on `m = 3` whose uniform `(ZMod 7)ˣ`
re-randomization distributions are identical. -/
theorem unlinkable_cl7 :
    sig4 ≠ sig2 ∧
      (PMF.uniformOfFintype (ZMod 7)ˣ).map (fun t : (ZMod 7)ˣ => rerand (t : ZMod 7) sig4) =
        (PMF.uniformOfFintype (ZMod 7)ˣ).map (fun t : (ZMod 7)ˣ => rerand (t : ZMod 7) sig2) := by
  refine ⟨by decide, ?_⟩
  refine cl7.map_rerand_eq_map_rerand (by decide)
    (fun u => ⟨u, by dsimp only [cl7]; rw [smul_eq_mul, mul_one]⟩) sk7 3 ?_ ?_
  · exact cl7.verify_sign sk7 3 (by decide)
  · exact cl7.verify_sign sk7 3 (by decide)

end CslibFrontierTests.Crypto.CamenischLysyanskayaSig

end CamenischLysyanskayaSigSection

/-! ## BlindSchnorr -/

section BlindSchnorrSection

namespace CslibFrontierTests.Crypto.BlindSchnorr

open Cslib.Crypto Cslib.Crypto.Protocols.BlindSchnorr Cslib.Probability
open scoped ENNReal

/-- Challenge function on `ZMod 7` separating messages `0` and `1` by `3`. -/
def hash7 (R : ZMod 7) (m : Fin 2) : ZMod 7 :=
  2 * R + 3 * (m.val : ZMod 7) + 1

/-- Challenge function on `ZMod 11`. -/
def hash11 (R : ZMod 11) (m : Fin 2) : ZMod 11 :=
  3 * R + 5 * (m.val : ZMod 11) + 2

/-- Challenge function `R ↦ -R` witnessing loss of challenge uniformity when `g = 0`. -/
def negHash7 (R : ZMod 7) (_ : Fin 2) : ZMod 7 :=
  -R

/-- Target valid signature `⟨6, 5⟩` on message `1` under `g = 1, pk = 3` in `ZMod 7`. -/
def targetSig7 : Sig (ZMod 7) 7 :=
  ⟨6, 5⟩

/-- Sample blinding factor `⟨2, 5⟩` in `ZMod 7`. -/
def bf7A : BlindFactor 7 :=
  ⟨2, 5⟩

/-- Sample blinding factor `⟨4, 1⟩` in `ZMod 7`. -/
def bf7B : BlindFactor 7 :=
  ⟨4, 1⟩

/-- Sample blinding factor `⟨3, 8⟩` in `ZMod 11`. -/
def bf11 : BlindFactor 11 :=
  ⟨3, 8⟩

/-- Round-2 response map of a stateful selective-aborting malicious signer over `ZMod 7`
(`x = 3, k₀ = 2, k₁ = 5`): aborts session 1 with a tampered response and flips `st := true`
whenever `c'₀ = 0`, and answers both sessions honestly otherwise. -/
def selectiveAbortResp7 (_ : Bool) (c'₀ c'₁ : ZMod 7) : RespPair Bool 7 :=
  if c'₀ = 0 then
    ⟨true, honestResp 2 3 c'₀, honestResp 5 3 c'₁ + 1⟩
  else
    ⟨false, honestResp 2 3 c'₀, honestResp 5 3 c'₁⟩

/-- Stateful malicious two-message signer wrapping `selectiveAbortResp7`. -/
noncomputable def selectiveAbortSigner7 : BlindSigner Bool Bool (ZMod 7) 7 where
  commit := PMF.pure ⟨false, (2 : ZMod 7), (5 : ZMod 7)⟩
  respond st c'₀ c'₁ := PMF.pure (selectiveAbortResp7 st c'₀ c'₁)

/-- Honest Blind Schnorr completeness over `ZMod 7` (exhaustive across all blinding factors) and
`ZMod 11`, together with tampered-response rejection. -/
theorem honest_and_tampered_decide :
    (∀ (bf : BlindFactor 7) (m : Fin 2),
      verify (1 : ZMod 7) hash7 3 m
        (unblindSig 1 3 2 (honestResp 2 3 (blindChallenge hash7 1 3 2 m bf)) bf)) ∧
    verify (1 : ZMod 11) hash11 4 1
      (unblindSig 1 4 7 (honestResp 7 4 (blindChallenge hash11 1 4 7 1 bf11)) bf11) ∧
    ¬ verifyBlind (q := 7) (1 : ZMod 7) 3 2 4 1 ∧
    ¬ verify (1 : ZMod 7) hash7 3 0
      (unblindSig 1 3 2 (honestResp 2 3 (blindChallenge hash7 1 3 2 0 bf7A) + 1) bf7A) ∧
    ¬ verify (1 : ZMod 11) hash11 4 1
      (unblindSig 1 4 7 (honestResp 7 4 (blindChallenge hash11 1 4 7 1 bf11) + 1) bf11) := by
  decide

/-- Unique blinding-factor linking on `ZMod 7`: transcript `(R = 2, c' = 4, s' = 0)` and valid
signature `targetSig7 = ⟨6, 5⟩` on message `1` are linked uniquely by `⟨5, 2⟩`. -/
theorem unique_linkFactor_zmod7 :
    verifyBlind (q := 7) (1 : ZMod 7) 3 2 4 0 ∧
    verify (1 : ZMod 7) hash7 3 1 targetSig7 ∧
    linkFactor hash7 1 4 0 targetSig7 = ⟨5, 2⟩ ∧
    (∀ bf : BlindFactor 7,
      (blindNonce (1 : ZMod 7) 3 2 bf = targetSig7.R ∧
          blindChallenge hash7 1 3 2 1 bf = 4 ∧
          unblindResp 0 bf = targetSig7.s) ↔
        bf = ⟨5, 2⟩) := by
  decide

/-- Executable check that `selectiveAbortSigner7` aborts (`assembleOutput = none`) when `c'₀ = 0`
and releases two valid signatures when `c'₀ ≠ 0`. -/
theorem selectiveAbortSigner7_behavior_decide :
    assembleOutput (1 : ZMod 7) 3 2 5 0 3
      (selectiveAbortResp7 false 0 3).s'₀ (selectiveAbortResp7 false 0 3).s'₁
      bf7A bf7B false = none ∧
    (selectiveAbortResp7 false 0 3).st = true ∧
    (selectiveAbortResp7 false 1 3).st = false ∧
    assembleOutput (1 : ZMod 7) 3 2 5
      (blindChallenge hash7 1 3 2 0 bf7A) (blindChallenge hash7 1 3 5 1 bf7B)
      (selectiveAbortResp7 false
        (blindChallenge hash7 1 3 2 0 bf7A) (blindChallenge hash7 1 3 5 1 bf7B)).s'₀
      (selectiveAbortResp7 false
        (blindChallenge hash7 1 3 2 0 bf7A) (blindChallenge hash7 1 3 5 1 bf7B)).s'₁
      bf7A bf7B false ≠ none := by
  decide

/-- Negative boundary witnesses: fixing `beta = 0` exposes `c' = H(R', m)`, fixing `alpha = 0`
exposes `s' = s` verbatim, and `g = 0` collapses `blindChallenge negHash7` to constant `0`. -/
theorem negative_boundary_witnesses :
    (∀ α : ZMod 7,
      blindChallenge hash7 (1 : ZMod 7) 3 2 0 ⟨α, 0⟩ =
        hash7 (blindNonce 1 3 2 ⟨α, 0⟩) 0 ∧
      blindChallenge hash7 (1 : ZMod 7) 3 2 0 ⟨α, 0⟩ ≠
        hash7 (blindNonce 1 3 2 ⟨α, 0⟩) 1) ∧
    (∀ (β s'₀ s'₁ : ZMod 7),
      unblindResp s'₀ ⟨0, β⟩ = s'₀ ∧
      (s'₀ ≠ s'₁ → unblindResp s'₀ ⟨0, β⟩ ≠ unblindResp s'₁ ⟨0, β⟩)) ∧
    (∀ bf : BlindFactor 7,
      blindChallenge negHash7 (0 : ZMod 7) 1 0 0 bf = 0) := by
  decide

/-- Local primality witness for `7`. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Exact `PMF` instantiations over `ZMod 7`: joint mass `49⁻¹`, marginal challenge mass `7⁻¹`,
and zero distinguishing advantage against `selectiveAbortSigner7` for every distinguisher `D`. -/
theorem pmf_uniformity_and_blindness_zmod7 (D : BlindnessView Bool (ZMod 7) 7 → PMF Bool) :
    (PMF.uniformOfFintype (BlindFactor 7)).map (blindMap hash7 (1 : ZMod 7) 3 2 0) ⟨6, 4⟩ =
      (49 : ℝ≥0∞)⁻¹ ∧
    (PMF.uniformOfFintype (BlindFactor 7)).map (blindChallenge hash7 (1 : ZMod 7) 3 2 0) 4 =
      (7 : ℝ≥0∞)⁻¹ ∧
    Game.advantage
      (blindnessGame (1 : ZMod 7) hash7 3 0 1 selectiveAbortSigner7 D false)
      (blindnessGame (1 : ZMod 7) hash7 3 0 1 selectiveAbortSigner7 D true) = 0 := by
  have hg : (1 : ZMod 7) ≠ 0 := by decide
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  refine ⟨?_, ?_, ?_⟩
  · rw [map_blindMap_uniform hg hcard hash7 3 2 0, PMF.uniformOfFintype_apply]
    have hbo : Fintype.card (BlindOutput (ZMod 7) 7) = 49 := by decide
    rw [hbo]
    norm_num
  · rw [map_blindChallenge_uniform hg hcard hash7 3 2 0, PMF.uniformOfFintype_apply, ZMod.card]
    norm_num
  · exact blindnessAdvantage_eq_zero (1 : ZMod 7) hg hcard hash7 3 0 1 selectiveAbortSigner7 D

end CslibFrontierTests.Crypto.BlindSchnorr

end BlindSchnorrSection

/-! ## ChaumBlindRSA -/

section ChaumBlindRSASection

namespace CslibFrontierTests.Crypto.ChaumBlindRSA

open Cslib.Crypto
open Cslib.Crypto.Protocols.ChaumBlindRSA
open Cslib.Probability

/-- Exhaustive executable verification of `(ZMod 15)ˣ` (`e = 3, d = 3`): every `(m, r)` unblinds
to `m ^ 3` and passes `verifyBool 3`. -/
theorem zmod15_exhaustive_protocol_decide :
    ∀ m r : (ZMod 15)ˣ,
      unblind (blindSign 3 (blind 3 m r)) r = m ^ 3 ∧
        verifyBool 3 m (unblind (blindSign 3 (blind 3 m r)) r) = true := by
  decide

/-- Concrete `ValidKey` theorem on `(ZMod 15)ˣ` derived from `validKey_zmodUnits_of_mul_primes`. -/
theorem zmod15_validKey_3_3 : ValidKey (G := (ZMod (3 * 5))ˣ) 3 3 :=
  validKey_zmodUnits_of_mul_primes (by decide) (by decide) (by decide) (by decide)

/-- The message `2` in `(ZMod 77)ˣ`. -/
def n₁ : (ZMod 77)ˣ := ⟨2, 39, by decide, by decide⟩
/-- The message `3` in `(ZMod 77)ˣ`. -/
def n₂ : (ZMod 77)ˣ := ⟨3, 26, by decide, by decide⟩
/-- The blinding factor `5` in `(ZMod 77)ˣ`. -/
def q₁ : (ZMod 77)ˣ := ⟨5, 31, by decide, by decide⟩
/-- The blinding factor `6` in `(ZMod 77)ˣ`. -/
def q₂ : (ZMod 77)ˣ := ⟨6, 13, by decide, by decide⟩

/-- Concrete `(ZMod 77)ˣ` (`e = 7, d = 43`) protocol checks together with multiplicative
chosen-message combinations via `decide`. -/
theorem zmod77_protocol_and_mul_forgery_decide :
    verifyBool 7 n₁ (unblind (blindSign 43 (blind 7 n₁ q₁)) q₁) = true ∧
      verifyBool 7 n₂ (unblind (blindSign 43 (blind 7 n₂ q₂)) q₂) = true ∧
      verifyBool 7 (n₁ * n₂) (unblind (blindSign 43 (blind 7 n₁ q₁)) q₁ *
        unblind (blindSign 43 (blind 7 n₂ q₂)) q₂) = true ∧
      unblind (blindSign 43 (blind 7 n₁ q₁ * blind 7 n₂ q₂)) (q₁ * q₂) =
        unblind (blindSign 43 (blind 7 n₁ q₁)) q₁ * unblind (blindSign 43 (blind 7 n₂ q₂)) q₂ := by
  decide

/-- Non-coprime exponent `e = 2` on `(ZMod 15)ˣ` (`gcd(2, 8) = 2 ≠ 1`): blinding collapses `1`
and `-1`, refutes bijectivity, assigns zero mass to `-1`, and fails uniform blindness. -/
theorem badExponent_not_bijective_and_nonuniform :
    blind (G := (ZMod 15)ˣ) 2 1 1 = blind (G := (ZMod 15)ˣ) 2 1 (-1) ∧
      ¬ Function.Bijective (fun r : (ZMod 15)ˣ => blind (G := (ZMod 15)ˣ) 2 1 r) ∧
      blindDist (G := (ZMod 15)ˣ) 2 1 ≠ PMF.uniformOfFintype (ZMod 15)ˣ := by
  have hcoll : blind (G := (ZMod 15)ˣ) 2 1 1 = blind (G := (ZMod 15)ˣ) 2 1 (-1) := by decide
  have hneq : (1 : (ZMod 15)ˣ) ≠ -1 := by decide
  have hnbij : ¬ Function.Bijective (fun r : (ZMod 15)ˣ => blind (G := (ZMod 15)ˣ) 2 1 r) :=
    fun h => hneq (h.injective hcoll)
  have hzero : (blindDist (G := (ZMod 15)ˣ) 2 1) (-1) = 0 := by
    rw [blindDist, PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
    intro r _
    have hr : (-1 : (ZMod 15)ˣ) ≠ blind 2 1 r := by
      revert r
      decide
    simp [hr]
  have hne : blindDist (G := (ZMod 15)ˣ) 2 1 ≠ PMF.uniformOfFintype (ZMod 15)ˣ := by
    intro heq
    have hpt := congrArg (fun μ : PMF (ZMod 15)ˣ => μ (-1)) heq
    rw [hzero, PMF.uniformOfFintype_apply] at hpt
    exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) hpt.symm
  exact ⟨hcoll, hnbij, hne⟩

/-- The message `2` in `(ZMod 15)ˣ`. -/
def u₂ : (ZMod 15)ˣ := ⟨2, 8, by decide, by decide⟩
/-- The unit `4` in `(ZMod 15)ˣ`. -/
def u₄ : (ZMod 15)ˣ := ⟨4, 4, by decide, by decide⟩
/-- The unit `7` in `(ZMod 15)ˣ`. -/
def u₇ : (ZMod 15)ˣ := ⟨7, 13, by decide, by decide⟩

/-- Negative boundary checks: wrong unblinding factor fails verification, and non-invertible
exponent pair `(2, 4)` fails `ValidKey` on `(ZMod 15)ˣ`. -/
theorem negative_wrong_unblind_and_invalid_key :
    verifyBool 3 u₂ (unblind (blindSign 3 (blind 3 u₂ u₄)) u₇) = false ∧
      ¬ ValidKey (G := (ZMod 15)ˣ) 2 4 := by
  refine ⟨by decide, fun h => ?_⟩
  have h2 := h u₂
  revert h2
  decide

/-- A selective-aborting, stateful malicious signer on `(ZMod 15)ˣ`: it signs `q₀` honestly,
answers `q₁` with `1` (invalid whenever `q₁ ≠ 1`) when `q₀ = 1`, and records this in its state. -/
noncomputable def maliciousSigner :
    (ZMod 15)ˣ × (ZMod 15)ˣ → PMF (Bool × (ZMod 15)ˣ × (ZMod 15)ˣ) :=
  fun (q₀, q₁) => if q₀ = 1 then PMF.pure (true, q₀ ^ 3, 1) else PMF.pure (false, q₀ ^ 3, q₁ ^ 3)

/-- Concrete selective-abort guard witnesses (`some` honest branch and `none` abort branch) and
exact `0` advantage in the 2-message blindness game against `maliciousSigner` on `(ZMod 15)ˣ`. -/
theorem zmod15_blindness_and_selective_abort_advantage_zero
    (distinguisher : BlindnessView Bool (ZMod 15)ˣ → PMF Bool) :
    (∃ v ∈ (blindnessView 3 maliciousSigner u₂ u₇ false).support,
        v.out = some (u₂ ^ 3, u₇ ^ 3)) ∧
      (∃ v ∈ (blindnessView 3 maliciousSigner u₂ u₇ false).support, v.out = none) ∧
      Game.advantage ((blindnessView 3 maliciousSigner u₂ u₇ false).bind distinguisher)
        ((blindnessView 3 maliciousSigner u₂ u₇ true).bind distinguisher) = 0 := by
  have hed : 3 * 3 ≡ 1 [MOD (15 : ℕ).totient] := by decide
  have h2_ne : blind (G := (ZMod 15)ˣ) 3 u₂ 1 ≠ 1 := by decide
  have h2_eq : blind (G := (ZMod 15)ˣ) 3 u₂ u₂ = 1 := by decide
  have hsome : ∃ v ∈ (blindnessView 3 maliciousSigner u₂ u₇ false).support,
      v.out = some (u₂ ^ 3, u₇ ^ 3) := by
    refine ⟨_, (PMF.mem_support_bind_iff _ _ _).mpr ⟨1, PMF.mem_support_uniformOfFintype 1,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨1, PMF.mem_support_uniformOfFintype 1,
        (PMF.mem_support_map_iff _ _ _).mpr
          ⟨(false, (blind 3 u₂ 1) ^ 3, (blind 3 u₇ 1) ^ 3), ?_, rfl⟩⟩⟩, ?_⟩
    · simp [maliciousSigner, h2_ne]
    · decide
  have hnone : ∃ v ∈ (blindnessView 3 maliciousSigner u₂ u₇ false).support, v.out = none := by
    refine ⟨_, (PMF.mem_support_bind_iff _ _ _).mpr ⟨u₂, PMF.mem_support_uniformOfFintype u₂,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨1, PMF.mem_support_uniformOfFintype 1,
        (PMF.mem_support_map_iff _ _ _).mpr
          ⟨(true, (blind 3 u₂ u₂) ^ 3, 1), ?_, rfl⟩⟩⟩, ?_⟩
    · simp [maliciousSigner, h2_eq]
    · decide
  exact ⟨hsome, hnone, blindnessAdvantage_eq_zero (validKey_zmodUnits hed) _ _ _ distinguisher⟩

end CslibFrontierTests.Crypto.ChaumBlindRSA

end ChaumBlindRSASection

/-! ## ChameleonHash -/

section ChameleonHashSection

namespace CslibFrontierTests.Crypto.ChameleonHash

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open CslibFrontierTests.Crypto.Pairing (primeDecodableFields)
open CslibFrontierTests.Crypto.PrimeFieldGroups

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def d11 : PrimeDesc := ⟨11, Fact.out⟩

/-- The public key `3 • 1` over `primeFields` at `q = 11`. -/
private def pk11 : ZMod 11 := (3 : ZMod 11) • (1 : ZMod 11)

/-- Over `primeFields` (`q = 11`), trapdoor `sk = 3` is valid for `pk11`, `(0, 0)` is invalid,
`dlChameleonForge 11 3 4 5 2 = 2`, and at `pk = 0` `(4, 5)` collides with `(4, 9)` while `4 ≠ 2`
produce distinct digests. -/
theorem dlChameleon_primeField_zmod11_witness :
    (primeFields.dlChameleonHash d11).ValidKey pk11 3 ∧
      ¬ (primeFields.dlChameleonHash d11).ValidKey 0 0 ∧
      dlChameleonForge 11 3 4 5 2 = 2 ∧
      (primeFields.dlChameleonHash d11).hash 0 4 5 =
        (primeFields.dlChameleonHash d11).hash 0 4 9 ∧
      (primeFields.dlChameleonHash d11).hash 0 4 5 ≠
        (primeFields.dlChameleonHash d11).hash 0 2 9 := by
  have hvalid : (primeFields.dlChameleonHash d11).ValidKey pk11 3 := ⟨by decide, rfl⟩
  have hzero : ¬ (primeFields.dlChameleonHash d11).ValidKey 0 0 := by
    simp [dlChameleonHash]
  have hinv : (3 : ZMod 11)⁻¹ = 4 :=
    inv_eq_of_mul_eq_one_right (show (3 : ZMod 11) * 4 = 1 by decide)
  have hforge : dlChameleonForge 11 3 4 5 2 = 2 := by
    rw [dlChameleonForge, hinv]
    decide
  refine ⟨hvalid, hzero, hforge, ?_, ?_⟩
  · simp [dlChameleonHash, primeFields, pedersenCommit]
  · simp only [dlChameleonHash, primeFields, pedersenCommit, smul_zero, add_zero]
    decide

/-! ### Concrete security and `ControlProfile` bounds over `ZMod 7` -/

section Concrete

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

private abbrev p7 : PrimeDesc := ⟨7, by decide⟩

private def p7Collider :
    ℕ → List Bool → Cslib.ProbComp WordDLCollision :=
  fun _ _ => pure ⟨[], [], [true], [false, true]⟩

private def p7InputCollider :
    ℕ → List Bool → Cslib.ProbComp WordDLCollision :=
  fun k encPk => pure ⟨[], [], [true], if k % 2 = 0 then [false, true] else encPk⟩

private theorem p7_validKey_3 :
    (primeFields.dlChameleonHash p7).ValidKey (3 : ZMod 7) 3 :=
  ⟨by decide, by
    change (3 • (1 : ZMod 7)) = 3
    decide⟩

example :
    ((3 : ZMod (primeFields.order p7)), (3 : ZMod (primeFields.order p7))) ∈
        (primeFields.dlValidKeyDist p7).support ∧
      ((0 : ZMod (primeFields.order p7)), (0 : ZMod (primeFields.order p7))) ∉
        (primeFields.dlValidKeyDist p7).support := by
  refine ⟨primeFields.mem_support_dlValidKeyDist_iff.mpr p7_validKey_3, fun h => ?_⟩
  exact (primeFields.mem_support_dlValidKeyDist_iff.mp h).1 rfl

private theorem p7_coll_0012 :
    primeFields.isWordDLChameleonCollision p7 (primeFields.encode p7 (3 : ZMod 7))
      ⟨[], [], [true], [false, true]⟩ = true := by
  have hinv3 : (3 : ZMod 7)⁻¹ = 5 := by
    have hmul : (3 : ZMod 7) * 5 = 1 := by decide
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact inv_eq_of_mul_eq_one_right hmul
  have hforge : (primeFields.dlChameleonHash p7).forge 3 0 0 1 = (2 : ZMod 7) := by
    change (0 : ZMod 7) + (0 - 1) * (3 : ZMod 7)⁻¹ = 2
    rw [hinv3]
    decide
  have hhash : (primeFields.dlChameleonHash p7).hash (3 : ZMod 7) 0 0 =
      (primeFields.dlChameleonHash p7).hash (3 : ZMod 7) 1 2 := by
    simpa [hforge] using ((primeFields.dlChameleonHash p7).hash_forge p7_validKey_3 0 0 1).symm
  rw [primeFields.isWordDLChameleonCollision_encode_iff]
  refine ⟨⟨by decide, by rfl⟩, ⟨by decide, by rfl⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, Or.inl (by decide), ?_⟩
  simpa [ofBits] using hhash

example :
    primeFields.isWordDLChameleonCollision p7 (primeFields.encode p7 (3 : ZMod 7))
        ⟨[], [], [true], [false, true]⟩ = true ∧
      Cslib.ProbComp.eval (primeFields.dlChameleonToDLAdversary p7Collider 0
        (p7, primeFields.encode p7 (3 : ZMod 7))) =
        PMF.pure (3 : ℕ).bits := by
  refine ⟨p7_coll_0012, ?_⟩
  simp only [dlChameleonToDLAdversary, dlExtractCollisionWord, p7Collider,
    Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure, PMF.pure_bind]
  change PMF.pure (if primeFields.isWordDLChameleonCollision p7 (primeFields.encode p7 (3 : ZMod 7))
      ⟨[], [], [true], [false, true]⟩ then _ else _) = _
  rw [p7_coll_0012]
  simp only [↓reduceIte]
  rfl

-- Checked input-reading non-vacuity witness: `p7InputCollider` depends non-trivially on both `k`
-- and `encPk`, `dlChameleonToDLAdversary p7InputCollider` produces distinct outputs across inputs,
-- `p7InputCollider` inhabits `WithinChameleonCollisionControl` at a single polynomial-step
-- `ControlProfile` across all `n`, and `exists_withinControlProfile_dlChameleonToDLAdversary`
-- maps it to a `WithinDiscreteLogControl` solver across all `n`.
example :
    p7InputCollider 0 [] ≠ p7InputCollider 1 [] ∧
      p7InputCollider 1 [] ≠ p7InputCollider 1 [true] ∧
      primeFields.dlChameleonToDLAdversary p7InputCollider 0
          (p7, primeFields.encode p7 (3 : ZMod 7)) ≠
        primeFields.dlChameleonToDLAdversary p7InputCollider 1
          (p7, primeFields.encode p7 (3 : ZMod 7)) ∧
      ∃ B B' : ControlProfile,
        PolynomiallyBounded B.profile ∧ PolynomiallyBounded B'.profile ∧
          (∀ n, primeFields.WithinChameleonCollisionControl n B p7InputCollider) ∧
          (∀ n, primeFields.WithinDiscreteLogControl n B'
            (primeFields.dlChameleonToDLAdversary p7InputCollider)) := by
  have hppt : IsPPTOn (encProd encUnary encBits) encWordDLCollision
      (fun input => p7InputCollider input.1 input.2) := by
    unfold p7InputCollider
    realize_ppt
  obtain ⟨B, hB, hwB⟩ := exists_withinControlProfile_of_isPPTOn hppt
  obtain ⟨kGlue, sGlue, c, dGlue, _, _, hmap⟩ :=
    primeFields.exists_withinControlProfile_dlChameleonToDLAdversary
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_,
    B, keepPrepPostControlProfile kGlue sGlue c dGlue B,
    hB, polynomiallyBounded_keepPrepPostSteps hB, hwB, fun n => hmap n B p7InputCollider (hwB n)⟩
  · have he := congrArg (fun q => (Cslib.ProbComp.eval q) ⟨[], [], [true], [false, true]⟩) h
    simp [p7InputCollider] at he
  · have he := congrArg (fun q => (Cslib.ProbComp.eval q) ⟨[], [], [true], []⟩) h
    simp [p7InputCollider] at he
  · have hcoll0 := p7_coll_0012
    have hnocoll1 :
        primeFields.isWordDLChameleonCollision p7 (primeFields.encode p7 (3 : ZMod 7))
          ⟨[], [], [true],
            encProd primeFields.encDesc encBits (p7, primeFields.encode p7 (3 : ZMod 7))⟩ =
          false := by
      rw [Bool.eq_false_iff, ne_eq, primeFields.isWordDLChameleonCollision_encode_iff]
      rintro ⟨_, _, _, hval, _, _⟩
      exact absurd hval.1 (by decide)
    have h0' :
        primeFields.isWordDLChameleonCollision p7 (ZMod.val (3 : ZMod 7)).bits
          ⟨[], [], [true], [false, true]⟩ = true := hcoll0
    have h1' :
        primeFields.isWordDLChameleonCollision p7 (ZMod.val (3 : ZMod 7)).bits
          ⟨[], [], [true], delimit (Nat.bits 7) ++ (ZMod.val (3 : ZMod 7)).bits⟩ =
          false := hnocoll1
    have hval0 :
        (Cslib.ProbComp.eval
            (primeFields.dlChameleonToDLAdversary p7InputCollider 0
              (p7, primeFields.encode p7 (3 : ZMod 7)))) (3 : ℕ).bits = 1 := by
      simp [dlChameleonToDLAdversary, dlExtractCollisionWord, p7InputCollider, h0',
        show (extractNat 7 (ofBits [false, true]) (ofBits []) (ofBits [])
          (ofBits [true])).bits = (3 : ℕ).bits by decide]
    have hval1 :
        (Cslib.ProbComp.eval
            (primeFields.dlChameleonToDLAdversary p7InputCollider 1
              (p7, primeFields.encode p7 (3 : ZMod 7)))) (3 : ℕ).bits = 0 := by
      simp [dlChameleonToDLAdversary, dlExtractCollisionWord, p7InputCollider, h1']
    have he := congrArg (fun q => (Cslib.ProbComp.eval q) (3 : ℕ).bits) h
    rw [hval0, hval1] at he
    exact one_ne_zero he

example :
    ¬ Game.SuccWithin (primeFields.dlWordKeyCollisionGame p7 (3 : ZMod 7))
      primeFields.WithinChameleonCollisionControl (fun _ _ => (1 : ℝ≥0) / 2) := by
  obtain ⟨b, _, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (primeFields.isPPTOn_dlWordTrapdoorCollider p7 (3 : ZMod 7))
  exact Game.SuccWithin.not_of_lt 0 b (primeFields.dlWordTrapdoorCollider p7 3) (hw 0) <| by
    rw [primeFields.succProbability_dlWordKeyCollisionGame_trapdoorCollider_eq_one p7
      p7_validKey_3 0]
    norm_num

example :
    ¬ Game.IndistinguishableWithin
        ((primeFields.dlChameleonHash p7).trapdoorRealGame (State := primeFields.Carrier p7)
          (fun _ => PMF.pure ((1 : ZMod 7), 0)))
        ((primeFields.dlChameleonHash p7).trapdoorIdealGame (State := primeFields.Carrier p7)
          (fun _ => PMF.pure ((1 : ZMod 7), 0)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) ∧
      ¬ Game.IndistinguishableWithin
        ((primeFields.dlChameleonHash p7).trapdoorRealGame (State := primeFields.Carrier p7)
          (fun _ => PMF.pure ((3 : ZMod 7), 2)))
        ((primeFields.dlChameleonHash p7).trapdoorIdealGame (State := primeFields.Carrier p7)
          (fun _ => PMF.pure ((3 : ZMod 7), 2)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hbad0 : ¬ (primeFields.dlChameleonHash p7).ValidKey (1 : ZMod 7) 0 := fun h => h.1 rfl
  have hbad1 : ¬ (primeFields.dlChameleonHash p7).ValidKey (3 : ZMod 7) 2 := by
    rintro ⟨_, hpk⟩
    revert hpk
    change ((2 • (1 : ZMod 7)) = 3) → False
    decide
  refine ⟨Game.IndistinguishableWithin.not_of_lt 0 ()
      (primeFields.dlInvalidKeyDistinguisher p7) trivial ?_,
    Game.IndistinguishableWithin.not_of_lt 0 ()
      (primeFields.dlInvalidKeyDistinguisher p7) trivial ?_⟩
  · rw [primeFields.advantage_trapdoor_dlInvalidKeyDistinguisher_eq_one p7 hbad0 0]
    norm_num
  · rw [primeFields.advantage_trapdoor_dlInvalidKeyDistinguisher_eq_one p7 hbad1 0]
    norm_num

/-! ### Fair-coin bridge and chameleon signature consumer over `ZMod 7` -/

/-- Executable checks for `dlChameleonForgeNat` (including `q = 2` boundary), canonical input
validity `validDLChameleonInput`, and colliding `dlChameleonWordHash` evaluations over `ZMod 7`. -/
theorem dlChameleon_fairCoin_wordHash_exec :
    dlChameleonForgeNat 2 1 0 0 1 = 1 ∧
      dlChameleonForgeNat 7 3 0 0 1 = 2 ∧
      dlChameleonForgeNat 11 3 4 5 2 = 2 ∧
      primeFields.validDLChameleonInput 0 (p7, primeFields.encode p7 (3 : ZMod 7))
        (encProd encBits encBits ([], [])) = true ∧
      primeFields.validDLChameleonInput 0 (p7, primeFields.encode p7 (3 : ZMod 7))
        (encProd encBits encBits ([false], [])) = false ∧
      isCollisionFor (Param := primeFields.Desc × List Bool) (Digest := fun _ => List Bool)
        primeFields.dlChameleonWordHash primeFields.validDLChameleonInput 0
        (p7, primeFields.encode p7 (3 : ZMod 7))
        (encProd encBits encBits ([], []))
        (encProd encBits encBits ([true], [false, true])) = true := by
  simp only [isCollisionFor, primeFields.validDLChameleonInput_encProd,
    primeFields.dlChameleonWordHash_encProd, primeFields.encodePedersenCommit_encode,
    PrimeOrderGroupFamily.pedersenCommit]
  decide

/-- Concrete non-vacuity regime check for `dlChameleonKeyGenProb` support nonemptiness and the
`2 * ε + 1 / 2^n` control bound (`n = 2`, `ε = 1 / 4` gives `3 / 4 < 1`). -/
example :
    (∃ pk sk, (pk, sk) ∈ (Cslib.ProbComp.eval (primeFields.dlChameleonKeyGenProb 2 p7)).support) ∧
      (2 * ((1 : ℝ≥0) / 4) + 1 / 2 ^ 2 < 1) := by
  obtain ⟨⟨pk, sk⟩, hmem⟩ :=
    (Cslib.ProbComp.eval (primeFields.dlChameleonKeyGenProb 2 p7)).support_nonempty
  exact ⟨⟨pk, sk, hmem⟩, by norm_num⟩

/-- Toy echo `Signature.Scheme` on `ZMod 7` exercising `ChameleonSignature.scheme` and
`adaptSig`. -/
private def echoSig7 : Signature.Scheme Unit Unit (ZMod 7) (ZMod 7) where
  keyGen := pure ((), ())
  sign _ h := pure h
  verify _ h σ := decide (σ = h)

/-- Concrete executable check of `ChameleonSignature.adaptSig` and `scheme.verify` over `ZMod 7`
(evaluated directly without rewriting by `verify_adaptSig`), plus rejection of a tampered
message. -/
example :
    let sig₁ := ChameleonSignature.adaptSig (primeFields.dlChameleonHash p7) 3 0 1 (0, 0)
    sig₁ = (2, 0) ∧
      (ChameleonSignature.scheme (primeFields.dlChameleonHash p7) (pure ((3 : ZMod 7), 3))
          echoSig7).verify ((), (3 : ZMod 7)) 1 sig₁ = true ∧
      (ChameleonSignature.scheme (primeFields.dlChameleonHash p7) (pure ((3 : ZMod 7), 3))
          echoSig7).verify ((), (3 : ZMod 7)) 2 sig₁ = false := by
  have hinv3 : (3 : ZMod 7)⁻¹ = 5 := by
    have hmul : (3 : ZMod 7) * 5 = 1 := by decide
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact inv_eq_of_mul_eq_one_right hmul
  have hforge : (primeFields.dlChameleonHash p7).forge 3 0 0 1 = (2 : ZMod 7) := by
    change (0 : ZMod 7) + (0 - 1) * (3 : ZMod 7)⁻¹ = 2
    rw [hinv3]
    decide
  dsimp only [ChameleonSignature.adaptSig]
  rw [hforge]
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-- Toy echo `WordSignatureScheme` exercising `dlChameleonSigVerify` and `dlChameleonSigAdapt`. -/
private def echoWordSig : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ m := pure m
  verify _ m σ := decide (σ = m)
  keyGen_ppt := (ComputableInPolyTime.const (([], []) : List Bool × List Bool)).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by realize_ppt
  verify_sign _ _ _ _ m σ hσ := by
    simp only [Cslib.ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hσ
    simp [hσ]

/-- Concrete word-level DL chameleon signature checks over `ZMod 7`: honest verification,
online-offline adaptation to `1`, and rejection of tampered messages, tampered signatures,
non-canonical messages (`[false]`), and non-canonical randomness (`[false]`). -/
theorem dlChameleonSig_zmod7_exec_and_boundaries :
    let encPk := primeDecodableFields.encode p7 (3 : ZMod 7)
    let sig0 := encProd encBits encBits
      ([], primeDecodableFields.encodePedersenCommit (p7, encPk, 0, 0))
    let sig1 := ChameleonSignature.dlChameleonSigAdapt primeDecodableFields p7 (3 : ℕ).bits []
      [true] sig0
    ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk [] [] sig0 =
        true ∧
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk [] [true]
        sig1 = true ∧
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk []
        [false, true] sig1 = false ∧
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk [] [true]
        (encProd encBits encBits ([false, true], [true])) = false ∧
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk [] [false]
        sig0 = false ∧
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk [] []
        (encProd encBits encBits
          ([false], primeDecodableFields.encodePedersenCommit (p7, encPk, 0, 0))) = false := by
  dsimp only
  simp only [ChameleonSignature.dlChameleonSigAdapt_encProd,
    ChameleonSignature.dlChameleonSigVerify_encProd, echoWordSig,
    primeDecodableFields.isElem_encode, primeDecodableFields.encodePedersenCommit_encode,
    PrimeOrderGroupFamily.pedersenCommit]
  decide

/-- `delimit w` with its trailing `false` terminator omitted. -/
private def delimitNoEnd (w : List Bool) : List Bool :=
  w.flatMap fun b => [true, b]

private theorem delimit_eq_delimitNoEnd_append_false (w : List Bool) :
    delimit w = delimitNoEnd w ++ [false] :=
  rfl

private theorem decode_delimitNoEnd (w : List Bool) :
    (Decoder.bits.pair Decoder.bits).decode (delimitNoEnd w) = (w, []) ∧
      (Decoder.bits.pair Decoder.bits).decode (delimitNoEnd w ++ [true]) = (w, []) := by
  induction w with
  | nil => decide
  | cons b ws ih =>
    rcases ih with ⟨ih₁, ih₂⟩
    simp only [Decoder.pair, Decoder.bits, id_eq, Prod.mk.injEq] at ih₁ ih₂ ⊢
    exact ⟨⟨by simpa only [delimitNoEnd, List.flatMap_cons, List.cons_append, List.nil_append,
        undelimit] using congrArg (b :: ·) ih₁.1, ih₁.2⟩,
      ⟨by simpa only [delimitNoEnd, List.flatMap_cons, List.cons_append, List.nil_append,
        undelimit] using congrArg (b :: ·) ih₂.1, ih₂.2⟩⟩

/-- Regression theorem over every `DecodablePrimeOrderGroupFamily` and `WordSignatureScheme`:
`dlChameleonSigVerify` rejects any non-element chameleon public key (`F.isElem (d, badPk) = false`),
the identity chameleon public key `F.encode d 0`, and malformed non-canonical signature words
`delimitNoEnd rWord` and `delimitNoEnd rWord ++ [true]`. -/
theorem dlChameleonSigVerify_rejects_invalid_pk_and_delimitNoEnd
    (F : DecodablePrimeOrderGroupFamily) (S : WordSignatureScheme) (d : F.Desc)
    (encPk badPk spk m rWord sig : List Bool)
    (hnotElem : F.isElem (d, badPk) = false) :
    ChameleonSignature.dlChameleonSigVerify F S d badPk spk m sig = false ∧
      ChameleonSignature.dlChameleonSigVerify F S d (F.encode d 0) spk m sig = false ∧
      ChameleonSignature.dlChameleonSigVerify F S d encPk spk m (delimitNoEnd rWord) = false ∧
      ChameleonSignature.dlChameleonSigVerify F S d encPk spk m (delimitNoEnd rWord ++ [true]) =
        false := by
  have hdec := decode_delimitNoEnd rWord
  have hcanon : encProd encBits encBits (rWord, []) = delimitNoEnd rWord ++ [false] := by
    simp only [encProd_apply, encBits_apply, List.append_nil, delimit_eq_delimitNoEnd_append_false]
  have hne₁ :
      encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode (delimitNoEnd rWord)) ≠
        delimitNoEnd rWord := by
    rw [hdec.1, hcanon]
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  have hne₂ :
      encProd encBits encBits
          ((Decoder.bits.pair Decoder.bits).decode (delimitNoEnd rWord ++ [true])) ≠
        delimitNoEnd rWord ++ [true] := by
    rw [hdec.2, hcanon]
    intro h
    have hlast := List.append_cancel_left h
    cases hlast
  exact ⟨ChameleonSignature.dlChameleonSigVerify_eq_false_of_isElem_false F S d badPk spk m sig
      hnotElem,
    ChameleonSignature.dlChameleonSigVerify_encode_zero F S d spk m sig,
    ChameleonSignature.dlChameleonSigVerify_eq_false_of_ne_encProd F S d encPk spk m _ hne₁,
    ChameleonSignature.dlChameleonSigVerify_eq_false_of_ne_encProd F S d encPk spk m _ hne₂⟩

/-- Concrete non-vacuous `ZMod 7` regressions: under `echoWordSig`, canonical signatures that
would otherwise pass verification fail when `encPk = primeDecodableFields.encode p7 0` (blocking
trapdoor-free randomness malleability), and malformed `delimitNoEnd` / `delimitNoEnd ++ [true]`
signature words fail even when the matching canonical `encProd encBits encBits (rWord, [])`
signature verifies. -/
theorem dlChameleonSig_zmod7_identity_pk_and_framing_regressions :
    let encPk := primeDecodableFields.encode p7 (3 : ZMod 7)
    let encPk0 := primeDecodableFields.encode p7 (0 : ZMod 7)
    let sigZeroPk0 := encProd encBits encBits
      ([], primeDecodableFields.encodePedersenCommit (p7, encPk0, 0, 0))
    let sigZeroPk1 := encProd encBits encBits
      ([true], primeDecodableFields.encodePedersenCommit (p7, encPk0, 0, 0))
    let sigCanon0 := encProd encBits encBits ([], [])
    let sigCanon1 := encProd encBits encBits ([true], [])
    ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk0 [] []
        sigZeroPk0 = false ∧
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk0 [] []
          sigZeroPk1 = false ∧
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk [] []
          sigCanon0 = true ∧
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk [] []
          (delimitNoEnd []) = false ∧
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk [] []
          (delimitNoEnd [] ++ [true]) = false ∧
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk []
          [false, false, true] sigCanon1 = true ∧
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk []
          [false, false, true] (delimitNoEnd [true]) = false ∧
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7 encPk []
          [false, false, true] (delimitNoEnd [true] ++ [true]) = false := by
  dsimp only
  simp only [ChameleonSignature.dlChameleonSigVerify, echoWordSig,
    primeDecodableFields.isElem_encode, primeDecodableFields.encodePedersenCommit_encode,
    PrimeOrderGroupFamily.pedersenCommit]
  decide

/-- Concrete completeness check over `ZMod 7` exercising both `dlChameleonSigVerify_sign_keyGen`
(fair-coin chameleon key generation emits canonical non-identity keys) and
`dlChameleonSigVerify_sign` (canonical non-identity key verification) on nonempty supports. -/
theorem dlChameleonSig_zmod7_sign_keyGen_verifies :
    (∃ chPk td sig,
      (chPk, td) ∈
        (Cslib.ProbComp.eval (primeDecodableFields.dlChameleonWordKeyGenProb 2 p7)).support ∧
      sig ∈ (Cslib.ProbComp.eval
        (ChameleonSignature.dlChameleonSigSign primeDecodableFields echoWordSig 2 p7
          (dropDelimited chPk) [] [])).support ∧
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7
        (dropDelimited chPk) [] [] sig = true) ∧
    (∀ sig ∈ (Cslib.ProbComp.eval
        (ChameleonSignature.dlChameleonSigSign primeDecodableFields echoWordSig 2 p7
          (primeDecodableFields.encode p7 (3 : ZMod 7)) [] [])).support,
      ChameleonSignature.dlChameleonSigVerify primeDecodableFields echoWordSig p7
        (primeDecodableFields.encode p7 (3 : ZMod 7)) [] [] sig = true) := by
  have hkeys : (([], []) : List Bool × List Bool) ∈
      (Cslib.ProbComp.eval (echoWordSig.keyGen 2)).support := by
    simp only [echoWordSig, Cslib.ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff]
  have hm : primeDecodableFields.ValidPedersenMessage p7 [] := ⟨by decide, by decide⟩
  have hpkElem : primeDecodableFields.isElem (p7, primeDecodableFields.encode p7 (3 : ZMod 7)) =
      true :=
    primeDecodableFields.isElem_encode p7 (3 : ZMod 7)
  have hpkNe : primeDecodableFields.encode p7 (3 : ZMod 7) ≠
      primeDecodableFields.encode p7 (0 : ZMod 7) := by
    decide
  obtain ⟨⟨chPk, td⟩, hch⟩ :=
    (Cslib.ProbComp.eval (primeDecodableFields.dlChameleonWordKeyGenProb 2 p7)).support_nonempty
  obtain ⟨sig, hsig⟩ :=
    (Cslib.ProbComp.eval (ChameleonSignature.dlChameleonSigSign primeDecodableFields echoWordSig 2
      p7 (dropDelimited chPk) [] [])).support_nonempty
  exact ⟨⟨chPk, td, sig, hch, hsig,
      ChameleonSignature.dlChameleonSigVerify_sign_keyGen primeDecodableFields echoWordSig hch hkeys
        hm hsig⟩,
    fun sig' hsig' =>
      ChameleonSignature.dlChameleonSigVerify_sign primeDecodableFields echoWordSig hpkElem hpkNe
        hkeys hm hsig'⟩

/-- Concrete Schnorr group `(p = 7, q = 3, g = 2)` of prime order `3` inside `(ZMod 7)ˣ`. -/
private abbrev schnorr7_3_2 : schnorrDecodableGroups.Desc :=
  ⟨7, 3, 2, by decide, by decide, by decide, by decide, by decide⟩

/-- Universal Schnorr-group subgroup and canonical-key validation regressions: for every
`d : SchnorrGroup.Desc`, `dlChameleonSigVerify` rejects the zero-residue key `[]`, padded identity
`[true, false]`, unreduced identity `(d.modulus + 1).bits`, and (whenever `d.order` is odd) the
canonical reduced order-2 twist key `(d.modulus - 1).bits`. -/
theorem dlChameleonSigVerify_schnorr_rejects_nonSubgroup_and_nonCanonical_pks
    (S : WordSignatureScheme) (d : SchnorrGroup.Desc) (spk m sig : List Bool) :
    ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups S d [] spk m sig = false ∧
      ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups S d [true, false] spk m sig =
        false ∧
      ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups S d (d.modulus + 1).bits spk m
          sig = false ∧
      (d.order % 2 = 1 →
        ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups S d (d.modulus - 1).bits spk
            m sig = false) := by
  have h0 : schnorrDecodableGroups.isElem (d, []) = false := by
    simp only [schnorrDecodableGroups_isElem, SchnorrGroup.isElem, ofBits, List.foldr_nil,
      lt_self_iff_false, false_and, decide_false, Bool.and_false]
  have hpad : schnorrDecodableGroups.isElem (d, [true, false]) = false := by
    simp only [schnorrDecodableGroups_isElem, SchnorrGroup.isElem]
    have hneq : (encNat (ofBits [true, false]) == [true, false]) = false := by decide
    simp only [hneq, Bool.false_and]
  have hunred : schnorrDecodableGroups.isElem (d, (d.modulus + 1).bits) = false := by
    have hnotlt : ¬ (d.modulus + 1 < d.modulus) := by omega
    simp only [schnorrDecodableGroups_isElem, SchnorrGroup.isElem, ofBits_bits, hnotlt, false_and,
      and_false, decide_false, Bool.and_false]
  refine ⟨ChameleonSignature.dlChameleonSigVerify_eq_false_of_isElem_false schnorrDecodableGroups
      S d [] spk m sig h0,
    ChameleonSignature.dlChameleonSigVerify_eq_false_of_isElem_false schnorrDecodableGroups
      S d [true, false] spk m sig hpad,
    ChameleonSignature.dlChameleonSigVerify_eq_false_of_isElem_false schnorrDecodableGroups
      S d (d.modulus + 1).bits spk m sig hunred,
    fun hodd => ?_⟩
  have htwist : schnorrDecodableGroups.isElem (d, (d.modulus - 1).bits) = false := by
    have hp3 : 3 ≤ d.modulus := by
      have := d.one_lt_generator
      have := d.generator_lt
      omega
    have hpowNe : (d.modulus - 1) ^ d.order % d.modulus ≠ 1 := by
      intro hpow
      have hcast : (((d.modulus - 1) ^ d.order : ℕ) : ZMod d.modulus) = 1 := by
        rw [← ZMod.natCast_mod, hpow, Nat.cast_one]
      have hsub : ((d.modulus - 1 : ℕ) : ZMod d.modulus) = -1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [Nat.cast_pow, hsub, Odd.neg_one_pow (Nat.odd_iff.mpr hodd)] at hcast
      have h2 : (2 : ZMod d.modulus) = 0 := by
        rw [← one_add_one_eq_two]
        exact (congrArg (1 + ·) hcast.symm).trans (add_neg_cancel 1)
      have hdvd : d.modulus ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d.modulus).mp (by simpa using h2)
      have hle : d.modulus ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    simp only [schnorrDecodableGroups_isElem, SchnorrGroup.isElem, ofBits_bits, hpowNe, and_false,
      decide_false, Bool.and_false]
  exact ChameleonSignature.dlChameleonSigVerify_eq_false_of_isElem_false schnorrDecodableGroups
    S d (d.modulus - 1).bits spk m sig htwist

/-- Concrete positive and negative Schnorr-group witness on `(7, 3, 2)` under `echoWordSig`:
a canonical generator key (`2.bits`) verifies honestly, adapts from `m = 0` to `m = 1` via
`dlChameleonSigAdapt`, and satisfies `dlChameleonSigVerify_sign_keyGen` on nonempty support,
whereas all five invalid keys (`[]` zero residue, `[true]` identity, `[true, false]` padded
identity, `(7 + 1).bits` unreduced identity, and `(7 - 1).bits` order-2 twist) are rejected even on
matching canonical signatures whose underlying Pedersen commitments collide. -/
theorem dlChameleonSig_schnorr7_3_2_positive_and_negative_witnesses :
    let encPk := schnorrDecodableGroups.encode schnorr7_3_2
      (schnorrDecodableGroups.generator schnorr7_3_2)
    let sig0 := encProd encBits encBits
      ([], schnorrDecodableGroups.encodePedersenCommit (schnorr7_3_2, encPk, 0, 0))
    let sig1 := ChameleonSignature.dlChameleonSigAdapt schnorrDecodableGroups schnorr7_3_2 [true]
      [] [true] sig0
    let sigZero := encProd encBits encBits ([true], [])
    let sigId := encProd encBits encBits ([], [true])
    let sigTwist2 := encProd encBits encBits ([false, true], [true])
    (schnorrDecodableGroups.encodePedersenCommit (schnorr7_3_2, [], 0, 1) = [] ∧
      schnorrDecodableGroups.encodePedersenCommit (schnorr7_3_2, [], 1, 1) = [] ∧
      schnorrDecodableGroups.encodePedersenCommit (schnorr7_3_2, (7 - 1).bits, 0, 0) = [true] ∧
      schnorrDecodableGroups.encodePedersenCommit (schnorr7_3_2, (7 - 1).bits, 0, 2) = [true] ∧
      ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups echoWordSig schnorr7_3_2
          encPk [] [] sig0 = true ∧
      ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups echoWordSig schnorr7_3_2
          encPk [] [true] sig1 = true ∧
      ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups echoWordSig schnorr7_3_2
          encPk [] [false, true] sig1 = false ∧
      ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups echoWordSig schnorr7_3_2
          [] [] [true] sigZero = false ∧
      ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups echoWordSig schnorr7_3_2
          [true] [] [] sigId = false ∧
      ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups echoWordSig schnorr7_3_2
          [true, false] [] [] sigId = false ∧
      ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups echoWordSig schnorr7_3_2
          (7 + 1).bits [] [] sigId = false ∧
      ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups echoWordSig schnorr7_3_2
          (7 - 1).bits [] [] sigId = false ∧
      ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups echoWordSig schnorr7_3_2
          (7 - 1).bits [] [] sigTwist2 = false) ∧
    (∃ chPk td sig,
      (chPk, td) ∈ (Cslib.ProbComp.eval
        (schnorrDecodableGroups.dlChameleonWordKeyGenProb 2 schnorr7_3_2)).support ∧
      sig ∈ (Cslib.ProbComp.eval
        (ChameleonSignature.dlChameleonSigSign schnorrDecodableGroups echoWordSig 2 schnorr7_3_2
          (dropDelimited chPk) [] [])).support ∧
      ChameleonSignature.dlChameleonSigVerify schnorrDecodableGroups echoWordSig schnorr7_3_2
        (dropDelimited chPk) [] [] sig = true) := by
  dsimp only
  have hkeys : (([], []) : List Bool × List Bool) ∈
      (Cslib.ProbComp.eval (echoWordSig.keyGen 2)).support := by
    simp only [echoWordSig, Cslib.ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff]
  have hm : schnorrDecodableGroups.ValidPedersenMessage schnorr7_3_2 [] := ⟨by decide, by decide⟩
  obtain ⟨⟨chPk, td⟩, hch⟩ := (Cslib.ProbComp.eval
    (schnorrDecodableGroups.dlChameleonWordKeyGenProb 2 schnorr7_3_2)).support_nonempty
  obtain ⟨sig, hsig⟩ := (Cslib.ProbComp.eval
    (ChameleonSignature.dlChameleonSigSign schnorrDecodableGroups echoWordSig 2 schnorr7_3_2
      (dropDelimited chPk) [] [])).support_nonempty
  refine ⟨?_, ⟨chPk, td, sig, hch, hsig,
    ChameleonSignature.dlChameleonSigVerify_sign_keyGen schnorrDecodableGroups echoWordSig hch hkeys
      hm hsig⟩⟩
  have hgen : schnorrDecodableGroups.encode schnorr7_3_2
      (schnorrDecodableGroups.generator schnorr7_3_2) = [false, true] :=
    SchnorrGroup.encode_generator schnorr7_3_2
  simp only [ChameleonSignature.dlChameleonSigAdapt_encProd,
    ChameleonSignature.dlChameleonSigVerify_encProd, echoWordSig,
    schnorrDecodableGroups_isElem, hgen]
  decide

end Concrete

end CslibFrontierTests.Crypto.ChameleonHash

end ChameleonHashSection
