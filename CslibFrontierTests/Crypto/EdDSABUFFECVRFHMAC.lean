/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.PseudorandomFunction.HMAC
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.ECVRF
import CslibFrontier.Crypto.Protocols.EdDSABUFF
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# RFC 8032 EdDSA BUFF & Cofactor Taxonomy, RFC 9381 ECVRF, and RFC 2104 HMAC Tests

Ordinary `module` client checks and non-vacuity witnesses covering all three protocols:

1. **Key-Prefixed Prime-Order Schnorr and RFC 8032 EdDSA Cofactor Taxonomy (`EdDSABUFF`)**:
   - Concrete torsion-order and policy classification checks (`order2Point`, `order4Point`,
     `order8Point`, `isSmallOrderPoint`, `isPrimeOrderPoint`, `verifyWithPolicy`), plus the
     small-order MBS / dual-malicious-key EO witness
     (`smallOrder_key_breaks_mbs_and_maliciousKey_eo`) paired with
     `keygen_ne_encodePoint_of_smallOrder`.
   - Instantiations of defensive counterexamples: cofactored vs. cofactorless verification
     divergence (`cofactored_accepts_cofactorless_rejects_of_torsion_R`) and missing-`pk`
     plain-Schnorr DEO break (`plainSchnorr_deo_break` concretely over `ZMod 23`).
   - Positive and negative witnesses for `eddsaVerifyBits` and `eddsaStrictVerifyBits` on
     `primeFields` over `ZMod 23` (valid signature acceptance, canonical identity-key
     `primeFields.encode d23 0` rejection, non-canonical `z ≥ q` and trailing-zero bit-string
     rejection, completeness `eddsaNativeROMScheme_correct` / `eddsaStrictNativeROMScheme_correct`,
     and `computableInPolyTime_eddsaStrictVerifyBits`).
   - Typed BUFF alignment (`eddsaTypedROMScheme_verify`, `eddsaTypedROMScheme_correct`,
     `ed25519SubgroupROMScheme_correct`, `verifyStrict_encode_eq_ed25519Subgroup_verify`,
     `eddsa_mbs_rom_le`, `eddsa_ceo_rom_le`, `eddsa_deo_rom_le`, `eddsa_nr_rom_le`, and a negative
     witness showing `eddsaTypedROMScheme.verify` rejects `(pk = 0, σ = (0, 0))` while unguarded
     Schnorr accepts).
   - Asymptotic uniform strict-PPT `eufCma_eddsaNativeROMScheme` and
     `sufCma_eddsaStrictNativeROMScheme` instantiated with an oversized challenge width
     `width n = 2 * n + 512` (so `2 ^ width n` strictly exceeds the Bertrand-prime group order
     `2 ^ n < p ≤ 2^(n+1)`), with all non-hardness hypotheses discharged unconditionally and
     applied to `adaptiveEdDSAForger`.
2. **RFC 9381 ECVRF (`ECVRF`)**:
   - Kernel-checked `ecvrfDecodeProof_mk` round-trip, concrete
     `ecvrf_ed25519_maliciousKey_uniqueness_rom_le`, `cofactor_smul_uniform_eq` on `ZMod 23`,
     non-vacuous DDH pseudorandomness (`ecvrfWord_singleChallenge_pseudorandom_of_ddh`), and a
     checked negative witness showing DDH failure over `primeFields` (`p = 3`) breaks ECVRF
     pseudorandomness.
3. **RFC 2104 Single-Key HMAC and `NMAC → HMAC` Reduction (`PseudorandomFunction.HMAC`)**:
   - Kernel-checked `rfc2104IpadBits` / `rfc2104OpadBits` distinctness and concrete word-level
     `hmacWord_eq_nmac` evaluation.
   - Non-vacuity of `isOraclePPT_hmacToDualRK`, `PseudorandomFunctionOver.hmac_indistinguishable`,
     and the equal-pad defensive counterexample (`advantage_hmacEqualPadDistinguisher_eq` =
     `15 / 16` at `n = 4`, `not_hmacDualRK_indistinguishable_of_eq_pads`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.EdDSABUFFECVRFHMAC

open Cslib Cslib.Crypto Cslib.Crypto.Ed25519 Cslib.Crypto.HMAC Cslib.Crypto.PRF
open Cslib.Crypto.Curve25519 hiding basePoint
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ECVRF
open Cslib.Crypto.Protocols.EdDSABUFF Cslib.Crypto.Protocols.ROMSignature
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-! ### 1. RFC 8032 EdDSA Cofactor Taxonomy, BUFF, EUF-CMA, and SUF-CMA -/

-- Classification of small-order torsion points vs. the prime-order base point.
example :
    isSmallOrderPoint Ed25519.order2Point = true ∧
      isSmallOrderPoint order4Point = true ∧
      isSmallOrderPoint order8Point = true ∧
      isSmallOrderPoint Ed25519.basePoint = false ∧
      isPrimeOrderPoint Ed25519.basePoint = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [isSmallOrderPoint_eq_true_iff, eight_smul_order2Point]
  · simp [isSmallOrderPoint_eq_true_iff, eight_smul_order4Point]
  · simp [isSmallOrderPoint_eq_true_iff, eight_smul_order8Point]
  · simp [Bool.eq_false_iff, isSmallOrderPoint_eq_true_iff, basePoint_not_smallOrder]
  · simp [isPrimeOrderPoint_eq_true_iff, AddSubgroup.mem_zmultiples]

-- Small-order keys break MBS and dual-malicious-key EO under cofactored `Ed25519.verify`, and
-- neither `encodePoint 0` nor `encodePoint order2Point` lies in `Set.range Ed25519.keygen`.
example (msg₁ msg₂ : List Byte) :
    let pk₁ := encodePoint (0 : Ed25519Point)
    let pk₂ := encodePoint Ed25519.order2Point
    let sig := encodePoint (0 : Ed25519Point) ++ natToBytesLE 32 0
    pk₁ ≠ pk₂ ∧
      Ed25519.verify pk₁ msg₁ sig = true ∧
      Ed25519.verify pk₁ msg₂ sig = true ∧
      Ed25519.verify pk₂ msg₁ sig = true ∧
      Ed25519.verify pk₂ msg₂ sig = true ∧
      verifyStrict pk₁ msg₁ sig = false ∧
      verifyStrict pk₂ msg₁ sig = false ∧
      pk₁ ∉ Set.range Ed25519.keygen ∧
      pk₂ ∉ Set.range Ed25519.keygen := by
  have h := smallOrder_key_breaks_mbs_and_maliciousKey_eo msg₁ msg₂
  have hrej : ∀ {A : Ed25519Point}, 8 • A = 0 →
      verifyStrict (encodePoint A) msg₁ (encodePoint (0 : Ed25519Point) ++ natToBytesLE 32 0) =
        false := fun hA => Bool.eq_false_iff.mpr fun ht => by
    rw [verifyStrict, verifyWithPolicy_eq_true_iff] at ht
    obtain ⟨_, _, A', _, hdec, _, _, h8, _⟩ := ht
    rw [decodePoint_encodePoint] at hdec
    exact h8 rfl (by rw [← Option.some.inj hdec]; exact hA)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
    hrej (smul_zero 8), hrej eight_smul_order2Point,
    fun ⟨sk, hsk⟩ => keygen_ne_encodePoint_of_smallOrder sk (smul_zero 8) hsk,
    fun ⟨sk, hsk⟩ => keygen_ne_encodePoint_of_smallOrder sk eight_smul_order2Point hsk⟩

-- Defensive Counterexample 1a: concrete cofactored vs. cofactorless divergence via torsion R.
example :
    let sk := List.replicate 32 (0 : Byte)
    let msg : List Byte := [0x01]
    let sig := torsionPerturbedSig sk msg 5 order8Point
    sig.length = 64 ∧
      Ed25519.verify (Ed25519.keygen sk) msg sig = true ∧
      verifyCofactorless (Ed25519.keygen sk) msg sig = false :=
  ⟨length_torsionPerturbedSig _ _ _ _,
    cofactored_accepts_cofactorless_rejects_of_torsion_R _ _ 5
      eight_smul_order8Point order8Point_ne_zero⟩

-- Defensive Counterexample 1b: omitting `pk` from the challenge hash breaks DEO concretely over
-- `ZMod 23`: `17 • 1 = 2 + 3 • 5` yields `pk₂ = (7⁻¹ * 3) • 5 ≠ 5` verifying the same `(2, 17)`.
private local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

example :
    let pk₁ : ZMod 23 := 5
    let R : ZMod 23 := 2
    let S : ZMod 23 := 17
    let c₁ : ZMod 23 := 3
    let c₂ : ZMod 23 := 7
    let pk₂ : ZMod 23 := (c₂⁻¹ * c₁) • pk₁
    pk₂ ≠ pk₁ ∧ S • (1 : ZMod 23) = R + c₂ • pk₂ :=
  plainSchnorr_deo_break (q := 23) (g := (1 : ZMod 23))
    (by decide) (by decide) (by decide) (by decide)

-- Concrete non-vacuity of `eddsaStrictVerifyBits` on `primeFields` over `ZMod 23`:
-- `pk = 5`, `r = 2`, `c = 3`, `z = 17` (`17 = 2 + 3 * 5 mod 23`).
private def d23 : PrimeDesc := ⟨23, by norm_num⟩

example :
    eddsaStrictVerifyBits primeFields d23 ((5 : ℕ).bits) [true]
      (encProd encBits encBits ((2 : ℕ).bits, (17 : ℕ).bits)) ((3 : ℕ).bits) = true := by
  simp only [eddsaStrictVerifyBits, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Decoder.decode_enc]
  refine ⟨⟨⟨by decide, trivial⟩, by decide⟩, ?_⟩
  let u : primeFields.Carrier d23 := (5 : ZMod 23)
  have hu : ((5 : ℕ).bits) = primeFields.encode d23 u := by decide
  rw [hu, PrimeOrderGroupFamily.encodeSchnorrVerify_eq_true_iff]
  decide

-- Non-canonical responses (`17 + 23 = 40 ≥ 23`, and trailing-zero bit list `(17).bits ++ [false]`)
-- are both rejected by `eddsaStrictVerifyBits`.
example :
    eddsaStrictVerifyBits primeFields d23 ((5 : ℕ).bits) [true]
      (encProd encBits encBits ((2 : ℕ).bits, (40 : ℕ).bits)) ((3 : ℕ).bits) = false ∧
    eddsaStrictVerifyBits primeFields d23 ((5 : ℕ).bits) [true]
      (encProd encBits encBits ((2 : ℕ).bits, (17 : ℕ).bits ++ [false])) ((3 : ℕ).bits) =
      false := by
  constructor
  · have hne : (40 : ℕ) ≠ 40 % primeFields.order d23 := by decide
    simp only [eddsaStrictVerifyBits, Decoder.decode_enc]
    simp [hne]
  · have hne : (17 : ℕ).bits ++ [false] ≠ (ofBits ((17 : ℕ).bits ++ [false]) %
        primeFields.order d23).bits := by decide
    simp only [eddsaStrictVerifyBits, Decoder.decode_enc]
    simp [hne]

-- Negative witness for canonical identity-key rejection: both `eddsaVerifyBits` and
-- `eddsaStrictVerifyBits` reject `pk = primeFields.encode d23 0` on `(R = 0, z = [])` for every
-- message and challenge.
example (msg c : List Bool) :
    let zpk := primeFields.encode d23 0
    let sig := encProd encBits encBits (zpk, [])
    eddsaVerifyBits primeFields d23 zpk msg sig c = false ∧
      eddsaStrictVerifyBits primeFields d23 zpk msg sig c = false := by
  simp [eddsaVerifyBits, eddsaStrictVerifyBits]

-- Positive completeness and plain polytime verification witnesses for the native schemes.
example :
    (eddsaNativeROMScheme primeFields 1 d23 4).Correct ∧
      (eddsaStrictNativeROMScheme primeFields 1 d23 4).Correct ∧
      ComputableInPolyTime
        (fun (d, pk, msg, sig, roOut) => eddsaStrictVerifyBits primeFields d pk msg sig roOut)
        (encProd primeFields.encDesc (encProd encBits (encProd encBits (encProd encBits encBits))))
        encBool :=
  ⟨eddsaNativeROMScheme_correct primeFields 1 d23 4,
   eddsaStrictNativeROMScheme_correct primeFields 1 d23 4,
   computableInPolyTime_eddsaStrictVerifyBits primeFields⟩

-- Typed scheme verifier interface, completeness on `ZMod 23` and `Ed25519Subgroup`, algebraic
-- bridge to `Taxonomy.verifyStrict` via `OracleComp.interpret (m := Id)`, and negative witness
-- showing `eddsaTypedROMScheme.verify` rejects `(pk = 0, σ = (0, 0))` with probability 1 while
-- unguarded Schnorr accepts for every challenge.
example :
    (∀ (pk : ZMod 23) (m : Bool) (σ : ZMod 23 × ZMod 23),
        (eddsaTypedROMScheme (M := Bool) (Function.Embedding.refl (ZMod 23))
          (1 : ZMod 23)).verify pk m σ =
          (fun c => decide (pk ≠ 0) &&
            (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod 23)) (1 : ZMod 23)).verify
              pk σ.1 c σ.2) <$> OracleComp.query (σ.1, pk, m)) ∧
      (eddsaTypedROMScheme (M := Bool) (Function.Embedding.refl (ZMod 23)) (1 : ZMod 23)).Correct ∧
      (ed25519SubgroupROMScheme (M := List Byte)
        (Function.Embedding.refl (ZMod Ed25519.ell25519))).Correct ∧
      (∀ (pk R : Ed25519Subgroup) (S : ZMod Ed25519.ell25519) (msg : List Byte),
        let sha512ModL :
            Ed25519Subgroup × Ed25519Subgroup × List Byte → Id (ZMod Ed25519.ell25519) :=
          fun (R', pk', m') =>
            (bytesToNatLE (SHA2.sha512Bytes
              (encodePoint R'.val ++ encodePoint pk'.val ++ m')) :
              ZMod Ed25519.ell25519)
        verifyStrict (encodePoint pk.val) msg (encodePoint R.val ++ natToBytesLE 32 S.val) =
          (OracleComp.interpret (m := Id) sha512ModL
            ((ed25519SubgroupROMScheme (Function.Embedding.refl (ZMod Ed25519.ell25519))).verify
              pk msg (R, S))).run) ∧
      ((OracleComp.interpret (ROMSignature.oracle (ZMod 23))
          ((eddsaTypedROMScheme (M := Bool) (Function.Embedding.refl (ZMod 23))
            (1 : ZMod 23)).verify 0 false (0, 0))).run []).map Prod.fst = PMF.pure false ∧
      (∀ c : ZMod 23,
        (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod 23)) (1 : ZMod 23)).verify
          0 0 c 0 = true) := by
  refine ⟨fun pk m σ => eddsaTypedROMScheme_verify _ _ pk m σ,
    eddsaTypedROMScheme_correct _ (by decide), ed25519SubgroupROMScheme_correct _,
    verifyStrict_encode_eq_ed25519Subgroup_verify, eddsaTypedROMScheme_verify_zero _ _ _ _ _,
    fun c => SigmaProtocol.schnorr_accepts_iff.mpr (by simp)⟩

-- Concrete non-vacuity of BUFF ROM bounds (MBS, CEO, DEO, NR) on `ZMod 23` with 0-query programs.
private def dummyMBS :
    ProbOracleComp (fun _ : ZMod 23 × ZMod 23 × Bool => ZMod 23)
      (ZMod 23 × Bool × Bool × (ZMod 23 × ZMod 23)) :=
  pure (1, false, true, (0, 0))

private def dummyCEO :
    ProbOracleComp (fun _ : ZMod 23 × ZMod 23 × Bool => ZMod 23)
      (ZMod 23 × ZMod 23 × Bool × (ZMod 23 × ZMod 23)) :=
  pure (1, 2, false, (0, 0))

private def dummyDEO :
    ProbOracleComp (fun _ : ZMod 23 × ZMod 23 × Bool => ZMod 23)
      (ZMod 23 × ZMod 23 × Bool × Bool × (ZMod 23 × ZMod 23)) :=
  pure (1, 2, false, true, (0, 0))

private def dummyNR (_ : ZMod 23) (_ : ZMod 23 × ZMod 23) (_ : Unit) :
    ProbOracleComp (ROMSignature.ForgerSpec Bool (ZMod 23 × ZMod 23 × Bool) (ZMod 23 × ZMod 23)
      (ZMod 23)) (ZMod 23 × (ZMod 23 × ZMod 23)) :=
  pure (1, (0, 0))

example :
    (Game.succProbability (eddsaMBSGame (Function.Embedding.refl (ZMod 23)) (1 : ZMod 23)
        dummyMBS) : ℝ) ≤ (Nat.choose 2 2 : ℝ) / Fintype.card (ZMod 23) ∧
      (Game.succProbability (eddsaCEOGame (Function.Embedding.refl (ZMod 23)) (1 : ZMod 23)
        dummyCEO) : ℝ) ≤ (Nat.choose 2 2 : ℝ) / Fintype.card (ZMod 23) ∧
      (Game.succProbability (eddsaDEOGame (Function.Embedding.refl (ZMod 23)) (1 : ZMod 23)
        dummyDEO) : ℝ) ≤ (Nat.choose 2 2 : ℝ) / Fintype.card (ZMod 23) ∧
      (Game.succProbability (eddsaNRGame (Function.Embedding.refl (ZMod 23)) (1 : ZMod 23)
        (fun _ => (PMF.uniformOfFintype Bool).map fun m => (m, ())) dummyNR) : ℝ) ≤
        2 * (0 : ℝ) * ((2 : ℝ≥0)⁻¹ : ℝ) + ((0 + 0 * 0 + Nat.choose 0 2 : ℕ) : ℝ) / 23 +
          1 / Fintype.card (ZMod 23) := by
  refine ⟨eddsa_mbs_rom_le _ _ (OracleComp.IsCostBounded.pure _ 0),
    eddsa_ceo_rom_le _ _ (OracleComp.IsCostBounded.pure _ 0),
    eddsa_deo_rom_le _ _ (OracleComp.IsCostBounded.pure _ 0), ?_⟩
  simpa [dummyNR] using eddsa_nr_rom_le (Function.Embedding.refl (ZMod 23)) (1 : ZMod 23)
    (fun _ => (PMF.uniformOfFintype Bool).map fun m => (m, ())) (δ := (2 : ℝ≥0)⁻¹)
    (fun _ _ m => by
      have hmap : ((PMF.uniformOfFintype Bool).map fun b => (b, ())).map Prod.snd () = 1 := by
        rw [PMF.map_comp]
        simp only [Function.comp_def, PMF.map_apply, PMF.uniformOfFintype_apply, ↓reduceIte,
          Fintype.card_bool, Nat.cast_ofNat, tsum_fintype, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      have hpt : ((PMF.uniformOfFintype Bool).map fun b => (b, ())) (m, ()) = (2 : ℝ≥0∞)⁻¹ := by
        rw [PMF.map_apply, tsum_eq_single m fun b hb => by simp [hb.symm]]
        simp [PMF.uniformOfFintype_apply]
      simp [hmap, hpt, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat])
    (A := dummyNR)
    (fun _ _ _ => OracleComp.IsCostBounded.pure (1, (0, 0)) 0)
    (fun _ _ _ => OracleComp.IsCostBounded.pure (1, (0, 0)) 0)

-- Non-trivial `< 1` CMA NR instantiation on `ZMod 23`: `pk₁`-dependent sampler `D pk₁` drawing
-- `(u + pk₁, decide (pk₁ = 1))` with conditional min-entropy `δ = 1 / 23`, and an adaptive
-- adversary making `Qs = 1` signing query and `Qro = 1` random-oracle query, yielding bound
-- `5 / 23 < 1`.
private def cmaNRAdversary (pk₁ : ZMod 23) (σ₁ : ZMod 23 × ZMod 23) (aux : Bool) :
    ProbOracleComp (ROMSignature.ForgerSpec (ZMod 23) (ZMod 23 × ZMod 23 × ZMod 23)
      (ZMod 23 × ZMod 23) (ZMod 23)) (ZMod 23 × (ZMod 23 × ZMod 23)) := do
  let m' : ZMod 23 := if aux then 1 else 2
  let _ ← ProbOracleComp.query (Sum.inl m')
  let _ ← ProbOracleComp.query (Sum.inr (σ₁.1, pk₁, m'))
  return (pk₁ + 1, σ₁)

example :
    let D : ZMod 23 → PMF (ZMod 23 × Bool) :=
      fun pk₁ => (PMF.uniformOfFintype (ZMod 23)).map fun u => (u + pk₁, decide (pk₁ = 1))
    (Game.succProbability (eddsaNRGame (Function.Embedding.refl (ZMod 23)) (1 : ZMod 23)
        D cmaNRAdversary) : ℝ) ≤ 5 / 23 ∧
      (Game.succProbability (eddsaNRGame (Function.Embedding.refl (ZMod 23)) (0 : ZMod 23)
        D cmaNRAdversary) : ℝ) ≤ 5 / 23 ∧
      (5 / 23 : ℝ) < 1 := by
  intro D
  have hD : ∀ (pk₁ : ZMod 23) (aux : Bool) (m : ZMod 23),
      ((D pk₁) (m, aux)).toNNReal ≤
        ((23 : ℝ≥0)⁻¹) * (((D pk₁).map Prod.snd) aux).toNNReal := by
    intro pk₁ aux m
    by_cases haux : aux = decide (pk₁ = 1)
    · subst haux
      have hmap : ((D pk₁).map Prod.snd) (decide (pk₁ = 1)) = 1 := by
        simp only [D, PMF.map_comp, Function.comp_def, PMF.map_apply, PMF.uniformOfFintype_apply,
          ↓reduceIte, ZMod.card, Nat.cast_ofNat, tsum_fintype, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      have hpt : (D pk₁) (m, decide (pk₁ = 1)) = (23 : ℝ≥0∞)⁻¹ := by
        rw [show D pk₁ = (PMF.uniformOfFintype (ZMod 23)).map fun u => (u + pk₁, decide (pk₁ = 1))
          from rfl, PMF.map_apply,
          tsum_eq_single (m - pk₁) fun u hu => by
            simp only [Prod.mk.injEq, and_true, ite_eq_right_iff]
            intro heq; exact absurd (eq_sub_of_add_eq heq.symm) hu]
        simp [PMF.uniformOfFintype_apply]
      simp [hmap, hpt, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    · have hzero : (D pk₁) (m, aux) = 0 := by
        simp [D, PMF.map_apply, haux]
      simp [hzero]
  have hQs : ∀ pk₁ σ₁ aux,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) ROMSignature.signingCost)
        (cmaNRAdversary pk₁ σ₁ aux) 1 := fun pk₁ σ₁ aux =>
    (ProbOracleComp.isCostBounded_query ROMSignature.signingCost (Sum.inl _)).bind fun _ =>
      (ProbOracleComp.isCostBounded_query ROMSignature.signingCost (Sum.inr _)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  have hQro : ∀ pk₁ σ₁ aux,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) ROMSignature.hashCost)
        (cmaNRAdversary pk₁ σ₁ aux) 1 := fun pk₁ σ₁ aux =>
    (ProbOracleComp.isCostBounded_query ROMSignature.hashCost (Sum.inl _)).bind fun _ =>
      (ProbOracleComp.isCostBounded_query ROMSignature.hashCost (Sum.inr _)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  have hle₁ := eddsa_nr_rom_le (Function.Embedding.refl (ZMod 23)) (1 : ZMod 23) D hD hQs hQro
  have hle₀ := eddsa_nr_rom_le (Function.Embedding.refl (ZMod 23)) (0 : ZMod 23) D hD hQs hQro
  exact ⟨hle₁.trans_eq (by norm_num [ZMod.card]), hle₀.trans_eq (by norm_num [ZMod.card]),
    by norm_num⟩

-- Unconditional parameter-hypothesis non-vacuity for `eufCma_eddsaNativeROMScheme` and
-- `sufCma_eddsaStrictNativeROMScheme` via Bertrand primes over `primeFields`, plus concrete
-- instantiation on an explicit adaptive `IsOraclePPT` native word forger.
private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private noncomputable def bertrandPrime (n : ℕ) : primeFields.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrime n)).length := by
  refine PolynomiallyBounded.of_forall_le 2 1 fun n => ?_
  change (exists_bertrandPrime n).choose.bits.length ≤ _
  have hle := (exists_bertrandPrime n).choose_spec.2.2
  have hsize : (exists_bertrandPrime n).choose.size ≤ n + 2 := by
    apply Nat.size_le.mpr
    have hpos := Nat.two_pow_pos n
    rw [pow_succ, pow_succ]
    omega
  rw [Nat.size_eq_bits_len, pow_one]
  omega

-- Oversized challenge width `2 * n + 512` has `2 ^ (2 * n + 512)` strictly exceeding
-- `primeFields.order (bertrandPrime n)` for every `n`, verifying that `eufCma_eddsaNativeROMScheme`
-- and `sufCma_eddsaStrictNativeROMScheme` require no `2 ^ width n ≤ q` upper bound.
private def oversizedWidth (n : ℕ) : ℕ := 2 * n + 512

private theorem computableInPolyTime_oversizedWidth :
    ComputableInPolyTime oversizedWidth encUnary encUnary := by
  realize_ppt [oversizedWidth]

private theorem negligible_oversizedWidth :
    Negligible fun n => (1 / 2 ^ oversizedWidth n : ℝ≥0) :=
  negligible_inv_two_pow_of_le fun n => by dsimp [oversizedWidth]; omega

example :
    (PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrime n)).length) ∧
      ComputableInPolyTime oversizedWidth encUnary encUnary ∧
      (∀ n, primeFields.order (bertrandPrime n) < 2 ^ oversizedWidth n) ∧
      Negligible (fun n => (1 / 2 ^ oversizedWidth n : ℝ≥0)) :=
  ⟨polynomiallyBounded_bertrandPrime, computableInPolyTime_oversizedWidth, fun n => by
      have hle := (exists_bertrandPrime n).choose_spec.2.2
      have hpow : 2 * 2 ^ n < 2 ^ oversizedWidth n := by
        rw [← pow_succ']
        exact Nat.pow_lt_pow_right (by decide) (by dsimp [oversizedWidth]; omega)
      exact lt_of_le_of_lt hle hpow,
    negligible_oversizedWidth⟩

private def adaptiveEdDSAForger (_ : ℕ) (_ : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let sig ← List.take 1 <$> ProbOracleComp.query (false, [])
  let digest ← List.take 2 <$> ProbOracleComp.query (true, sig)
  return (digest, sig)

private theorem isOraclePPT_adaptiveEdDSAForger :
    IsOraclePPT (encProd encBits encBits) adaptiveEdDSAForger := by
  unfold IsOraclePPT adaptiveEdDSAForger
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  fun_prop

example (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (hsize : PolynomiallyBounded fun n => (F.encDesc (desc n)).length)
    (hDL : F.DiscreteLog fun n => PMF.pure (desc n)) :
    Negligible (fun n => Game.succProbability (wordEufCmaGame (encBitString (oversizedWidth n))
        (eddsaNativeROMScheme F n (desc n) (oversizedWidth n)) (adaptiveEdDSAForger n))) ∧
      Negligible (fun n => Game.succProbability (wordSufCmaGame (encBitString (oversizedWidth n))
        (eddsaStrictNativeROMScheme F n (desc n) (oversizedWidth n)) (adaptiveEdDSAForger n))) ∧
      Negligible (fun n => Game.succProbability (wordSufCmaGame (encBitString (oversizedWidth n))
        (schnorrStrictNativeROMScheme F n (desc n) (oversizedWidth n)) (adaptiveEdDSAForger n))) :=
  ⟨(eufCma_eddsaNativeROMScheme hDL hsize computableInPolyTime_oversizedWidth
      negligible_oversizedWidth).negligible adaptiveEdDSAForger isOraclePPT_adaptiveEdDSAForger,
   (sufCma_eddsaStrictNativeROMScheme hDL hsize computableInPolyTime_oversizedWidth
      negligible_oversizedWidth).negligible adaptiveEdDSAForger isOraclePPT_adaptiveEdDSAForger,
   (sufCma_schnorrStrictNativeROMScheme hDL hsize computableInPolyTime_oversizedWidth
      negligible_oversizedWidth).negligible adaptiveEdDSAForger isOraclePPT_adaptiveEdDSAForger⟩

/-! ### 2. RFC 9381 ECVRF Specification, Uniqueness Counterexample, and DDH Pseudorandomness -/

-- Kernel-checked proof encoding / decoding round-trip on the base point.
example :
    ecvrfDecodeProof (encodePoint Ed25519.basePoint ++ natToBytesLE 16 42 ++ natToBytesLE 32 7) =
      some (Ed25519.basePoint, 42, 7) :=
  ecvrfDecodeProof_mk Ed25519.basePoint (by decide) (by decide)

-- Malicious-key ROM uniqueness bound instantiated on a concrete 0-query program over `Ed25519`.
private def dummyECVRFUniq :
    ProbOracleComp (fun _ : Ed25519Point × Ed25519Point × Ed25519Point × Ed25519Point ×
        Ed25519Point => Fin (2 ^ 128))
      (Ed25519Point × Ed25519Point × (Ed25519Point × Fin (2 ^ 128) × ZMod ell25519) ×
        (Ed25519Point × Fin (2 ^ 128) × ZMod ell25519)) :=
  pure (Ed25519.basePoint + Ed25519.order2Point, Ed25519.basePoint,
    (Ed25519.basePoint, ⟨0, by decide⟩, 0), (Ed25519.basePoint, ⟨0, by decide⟩, 0))

example :
    (Game.succProbability (ecvrfMaliciousUniquenessGame ed25519CofactorGroup
      ed25519ChallengeEmbed dummyECVRFUniq) : ℝ) ≤ (0 + 2 : ℝ) / (2 ^ 128 : ℝ) := by
  simpa [dummyECVRFUniq] using
    ecvrf_ed25519_maliciousKey_uniqueness_rom_le (OracleComp.IsCostBounded.pure _ 0)

-- Uniformity of cofactor-cleared random output on `primeFields` (`d23`, cofactor `8`).
example :
    letI : NeZero (primeFields.order d23) := ⟨by decide⟩
    (PMF.uniformOfFintype (ZMod (primeFields.order d23))).map
        (fun r => (8 : ZMod (primeFields.order d23)) • (r • primeFields.generator d23)) =
      (PMF.uniformOfFintype (ZMod (primeFields.order d23))).map
        (fun r => r • primeFields.generator d23) :=
  cofactor_smul_uniform_eq primeFields d23 8 (by decide)

-- Explicit `IsOraclePPT` word distinguisher against cofactor-cleared ECVRF pseudorandomness.
private def dummyECVRFDistinguisher : OracleDistinguisher :=
  fun _ w => pure (w.getD 0 false)

private theorem isOraclePPT_dummyECVRFDistinguisher :
    IsOraclePPT encBool dummyECVRFDistinguisher := by
  have hhead : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.getD 0 false)
      (encProd encUnary encBits) encBool :=
    ComputableInPolyTime.listGetDWithInput (encIn := encProd encUnary encBits)
      (encA := encBool) (list := fun p : ℕ × List Bool => p.2) (index := fun _ => 0)
      (fallback := false) (by fun_prop) (by fun_prop)
  exact hhead.isOraclePPTOn.isOraclePPT

-- Unconditional coprimality witness for cofactor `h = 8` on the scaling `bertrandPrime` family
-- (`2 ^ (n + 1) < p` implies `p` is an odd prime, hence coprime to `8`).
private theorem coprime_eight_bertrandPrime (n : ℕ) :
    Nat.Coprime 8 (primeFields.order (bertrandPrime (n + 1))) := by
  have hprime : (primeFields.order (bertrandPrime (n + 1))).Prime :=
    (exists_bertrandPrime (n + 1)).choose_spec.1
  have hgt : 2 < primeFields.order (bertrandPrime (n + 1)) := by
    have hlt := (exists_bertrandPrime (n + 1)).choose_spec.2.1
    have hpos : 2 ≤ 2 ^ (n + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_right 2 (Nat.two_pow_pos n)
    exact lt_of_le_of_lt hpos hlt
  exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hdvd =>
    absurd (hprime.eq_one_or_self_of_dvd 2 hdvd) (by omega)).pow_left 3

example (n : ℕ) :
    ∀ d ∈ (PMF.pure (bertrandPrime (n + 1)) : PMF primeFields.Desc).support,
      Nat.Coprime 8 (primeFields.order d) := by
  intro d hd
  simp only [PMF.mem_support_pure_iff] at hd
  rw [hd]
  exact coprime_eight_bertrandPrime n

example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (hcop : ∀ n, ∀ d ∈ (setup n).support, Nat.Coprime 8 (F.order d)) (hDDH : F.DDH setup) :
    Negligible fun n => Game.advantage
      (ecvrfRealWordGame F 8 setup id dummyECVRFDistinguisher n)
      (ecvrfRandomWordGame F 8 setup id dummyECVRFDistinguisher n) :=
  ecvrfWord_singleChallenge_pseudorandom_of_ddh 8 hcop hDDH (by fun_prop)
    dummyECVRFDistinguisher isOraclePPT_dummyECVRFDistinguisher

-- Checked negative witness for `ecvrfRealWordGame` and `ecvrfRandomWordGame`: over the additive
-- prime-order group `primeFields` at `p = 3` (where DDH fails), checking the cofactor-cleared
-- relation `cofactorOutput == (8 * pk * input % 3).bits` accepts with probability `1` in
-- `ecvrfRealWordGame` and strictly less than `1` in `ecvrfRandomWordGame`, yielding strictly
-- positive distinguishing advantage.
private def d3 : PrimeDesc := ⟨3, Nat.prime_three⟩

private def breakECVRFDDH : OracleDistinguisher := fun _ w =>
  let (_, pk, input, _, cofactorOutput, _) :=
    (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair
      (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))))).decode w
  pure (cofactorOutput == primeFields.smul (d3, 8, primeFields.smul (d3, ofBits pk, input)))

private lemma breakECVRFDDH_enc (ch : ECVRFChallenge primeFields) :
    breakECVRFDDH 1 (encECVRFChallenge primeFields ch) =
      pure (ch.cofactorOutput ==
        primeFields.smul (d3, 8, primeFields.smul (d3, ofBits ch.publicKey, ch.input))) := by
  have henc : encECVRFChallenge primeFields ch =
      encProd encBits (encProd encBits (encProd encBits
        (encProd encBits (encProd encBits encBits))))
        (encPrime ch.groupParameters, ch.publicKey, ch.input, ch.gamma, ch.cofactorOutput,
          DLEQVRF.encDLEQVRFProof ch.proof) := rfl
  rw [breakECVRFDDH, henc, Decoder.decode_enc]

example :
    0 < Game.advantage
      (ecvrfRealWordGame primeFields 8 (fun _ => PMF.pure d3) (fun _ => 1) breakECVRFDDH 1)
      (ecvrfRandomWordGame primeFields 8 (fun _ => PMF.pure d3) (fun _ => 1) breakECVRFDDH 1) := by
  set gReal := ecvrfRealWordGame primeFields 8 (fun _ => PMF.pure d3) (fun _ => 1) breakECVRFDDH 1
  set gRand := ecvrfRandomWordGame primeFields 8 (fun _ => PMF.pure d3) (fun _ => 1) breakECVRFDDH 1
  have hsmul : ∀ (a : ℕ) (x : ZMod d3.val),
      primeSMul (d3, a, x.val.bits) = (((a : ZMod d3.val) • x).val).bits :=
    fun a x => primeFields.smul_encode d3 a x
  have hreal : gReal = PMF.pure true := by
    have hstep : ∀ (sk inputExp : ℕ),
        (primeSMul (d3, 8, primeSMul (d3, sk,
            (((inputExp : ZMod d3.val) • (1 : ZMod d3.val)).val).bits)) ==
          primeSMul (d3, 8, primeSMul (d3,
            ofBits (primeSMul (d3, sk, ((1 : ZMod d3.val).val).bits)),
            (((inputExp : ZMod d3.val) • (1 : ZMod d3.val)).val).bits))) = true := fun sk _ => by
      have : NeZero d3.val := ⟨by decide⟩
      rw [hsmul sk (1 : ZMod d3.val), ofBits_bits, hsmul, hsmul, hsmul, hsmul, beq_iff_eq]
      congr 1
      simp only [smul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    simp only [gReal, ecvrfRealWordGame, Game.withSetup, DLEQVRF.dleqVRFKeyGen,
      DLEQVRF.dleqVRFEval, ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_map, ProbOracleComp.runState_query,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, PMF.bind_bind,
      PMF.pure_bind, breakECVRFDDH_enc, hstep, PMF.bind_const]
  have hrand_false : false ∈ gRand.support := by
    have hmem (k : ℕ) (hk : k < 2 ^ (1 + (encNat (primeFields.order d3)).length)) :
        k % primeFields.order d3 ∈ (ProbComp.eval (primeFields.sampleExp 1 d3)).support := by
      rw [PrimeOrderGroupFamily.sampleExp, ProbComp.eval_sampleModNat, PMF.support_map]
      refine ⟨⟨k, hk⟩, ?_, rfl⟩
      rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hne : ((((1 : ZMod d3.val) • (1 : ZMod d3.val)).val).bits ==
        primeSMul (d3, 8, primeSMul (d3,
          ofBits (primeSMul (d3, 0, ((1 : ZMod d3.val).val).bits)),
          (((0 : ZMod d3.val) • (1 : ZMod d3.val)).val).bits))) = false := by
      rw [hsmul 0 (1 : ZMod d3.val), ofBits_bits, hsmul, hsmul]
      decide
    simp only [gRand, ecvrfRandomWordGame, Game.withSetup, DLEQVRF.dleqVRFKeyGen,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runState_pure, StateT.run_pure,
      PMF.bind_bind, PMF.pure_bind, breakECVRFDDH_enc, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    refine ⟨0, hmem 0 (by decide), 0, hmem 0 (by decide), 1, hmem 1 (by decide), [false],
      (BitString.eval_sampleList 1).symm ▸ BitString.mem_support_uniformList_iff.mpr rfl, ?_⟩
    obtain ⟨proof, hproof⟩ := PMF.support_nonempty _
    exact ⟨proof, hproof, by simpa only [Nat.cast_zero, Nat.cast_one] using hne.symm⟩
  rw [hreal, Game.advantage_pure_true_left]
  exact ENNReal.toNNReal_pos (Function.mem_support.mp hrand_false) (PMF.apply_ne_top _ _)

-- Checked negative witness for the `Nat.Coprime h (F.order d)` premise of
-- `ecvrfWord_singleChallenge_pseudorandom_of_ddh`: at degenerate cofactor `h = 0`, an explicit
-- uniform strict `IsOraclePPT` distinguisher testing `cofactorOutput.isEmpty` (`encode d 0 = []`
-- on `primeFields`) breaks `Game.Indistinguishable` across the scaling `bertrandPrime` family.
private def extractECVRFCofactorOutput (w : List Bool) : List Bool :=
  ((Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))))).decode w).2.2.2.2.1

private def zeroCofactorECVRFDist : OracleDistinguisher := fun _ w =>
  pure (extractECVRFCofactorOutput w).isEmpty

private theorem isOraclePPT_zeroCofactorECVRFDist :
    IsOraclePPT encBool zeroCofactorECVRFDist := by
  let D := Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))))
  have hdec := D.computableInPolyTime
  have hcomp : ComputableInPolyTime
      (fun p : ℕ × List Bool => (extractECVRFCofactorOutput p.2).isEmpty)
      (encProd encUnary encBits) encBool := by
    unfold extractECVRFCofactorOutput
    fun_prop
  exact hcomp.isOraclePPTOn.isOraclePPT

private lemma zeroCofactorECVRFDist_enc (n : ℕ) (ch : ECVRFChallenge primeFields) :
    zeroCofactorECVRFDist n (encECVRFChallenge primeFields ch) =
      pure ch.cofactorOutput.isEmpty := by
  have henc : encECVRFChallenge primeFields ch =
      encProd encBits (encProd encBits (encProd encBits
        (encProd encBits (encProd encBits encBits))))
        (encPrime ch.groupParameters, ch.publicKey, ch.input, ch.gamma, ch.cofactorOutput,
          DLEQVRF.encDLEQVRFProof ch.proof) := rfl
  rw [zeroCofactorECVRFDist, extractECVRFCofactorOutput, henc, Decoder.decode_enc]

private theorem advantage_zeroCofactorECVRFDist_ge {s : ℕ → PMF primeFields.Desc}
    {n : ℕ} {d : primeFields.Desc} (hs : s n = PMF.pure d) (hn : 2 ≤ n) (hd : 4 ≤ d.val) :
    (1 / 2 : ℝ) ≤ (Game.advantage
      (ecvrfRealWordGame primeFields 0 s (fun _ => 1) zeroCofactorECVRFDist n)
      (ecvrfRandomWordGame primeFields 0 s (fun _ => 1) zeroCofactorECVRFDist n) : ℝ) := by
  set gReal := ecvrfRealWordGame primeFields 0 s (fun _ => 1) zeroCofactorECVRFDist n
  set gRand := ecvrfRandomWordGame primeFields 0 s (fun _ => 1) zeroCofactorECVRFDist n
  have : NeZero d.val := ⟨d.property.ne_zero⟩
  have hreal : gReal = PMF.pure true := by
    have hsmul (a : ℕ) (x : ZMod d.val) :
        primeSMul (d, a, x.val.bits) = (((a : ZMod d.val) • x).val).bits :=
      primeFields.smul_encode d a x
    have h0 (sk inputExp : ℕ) : (primeSMul (d, 0, primeSMul (d, sk,
        (((inputExp : ZMod d.val) • (1 : ZMod d.val)).val).bits))).isEmpty = true := by
      rw [hsmul, hsmul, Nat.cast_zero, zero_smul, ZMod.val_zero]
      rfl
    simp only [gReal, hs, ecvrfRealWordGame, Game.withSetup, DLEQVRF.dleqVRFKeyGen,
      DLEQVRF.dleqVRFEval, ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_map, ProbOracleComp.runState_query,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, PMF.bind_bind,
      PMF.pure_bind, zeroCofactorECVRFDist_enc, h0, PMF.bind_const]
  have hrand : gRand = (ProbComp.eval (primeFields.sampleExp n d)).bind fun u =>
      PMF.pure (decide ((u : ZMod d.val) = 0)) := by
    have hpred (u : ℕ) : (((u : ZMod d.val) • (1 : ZMod d.val)).val.bits).isEmpty =
        decide ((u : ZMod d.val) = 0) := by
      rw [Bool.eq_iff_iff]
      simp only [smul_eq_mul, mul_one, List.isEmpty_iff, decide_eq_true_eq]
      refine ⟨fun hb => ?_, fun hu => by simp only [hu, ZMod.val_zero, Nat.zero_bits]⟩
      exact (ZMod.val_eq_zero _).mp (hb ▸ ofBits_bits (u : ZMod d.val).val).symm
    simp only [gRand, hs, ecvrfRandomWordGame, Game.withSetup, DLEQVRF.dleqVRFKeyGen,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runState_pure, StateT.run_pure,
      PMF.pure_bind, zeroCofactorECVRFDist_enc, hpred, PMF.bind_const]
  have hadv : |(Game.succProbability gRand : ℝ) - (d.val : ℝ)⁻¹| ≤ (1 : ℝ) / 2 ^ n := by
    have hunif : Game.succProbability
        ((PMF.uniformOfFintype (ZMod (primeFields.order d))).bind fun t =>
          PMF.pure (decide (t = 0))) = (primeFields.order d : ℝ≥0)⁻¹ := by
      change Game.succProbability ((PMF.uniformOfFintype (ZMod d.val)).bind
        (PMF.pure ∘ fun t => decide (t = 0))) = (d.val : ℝ≥0)⁻¹
      rw [PMF.bind_pure_comp, Game.succProbability]
      simp only [PMF.map_apply, PMF.uniformOfFintype_apply, ZMod.card, eq_comm (a := true),
        decide_eq_true_eq, tsum_ite_eq, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
    have hcoe := NNReal.coe_le_coe.mpr
      (primeFields.advantage_bind_sampleExp_le n d fun t : ZMod d.val => PMF.pure (decide (t = 0)))
    rw [Game.coe_advantage, hunif, NNReal.coe_inv, NNReal.coe_natCast] at hcoe
    rwa [hrand]
  have h1 : (d.val : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hd)
  have h2 : (1 : ℝ) / 2 ^ n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (Nat.pow_le_pow_right (by omega) hn : 2 ^ 2 ≤ 2 ^ n))
  rw [hreal, Game.coe_advantage_pure_true_left, ← Game.coe_succProbability]
  linarith [(abs_le.mp hadv).2]

example :
    ¬ Game.Indistinguishable
        (ecvrfRealWordGame primeFields 0 (fun n => PMF.pure (bertrandPrime (n + 1))) (fun _ => 1))
        (ecvrfRandomWordGame primeFields 0 (fun n => PMF.pure (bertrandPrime (n + 1)))
          (fun _ => 1))
        (IsOraclePPT encBool) := by
  intro hInd
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (hInd zeroCofactorECVRFDist isOraclePPT_zeroCofactorECVRFDist 0) (1 / 4) (by norm_num)
  set n := max N 2
  have hd4 : 4 ≤ (bertrandPrime (n + 1)).val := le_of_lt <| lt_of_le_of_lt
    (Nat.pow_le_pow_right (by omega) (by omega) : 2 ^ 2 ≤ 2 ^ (n + 1))
    (exists_bertrandPrime (n + 1)).choose_spec.2.1
  have hlow := advantage_zeroCofactorECVRFDist_ge (s := fun m => PMF.pure (bertrandPrime (m + 1)))
    (n := n) rfl (le_max_right N 2) hd4
  have hlt := hN n (le_max_left N 2)
  simp only [pow_zero, one_mul] at hlt
  rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at hlt
  linarith

/-! ### 3. RFC 2104 Single-Key HMAC and Bellare `NMAC → HMAC` Reduction -/

-- Kernel-checked RFC 2104 pad bit lengths and distinctness (`0x36` vs. `0x5c`).
example :
    (rfc2104IpadBits 16).length = 16 ∧
      (rfc2104OpadBits 16).length = 16 ∧
      rfc2104IpadBits 16 ≠ rfc2104OpadBits 16 :=
  ⟨length_rfc2104IpadBits 16, length_rfc2104OpadBits 16, rfc2104IpadBits_ne_opadBits (by decide)⟩

-- Concrete toy XOR compression function satisfying every non-hardness parameter hypothesis of
-- `hmacWord_eq_nmac`, `computableInPolyTime_hmacWord`, `isOraclePPT_hmacToDualRK`, and
-- `advantage_hmac_le`.
private def xorCompress (state block : List Bool) : List Bool :=
  List.zipWith xor state (block.take state.length)

private def hmacTestWidth (n : ℕ) : ℕ := 2 * n + 2
private def hmacTestBlocks (n : ℕ) : ℕ := n + 1
private def hmacTestIV (n : ℕ) : List Bool := List.replicate n false
private def hmacTestIpad (n : ℕ) : List Bool := rfc2104IpadBits (hmacTestWidth n)
private def hmacTestOpad (n : ℕ) : List Bool := rfc2104OpadBits (hmacTestWidth n)

private lemma xorCompress_length (state block : List Bool)
    (h : block.length = hmacTestWidth state.length) :
    (xorCompress state block).length = state.length := by
  simp only [xorCompress, List.length_zipWith, List.length_take, h, hmacTestWidth]
  omega

private lemma computableInPolyTime_xorCompress :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorCompress p.1 p.2)
      (encProd encBits encBits) encBits := by
  realize_ppt [xorCompress]

-- Kernel-checked single-key HMAC = two-key NMAC evaluation on concrete inputs at `n = 4`.
example :
    let key := [true, false, true, true]
    let msg := [false, true, false, false, true, true, false, true, true, false]
    hmacWord hmacTestWidth hmacTestIV hmacTestIpad hmacTestOpad xorCompress 4 key msg =
      xorCompress (hmacOuterKey hmacTestWidth hmacTestIV hmacTestOpad xorCompress 4 key)
        (PRF.nmacDigest hmacTestWidth xorCompress 4
          (hmacInnerKey hmacTestWidth hmacTestIV hmacTestIpad xorCompress 4 key) msg) := by
  decide

-- Concrete non-vacuity of `computableInPolyTime_hmacWord` and `isOraclePPT_hmacToDualRK`.
private def hmacDummyDist : OracleDistinguisher :=
  fun n _ => do
    let r ← List.take n <$> ProbOracleComp.query ((), List.replicate (hmacTestWidth n) false)
    return r.getD 0 false

private lemma computableInPolyTime_hmacTestIV :
    ComputableInPolyTime hmacTestIV encUnary encBits := by
  realize_ppt [hmacTestIV]

private lemma computableInPolyTime_hmacTestWidth :
    ComputableInPolyTime hmacTestWidth encUnary encUnary := by
  realize_ppt [hmacTestWidth]

private lemma computableInPolyTime_hmacTestBlocks :
    ComputableInPolyTime hmacTestBlocks encUnary encUnary := by
  realize_ppt [hmacTestBlocks]

private lemma isOraclePPT_hmacDummyDist : IsOraclePPT encBool hmacDummyDist := by
  have hw := computableInPolyTime_hmacTestWidth
  have hhead : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.getD 0 false)
      (encProd (encProd encUnary encBits) encBits) encBool :=
    ComputableInPolyTime.listGetDWithInput
      (encIn := encProd (encProd encUnary encBits) encBits)
      (encA := encBool) (list := fun p : (ℕ × List Bool) × List Bool => p.2) (index := fun _ => 0)
      (fallback := false) (by fun_prop) (by fun_prop)
  unfold IsOraclePPT hmacDummyDist
  refine IsOraclePPTOn.bind_with (middle := encBits) ?_ hhead.isOraclePPTOn
  exact IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)

example :
    IsOraclePPT encBool
      (hmacToDualRK hmacTestWidth hmacTestBlocks hmacTestIV xorCompress hmacDummyDist) :=
  isOraclePPT_hmacToDualRK computableInPolyTime_hmacTestWidth computableInPolyTime_hmacTestBlocks
    computableInPolyTime_hmacTestIV xorCompress_length computableInPolyTime_xorCompress
    isOraclePPT_hmacDummyDist

-- Non-vacuity of `PseudorandomFunctionOver.hmac_indistinguishable` on the concrete RFC 2104 pad
-- schedules `(hmacTestWidth, hmacTestBlocks, hmacTestIV, hmacTestIpad, hmacTestOpad)`.
example {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver hmacTestWidth id F)
    (hRK : Game.Indistinguishable
      (fun B n => ProbComp.eval (hmacDualRKRealGame hmacTestWidth hmacTestIpad hmacTestOpad F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn hmacDualRKValid id B n))
      (IsOraclePPT encBool)) :
    Negligible fun n => Game.advantage
      (ProbComp.eval (hmacWordRealGame hmacTestWidth hmacTestBlocks hmacTestIV hmacTestIpad
        hmacTestOpad F hmacDummyDist n))
      ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id
        (PRF.boundedBlockWordValid hmacTestWidth hmacTestBlocks) hmacDummyDist (n, []))).map
        Prod.fst) :=
  hF.hmac_indistinguishable computableInPolyTime_hmacTestWidth computableInPolyTime_hmacTestBlocks
    computableInPolyTime_hmacTestIV (fun n => by dsimp [hmacTestWidth]; omega)
    (fun n => by dsimp [hmacTestWidth]; omega) (fun n => by simp [hmacTestIV])
    (fun n => length_rfc2104IpadBits _) (fun n => length_rfc2104OpadBits _) hRK
    hmacDummyDist isOraclePPT_hmacDummyDist

-- Defensive Counterexample 3: omitting `ipad ≠ opad` (`ipad = opad`) yields exact distinguishing
-- advantage `15 / 16` at `n = 4` and refutes related-key dual-PRF indistinguishability.
example :
    Game.advantage
        (ProbComp.eval (hmacDualRKRealGame hmacTestWidth hmacTestIpad hmacTestIpad xorCompress
          (hmacEqualPadDistinguisher hmacTestIV) 4))
        (ProbComp.eval (prfIdealGameOn hmacDualRKValid id
          (hmacEqualPadDistinguisher hmacTestIV) 4)) =
      (15 / 16 : ℝ≥0) ∧
      ¬ Game.Indistinguishable
        (fun B n => ProbComp.eval (hmacDualRKRealGame hmacTestWidth hmacTestIpad hmacTestIpad
          xorCompress B n))
        (fun B n => ProbComp.eval (prfIdealGameOn hmacDualRKValid id B n))
        (IsOraclePPT encBool) := by
  refine ⟨?_, not_hmacDualRK_indistinguishable_of_eq_pads computableInPolyTime_hmacTestIV
    (fun n => by simp [hmacTestIV]) (fun _ => rfl)⟩
  rw [advantage_hmacEqualPadDistinguisher_eq (by simp [hmacTestIV]) rfl]
  apply NNReal.coe_injective
  have h16 : ((2 ^ 4 : ℝ≥0)⁻¹) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  rw [NNReal.coe_sub h16]
  norm_num

end CslibFrontierTests.Crypto.EdDSABUFFECVRFHMAC
