/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RSAAttacks
import CslibFrontier.Crypto.Computational.RSACRT
import CslibFrontier.Crypto.Computational.RSAHash.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Tactic.NormNum.Prime
meta import CslibFrontier.Crypto.Computational.RSACRT

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for RSA Trapdoor, Attacks, CRT, Common Root, and RSA Hash

Consolidates concrete witnesses for `RSATrapdoor`, `RSAAttacks`, `RSACRT`, `RSACommonRoot`, and
`RSAHash`:
1. `RSATrapdoor`: round-trip evaluation, `encRSAPublicKey` and `encRSAInput` layout guards.
2. `RSAAttacks`: malleability, common-modulus recovery and boundary counterexamples, Håstad
   broadcast on `[5, 7, 11]`, factoring from totient/square congruences (including truncated
   `ℕ` subtraction), and `BinaryGcd.modInv`.
3. `RSACRT`: `p = 61, q = 53` CRT inversion, Bellcore fault attack (`gcd = 53` vs honest `3233`),
   `p = 2` oddness counterexample (`rsa10`), and 31-bit prime RSA-CRT regression guards.
4. `RSACommonRoot`: Shamir's trick instances, `f = 1` / `f = 0` branches, and non-coprime /
   non-unit counterexamples.
5. `RSAHash`: collision extraction via `rsaHashRoot`, non-canonical word rejection, composite
   exponent `e = 9` coprime vs non-coprime distance boundary, fair-coin base sampling support and
   fixed-modulus refutation at `N = 21, e = 5` (`RSAHash.ProbComp`), and concrete finite-control
   lifted `Game.SuccWithin` bounds, constant-pair guessing floors, bounded-modulus root search,
   and exponent sharpness witnesses (`RSAUnitInversion.Concrete`, `RSAHash.Concrete`).
-/

namespace CslibFrontierTests.Crypto.RSAAttacks

open Cslib Cslib.Crypto Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

private def rsa33 : RSADesc :=
  { p := 3, q := 11, e := 3, d := 7, hp := by norm_num, hq := by norm_num, hpq := by decide,
    he := by decide, hed := by decide }

private def rsa3233 : RSADesc :=
  { p := 61, q := 53, e := 17, d := 2753, hp := by norm_num, hq := by norm_num, hpq := by decide,
    he := by decide, hed := by decide }

private def rsa10 : RSADesc :=
  { p := 2, q := 5, e := 3, d := 3, hp := by norm_num, hq := by norm_num, hpq := by decide,
    he := by decide, hed := by decide }

/-! ### 1. RSA trapdoor evaluation and encoding layout guards -/

example :
    rsaEval 33 3 2 = 8 ∧
    rsaInvert 33 7 8 = 2 ∧
    rsaInvert 33 7 (rsaEval 33 3 5) = 5 ∧
    (rsa33.publicKey.eval 5 : ℕ) = 26 ∧
    rsaEval 33 3 (rsaInvert 33 7 40) = 7 := by
  decide

-- Encoded words unchanged: `encRSAPublicKey` and `encRSAInput` preserve their tuple layouts.
example (pk : RSAPublicKey) (x : RSAInput) :
    encRSAPublicKey pk = encProd encNat encNat (pk.N, pk.e) ∧
    encRSAInput x = encProd encUnary (encProd
      ((Function.Embedding.subtype fun pk : RSAPublicKey => 0 < pk.N).trans encRSAPublicKey) encNat)
      (x.secParam, ⟨x.publicKey, x.challenge.pos⟩, (x.challenge : ℕ)) :=
  ⟨rfl, rfl⟩

/-! ### 2. Plain RSA attacks (malleability, common modulus, broadcast, factoring) -/

example :
    rsaEval 33 3 (4 * 5) = rsaEval 33 3 4 * rsaEval 33 3 5 % 33 ∧
    rsaInvert 33 7 (rsaEval 33 3 4 * rsaEval 33 3 5 % 33) = 20 ∧
    rsaEval 33 3 5 = 26 ∧ rsaEval 33 7 5 = 14 ∧
    commonRoot 33 7 3 26 14 = 5 ∧
    (Nat.Coprime 2 5 ∧ ¬ Nat.Coprime 2 2 ∧
      commonRoot 5 2 2 (rsaEval 5 2 2) (rsaEval 5 2 2) ≠ 2 % 5) ∧
    (Nat.Coprime 2 3 ∧ ¬ Nat.Coprime 2 4 ∧
      commonRoot 4 3 2 (rsaEval 4 2 2) (rsaEval 4 3 2) ≠ 2 % 4) ∧
    Nat.gcd (10 - 1) 33 = 3 ∧
    ¬ (1 < Nat.gcd (2 - 5) 21 ∧ Nat.gcd (2 - 5) 21 < 21) ∧
    BinaryGcd.modInv 3 20 = 7 := by
  unfold commonRoot BinaryGcd.modInv
  decide

private def moduli : Fin 3 → ℕ := ![5, 7, 11]

private theorem moduli_pairwise : [0, 1, 2].Pairwise (Function.onFun Nat.Coprime moduli) := by
  decide

example :
    (Nat.chineseRemainderOfList (fun i => rsaEval (moduli i) 3 4) moduli [0, 1, 2]
      moduli_pairwise : ℕ) = 64 ∧
    factorOfTotient 33 20 = (11, 3) ∧
    (1 < Nat.gcd (14 - 4) 45 ∧ Nat.gcd (14 - 4) 45 < 45 ∧
      1 < Nat.gcd (14 + 4) 45 ∧ Nat.gcd (14 + 4) 45 < 45) ∧
    (1 < Nat.gcd (2 + 5) 21 ∧ Nat.gcd (2 + 5) 21 < 21) := by
  refine ⟨chineseRemainderOfList_rsaEval_eq_pow _ moduli_pairwise (by decide) (by decide), ?_,
    ⟨(gcd_sub_proper_of_sq_modEq (by decide) (by decide) (by decide) (by decide)).1,
     (gcd_sub_proper_of_sq_modEq (by decide) (by decide) (by decide) (by decide)).2,
     (gcd_add_proper_of_sq_modEq (by decide) (by decide) (by decide)).1,
     (gcd_add_proper_of_sq_modEq (by decide) (by decide) (by decide)).2⟩,
    gcd_add_proper_of_sq_modEq (by decide) (by decide) (by decide)⟩
  rw [factorOfTotient, show (33 + 1 - 20) ^ 2 - 4 * 33 = 8 * 8 from rfl, Nat.sqrt_eq]

/-! ### 3. RSA-CRT inversion, Bellcore fault attack, and oddness boundary -/

example :
    rsa3233.crtQInv = 38 ∧
    [0, 1, 2, 65, 1000, 3232, 53, 61].map (rsa3233.crtKeyWith 38).invert =
      [0, 1, 1027, 588, 2951, 3232, 3074, 2806] ∧
    [0, 1, 2, 65, 1000, 3232, 53, 61].map (rsaInvert 3233 2753) =
      [0, 1, 1027, 588, 2951, 3232, 3074, 2806] ∧
    (rsa3233.crtKeyWith 38).combine 40 5 = 2602 ∧
    Nat.gcd ((((rsa3233.crtKeyWith 38).combine 40 5 : ℕ) : ZMod 3233) ^ 17 -
      ((65 : ℕ) : ZMod 3233)).val 3233 = 53 ∧
    Nat.gcd ((((rsa3233.crtKeyWith 38).combine 39 5 : ℕ) : ZMod 3233) ^ 17 -
      ((65 : ℕ) : ZMod 3233)).val 3233 = 3233 ∧
    (1 * rsa10.q ≡ 1 [MOD rsa10.p] ∧ (rsa10.crtKeyWith 1).dp = 0 ∧
      (rsa10.crtKeyWith 1).invert 2 = 3 ∧ rsaInvert rsa10.modulus rsa10.d 2 = 8) := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide⟩
  rw [RSADesc.crtQInv_eq_zmod_inv_val]
  change ((53 : ℕ) : ZMod 61)⁻¹.val = 38
  rw [ZMod.inv_eq_of_mul_eq_one 61 _ 38 (by decide)]
  rfl

example : ¬ ∀ y, (rsa10.crtKeyWith 1).invert y = rsaInvert rsa10.modulus rsa10.d y :=
  fun h => absurd (h 2) (by decide)

-- 31-bit prime RSA-CRT regression guards: both `dp` and `dq` exceed `10^9`, so evaluating
-- `powP`, `powQ`, and `invert` completes in milliseconds via `Nat.powMod` and would diverge
-- under unreduced `Nat.pow`.
set_option linter.hashCommand false in
#guard
  let key : RSACRTKey :=
    { p := 2147483647, q := 2147483629, dp := 1431677609, dq := 1762039529, qInv := 119304647 }
  let n := key.p * key.q
  key.powP 4389798488183613479 == 123456789 &&
    key.powQ 4389798488183613479 == 123456789 &&
    key.invert 4389798488183613479 == 123456789 &&
    key.invert (Nat.powMod 123456789 65537 n) == 123456789 &&
    key.invert (Nat.powMod 2 65537 n) == 2 &&
    Nat.powMod (key.invert 123456789) 65537 n == 123456789

/-! ### 4. Shamir's trick (`RSACommonRoot`) edge cases and counterexamples -/

example :
    commonRoot 35 3 2 4 8 = 2 ∧
    commonRoot 35 3 5 32 8 = 2 ∧
    commonRoot 35 3 1 4 29 = 4 ∧
    powMod 35 29 (BinaryGcd.modInv 3 1) *
      powMod 35 (BinaryGcd.modInv 4 35) ((3 * BinaryGcd.modInv 3 1 - 1) / 1) % 35 = 1 ∧
    commonRoot 4 1 0 1 2 = 2 ∧
    ¬ Nat.Coprime (commonRoot 4 1 0 1 2) 4 ∧
    (1 ^ 2 ≡ 2 ^ 2 [MOD 3] ∧ (∀ x : ZMod 3, x ^ 2 ≠ 2) ∧
      ¬ commonRoot 3 2 2 1 2 ^ 2 ≡ 2 [MOD 3]) ∧
    (2 ^ 3 ≡ 4 ^ 2 [MOD 8] ∧ ∀ x : ZMod 8, x ^ 3 ≠ 4) := by
  unfold commonRoot BinaryGcd.modInv
  decide

/-! ### 5. Collision resistance from RSA (`RSAHash`) and non-canonical / composite boundaries -/

private def desc15 : RSADesc :=
  { p := 3, q := 5, e := 3, d := 3, hp := by norm_num, hq := by norm_num, hpq := by decide,
    he := by decide, hed := by decide }

private def key15 : RSAHashKey := ⟨desc15.publicKey, 2⟩
private def word₁ : List Bool := encProd encNat encNat (1, 0)
private def word₂ : List Bool := encProd encNat encNat (2, 1)

example :
    isCollisionFor (Param := RSAHashKey) (Digest := fun _ => ℕ) rsaHash validRSAHashInput
      0 key15 word₁ word₂ = true ∧
    rsaHashDecoder.decode (word₁ ++ [false]) = (1, 0) ∧
    validRSAHashInput 0 key15 (word₁ ++ [false]) = false := by
  decide +kernel

example :
    rsaHashRoot 15 3 2 1 0 2 1 = 8 ∧
    rsaEval 15 3 8 = 2 ∧
    (1 ^ 9 * 2 ^ 0 : ℕ) ≡ 2 ^ 9 * 2 ^ 3 [MOD 15] ∧
    ¬ Nat.Coprime 9 (Nat.dist 0 3) ∧
    rsaHashRoot 15 9 2 1 0 2 3 = 1 ∧
    rsaEval 15 9 (rsaHashRoot 15 9 2 1 0 2 3) ≠ 2 ∧
    rsaEval 15 9 (rsaHashRoot 15 9 2 4 0 1 2) = 2 := by
  unfold rsaHashRoot commonRoot BinaryGcd.modInv
  decide

/-- External `module` clients can unfold all nine RSA attack games, hardness assumptions, and
explicit PPT reductions in `RSAAttacks.lean` directly by definitional equality. -/
example (gen : RSAGen) (T : ℕ → ℕ → ProbComp ℕ) (F : ℕ → ℕ → ProbComp (ℕ × ℕ))
    (K : ℕ → RSAPublicKey → ProbComp ℕ) (n N : ℕ) (pk : RSAPublicKey) (y : Fin pk.N) :
    (totientGame gen T n =
        (do
          let desc ← gen n
          let φ' ← ProbComp.eval (T n desc.modulus)
          return decide (φ' = desc.totient))) ∧
      (TotientHard gen ↔
        ∀ T' : ℕ → ℕ → ProbComp ℕ,
          Probability.IsPPTOn (encProd encUnary encNat) encNat (fun input => T' input.1 input.2) →
          Negligible (fun k => Game.succProbability (totientGame gen T' k))) ∧
      (factorToTotient F n N =
        (do
          let ab ← F n N
          return if 1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N then (ab.1 - 1) * (ab.2 - 1) else 0)) ∧
      (totientToFactor T n N = (do let φ' ← T n N; return factorOfTotient N φ')) ∧
      (rsaKeyRecoveryGame gen K n =
        (do
          let desc ← gen n
          let d' ← ProbComp.eval (K n desc.publicKey)
          return decide (desc.e * d' % desc.totient = 1))) ∧
      (RSAKeyRecoveryHard gen ↔
        ∀ K' : ℕ → RSAPublicKey → ProbComp ℕ,
          Probability.IsPPTOn (encProd encUnary encRSAPublicKey) encNat
            (fun input => K' input.1 input.2) →
          Negligible (fun k => Game.succProbability (rsaKeyRecoveryGame gen K' k))) ∧
      (totientToKeyRecovery T n pk = (do let φ' ← T n pk.N; return BinaryGcd.modInv pk.e φ')) ∧
      (keyRecoveryToRSA K n pk y =
        ((fun d' => ⟨rsaInvert pk.N d' y, Nat.mod_lt _ y.pos⟩) <$> K n pk)) ∧
      (factorToRSA F = keyRecoveryToRSA (totientToKeyRecovery (factorToTotient F))) :=
  ⟨rfl, Iff.rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl⟩

example :
    collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
      (rsaHashSetup (fun _ => PMF.pure desc15)) rsaHash validRSAHashInput
      rsaHashConstOnePairFinder 0 =
      rsaUnitInversionGame (fun _ => PMF.pure desc15) rsaUnitTrivialOneInverter 0 ∧
    (8 : ℝ≥0)⁻¹ ≤
      Game.succProbability
        (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
          (rsaHashSetup (fun _ => PMF.pure desc15)) rsaHash validRSAHashInput
          rsaHashConstOnePairFinder 0) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin
          (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
            (rsaHashSetup (fun _ => PMF.pure desc15)) rsaHash validRSAHashInput)
          (WithinCollisionControl encRSAHashKey) (fun _ _ => (9 : ℝ≥0)⁻¹)) ∧
    ¬ CollisionResistantForOn (Param := RSAHashKey) (Digest := fun _ => ℕ)
        encRSAHashKey (rsaHashSetup (fun _ => PMF.pure desc15)) rsaHash validRSAHashInput := by
  have h15 : ∀ desc ∈ (PMF.pure desc15).support, 2 ≤ desc.e ∧ desc.totient ≤ 8 := fun desc hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  obtain ⟨B, hB, _, hnot⟩ := not_rsaHashControlWithin_of_totient_le
  refine ⟨collisionGameFor_rsaHash_constOnePair_eq_rsaUnitInversionGame (fun _ => PMF.pure desc15) 0
      (fun d hd => (h15 d hd).1),
    succProbability_collisionGameFor_rsaHash_constOnePair_ge (fun _ => PMF.pure desc15) 0 8 h15,
    ⟨B, hB, hnot (fun _ => PMF.pure desc15) (ε := fun _ _ => (9 : ℝ≥0)⁻¹) 0 8 h15 ?_⟩,
    not_collisionResistantForOn_rsaHash_of_nonnegl_totient_inv (M := fun _ => 8)
      (Filter.Eventually.of_forall fun _ => h15)
      (not_negligible_const (inv_ne_zero (by norm_num : (8 : ℝ≥0) ≠ 0)))⟩
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num

example :
    rsaHashSmallModRoot 16 15 3 2 = 8 ∧
    rsaHashSmallModRoot 8 15 3 2 = 0 ∧
    Game.succProbability
      (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
        (rsaHashSetup (fun _ => PMF.pure desc15)) rsaHash validRSAHashInput
        (rsaHashSmallModFinder 15) 0) = 1 ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin
          (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
            (rsaHashSetup (fun _ => PMF.pure desc15)) rsaHash validRSAHashInput)
          (WithinCollisionControl encRSAHashKey) (fun _ _ => (1 / 2 : ℝ≥0))) := by
  have h15 : ∀ desc ∈ (PMF.pure desc15).support, desc.modulus ≤ 15 ∧ 2 ≤ desc.e :=
    fun desc hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      decide
  obtain ⟨B, hB, _, hnot⟩ := not_rsaHashControlWithin_of_modulus_le 15
  exact ⟨by decide, by decide,
    succProbability_collisionGameFor_rsaHash_smallMod_eq_one (fun _ => PMF.pure desc15) 15 0 h15,
    ⟨B, hB, hnot (fun _ => PMF.pure desc15) (ε := fun _ _ => (1 / 2 : ℝ≥0)) 0 h15
      (by norm_num)⟩⟩

example (A : CollisionFinderFor RSAHashKey) :
    (let desc15_e1 : RSADesc :=
        { p := 3, q := 5, e := 1, d := 1, hp := by norm_num, hq := by norm_num,
          hpq := by decide, he := by decide, hed := by decide };
      Game.succProbability
        (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
          (rsaHashSetup (fun _ => PMF.pure desc15_e1)) rsaHash validRSAHashInput A 0) = 0) :=
  succProbability_collisionGameFor_rsaHash_e_eq_one _ A 0 fun _ hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    rfl

private def desc21 : RSADesc :=
  { p := 3, q := 7, e := 5, d := 5, hp := by norm_num, hq := by norm_num, hpq := by decide,
    he := by decide, hed := by decide }

-- Positive support/coprimality witness at `N = 21, e = 5` (where `φ(21) = 12` is non-dyadic) and
-- negative fixed-modulus refutation witness for `rsaHashSetupProb`.
example :
    (∀ y ∈ (ProbComp.eval (rsaHashSampleBase 1 desc21.publicKey)).support,
      y < 21 ∧ Nat.Coprime y 21) ∧
    2 ∈ (ProbComp.eval (rsaHashSampleBase 1 desc21.publicKey)).support ∧
    3 ∉ (ProbComp.eval (rsaHashSampleBase 1 desc21.publicKey)).support ∧
    rsaHashSampleBase 0 desc21.publicKey = pure 1 ∧
    Game.succProbability
      (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
        (rsaHashSetupProb (fun _ => PMF.pure desc21)) rsaHash validRSAHashInput
        (rsaHashSmallModFinder 21) 1) = 1 ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin
          (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
            (rsaHashSetupProb (fun _ => PMF.pure desc21)) rsaHash validRSAHashInput)
          (WithinCollisionControl encRSAHashKey) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    ¬ CollisionResistantForOn (Param := RSAHashKey) (Digest := fun _ => ℕ)
        encRSAHashKey (rsaHashSetupProb (fun _ => PMF.pure desc21)) rsaHash validRSAHashInput := by
  have h21 : ∀ desc ∈ (PMF.pure desc21).support, desc.modulus ≤ 21 ∧ 2 ≤ desc.e :=
    fun desc hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      decide
  obtain ⟨B, hB, _, hnot⟩ := not_rsaHashProbControlWithin_of_modulus_le 21
  refine ⟨fun y hy => ⟨lt_of_mem_support_rsaHashSampleBase (by decide) hy,
      coprime_of_mem_support_rsaHashSampleBase hy⟩,
    mem_support_rsaHashSampleBase_of_coprime Nat.zero_lt_one (by decide) (by decide),
    fun h3 => absurd (coprime_of_mem_support_rsaHashSampleBase h3) (by decide),
    rsaHashSampleBase_zero desc21.publicKey,
    succProbability_collisionGameFor_rsaHashProb_smallMod_eq_one
      (fun _ => PMF.pure desc21) 21 1 h21,
    ⟨B, hB, hnot (fun _ => PMF.pure desc21) (ε := fun _ _ => (1 / 2 : ℝ≥0)) 1 h21 (by norm_num)⟩,
    not_collisionResistantForOn_rsaHashProb_of_modulus_le 21
      (Filter.Eventually.of_forall fun _ => h21)⟩

-- Positive lifted `Game.SuccWithin` transfer witness for
-- `succWithin_collisionGameFor_rsaHash_of_rsaControlWithin`: universal overheads chosen ahead of
-- `gen` and `εRSA` preserve polynomial bounds, apply non-vacuously on `desc21` (`e = 5` prime),
-- and propagate the `(12 : ℝ≥0)⁻¹` blind-guessing floor to every valid RSA bound `εRSA`.
example :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∃ B₀ : ControlProfile,
        PolynomiallyBounded B₀.profile ∧
        PolynomiallyBounded
          (keepPrepPostControlProfile k₂ s₂ c₂ d₂
            (keepPrepPostControlProfile k₁ s₁ c₁ d₁ B₀)).profile ∧
        Game.SuccWithin
          (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
            (rsaHashSetup (fun _ => PMF.pure desc21)) rsaHash validRSAHashInput)
          (WithinCollisionControl encRSAHashKey) (fun _ _ => (1 : ℝ≥0)) ∧
        (∀ εRSA : ℕ → ControlProfile → ℝ≥0,
          Game.SuccWithin (rsaInversionGame (fun _ => PMF.pure desc21))
            WithinRSAInversionControl εRSA →
          (12 : ℝ≥0)⁻¹ ≤
            εRSA 0 (keepPrepPostControlProfile k₂ s₂ c₂ d₂
              (keepPrepPostControlProfile k₁ s₁ c₁ d₁ B₀))) := by
  have hprime21 : ∀ _n : ℕ, ∀ desc ∈ (PMF.pure desc21).support, desc.e.Prime := fun _ desc hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    change Nat.Prime 5
    norm_num
  have htot21 : ∀ desc ∈ (PMF.pure desc21).support, 2 ≤ desc.e ∧ desc.totient ≤ 12 :=
    fun desc hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      decide
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, htrans⟩ :=
    succWithin_collisionGameFor_rsaHash_of_rsaControlWithin
  obtain ⟨B₀, hB₀, hw₀⟩ := exists_withinControlProfile_of_isPPTOn isPPTOn_rsaHashConstOnePairFinder
  have htriv : Game.SuccWithin (rsaInversionGame (fun _ => PMF.pure desc21))
      WithinRSAInversionControl (fun _ _ => (1 : ℝ≥0)) :=
    fun n _ A _ => Game.succProbability_le_one _
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, B₀, hB₀,
    polynomiallyBounded_keepPrepPostSteps (polynomiallyBounded_keepPrepPostSteps hB₀),
    htrans (fun _ => PMF.pure desc21) htriv hprime21, fun εRSA hRSA => ?_⟩
  exact (succProbability_collisionGameFor_rsaHash_constOnePair_ge
      (fun _ => PMF.pure desc21) 0 12 htot21).trans
    (htrans (fun _ => PMF.pure desc21) hRSA hprime21 0 B₀ rsaHashConstOnePairFinder (hw₀ 0))

-- Positive lifted `Game.SuccWithin` transfer witness for
-- `succWithin_rsaUnitInversionGame_of_rsaControlWithin`: universal overheads chosen ahead of `gen`
-- and `εRSA` preserve polynomial bounds, apply non-vacuously on `desc21`, and propagate the
-- `(12 : ℝ≥0)⁻¹` unit-inversion floor of `rsaUnitTrivialOneInverter` to every valid `εRSA`.
example :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∃ B₀ : ControlProfile,
        PolynomiallyBounded B₀.profile ∧
        PolynomiallyBounded (keepPrepPostControlProfile kGlue sGlue c d B₀).profile ∧
        Game.SuccWithin (rsaUnitInversionGame (fun _ => PMF.pure desc21))
          WithinRSAInversionControl (fun _ _ => (1 : ℝ≥0)) ∧
        (∀ εRSA : ℕ → ControlProfile → ℝ≥0,
          Game.SuccWithin (rsaInversionGame (fun _ => PMF.pure desc21))
            WithinRSAInversionControl εRSA →
          (12 : ℝ≥0)⁻¹ ≤ εRSA 0 (keepPrepPostControlProfile kGlue sGlue c d B₀)) := by
  have htot21 : ∀ desc ∈ (PMF.pure desc21).support, desc.totient ≤ 12 := fun _ hd => by
    rcases Set.mem_singleton_iff.mp (PMF.support_pure desc21 ▸ hd) with rfl
    decide
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htrans⟩ := succWithin_rsaUnitInversionGame_of_rsaControlWithin
  obtain ⟨B₀, hB₀, hw₀⟩ := exists_withinControlProfile_of_isPPTOn isPPT_rsaUnitTrivialOneInverter
  have htriv : Game.SuccWithin (rsaInversionGame (fun _ => PMF.pure desc21))
      WithinRSAInversionControl (fun _ _ => (1 : ℝ≥0)) :=
    fun _ _ _ _ => Game.succProbability_le_one _
  refine ⟨kGlue, sGlue, c, d, hc, hd, B₀, hB₀, polynomiallyBounded_keepPrepPostSteps hB₀,
    htrans (fun _ => PMF.pure desc21) htriv, fun εRSA hRSA => ?_⟩
  exact (succProbability_rsaUnitInversionGame_trivialOne_ge
      (fun _ => PMF.pure desc21) 0 12 htot21).trans
    (htrans (fun _ => PMF.pure desc21) hRSA 0 B₀ rsaUnitTrivialOneInverter (hw₀ 0))

-- Positive lifted `Game.SuccWithin` transfer witness for
-- `succWithin_collisionGameFor_rsaHashProb_of_rsaControlWithin`: universal overheads chosen ahead
-- of `gen` and `εRSA` transfer concrete RSA bounds to fair-coin `rsaHashSetupProb`, and at `n = 2`
-- (where `(2 / 3) ^ 2 + 2 / 2 ^ 2 = 17 / 18 < 1`) the `= 1` break of `rsaHashSmallModFinder 21`
-- forces a strictly positive `(1 / 18 : ℝ≥0)` lower bound on every valid `εRSA`.
example :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∃ B₁ : ControlProfile,
        PolynomiallyBounded B₁.profile ∧
        PolynomiallyBounded
          (keepPrepPostControlProfile k₂ s₂ c₂ d₂
            (keepPrepPostControlProfile k₁ s₁ c₁ d₁ B₁)).profile ∧
        Game.SuccWithin
          (collisionGameFor (Param := RSAHashKey) (Digest := fun _ => ℕ)
            (rsaHashSetupProb (fun _ => PMF.pure desc21)) rsaHash validRSAHashInput)
          (WithinCollisionControl encRSAHashKey)
          (fun n _ => (1 : ℝ≥0) + ((2 / 3 : ℝ≥0) ^ n + (n : ℝ≥0) / 2 ^ n)) ∧
        (∀ εRSA : ℕ → ControlProfile → ℝ≥0,
          Game.SuccWithin (rsaInversionGame (fun _ => PMF.pure desc21))
            WithinRSAInversionControl εRSA →
          (1 / 18 : ℝ≥0) ≤
            εRSA 2 (keepPrepPostControlProfile k₂ s₂ c₂ d₂
              (keepPrepPostControlProfile k₁ s₁ c₁ d₁ B₁))) := by
  have hprime21 : ∀ _n : ℕ, ∀ desc ∈ (PMF.pure desc21).support, desc.e.Prime := fun _ _ hd => by
    rcases Set.mem_singleton_iff.mp (PMF.support_pure desc21 ▸ hd) with rfl
    change Nat.Prime 5
    norm_num
  have h21 : ∀ desc ∈ (PMF.pure desc21).support, desc.modulus ≤ 21 ∧ 2 ≤ desc.e := fun _ hd => by
    rcases Set.mem_singleton_iff.mp (PMF.support_pure desc21 ▸ hd) with rfl
    decide
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, htrans⟩ :=
    succWithin_collisionGameFor_rsaHashProb_of_rsaControlWithin
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn (isPPTOn_rsaHashSmallModFinder 21)
  have htriv : Game.SuccWithin (rsaInversionGame (fun _ => PMF.pure desc21))
      WithinRSAInversionControl (fun _ _ => (1 : ℝ≥0)) :=
    fun _ _ _ _ => Game.succProbability_le_one _
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, B₁, hB₁,
    polynomiallyBounded_keepPrepPostSteps (polynomiallyBounded_keepPrepPostSteps hB₁),
    htrans (fun _ => PMF.pure desc21) htriv hprime21, fun εRSA hRSA => ?_⟩
  have hle :=
    htrans (fun _ => PMF.pure desc21) hRSA hprime21 2 B₁ (rsaHashSmallModFinder 21) (hw₁ 2)
  rw [succProbability_collisionGameFor_rsaHashProb_smallMod_eq_one
    (fun _ => PMF.pure desc21) 21 2 h21] at hle
  have h18 : (1 / 18 : ℝ≥0) + ((2 / 3 : ℝ≥0) ^ 2 + (2 : ℝ≥0) / 2 ^ 2) = 1 := by
    rw [← NNReal.coe_inj]
    push_cast
    norm_num
  exact le_of_add_le_add_right (h18.trans_le hle)

end CslibFrontierTests.Crypto.RSAAttacks
