/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.Pairing
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Dodis–Yampolskiy VRF Correctness, Encoding, and Security Tests

Consolidated concrete VRF evaluation, `enc_structure` layout checks, and security tests.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.DodisYampolskiyVRF

open Cslib.Crypto.DodisYampolskiyVRF
open Cslib.Probability
open scoped ENNReal

/-- Concrete multiplicative pairing parameters over `ZMod q` with `g₁ = 1` and `g₂ = 1`. -/
def multParams (q : ℕ) : Params q (ZMod q) (ZMod q) (ZMod q) where
  pair := LinearMap.mul (ZMod q) (ZMod q)
  g₁ := 1
  g₂ := 1

/-- Degenerate zero-pairing parameters over `ZMod q` (`pair = 0`, violating left
non-degeneracy). -/
def zeroPairParams (q : ℕ) : Params q (ZMod q) (ZMod q) (ZMod q) where
  pair := 0
  g₁ := 1
  g₂ := 1

/-- Left-nondegenerate parameters over `ZMod q` with `g₁ = 0`, making `target = 0`. -/
def zeroG1Params (q : ℕ) : Params q (ZMod q) (ZMod q) (ZMod q) where
  pair := LinearMap.mul (ZMod q) (ZMod q)
  g₁ := 0
  g₂ := 1

private theorem multParams_leftNondegenerate (q : ℕ) : (multParams q).LeftNondegenerate := by
  intro a ha
  simpa [multParams] using ha

private theorem zeroG1Params_leftNondegenerate (q : ℕ) : (zeroG1Params q).LeftNondegenerate := by
  intro a ha
  simpa [zeroG1Params] using ha

private theorem multParams_target_ne_zero (q : ℕ) (hq : 1 < q) :
    (multParams q).target ≠ 0 := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq.ne'
  simp [multParams, Params.target]

/- ### Exhaustive `ZMod 7` completeness, injectivity, and negative witnesses -/

/-- Exhaustive check over all `49` `(s, x)` pairs in `ZMod 7`: completeness of `verify` and
specification of `evalWithProof`. -/
theorem zmod7_exhaustive_completeness :
    ∀ s x : ZMod 7,
      (s + x ≠ 0 →
        (multParams 7).verify ((multParams 7).pk s) x ((multParams 7).eval s x)
            ((multParams 7).proof s x) ∧
          (multParams 7).evalWithProof s x =
            some ⟨(multParams 7).eval s x, (multParams 7).proof s x⟩) ∧
      (s + x = 0 →
        (multParams 7).evalWithProof s x = none ∧
          ∀ y π : ZMod 7, ¬ (multParams 7).verify ((multParams 7).pk s) x y π) := by
  decide +kernel

/-- Exhaustive check over `ZMod 7`: `eval s` is injective on `ZMod 7`. -/
theorem zmod7_exhaustive_injectivity :
    ∀ s x₁ x₂ : ZMod 7,
      (multParams 7).eval s x₁ = (multParams 7).eval s x₂ → x₁ = x₂ := by
  decide +kernel

/-- Exact `PMF` output uniformity over `ZMod 7`: `eval 3` maps uniform valid inputs to the
uniform distribution on `(ZMod 7) \ {0}` with mass `6⁻¹` on nonzero outputs and `0` on `0`. -/
theorem zmod7_pmf_uniformity :
    (((PMF.uniformOfFinset (validInputs (3 : ZMod 7))
          (@validInputs_nonempty 7 ⟨by decide⟩ 3)).map
        ((multParams 7).eval 3)) 4 = (6 : ℝ≥0∞)⁻¹) ∧
    (((PMF.uniformOfFinset (validInputs (3 : ZMod 7))
          (@validInputs_nonempty 7 ⟨by decide⟩ 3)).map
        ((multParams 7).eval 3)) 0 = 0) := by
  have hcard : ((Finset.univ : Finset (ZMod 7)).erase 0).card = 6 := by decide
  have h4' : (4 : ZMod 7) ∈ (Finset.univ : Finset (ZMod 7)).erase 0 := by decide
  have h0' : (0 : ZMod 7) ∉ (Finset.univ : Finset (ZMod 7)).erase 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hz : (multParams 7).target ≠ 0 := multParams_target_ne_zero 7 (by decide)
  have hspan : (multParams 7).nonzeroTargetSpan = (Finset.univ : Finset (ZMod 7)).erase 0 :=
    (multParams 7).nonzeroTargetSpan_eq_erase_zero (ZMod.card 7) hz
  have hmap := (multParams 7).map_eval_validInputs hz (3 : ZMod 7)
  rw [hmap]
  constructor
  · have h4 : (4 : ZMod 7) ∈ (multParams 7).nonzeroTargetSpan := hspan ▸ h4'
    rw [PMF.uniformOfFinset_apply, ite_eq_left h4, hspan, hcard]
    norm_num
  · have h0 : (0 : ZMod 7) ∉ (multParams 7).nonzeroTargetSpan := hspan ▸ h0'
    rw [PMF.uniformOfFinset_apply, ite_eq_right h0]

/- ### `ZMod 11` evaluations, witness checks, and secret-key `PMF` uniformity -/

/-- Exhaustive completeness over all `x : ZMod 11` at `s = 3`, concrete `eval`/`proof` values at
`x = 5` (`(3 + 5)⁻¹ = 7` in `ZMod 11`), and `q`-DBDHI / `q`-SDH algebraic witness identities. -/
theorem zmod11_completeness_and_witnesses :
    (∀ x : ZMod 11, x ≠ 8 →
      (multParams 11).verify ((multParams 11).pk 3) x ((multParams 11).eval 3 x)
        ((multParams 11).proof 3 x)) ∧
    (multParams 11).eval 3 5 = 7 ∧
    (multParams 11).proof 3 5 = 7 ∧
    ((3 + 5 : ZMod 11) • (multParams 11).eval 3 5 = (multParams 11).target) ∧
    ((3 + 5 : ZMod 11) • (multParams 11).proof 3 5 = (multParams 11).g₁) := by
  have hdec :
      (∀ x : ZMod 11, x ≠ 8 →
        (multParams 11).verify ((multParams 11).pk 3) x ((multParams 11).eval 3 x)
          ((multParams 11).proof 3 x)) ∧
      (multParams 11).eval 3 5 = 7 ∧
      (multParams 11).proof 3 5 = 7 := by
    decide +kernel
  refine ⟨hdec.left, hdec.right.left, hdec.right.right, ?_⟩
  have hv := hdec.left 5 (by decide)
  exact ⟨(multParams 11).dbdhi_witness_of_verify hv,
    (multParams 11).sdh_witness_of_verify (multParams_leftNondegenerate 11) hv⟩

/-- `PMF` output uniformity over secret keys for `ZMod 11` at input `x = 5`: uniform `s ≠ 6`
induces mass `10⁻¹` on `y = 2` and `0` on `y = 0`. -/
theorem zmod11_secret_pmf :
    (((PMF.uniformOfFinset (validInputs (5 : ZMod 11))
          (@validInputs_nonempty 11 ⟨by decide⟩ 5)).map
        (fun s => (multParams 11).eval s 5)) 2 = (10 : ℝ≥0∞)⁻¹) ∧
    (((PMF.uniformOfFinset (validInputs (5 : ZMod 11))
          (@validInputs_nonempty 11 ⟨by decide⟩ 5)).map
        (fun s => (multParams 11).eval s 5)) 0 = 0) := by
  have hcard : ((Finset.univ : Finset (ZMod 11)).erase 0).card = 10 := by decide
  have h2' : (2 : ZMod 11) ∈ (Finset.univ : Finset (ZMod 11)).erase 0 := by decide
  have h0' : (0 : ZMod 11) ∉ (Finset.univ : Finset (ZMod 11)).erase 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hz : (multParams 11).target ≠ 0 := multParams_target_ne_zero 11 (by decide)
  have hspan : (multParams 11).nonzeroTargetSpan = (Finset.univ : Finset (ZMod 11)).erase 0 :=
    (multParams 11).nonzeroTargetSpan_eq_erase_zero (ZMod.card 11) hz
  have hmap := (multParams 11).map_eval_validSecrets hz (5 : ZMod 11)
  rw [hmap]
  constructor
  · have h2 : (2 : ZMod 11) ∈ (multParams 11).nonzeroTargetSpan := hspan ▸ h2'
    rw [PMF.uniformOfFinset_apply, ite_eq_left h2, hspan, hcard]
    norm_num
  · have h0 : (0 : ZMod 11) ∉ (multParams 11).nonzeroTargetSpan := hspan ▸ h0'
    rw [PMF.uniformOfFinset_apply, ite_eq_right h0]

/- ### Negative and boundary witnesses -/

/-- Negative witnesses in `ZMod 11`: forbidden point `s = 5, x = 6` (`5 + 6 = 0`) rejects all
`(y, π)`, and tampering with either `y` or `π` at `s = 3, x = 5` is rejected. -/
theorem zmod11_negative_witnesses :
    (multParams 11).evalWithProof 5 6 = none ∧
    (∀ y π : ZMod 11, ¬ (multParams 11).verify ((multParams 11).pk 5) 6 y π) ∧
    ¬ (multParams 11).verify ((multParams 11).pk 3) 5 6 7 ∧
    ¬ (multParams 11).verify ((multParams 11).pk 3) 5 7 6 := by
  decide +kernel

/-- Degenerate `zeroPairParams 7` fails `LeftNondegenerate` and breaks uniqueness even at an
admissible point `s = 1, x = 2` (`1 + 2 ≠ 0`): both `(0, 1)` and `(0, 2)` verify. -/
theorem zeroPair_breaks_uniqueness_at_admissible_input :
    ¬ (zeroPairParams 7).LeftNondegenerate ∧
    (zeroPairParams 7).verify ((zeroPairParams 7).pk 1) 2 0 1 ∧
    (zeroPairParams 7).verify ((zeroPairParams 7).pk 1) 2 0 2 := by
  refine ⟨?_, by decide, by decide⟩
  intro hnd
  have h1 : (1 : ZMod 7) = 0 := hnd 1 (by simp [zeroPairParams])
  exact (by decide : (1 : ZMod 7) ≠ 0) h1

/-- Left-nondegenerate `zeroG1Params 7` satisfies `LeftNondegenerate` with `target = 0` and breaks
uniqueness at the forbidden point `s = 3, x = 4` (`3 + 4 = 0`): both `(0, 0)` and `(1, 1)` verify,
demonstrating that `P.target ≠ 0` is strictly needed alongside `LeftNondegenerate`. -/
theorem zeroG1_leftNondegenerate_breaks_uniqueness_at_forbidden_input :
    (zeroG1Params 7).LeftNondegenerate ∧
    (zeroG1Params 7).target = 0 ∧
    (zeroG1Params 7).verify ((zeroG1Params 7).pk 3) 4 0 0 ∧
    (zeroG1Params 7).verify ((zeroG1Params 7).pk 3) 4 1 1 :=
  ⟨zeroG1Params_leftNondegenerate 7, by decide, by decide, by decide⟩

end CslibFrontierTests.Crypto.DodisYampolskiyVRF

end

section

noncomputable section

namespace CslibFrontierTests.Crypto.DodisYampolskiyVRFSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.DodisYampolskiyVRF Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open CslibFrontierTests.Crypto.Pairing (Cofactor2OddPrime biDecodablePrimePairing
  cofactor2PairingFamily cofactor2ShiftedWord cofactor2ShiftedWord_spec cofactor2TorsionWord
  cofactor2TorsionWord_spec primePairEncoded)
open scoped ENNReal NNReal

/- ### Checked encoding-layout equalities and `fun_prop` composition -/

example (δ s : ℕ) : encWordSecretKey ⟨δ, s⟩ = encProd encNat encNat (δ, s) := rfl

example (baseWord pkWord : List Bool) :
    encWordPublicKey ⟨baseWord, pkWord⟩ = encProd encBits encBits (baseWord, pkWord) := rfl

example (δ s : ℕ) (baseWord pkWord : List Bool) :
    encWordKeyPair ⟨⟨δ, s⟩, ⟨baseWord, pkWord⟩⟩ =
      encProd (encProd encNat encNat) (encProd encBits encBits) ((δ, s), (baseWord, pkWord)) := rfl

example (valueWord proofWord : List Bool) :
    encWordEvalOutput ⟨valueWord, proofWord⟩ =
      encProd encBits encBits (valueWord, proofWord) := rfl

example (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (baseWord pkWord : List Bool) :
    encWordChooseInput P ⟨n, d, ⟨baseWord, pkWord⟩⟩ =
      encProd encUnary encBits
        (n, encProd P.G₀.encDesc (encProd encBits encBits) (d, (baseWord, pkWord))) := rfl

example (xStar : ℕ) (stateWord : List Bool) :
    encWordChoice ⟨xStar, stateWord⟩ = encProd encNat encBits (xStar, stateWord) := rfl

example (n : ℕ) (yStarWord stateWord : List Bool) :
    encWordGuessInput ⟨n, yStarWord, stateWord⟩ =
      encProd encUnary (encProd encBits encBits) (n, (yStarWord, stateWord)) := rfl

example (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (baseWord pkWord yStarWord : List Bool) :
    encWordSelectiveInput P ⟨n, d, ⟨baseWord, pkWord⟩, yStarWord⟩ =
      encProd encUnary
        (encProd P.G₀.encDesc (encProd (encProd encBits encBits) encBits))
        (n, (d, ((baseWord, pkWord), yStarWord))) := rfl

example (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) encWordKeyPair
      (fun p => dyWordKeyGen P p.1 p.2) := by fun_prop

example (P : PairingGroupFamily) (sk : WordSecretKey) (pk : WordPublicKey) :
    ComputableInPolyTime (fun p : P.G₀.Desc × ℕ => dyWordEvalWithProof P p.1 sk pk p.2)
      (encProd P.G₀.encDesc encNat) (encSilentOption encWordEvalOutput) := by fun_prop

example (P : BiDecodablePairingGroupFamily) (pk : WordPublicKey) (x : ℕ) :
    ComputableInPolyTime (fun p : P.G₀.Desc × WordEvalOutput => dyWordVerify P p.1 pk x p.2)
      (encProd P.G₀.encDesc encWordEvalOutput) encBool := by fun_prop

/- ### Pairing fixture over `primeFields` -/

/-- Underlying `PairingGroupFamily` of `biDecodablePrimePairing` (`G₀ = G₁ = GT = ZMod p` with
generator `1` and pairing `(u, v) ↦ u * v`). -/
private abbrev primePairing : PairingGroupFamily :=
  biDecodablePrimePairing.toPairingGroupFamily

/- ### Concrete word-level VRF execution, rejection, and uniqueness on `d5` and `d7` -/

private abbrev d5 : PrimeDesc := ⟨5, by norm_num⟩
private abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

-- On `d7` with secret `⟨δ = 2, s = 3⟩` and public key `⟨Nat.bits 2, Nat.bits 3⟩`:
-- at `x = 1`, `3 + 1 = 4`, `4⁻¹ ≡ 2 (mod 7)`, `π = 2 * 2 = 4`, `y = 4 * 1 = 4`.
example :
    dyWordEvalWithProof primePairing d7 ⟨2, 3⟩ ⟨Nat.bits 2, Nat.bits 3⟩ 1 =
      some ⟨Nat.bits 4, Nat.bits 4⟩ := by
  rw [show (⟨Nat.bits 2, Nat.bits 3⟩ : WordPublicKey) =
        ⟨primePairing.G₀.encode d7 (2 : ZMod 7), Nat.bits 3⟩ from rfl,
    dyWordEvalWithProof_eq_evalWithProof]
  have hv : 1 < primePairing.G₀.order d7 ∧
      ((3 : ℕ) : ZMod (primePairing.G₀.order d7)) ≠ 0 := by decide
  rw [ite_eq_left hv]
  dsimp only [dyParams, Params.evalWithProof, Params.eval, Params.proof, Params.target,
    primePairing, primeFields, self]
  split_ifs with h
  · exact absurd h (by decide)
  · rw [Option.map_some, Option.some.injEq, WordEvalOutput.mk.injEq]
    decide +kernel

private theorem dyWordVerify_d7_honest :
    dyWordVerify biDecodablePrimePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1 ⟨Nat.bits 4, Nat.bits 4⟩ =
      true := by
  change dyWordVerify biDecodablePrimePairing d7
    ⟨biDecodablePrimePairing.G₀.encode d7 (2 : ZMod 7),
     biDecodablePrimePairing.G₁.encode d7 (3 : ZMod 7)⟩ 1
    ⟨biDecodablePrimePairing.GT.encode d7 (4 : ZMod 7),
     biDecodablePrimePairing.G₀.encode d7 (4 : ZMod 7)⟩ = true
  rw [dyWordVerify_iff_verify]
  dsimp only [dyParams, Params.verify, Params.target, biDecodablePrimePairing,
    primeFields, self]
  decide +kernel

-- Undefined input boundary: `3 + 4 = 7 ≡ 0 (mod 7)`, so `dyWordEvalWithProof` returns `none`.
example :
    dyWordEvalWithProof primePairing d7 ⟨2, 3⟩ ⟨Nat.bits 2, Nat.bits 3⟩ 4 = none := by
  decide

-- Tampered value or proof is rejected by `dyWordVerify`.
example :
    dyWordVerify biDecodablePrimePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1 ⟨Nat.bits 5, Nat.bits 4⟩ =
        false ∧
      dyWordVerify biDecodablePrimePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1 ⟨Nat.bits 4, Nat.bits 5⟩ =
        false := by
  rw [show (⟨Nat.bits 2, Nat.bits 3⟩ : WordPublicKey) =
        ⟨biDecodablePrimePairing.G₀.encode d7 (2 : ZMod 7),
         biDecodablePrimePairing.G₁.encode d7 (3 : ZMod 7)⟩ from rfl]
  have h5 : (Nat.bits 5 : List Bool) = biDecodablePrimePairing.GT.encode d7 (5 : ZMod 7) := rfl
  have h4 : (Nat.bits 4 : List Bool) = biDecodablePrimePairing.G₀.encode d7 (4 : ZMod 7) := rfl
  have h4T : (Nat.bits 4 : List Bool) = biDecodablePrimePairing.GT.encode d7 (4 : ZMod 7) := rfl
  have h5₀ : (Nat.bits 5 : List Bool) = biDecodablePrimePairing.G₀.encode d7 (5 : ZMod 7) := rfl
  refine ⟨?_, ?_⟩
  · rw [h5, h4, Bool.eq_false_iff, ne_eq, dyWordVerify_iff_verify]
    dsimp only [dyParams, Params.verify, Params.target, biDecodablePrimePairing, primeFields, self]
    decide +kernel
  · rw [h4T, h5₀, Bool.eq_false_iff, ne_eq, dyWordVerify_iff_verify]
    dsimp only [dyParams, Params.verify, Params.target, biDecodablePrimePairing, primeFields, self]
    decide +kernel

-- Completeness on `d5` via `dyWordVerify_dyWordEvalWithProof`:
-- with `⟨δ = 2, s = 1⟩` at `x = 2`, `(1 + 2)⁻¹ ≡ 2 (mod 5)`, `π = 4`, `y = 4`.
example :
    dyWordEvalWithProof primePairing d5 ⟨2, 1⟩
        ⟨primePairing.G₀.encode d5 ((2 : ZMod 5) • primePairing.G₀.generator d5),
         primePairing.G₁.encode d5 ((1 : ZMod 5) • primePairing.G₁.generator d5)⟩ 2 =
      some ⟨Nat.bits 4, Nat.bits 4⟩ ∧
      dyWordVerify biDecodablePrimePairing d5
        ⟨biDecodablePrimePairing.G₀.encode d5
           ((2 : ZMod 5) • biDecodablePrimePairing.G₀.generator d5),
         biDecodablePrimePairing.G₁.encode d5
           ((1 : ZMod 5) • biDecodablePrimePairing.G₁.generator d5)⟩
        2 ⟨Nat.bits 4, Nat.bits 4⟩ = true := by
  have hev :
      dyWordEvalWithProof primePairing d5 ⟨2, 1⟩
        ⟨primePairing.G₀.encode d5 ((2 : ZMod 5) • primePairing.G₀.generator d5),
         primePairing.G₁.encode d5 ((1 : ZMod 5) • primePairing.G₁.generator d5)⟩ 2 =
        some ⟨Nat.bits 4, Nat.bits 4⟩ := by
    rw [dyWordEvalWithProof_eq_evalWithProof]
    have hv : 2 < primePairing.G₀.order d5 ∧
        ((1 : ℕ) : ZMod (primePairing.G₀.order d5)) ≠ 0 := by decide
    rw [ite_eq_left hv]
    dsimp only [dyParams, Params.evalWithProof, Params.eval, Params.proof, Params.target,
      primePairing, biDecodablePrimePairing, primeFields, self]
    split_ifs with h
    · exact absurd h (by decide)
    · rw [Option.map_some, Option.some.injEq, WordEvalOutput.mk.injEq]
      decide +kernel
  exact ⟨hev,
    dyWordVerify_dyWordEvalWithProof biDecodablePrimePairing d5 ⟨2, 1⟩ _ (by decide) 2 hev⟩

-- Identity-base boundary (malformed key with `g₀' = 0`): `dyWordVerify` rejects `⟨0, -2 • g₁⟩` at
-- `x = 2` even for pairs `⟨y, π⟩` with `y = pair π g₁` that satisfy both pairing checks.
example :
    dyWordVerify biDecodablePrimePairing d5
      ⟨biDecodablePrimePairing.G₀.encode d5 0,
       biDecodablePrimePairing.G₁.encode d5
         ((-(2 : ZMod 5)) • biDecodablePrimePairing.G₁.generator d5)⟩
      2 ⟨biDecodablePrimePairing.GT.encode d5 (1 : ZMod 5),
         biDecodablePrimePairing.G₀.encode d5 (1 : ZMod 5)⟩ =
      false ∧
    dyWordVerify biDecodablePrimePairing d5
      ⟨biDecodablePrimePairing.G₀.encode d5 0,
       biDecodablePrimePairing.G₁.encode d5
         ((-(2 : ZMod 5)) • biDecodablePrimePairing.G₁.generator d5)⟩
      2 ⟨biDecodablePrimePairing.GT.encode d5 0,
         biDecodablePrimePairing.G₀.encode d5 0⟩ =
      false :=
  ⟨Bool.eq_false_iff.mpr <|
    (dyWordVerify_iff_verify biDecodablePrimePairing d5 0 _ 2 _ _).not.mpr
      (fun ⟨_, h0, _⟩ => h0 rfl),
    Bool.eq_false_iff.mpr <|
    (dyWordVerify_iff_verify biDecodablePrimePairing d5 0 _ 2 _ _).not.mpr
      (fun ⟨_, h0, _⟩ => h0 rfl)⟩

-- Non-canonical malicious key boundary on `d5`: `[false]` and `Nat.bits 5` both reduce to `0 mod 5`
-- while differing from `encode 0 = []`; canonical membership (`isElem₀`) rejects all five outputs
-- `y ∈ {0, 1, 2, 3, 4}` at `x = 2` for `pk = ⟨[false], Nat.bits 3⟩` and `⟨Nat.bits 5, Nat.bits 3⟩`.
example :
    (∀ y : Fin 5,
      dyWordVerify biDecodablePrimePairing d5 ⟨[false], Nat.bits 3⟩ 2
        ⟨Nat.bits y.val, Nat.bits y.val⟩ = false) ∧
    (∀ y : Fin 5,
      dyWordVerify biDecodablePrimePairing d5 ⟨Nat.bits 5, Nat.bits 3⟩ 2
        ⟨Nat.bits y.val, Nat.bits y.val⟩ = false) := by
  decide

-- Non-canonical proof, value, and public-key encodings on `d7` are rejected by `dyWordVerify`:
-- `Nat.bits 11` and `[false, false, true, false]` represent `4 mod 7` non-canonically, and
-- `Nat.bits 10` represents `3 mod 7` non-canonically.
example :
    dyWordVerify biDecodablePrimePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1
      ⟨Nat.bits 4, Nat.bits 11⟩ = false ∧
    dyWordVerify biDecodablePrimePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1
      ⟨Nat.bits 4, [false, false, true, false]⟩ = false ∧
    dyWordVerify biDecodablePrimePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1
      ⟨Nat.bits 11, Nat.bits 4⟩ = false ∧
    dyWordVerify biDecodablePrimePairing d7 ⟨Nat.bits 2, Nat.bits 10⟩ 1
      ⟨Nat.bits 4, Nat.bits 4⟩ = false := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  rw [dyWordVerify, Bool.and_eq_false_iff]
  refine Or.inr ?_
  change (biDecodablePrimePairing.pairEncoded
    (d7, biDecodablePrimePairing.G₀.encode d7 (4 : ZMod 7),
      biDecodablePrimePairing.G₁.encode d7 (biDecodablePrimePairing.G₁.generator d7)) ==
    Nat.bits 11) = false
  rw [biDecodablePrimePairing.pairEncoded_encode]
  dsimp only [biDecodablePrimePairing, primeFields, self]
  decide +kernel

-- Positive raw bit-string uniqueness check via `dyWordVerify_unique`: any raw `WordEvalOutput`
-- (without canonical-encoding hypotheses) accepted at `(⟨Nat.bits 2, Nat.bits 3⟩, 1)` on `d7`
-- must equal `⟨Nat.bits 4, Nat.bits 4⟩` verbatim.
example (out : WordEvalOutput)
    (h : dyWordVerify biDecodablePrimePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1 out = true) :
    out = ⟨Nat.bits 4, Nat.bits 4⟩ :=
  dyWordVerify_unique biDecodablePrimePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1 h
    dyWordVerify_d7_honest

/- ### Nonvacuity of `PairingGroupFamily.QDBDHI` -/

/-- **`q`-DBDHI fails for every fixed pairing group**, as an immediate corollary of
`QDBDHI.negligible_expected_inv_order`. -/
private theorem not_qDbdhi_const (P : PairingGroupFamily) (degree : ℕ → ℕ) (d : P.G₀.Desc) :
    ¬ P.QDBDHI degree fun _ => PMF.pure d := fun hQDBDHI =>
  not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) <|
    hQDBDHI.negligible_expected_inv_order.congr fun _ => by
      simp [PMF.pure_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/- ### Adaptive PPT VRF adversary and asymptotic instantiation -/

/-- Adaptive VRF adversary making one evaluation oracle query on `0`, adapting `xStar ∈ {1, 2}`
from the oracle reply, threading `pk.baseWord` and oracle response bits into `stateWord`, and
reading `(yStarWord, stateWord)` in `guess`. -/
private def queryVrfAdversaryOf (P : PairingGroupFamily) : VRFAdversary P where
  choose _ _ pk := do
    let resp ← List.take 1 <$> ProbOracleComp.query ((), [])
    return ⟨if resp.headD false then 2 else 1, List.take 1 pk.baseWord ++ resp⟩
  guess _ yStarWord stateWord := pure (yStarWord.headD false == stateWord.headD false)

private theorem queryVrfAdversaryOf_isPPT (P : PairingGroupFamily) :
    (queryVrfAdversaryOf P).IsPPT := by
  have _ := ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false
  exact ⟨by realize_ppt [queryVrfAdversaryOf], by realize_ppt [queryVrfAdversaryOf]⟩

/-- Zero-argument specialization of `queryVrfAdversaryOf` to `primePairing`. -/
private def queryVrfAdversary : VRFAdversary primePairing :=
  queryVrfAdversaryOf primePairing

private theorem queryVrfAdversary_isPPT : queryVrfAdversary.IsPPT :=
  queryVrfAdversaryOf_isPPT primePairing

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private def bertrandPrime (n : ℕ) : primePairing.G₀.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

/-- PPT distinguisher breaking `primePairing.QDBDHI` even under super-polynomial prime growth
(`bertrandPrime n > 2^n`), because `primePairing` encodes group elements as binary residues so
`pairEncoded` computes `((ofBits z * ofBits u₁) % p).bits`. -/
private def primePairingDbdhiBreaker : primePairing.QDBDHIDistinguisher :=
  fun _ d _ u₁ z =>
    pure (primePairEncoded (d, primePairing.GT.encode d z, primePairing.G₁.encode d u₁) == [true])

private theorem primePairingDbdhiBreaker_isPPT : primePairingDbdhiBreaker.IsPPT := by
  have hp := primePairing.computableInPolyTime_pairEncoded.comp
    ((primePairing.encQDBDHIInput_groupParameters_polyTime .id').prod
      ((primePairing.encQDBDHIInput_targetChallenge_polyTime .id').prod
        (primePairing.encQDBDHIInput_leftOne_polyTime .id')))
  refine (hp.beq (.const [true])).isPPTOn.congr fun x => ?_
  simp [primePairingDbdhiBreaker, ProbComp.eval_pure]

-- `primePairing` violates `QDBDHI` even with exponentially growing `bertrandPrime n > 2 ^ n`.
example : ¬ primePairing.QDBDHI (fun n => n + 1) fun n => PMF.pure (bertrandPrime n) := by
  intro hQDBDHI
  have hev : ∀ᶠ n in Filter.atTop, (3 / 5 : ℝ≥0) ≤ Game.advantage
      (primePairing.qDbdhiRealGame (fun n => n + 1)
        (fun n => PMF.pure (bertrandPrime n)) primePairingDbdhiBreaker n)
      (primePairing.qDbdhiRandomGame (fun n => n + 1)
        (fun n => PMF.pure (bertrandPrime n)) primePairingDbdhiBreaker n) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    set d := bertrandPrime n
    have hd : bertrandPrime n = d := rfl
    set realG := primePairing.qDbdhiRealGame (fun n => n + 1)
      (fun n => PMF.pure (bertrandPrime n)) primePairingDbdhiBreaker n
    set randG := primePairing.qDbdhiRandomGame (fun n => n + 1)
      (fun n => PMF.pure (bertrandPrime n)) primePairingDbdhiBreaker n
    have hd5 : (5 : ℝ≥0) ≤ d.val := by
      exact_mod_cast (Nat.succ_le_of_lt <| lt_of_le_of_lt
        (Nat.pow_le_pow_right (by decide : 0 < 2) hn) (exists_bertrandPrime n).choose_spec.2.1)
    have : Fact d.val.Prime := ⟨d.property⟩
    have : NeZero d.val := ⟨d.property.ne_zero⟩
    have hmul_eq (α β : ZMod d.val) : (primePairEncoded (d, (β • (1 : ZMod d.val)).val.bits,
          (α • (1 : ZMod d.val)).val.bits) == [true]) = decide (β * α = 1) := by
      simp only [primePairEncoded, smul_eq_mul, mul_one, ofBits_bits, ← ZMod.val_mul]
      change (encNat (β * α).val == encNat 1) = _
      simp [Bool.beq_eq_decide_eq, ← ZMod.val_one d.val, (ZMod.val_injective d.val).eq_iff]
    have hreal : (1 : ℝ≥0) - (d.val : ℝ≥0)⁻¹ ≤ realG.succProbability := by
      rw [Game.le_succProbability_iff_le_apply_true]
      simp only [realG, PairingGroupFamily.qDbdhiRealGame, hd, PMF.monad_bind_eq_bind,
        PMF.pure_bind, primePairingDbdhiBreaker, ProbComp.eval_pure, hmul_eq]
      have hmap : ((PMF.uniformOfFintype (ZMod d.val)).bind fun α =>
            PMF.pure (decide (α⁻¹ * α = 1))) =
          (PMF.uniformOfFintype (ZMod d.val)).map fun α => !decide (α = 0) :=
        congrArg _ (funext fun α => by by_cases hα : α = 0 <;> simp [hα])
      rw [hmap, PMF.map_not_true, PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply,
        ZMod.card, ENNReal.coe_sub, ENNReal.coe_one,
        ENNReal.coe_inv (Nat.cast_ne_zero.mpr d.property.ne_zero), ENNReal.coe_natCast]
    have hrand : randG.succProbability ≤ (d.val : ℝ≥0)⁻¹ := by
      rw [Game.succProbability_le_iff_apply_true_le]
      simp only [randG, PairingGroupFamily.qDbdhiRandomGame, hd, PMF.monad_bind_eq_bind,
        PMF.pure_bind, primePairingDbdhiBreaker, ProbComp.eval_pure, hmul_eq]
      refine PMF.bind_apply_le_on_support _ fun α _ =>
        (PMF.uniformOfFintype_bind_pure_apply_true_le fun β₁ h₁ β₂ h₂ =>
          (eq_inv_of_mul_eq_one_left (by simpa using h₁)).trans
            (eq_inv_of_mul_eq_one_left (by simpa using h₂)).symm).trans_eq ?_
      rw [ZMod.card, ENNReal.coe_inv (Nat.cast_ne_zero.mpr d.property.ne_zero), ENNReal.coe_natCast]
    have hinv : (d.val : ℝ≥0)⁻¹ ≤ 1 / 5 := (inv_anti₀ (by norm_num) hd5).trans_eq (by norm_num)
    refine (le_tsub_of_add_le_right <| le_tsub_of_add_le_right ?_).trans
      (Game.tsub_le_advantage_of_le hreal hrand)
    calc (3 / 5 : ℝ≥0) + (d.val : ℝ≥0)⁻¹ + (d.val : ℝ≥0)⁻¹
        ≤ 3 / 5 + 1 / 5 + 1 / 5 := by gcongr
      _ = 1 := by norm_num
  exact not_negligible_const (by norm_num) <| negligible_of_eventually_le
    (hQDBDHI primePairingDbdhiBreaker primePairingDbdhiBreaker_isPPT) hev

-- Asymptotic VRF security instantiation for `queryVrfAdversaryOf` over an arbitrary
-- `PairingGroupFamily` and parameter law `setup` satisfying `P.QDBDHI`.
example (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hQDBDHI : P.QDBDHI (fun n => n + 1) setup) :
    Negligible fun n => Game.advantage
      (dyVrfRealGame P (fun n => n + 1) setup (queryVrfAdversaryOf P) n)
      (dyVrfIdealGame P (fun n => n + 1) setup (queryVrfAdversaryOf P) n) := by
  have hB : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (.const 1)
  have hdeg : ∀ᶠ n in Filter.atTop, n + 1 ≤ n + 1 :=
    Filter.Eventually.of_forall fun _ => le_rfl
  exact QDBDHI.dyVrfPreChallengeSecure P hB hdeg hQDBDHI
    (queryVrfAdversaryOf P) (queryVrfAdversaryOf_isPPT P)

-- Exposed `dyVrfToQDBDHIDistinguisher` boundary witnesses and `qDbdhiGame_eq_bind_qDbdhiAtDesc`
-- under ordinary `import` (without `import all`):
example (powers₀ : List (primePairing.G₀.Carrier d5)) (u₁ : primePairing.G₁.Carrier d5)
    (z : primePairing.GT.Carrier d5) :
    dyVrfToQDBDHIDistinguisher primePairing (fun _ => 0) queryVrfAdversary 0 d5 powers₀ u₁ z =
      pure false ∧
    dyVrfToQDBDHIDistinguisher primePairing (fun _ => 6) queryVrfAdversary 0 d5 powers₀ u₁ z =
      pure false :=
  ⟨by simp [dyVrfToQDBDHIDistinguisher],
    dyVrfToQDBDHIDistinguisher_eq_pure_false_of_not_bounds primePairing (fun _ => 6)
      queryVrfAdversary 0 d5 powers₀ u₁ z (by decide)⟩

example :
    primePairing.qDbdhiRealGame (fun n => n + 1) (fun _ => PMF.pure d5)
        (dyVrfToQDBDHIDistinguisher primePairing (fun _ => 0) queryVrfAdversary) 0 =
      PMF.pure false := by
  have h := qDbdhiGame_eq_bind_qDbdhiAtDesc primePairing (fun n => n + 1) (fun _ => 0)
    (fun _ => PMF.pure d5) queryVrfAdversary 0 true
  simp only [↓reduceIte, PMF.pure_bind] at h
  rw [h]
  simp [qDbdhiAtDesc, PMF.bind_const]

/- ### In-range ordinary-`import` unfolding checks for `dyVrfToQDBDHIDistinguisher` and
`Detail.*` -/

private def simWitnessAdv : VRFAdversary primePairing where
  choose _ _ pk := do
    let resp ← ProbOracleComp.query ((), encNat 1)
    pure ⟨0, resp ++ pk.baseWord⟩
  guess _ yStarWord stateWord := pure (!(yStarWord.isEmpty || stateWord.isEmpty))

private lemma zmod5_one_eval_powers_one (m : ℕ) :
    let powers₀ : List (primePairing.G₀.Carrier d5) :=
      List.ofFn fun i : Fin (m + 1) => ((1 : ZMod 5) ^ i.val) • primePairing.G₀.generator d5
    let powersWords := powers₀.map (primePairing.G₀.encode d5)
    ∀ coeffs : List ℕ, coeffs.length ≤ m + 1 →
      Polynomial.evalCoeffList (1 : ZMod 5) (coeffs.map Nat.cast) = 1 →
      primePairing.G₀.evalPowers (primePairing.G₀.elemLenBound d5) d5 coeffs powersWords =
        primePairing.G₀.encode d5 (1 : ZMod 5) := by
  intro powers₀ powersWords coeffs hlen heval
  rw [primePairing.G₀.evalPowers_ofFn (primePairing.G₀.elemLenBound d5) d5
    (primePairing.G₀.length_encode_le_elemLenBound d5) (1 : ZMod 5)
    (primePairing.G₀.generator d5) (m + 1) coeffs hlen, heval]
  rfl

example :
    let powers₀ : List (primePairing.G₀.Carrier d5) :=
      List.ofFn fun i : Fin 3 => ((1 : ZMod 5) ^ i.val) • primePairing.G₀.generator d5
    let powersWords := powers₀.map (primePairing.G₀.encode d5)
    Detail.dyVrfSimReply primePairing 2 d5 0 1 powersWords 1 =
      encWordEvalOutput ⟨Nat.bits 1, Nat.bits 1⟩ ∧
    Detail.dyVrfSimOracle primePairing 2 d5 0 1 powersWords ((), encNat 1) false =
      pure (encWordEvalOutput ⟨Nat.bits 1, Nat.bits 1⟩, false) ∧
    Detail.dyVrfSimOracle primePairing 2 d5 0 1 powersWords ((), encNat 0) false =
      pure ([], true) ∧
    Detail.dyVrfSimOracle primePairing 2 d5 0 1 powersWords ((), encNat 2) false =
      pure ([], false) := by
  intro powers₀ powersWords
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have : NeZero (primePairing.G₀.order d5) := ⟨by decide⟩
  have hNone :
      Polynomial.evalCoeffList (1 : ZMod 5) ((shiftedLinearPoly 5 2 0 none).map Nat.cast) = 2 := by
    rw [evalCoeffList_shiftedLinearPoly_none]
    decide
  have hSome :
      Polynomial.evalCoeffList (1 : ZMod 5)
        ((shiftedLinearPoly 5 2 0 (some 1)).map Nat.cast) = 1 := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hmul := evalCoeffList_shiftedLinearPoly_some (q := 5) (bound := 2) (xGuess := 0) (x := 1)
      (by decide) (by decide) (1 : ZMod 5)
    rw [hNone] at hmul
    have h2 : (1 : ZMod 5) + (((1 : ℕ) : ZMod 5) - ((0 : ℕ) : ZMod 5)) = 2 := by ring
    rw [h2] at hmul
    exact mul_left_cancel₀ h2ne hmul
  have hlen : (shiftedLinearPoly 5 2 0 (some (min 2 1))).length ≤ 3 :=
    (length_shiftedLinearPoly_le _ _ _ _).trans (by decide)
  have hSmul := primePairing.G₀.smul_encode d5 1 (1 : ZMod 5)
  have hPair := primePairing.pairEncoded_encode d5 (1 : ZMod 5) (1 : ZMod 5)
  have hReply :
      Detail.dyVrfSimReply primePairing 2 d5 0 1 powersWords 1 =
        encWordEvalOutput ⟨Nat.bits 1, Nat.bits 1⟩ := by
    dsimp only [Detail.dyVrfSimReply]
    rw [zmod5_one_eval_powers_one 2 _ hlen hSome]
    dsimp only [primePairing, primeFields, self] at hSmul hPair ⊢
    rw [hSmul]
    simp only [Nat.cast_one, one_smul]
    rw [show (ZMod.val (1 : ZMod 5)).bits = (1 : ZMod 5).val.bits from rfl,
      hPair, LinearMap.mul_apply', one_mul]
    rfl
  refine ⟨hReply, ?_, ?_, ?_⟩
  · dsimp only [Detail.dyVrfSimOracle]
    rw [show ofBits (encNat 1) = 1 from ofBits_bits 1]
    simp [hReply]
  · dsimp only [Detail.dyVrfSimOracle]
    rw [show ofBits (encNat 0) = 0 from ofBits_bits 0]
    simp
  · dsimp only [Detail.dyVrfSimOracle]
    rw [show ofBits (encNat 2) = 2 from ofBits_bits 2]
    simp

private lemma simWitness_bad_pk {r : ℕ} (hr5 : r < 5) (z : ZMod 5) :
    let powers₀ : List (primePairing.G₀.Carrier d5) :=
      List.ofFn fun i : Fin 2 => ((1 : ZMod 5) ^ i.val) • primePairing.G₀.generator d5
    let x : QDBDHIInput primePairing :=
      ⟨0, d5, powers₀, (1 : ZMod 5) • primePairing.G₁.generator d5,
        z • primePairing.GT.generator d5⟩
    Detail.dyVrfSimBad primePairing (fun _ => 1) x 0 = false ∧
    Detail.dyVrfSimPublicKey primePairing (fun _ => 1) x 0 r = ⟨r.bits, Nat.bits 1⟩ := by
  intro powers₀ x
  have : NeZero (primePairing.G₀.order d5) := ⟨by decide⟩
  have hf :
      Polynomial.evalCoeffList (1 : ZMod 5) ((shiftedLinearPoly 5 1 0 none).map Nat.cast) = 1 := by
    rw [evalCoeffList_shiftedLinearPoly_none]
    decide
  have hflen : (shiftedLinearPoly (primePairing.G₀.order d5) 1 0 none).length ≤ 2 :=
    length_shiftedLinearPoly_le _ _ _ _
  have hevalBase := zmod5_one_eval_powers_one 1 _ hflen hf
  have hBad : Detail.dyVrfSimBad primePairing (fun _ => 1) x 0 = false := by
    dsimp only [Detail.dyVrfSimBad, x]
    rw [hevalBase]
    exact show ((Nat.bits 1 == (0 : ZMod 5).val.bits) ||
      ((1 : ZMod 5).val.bits == (0 : ZMod 5).val.bits)) = false by decide
  have hSmul0 := primePairing.G₀.smul_encode d5 r (1 : ZMod 5)
  have hSmul1 := primePairing.G₁.smul_encode d5 ((5 - 0 % 5) % 5) (1 : ZMod 5)
  have hAdd1 := primePairing.G₁.add_encode d5 (1 : ZMod 5)
    ((((5 - 0 % 5) % 5 : ℕ) : ZMod 5) • (1 : ZMod 5))
  refine ⟨hBad, ?_⟩
  dsimp only [Detail.dyVrfSimPublicKey, x]
  rw [hevalBase]
  dsimp only [primePairing, primeFields, self] at hSmul0 hSmul1 hAdd1 ⊢
  rw [hSmul0, show ((1 : ZMod 5) • (1 : ZMod 5)) = 1 from by simp,
    show (ZMod.val (1 : ZMod 5)).bits = (1 : ZMod 5).val.bits from rfl, hSmul1, hAdd1,
    WordPublicKey.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp [ZMod.val_natCast, Nat.mod_eq_of_lt hr5]
  · change ((1 : ZMod 5) + (((5 - 0 % 5) % 5 : ℕ) : ZMod 5) • (1 : ZMod 5)).val.bits = Nat.bits 1
    have h1 : (1 : ZMod 5) + (((5 - 0 % 5) % 5 : ℕ) : ZMod 5) • (1 : ZMod 5) = 1 := by decide
    rw [h1]
    rfl

private lemma simWitness_chal {r : ℕ} (hr5 : r < 5) :
    let powers₀ : List (primePairing.G₀.Carrier d5) :=
      List.ofFn fun i : Fin 2 => ((1 : ZMod 5) ^ i.val) • primePairing.G₀.generator d5
    let x : QDBDHIInput primePairing :=
      ⟨0, d5, powers₀, (1 : ZMod 5) • primePairing.G₁.generator d5,
        (1 : ZMod 5)⁻¹ • primePairing.GT.generator d5⟩
    Detail.dyVrfSimChallengeWord primePairing (fun _ => 1) x 0 r = r.bits := by
  intro powers₀ x
  let fCoeffs := shiftedLinearPoly 5 1 0 none
  have hflen : fCoeffs.length ≤ 2 := length_shiftedLinearPoly_le _ _ _ _
  have htailLen : fCoeffs.tail.length ≤ 2 := by
    rw [List.length_tail]
    exact (Nat.sub_le _ 1).trans hflen
  have : NeZero (primePairing.G₀.order d5) := ⟨by decide⟩
  have hf : Polynomial.evalCoeffList (1 : ZMod 5) (fCoeffs.map Nat.cast) = 1 := by
    rw [evalCoeffList_shiftedLinearPoly_none]
    decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hPair := primePairing.pairEncoded_encode d5
    (Polynomial.evalCoeffList (1 : ZMod 5) (fCoeffs.tail.map Nat.cast) • (1 : ZMod 5)) (1 : ZMod 5)
  have hSmA := primePairing.GT.smul_encode d5 (r * fCoeffs.headD 0 % 5) ((1 : ZMod 5)⁻¹ • 1)
  have hSmB := primePairing.GT.smul_encode d5 r
    ((Polynomial.evalCoeffList (1 : ZMod 5) (fCoeffs.tail.map Nat.cast) • (1 : ZMod 5)) * 1)
  have hAdd := primePairing.GT.add_encode d5
    (((r * fCoeffs.headD 0 % 5 : ℕ) : ZMod 5) • ((1 : ZMod 5)⁻¹ • (1 : ZMod 5)))
    ((r : ZMod 5) •
      ((Polynomial.evalCoeffList (1 : ZMod 5) (fCoeffs.tail.map Nat.cast) • (1 : ZMod 5)) * 1))
  dsimp only [Detail.dyVrfSimChallengeWord, x]
  rw [primePairing.G₀.evalPowers_ofFn (primePairing.G₀.elemLenBound d5) d5
    (primePairing.G₀.length_encode_le_elemLenBound d5) (1 : ZMod 5)
    (primePairing.G₀.generator d5) 2 fCoeffs.tail htailLen]
  dsimp only [primePairing, primeFields, self] at hPair hSmA hSmB hAdd ⊢
  rw [show (ZMod.val (1 : ZMod 5)).bits = (1 : ZMod 5).val.bits from rfl, hPair,
    LinearMap.mul_apply', hSmA, hSmB, hAdd]
  have hheadD : (fCoeffs.map (Nat.cast : ℕ → ZMod 5)).headD 0 = (fCoeffs.headD 0 : ZMod 5) := by
    cases fCoeffs <;> simp
  have htail : (fCoeffs.map (Nat.cast : ℕ → ZMod 5)).tail = fCoeffs.tail.map Nat.cast := by
    cases fCoeffs <;> rfl
  have hs := Polynomial.evalCoeffList_headD_add_tail (1 : ZMod 5)
    (fCoeffs.map (Nat.cast : ℕ → ZMod 5))
  rw [hheadD, htail, one_mul, hf] at hs
  have hZ : (r : ZMod 5) * (fCoeffs.headD 0 : ZMod 5) +
      (r : ZMod 5) * Polynomial.evalCoeffList (1 : ZMod 5) (fCoeffs.tail.map Nat.cast) =
      (r : ZMod 5) := by
    rw [← mul_add, ← hs, mul_one]
  congr 1
  simp only [smul_eq_mul, inv_one, mul_one, ZMod.natCast_mod, Nat.cast_mul, hZ]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr5]

private lemma simWitness_dyVrfSimRunWithR_true {r : ℕ} (hr0 : 0 < r) (hr5 : r < 5) :
    let powers₀ : List (primePairing.G₀.Carrier d5) :=
      List.ofFn fun i : Fin 2 => ((1 : ZMod 5) ^ i.val) • primePairing.G₀.generator d5
    Detail.dyVrfSimRunWithR primePairing (fun _ => 1) simWitnessAdv
      ⟨0, d5, powers₀, (1 : ZMod 5) • primePairing.G₁.generator d5,
        (1 : ZMod 5)⁻¹ • primePairing.GT.generator d5⟩ 0 r = pure true := by
  intro powers₀
  obtain ⟨hBad, hPk⟩ := simWitness_bad_pk hr5 ((1 : ZMod 5)⁻¹)
  have hChal := simWitness_chal hr5
  have hrBitsNe : r.bits ≠ [] := by
    intro h
    have := congrArg ofBits h
    rw [ofBits_bits] at this
    exact hr0.ne' this
  have hAfter :
      Detail.dyVrfSimAfterChoose primePairing (fun _ => 1) simWitnessAdv
        ⟨0, d5, powers₀, (1 : ZMod 5) • primePairing.G₁.generator d5,
          (1 : ZMod 5)⁻¹ • primePairing.GT.generator d5⟩ 0 r (⟨0, r.bits⟩, false) = pure true := by
    dsimp only [Detail.dyVrfSimAfterChoose, simWitnessAdv]
    rw [hChal]
    simp [hrBitsNe]
  dsimp only [Detail.dyVrfSimRunWithR]
  rw [hBad, hPk]
  simp only [Bool.false_eq_true, ↓reduceIte, simWitnessAdv, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
  dsimp only [Detail.dyVrfSimOracle, StateT.run]
  rw [show ofBits (encNat 1) = 1 from ofBits_bits 1]
  simp only [Nat.not_lt_of_le (le_refl 1), ↓reduceIte, pure_bind, List.nil_append]
  simpa [simWitnessAdv] using hAfter

private lemma simWitness_qDbdhiCore_true {r : ℕ} (hr0 : 0 < r) (hr5 : r < 5) (β : ZMod 5) :
    Detail.qDbdhiCore primePairing (fun _ => 1) (fun _ => 1) simWitnessAdv 0 d5 true 0 r 1 β =
      PMF.pure true := by
  dsimp only [Detail.qDbdhiCore]
  simp only [↓reduceIte]
  rw [simWitness_dyVrfSimRunWithR_true hr0 hr5, ProbComp.eval_pure]

private lemma simWitness_withGuess_true :
    let powers₀ : List (primePairing.G₀.Carrier d5) :=
      List.ofFn fun i : Fin 2 => ((1 : ZMod 5) ^ i.val) • primePairing.G₀.generator d5
    ProbComp.eval (Detail.dyVrfSimWithGuess primePairing (fun _ => 1) simWitnessAdv
      ⟨0, d5, powers₀, (1 : ZMod 5) • primePairing.G₁.generator d5,
        (1 : ZMod 5)⁻¹ • primePairing.GT.generator d5⟩ 0) = PMF.pure true := by
  intro powers₀
  dsimp only [Detail.dyVrfSimWithGuess]
  rw [ProbComp.eval_bind]
  have hsupp : ∀ rRaw, (ProbComp.eval (primePairing.G₀.sampleExp 0 d5)) rRaw ≠ 0 →
      ProbComp.eval (Detail.dyVrfSimRunWithR primePairing (fun _ => 1) simWitnessAdv
        ⟨0, d5, powers₀, (1 : ZMod 5) • primePairing.G₁.generator d5,
          (1 : ZMod 5)⁻¹ • primePairing.GT.generator d5⟩
        0 (if rRaw = 0 then 1 else rRaw)) = PMF.pure true := by
    intro rRaw hrRaw
    have hrlt : rRaw < 5 :=
      primePairing.G₀.lt_order_of_mem_support_sampleExp (Iff.mpr (PMF.mem_support_iff _ _) hrRaw)
    have hpos : 0 < (if rRaw = 0 then 1 else rRaw) := by split_ifs <;> omega
    have hlt : (if rRaw = 0 then 1 else rRaw) < 5 := by split_ifs <;> omega
    rw [simWitness_dyVrfSimRunWithR_true hpos hlt, ProbComp.eval_pure]
  ext b
  rw [PMF.bind_apply]
  have hcongr :
      (∑' rRaw, (ProbComp.eval (primePairing.G₀.sampleExp 0 d5)) rRaw *
        (ProbComp.eval (Detail.dyVrfSimRunWithR primePairing (fun _ => 1) simWitnessAdv
          ⟨0, d5, powers₀, (1 : ZMod 5) • primePairing.G₁.generator d5,
            (1 : ZMod 5)⁻¹ • primePairing.GT.generator d5⟩
          0 (if rRaw = 0 then 1 else rRaw))) b) =
        ∑' rRaw, (ProbComp.eval (primePairing.G₀.sampleExp 0 d5)) rRaw * (PMF.pure true) b := by
    refine tsum_congr fun rRaw => ?_
    by_cases h : (ProbComp.eval (primePairing.G₀.sampleExp 0 d5)) rRaw = 0
    · simp [h]
    · rw [hsupp rRaw h]
  rw [hcongr, ← PMF.bind_apply, PMF.bind_const]

example :
    let powers₀ : List (primePairing.G₀.Carrier d5) :=
      List.ofFn fun i : Fin 2 => ((1 : ZMod 5) ^ i.val) • primePairing.G₀.generator d5
    ProbComp.eval (dyVrfToQDBDHIDistinguisher primePairing (fun _ => 1) simWitnessAdv 0 d5
      powers₀ ((1 : ZMod 5) • primePairing.G₁.generator d5)
      ((1 : ZMod 5)⁻¹ • primePairing.GT.generator d5)) true = (1 / 2 : ℝ≥0∞) := by
  intro powers₀
  have hWithGuess := simWitness_withGuess_true
  have hds : dyadicSize (1 - 1) = 2 := by simp [dyadicSize]
  rw [dyVrfToQDBDHIDistinguisher]
  have hc : (0 < (1 : ℕ) && 1 ≤ primePairing.G₀.order d5) = true := by decide
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_apply, tsum_eq_single (0 : Fin (dyadicSize (1 - 1)))]
  · dsimp only at hWithGuess
    rw [show powers₀ = List.ofFn fun i : Fin 2 => ((1 : ZMod 5) ^ i.val) • (1 : ZMod 5) from rfl]
    simp only [smul_eq_mul, mul_one] at hWithGuess ⊢
    have h0 : (!( (0 : Fin (dyadicSize (1 - 1))).val < 1 )) = false := by simp
    rw [h0]
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero]
    rw [hWithGuess]
    simp [PMF.uniformOfFintype_apply, hds]
  · intro a ha
    simp [ha, ProbComp.eval_pure]

example :
    primePairing.qDbdhiRealGame (fun _ => 1) (fun _ => PMF.pure d5)
        (dyVrfToQDBDHIDistinguisher primePairing (fun _ => 1) simWitnessAdv) 0 ≠
      PMF.pure false := by
  intro hzero
  have hbind := qDbdhiGame_eq_bind_qDbdhiAtDesc primePairing (fun _ => 1) (fun _ => 1)
    (fun _ => PMF.pure d5) simWitnessAdv 0 true
  simp only [↓reduceIte, PMF.pure_bind] at hbind
  have hmem : true ∈
      (qDbdhiAtDesc primePairing (fun _ => 1) (fun _ => 1) simWitnessAdv 0 d5 true).support := by
    let μ := ProbComp.eval (primePairing.G₀.sampleExp 0 d5)
    obtain ⟨rRaw, hrRaw⟩ := μ.support_nonempty
    have hrlt : rRaw < 5 := primePairing.G₀.lt_order_of_mem_support_sampleExp hrRaw
    have hpos : 0 < (if rRaw = 0 then 1 else rRaw) := by split_ifs <;> omega
    have hlt : (if rRaw = 0 then 1 else rRaw) < 5 := by split_ifs <;> omega
    dsimp only [qDbdhiAtDesc]
    rw [PMF.mem_support_bind_iff]
    refine ⟨(1 : ZMod 5), ?_, ?_⟩
    · simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    · rw [PMF.mem_support_bind_iff]
      refine ⟨(0 : ZMod 5), ?_, ?_⟩
      · simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
      · have hc0 : (!(0 < 1 && 1 ≤ primePairing.G₀.order d5)) = false := by decide
        simp only [hc0, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_sampleDyadicIndex,
          PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff]
        refine ⟨0, ?_, ?_⟩
        · simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
        · have hxlt : (!(0 < (1 : ℕ))) = false := by decide
          rw [Fin.val_zero]
          simp only [hxlt, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff]
          have hcore : true ∈ (Detail.qDbdhiCore primePairing (fun _ => 1) (fun _ => 1)
              simWitnessAdv 0 d5 true 0 (if rRaw = 0 then 1 else rRaw) 1 0).support := by
            rw [simWitness_qDbdhiCore_true hpos hlt 0]
            simp
          exact ⟨rRaw, hrRaw, hcore⟩
  rw [← hbind, hzero, PMF.support_pure] at hmem
  simp at hmem

/- ### External `module` non-vacuity and game-unfolding checks for `TwoStageSecurity` -/

/-- Concrete selective word-level VRF adversary reading `pk.baseWord`, querying the evaluation
oracle at `0`, and combining the reply with `yStarWord`. -/
private def selectiveQueryVrfAdversary (P : PairingGroupFamily) : SelectiveWordVRFAdversary P :=
  fun _ _ pk yStarWord => do
    let resp ← List.take 1 <$> ProbOracleComp.query ((), [])
    return ((pk.baseWord.headD false == yStarWord.headD false) && resp.headD false)

private theorem selectiveQueryVrfAdversary_isPPT (P : PairingGroupFamily) :
    (selectiveQueryVrfAdversary P).IsPPT := by
  have _ := ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false
  unfold SelectiveWordVRFAdversary.IsPPT selectiveQueryVrfAdversary
  realize_ppt

/-- Concrete full two-stage adaptive word-level VRF adversary making a pre-challenge oracle query
at `0` in `phase1`, adapting `xStar ∈ {1, 2}`, and making a **post-challenge** oracle query at `3`
in `phase2`. -/
private def twoStageQueryVrfAdversary (P : PairingGroupFamily) : TwoStageWordVRFAdversary P where
  phase1 _ _ pk := do
    let resp ← List.take 1 <$> ProbOracleComp.query ((), [])
    return ⟨if resp.headD false then 2 else 1, List.take 1 pk.baseWord ++ resp⟩
  phase2 _ yStarWord stateWord := do
    let resp₂ ← List.take 1 <$> ProbOracleComp.query ((), [true, true])
    return ((yStarWord.headD false == stateWord.headD false) && resp₂.headD false)

private theorem twoStageQueryVrfAdversary_isPPT (P : PairingGroupFamily) :
    (twoStageQueryVrfAdversary P).IsPPT := by
  have _ := ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false
  exact ⟨by realize_ppt [twoStageQueryVrfAdversary], by realize_ppt [twoStageQueryVrfAdversary]⟩

-- External `module` efficiency certificate checks for both certified reductions on `primePairing`.
example :
    (dyWordSelectiveToQDBDHI primePairing (fun n => n + 2) (fun _ => 1)
      (selectiveQueryVrfAdversary primePairing)).IsPPT :=
  isPPT_dyWordSelectiveToQDBDHI primePairing (by realize_ppt) (by realize_ppt)
    (selectiveQueryVrfAdversary_isPPT primePairing)

example :
    (dyWordAdaptiveToQDBDHI primePairing (fun n => n + 2)
      (twoStageQueryVrfAdversary primePairing)).IsPPT :=
  isPPT_dyWordAdaptiveToQDBDHI primePairing (by realize_ppt)
    (twoStageQueryVrfAdversary_isPPT primePairing)

-- Concrete unconditional advantage-bound checks on `primePairing` (no `QDBDHI` premise needed).
example :
    Game.advantage
      (dyWordSelectiveGame primePairing (fun n => n + 2) (fun _ => 1) false
        (fun _ => PMF.pure d5) (selectiveQueryVrfAdversary primePairing) 0)
      (dyWordSelectiveGame primePairing (fun n => n + 2) (fun _ => 1) true
        (fun _ => PMF.pure d5) (selectiveQueryVrfAdversary primePairing) 0) ≤
      Game.advantage
        (primePairing.qDbdhiRealGame (fun n => n + 1) (fun _ => PMF.pure d5)
          (dyWordSelectiveToQDBDHI primePairing (fun n => n + 2) (fun _ => 1)
            (selectiveQueryVrfAdversary primePairing)) 0)
        (primePairing.qDbdhiRandomGame (fun n => n + 1) (fun _ => PMF.pure d5)
          (dyWordSelectiveToQDBDHI primePairing (fun n => n + 2) (fun _ => 1)
            (selectiveQueryVrfAdversary primePairing)) 0) +
        6 / 2 ^ 0 + (4 * ((0 + 2 : ℕ) : ℝ≥0) + 2) *
          (∑' d, (PMF.pure d5) d * (primePairing.G₀.order d : ℝ≥0∞)⁻¹).toNNReal :=
  dyWordSelective_advantage_le primePairing (fun _ => PMF.pure d5)
    (selectiveQueryVrfAdversary primePairing) 0 (by omega)

example :
    Game.advantage
      (dyWordAdaptiveGame primePairing (fun n => n + 2) false
        (fun _ => PMF.pure d5) (twoStageQueryVrfAdversary primePairing) 0)
      (dyWordAdaptiveGame primePairing (fun n => n + 2) true
        (fun _ => PMF.pure d5) (twoStageQueryVrfAdversary primePairing) 0) ≤
      4 / 2 ^ 0 + (2 * ((0 + 2 : ℕ) : ℝ≥0) + 2) *
          (∑' d, (PMF.pure d5) d * (primePairing.G₀.order d : ℝ≥0∞)⁻¹).toNNReal +
        ((0 + 2 : ℕ) : ℝ≥0) * (2 / 2 ^ 0 + 2 * ((0 + 2 : ℕ) : ℝ≥0) *
          (∑' d, (PMF.pure d5) d * (primePairing.G₀.order d : ℝ≥0∞)⁻¹).toNNReal) +
        (dyadicSize (0 + 2 - 1) : ℝ≥0) *
          Game.advantage
            (primePairing.qDbdhiRealGame (fun n => n + 1) (fun _ => PMF.pure d5)
              (dyWordAdaptiveToQDBDHI primePairing (fun n => n + 2)
                (twoStageQueryVrfAdversary primePairing)) 0)
            (primePairing.qDbdhiRandomGame (fun n => n + 1) (fun _ => PMF.pure d5)
              (dyWordAdaptiveToQDBDHI primePairing (fun n => n + 2)
                (twoStageQueryVrfAdversary primePairing)) 0) :=
  dyWordAdaptive_advantage_le primePairing (fun _ => PMF.pure d5)
    (twoStageQueryVrfAdversary primePairing) 0 (by omega)

-- External `module` unfolding checks on `dyWordSelectiveGame` and `dyWordAdaptiveGame`:
-- out-of-domain selective target, in-domain forbidden target query (`xStar = 0` queried by
-- `selectiveQueryVrfAdversary`), and empty adaptive domain all evaluate to `PMF.pure false`.
example (isRandom : Bool) (n : ℕ) :
    dyWordSelectiveGame primePairing (fun _ => 2) (fun _ => 2) isRandom
      (fun _ => PMF.pure d5) (selectiveQueryVrfAdversary primePairing) n = PMF.pure false := by
  simp [dyWordSelectiveGame, Game.withSetup, dyWordSelectiveExperiment]

example (isRandom : Bool) (n : ℕ) :
    dyWordSelectiveGame primePairing (fun _ => 1) (fun _ => 0) isRandom
      (fun _ => PMF.pure d5) (selectiveQueryVrfAdversary primePairing) n = PMF.pure false := by
  simp only [dyWordSelectiveGame, Game.withSetup, dyWordSelectiveExperiment, Nat.zero_lt_one,
    decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, ProbComp.eval_bind]
  refine (congrArg _ (funext fun kp => ?_)).trans (PMF.bind_const _ _)
  cases h : dyWordEvalWithProof primePairing d5 kp.sk kp.pk 0 with
  | none => exact ProbComp.eval_pure false
  | some out =>
    have hq (yStarWord : List Bool) :
        ProbComp.eval (((selectiveQueryVrfAdversary primePairing n d5 kp.pk yStarWord).runState
          (dyVrfOracle primePairing 1 d5 kp.sk kp.pk)).run [] >>=
          fun (b, queried) => pure (b && decide (0 ∉ queried))) = PMF.pure false := by
      simp only [selectiveQueryVrfAdversary, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_map, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
        StateT.run_bind, StateT.run_map, StateT.run_pure]
      dsimp only [StateT.run, dyVrfOracle]
      simp [ofBits, h]
    cases isRandom
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, hq]
    · simp only [↓reduceIte, pure_bind, ProbComp.eval_bind, hq, PMF.bind_const]

example (isRandom : Bool) (n : ℕ) :
    dyWordAdaptiveGame primePairing (fun _ => 0) isRandom
      (fun _ => PMF.pure d5) (twoStageQueryVrfAdversary primePairing) n = PMF.pure false := by
  simp [dyWordAdaptiveGame, Game.withSetup, dyWordAdaptiveExperiment,
    PMF.map, Function.comp_def, PMF.bind_const]

-- External `module` instantiations of `QDBDHI.dyWordSelectiveSecure` and
-- `QDBDHI.dyWordAdaptiveSecure` parameterized over an arbitrary pairing group family `P` and
-- setup distribution `setup` (avoiding the false `primePairing.QDBDHI` premise, since
-- `not_qDbdhi_const` shows `QDBDHI` fails on the additive `ZMod p` fixture; `B n = n + 2`,
-- `xStar _ = 1`, `degree n = n + 1` ensures `selectiveQueryVrfAdversary P`, which queries `0`,
-- never self-aborts).
example (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hQDBDHI : P.QDBDHI (fun n => n + 1) setup) :
    Negligible fun n => Game.advantage
      (dyWordSelectiveGame P (fun n => n + 2) (fun _ => 1) false
        setup (selectiveQueryVrfAdversary P) n)
      (dyWordSelectiveGame P (fun n => n + 2) (fun _ => 1) true
        setup (selectiveQueryVrfAdversary P) n) := by
  have hB : ComputableInPolyTime (fun n : ℕ => n + 2) encUnary encUnary := by realize_ppt
  have hx : ComputableInPolyTime (fun _ : ℕ => (1 : ℕ)) encUnary encNat := by realize_ppt
  have hdeg : ∀ᶠ n in Filter.atTop, n + 2 ≤ (n + 1) + 1 :=
    Filter.Eventually.of_forall fun _ => le_rfl
  exact QDBDHI.dyWordSelectiveSecure P hB hx hdeg hQDBDHI
    (selectiveQueryVrfAdversary P) (selectiveQueryVrfAdversary_isPPT P)

example (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hQDBDHI : P.QDBDHI (fun n => n + 1) setup) :
    Negligible fun n => Game.advantage
      (dyWordAdaptiveGame P (fun n => n + 2) false
        setup (twoStageQueryVrfAdversary P) n)
      (dyWordAdaptiveGame P (fun n => n + 2) true
        setup (twoStageQueryVrfAdversary P) n) := by
  have hB : ComputableInPolyTime (fun n : ℕ => n + 2) encUnary encUnary := by realize_ppt
  have hdeg : ∀ᶠ n in Filter.atTop, n + 2 ≤ (n + 1) + 1 :=
    Filter.Eventually.of_forall fun _ => le_rfl
  exact QDBDHI.dyWordAdaptiveSecure P hB hdeg hQDBDHI
    (twoStageQueryVrfAdversary P) (twoStageQueryVrfAdversary_isPPT P)

/- ### Concrete finite-control, `< 1` regime, and `0`-query refutation tests (`#4088`) -/

private theorem dyVrf_concrete_lt_one_regime :
    let B : ℕ → ℕ := fun _ => 4
    let εQ : ℝ≥0 := 1 / 100
    let εId : ℝ≥0 := 1 / 1000
    dyVrfConcreteError B 8 εQ εId < 1 ∧
      dyWordSelectiveConcreteError B 8 εQ εId < 1 ∧
      dyWordAdaptiveConcreteError B 8 εQ εId < 1 := by
  have hds : dyadicSize (4 - 1) = 4 := by decide
  refine ⟨?_, ?_, ?_⟩
  · refine dyVrfConcreteError_lt_one (fun _ => 4) 8 (1 / 100) (1 / 1000)
      (by rw [hds]; norm_num) ?_ ?_ <;> (rw [hds]; norm_num)
  · exact dyWordSelectiveConcreteError_lt_one (fun _ => 4) 8 (1 / 100) (1 / 1000)
      (by norm_num) (by norm_num) (by norm_num)
  · refine dyWordAdaptiveConcreteError_lt_one (fun _ => 4) 8 (1 / 100) (1 / 1000)
      (by norm_num) (by norm_num) ?_
    rw [hds]
    norm_num

private theorem qDbdhiIdentityTest_d5 :
    ∃ b₀ : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b₀.profile ∧
      (qDbdhiIdentityTest primePairing).IsPPT ∧
      (∀ n, primePairing.WithinQDBDHIControl n b₀ (qDbdhiIdentityTest primePairing)) ∧
      Game.advantage
        (primePairing.qDbdhiRealGame (fun _ => 1) (fun _ => PMF.pure d5)
          (qDbdhiIdentityTest primePairing) 0)
        (primePairing.qDbdhiRandomGame (fun _ => 1) (fun _ => PMF.pure d5)
          (qDbdhiIdentityTest primePairing) 0) = 4 / 25 ∧
      ¬ Game.IndistinguishableWithin
        (primePairing.qDbdhiRealGame (fun _ => 1) fun _ => PMF.pure d5)
        (primePairing.qDbdhiRandomGame (fun _ => 1) fun _ => PMF.pure d5)
        primePairing.WithinQDBDHIControl (fun _ _ => 1 / 10) := by
  obtain ⟨b₀, hb₀Poly, hb₀⟩ :=
    PairingGroupFamily.exists_withinQDBDHIControl_qDbdhiIdentityTest primePairing
  have hord : primePairing.G₀.order d5 = 5 := rfl
  have hrealTrue := PairingGroupFamily.qDbdhiReal_identity_apply primePairing (fun _ => 1) d5 0
  have hrandTrue := PairingGroupFamily.qDbdhiRandom_identity_apply primePairing (fun _ => 1) d5 0
  have _ := hrealTrue
  have _ := hrandTrue
  have _ := PairingGroupFamily.expected_inv_order_le_two_mul_advantage_qdbdhi
    primePairing (fun _ => 1) (fun _ => PMF.pure d5) 0
  have hadv : Game.advantage
      (primePairing.qDbdhiRealGame (fun _ => 1) (fun _ => PMF.pure d5)
        (qDbdhiIdentityTest primePairing) 0)
      (primePairing.qDbdhiRandomGame (fun _ => 1) (fun _ => PMF.pure d5)
        (qDbdhiIdentityTest primePairing) 0) = 4 / 25 := by
    rw [PairingGroupFamily.advantage_qDbdhi_qDbdhiIdentityTest_pure, hord]
    norm_num
  refine ⟨b₀, hb₀Poly, PairingGroupFamily.isPPT_qDbdhiIdentityTest primePairing, hb₀, hadv,
    PairingGroupFamily.not_qdbdhi_indistinguishableWithin_of_identityTest
      primePairing (fun _ => 1) d5 (hb₀ 0) (by rw [hord]; norm_num)⟩

private theorem dyVrfZeroOutputDistinguisher_d5 :
    ∃ b₀ : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b₀.profile ∧
      (dyVrfZeroOutputDistinguisher primePairing).IsPPT ∧
      (∀ n, WithinVRFControl primePairing (fun _ => 4) n b₀
        (dyVrfZeroOutputDistinguisher primePairing)) ∧
      (4 / 25 - 1 / 256 : ℝ≥0) ≤ Game.advantage
        (dyVrfRealGame primePairing (fun _ => 4) (fun _ => PMF.pure d5)
          (dyVrfZeroOutputDistinguisher primePairing) 8)
        (dyVrfIdealGame primePairing (fun _ => 4) (fun _ => PMF.pure d5)
          (dyVrfZeroOutputDistinguisher primePairing) 8) ∧
      ¬ Game.IndistinguishableWithin
        (dyVrfRealGame primePairing (fun _ => 4) fun _ => PMF.pure d5)
        (dyVrfIdealGame primePairing (fun _ => 4) fun _ => PMF.pure d5)
        (WithinVRFControl primePairing (fun _ => 4)) (fun _ _ => 1 / 10) := by
  obtain ⟨b₀, hb₀, hw⟩ := exists_withinVRFControl_dyVrfZeroOutputDistinguisher
    primePairing (B := fun _ => 4) (ComputableInPolyTime.const 4)
  have hord : primePairing.G₀.order d5 = 5 := rfl
  have hge := advantage_dyVrfZeroOutputDistinguisher_ge primePairing (fun _ => 4) d5 8 (by omega)
  rw [hord] at hge
  norm_num at hge
  refine ⟨b₀, hb₀, isPPT_dyVrfZeroOutputDistinguisher primePairing, hw, tsub_le_iff_right.mpr hge,
    not_dyVrf_indistinguishableWithin_of_zeroOutput primePairing (fun _ => 4) d5
      (n := 8) (by omega) (hw 8)
      (lt_tsub_iff_right.mpr (by rw [hord]; norm_num))⟩

private theorem dyWordSelectiveZeroOutput_d5 :
    ∃ b₀ : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b₀.profile ∧
      (dyWordSelectiveZeroOutputDistinguisher primePairing).IsPPT ∧
      (∀ n, WithinWordSelectiveControl primePairing (fun _ => 4) (fun _ => 1) n b₀
        (dyWordSelectiveZeroOutputDistinguisher primePairing)) ∧
      (4 / 25 - 1 / 256 : ℝ≥0) ≤ Game.advantage
        (dyWordSelectiveGame primePairing (fun _ => 4) (fun _ => 1) false (fun _ => PMF.pure d5)
          (dyWordSelectiveZeroOutputDistinguisher primePairing) 8)
        (dyWordSelectiveGame primePairing (fun _ => 4) (fun _ => 1) true (fun _ => PMF.pure d5)
          (dyWordSelectiveZeroOutputDistinguisher primePairing) 8) ∧
      ¬ Game.IndistinguishableWithin
        (dyWordSelectiveGame primePairing (fun _ => 4) (fun _ => 1) false fun _ => PMF.pure d5)
        (dyWordSelectiveGame primePairing (fun _ => 4) (fun _ => 1) true fun _ => PMF.pure d5)
        (WithinWordSelectiveControl primePairing (fun _ => 4) (fun _ => 1))
        (fun _ _ => 1 / 10) := by
  obtain ⟨b₀, hb₀, hw⟩ := exists_withinWordSelectiveControl_dyWordSelectiveZeroOutput
    primePairing (B := fun _ => 4) (xStar := fun _ => 1)
    (ComputableInPolyTime.const 4) (ComputableInPolyTime.const 1)
  have hord : primePairing.G₀.order d5 = 5 := rfl
  have hge := advantage_dyWordSelectiveZeroOutputDistinguisher_ge
    primePairing (fun _ => 4) (fun _ => 1) d5 8 (by omega) (by rw [hord]; omega)
  rw [hord] at hge
  norm_num at hge
  refine ⟨b₀, hb₀, isPPT_dyWordSelectiveZeroOutputDistinguisher primePairing, hw,
    tsub_le_iff_right.mpr hge,
    not_dyWordSelective_indistinguishableWithin_of_zeroOutput
      primePairing (fun _ => 4) (fun _ => 1) d5 (n := 8) (by omega) (by rw [hord]; omega) (hw 8)
      (lt_tsub_iff_right.mpr (by rw [hord]; norm_num))⟩

private theorem dyWordAdaptiveZeroOutput_d5 :
    ∃ b₀ : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b₀.profile ∧
      (dyWordAdaptiveZeroOutputDistinguisher primePairing).IsPPT ∧
      (∀ n, WithinWordAdaptiveControl primePairing (fun _ => 4) n b₀
        (dyWordAdaptiveZeroOutputDistinguisher primePairing)) ∧
      (4 / 25 - 1 / 256 : ℝ≥0) ≤ Game.advantage
        (dyWordAdaptiveGame primePairing (fun _ => 4) false (fun _ => PMF.pure d5)
          (dyWordAdaptiveZeroOutputDistinguisher primePairing) 8)
        (dyWordAdaptiveGame primePairing (fun _ => 4) true (fun _ => PMF.pure d5)
          (dyWordAdaptiveZeroOutputDistinguisher primePairing) 8) ∧
      ¬ Game.IndistinguishableWithin
        (dyWordAdaptiveGame primePairing (fun _ => 4) false fun _ => PMF.pure d5)
        (dyWordAdaptiveGame primePairing (fun _ => 4) true fun _ => PMF.pure d5)
        (WithinWordAdaptiveControl primePairing (fun _ => 4)) (fun _ _ => 1 / 10) := by
  obtain ⟨b₀, hb₀, hw⟩ := exists_withinWordAdaptiveControl_dyWordAdaptiveZeroOutput
    primePairing (B := fun _ => 4) (ComputableInPolyTime.const 4)
  have hord : primePairing.G₀.order d5 = 5 := rfl
  have hge := advantage_dyWordAdaptiveZeroOutputDistinguisher_ge
    primePairing (fun _ => 4) d5 8 (by omega)
  rw [hord] at hge
  norm_num at hge
  refine ⟨b₀, hb₀, isPPT_dyWordAdaptiveZeroOutputDistinguisher primePairing, hw,
    tsub_le_iff_right.mpr hge,
    not_dyWordAdaptive_indistinguishableWithin_of_zeroOutput primePairing (fun _ => 4) d5
      (n := 8) (by omega) (hw 8)
      (lt_tsub_iff_right.mpr (by rw [hord]; norm_num))⟩

private theorem dyVrf_reductionTransfers_and_qdbdhi_recovery
    (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {εQ : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hQ : Game.IndistinguishableWithin (P.qDbdhiRealGame (fun _ => 4) setup)
      (P.qDbdhiRandomGame (fun _ => 4) setup) P.WithinQDBDHIControl εQ)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => εQ n b) :
    (∃ b₀ : Probability.ControlTime.ControlProfile,
      (∀ n, (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal ≤ 2 * εQ n b₀) ∧
      Game.IndistinguishableWithin (dyVrfRealGame P (fun _ => 4) setup)
        (dyVrfIdealGame P (fun _ => 4) setup) (WithinVRFControl P fun _ => 4)
        (fun n b => dyVrfConcreteError (fun _ => 4) n (εQ n b) (εQ n b₀)) ∧
      Game.IndistinguishableWithin (dyWordSelectiveGame P (fun _ => 4) (fun _ => 1) false setup)
        (dyWordSelectiveGame P (fun _ => 4) (fun _ => 1) true setup)
        (WithinWordSelectiveControl P (fun _ => 4) (fun _ => 1))
        (fun n b => dyWordSelectiveConcreteError (fun _ => 4) n (εQ n b) (εQ n b₀)) ∧
      Game.IndistinguishableWithin (dyWordAdaptiveGame P (fun _ => 4) false setup)
        (dyWordAdaptiveGame P (fun _ => 4) true setup)
        (WithinWordAdaptiveControl P (fun _ => 4))
        (fun n b => dyWordAdaptiveConcreteError (fun _ => 4) n (εQ n b) (εQ n b₀))) ∧
    P.QDBDHI (fun _ => 4) setup := by
  obtain ⟨b₀, -, hb₀⟩ := PairingGroupFamily.exists_withinQDBDHIControl_qDbdhiIdentityTest P
  exact ⟨⟨b₀,
      fun n => PairingGroupFamily.expected_inv_order_le_two_mul_epsilon_of_controlWithin hQ (hb₀ n),
      dyVrf_indistinguishableWithin_of_reduction_le (fun _ => le_rfl) hQ hb₀,
      dyWordSelective_indistinguishableWithin_of_reduction_le (fun _ => by omega) hQ hb₀,
      dyWordAdaptive_indistinguishableWithin_of_reduction_le (fun _ => by omega) hQ hb₀⟩,
    PairingGroupFamily.qdbdhi_of_controlWithin hQ hneg⟩

/- ### Input-range, nonzero-key, domain-aliasing, and cofactor-2 subgroup regressions -/

-- Universal input-range & modular-aliasing rejection: every `x ≥ order d` (in particular every
-- shifted input `x + k * order d` with `1 ≤ k`) is rejected by both `dyWordVerify` and
-- `dyWordEvalWithProof`.
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (sk : WordSecretKey)
    (pk : WordPublicKey) (x : ℕ) (out : WordEvalOutput) :
    (P.G₀.order d ≤ x →
      dyWordVerify P d pk x out = false ∧
        dyWordEvalWithProof P.toPairingGroupFamily d sk pk x = none) ∧
    (∀ k : ℕ, 1 ≤ k →
      dyWordVerify P d pk (x + k * P.G₀.order d) out = false ∧
        dyWordEvalWithProof P.toPairingGroupFamily d sk pk (x + k * P.G₀.order d) = none) := by
  have hge : ∀ z : ℕ, P.G₀.order d ≤ z →
      dyWordVerify P d pk z out = false ∧
        dyWordEvalWithProof P.toPairingGroupFamily d sk pk z = none := fun z hz => by
    have hnot : ¬ (z < P.G₀.order d) := Nat.not_lt.mpr hz
    exact ⟨Bool.eq_false_iff.mpr fun hv => hnot ((dyWordVerify_eq_true_iff P d pk z out).mp hv).1,
      by simp [dyWordEvalWithProof, hnot]⟩
  refine ⟨hge x, fun k hk => hge (x + k * P.G₀.order d) ?_⟩
  calc P.G₀.order d = 1 * P.G₀.order d := (one_mul _).symm
    _ ≤ k * P.G₀.order d := Nat.mul_le_mul_right _ hk
    _ ≤ x + k * P.G₀.order d := Nat.le_add_left _ _

/-- Zero-query public forgery candidate under a malformed zero-secret key `pkWord = encode₁ d 0`. -/
private def publicForgeZeroKey (P : PairingGroupFamily) (d : P.G₀.Desc) (pk : WordPublicKey)
    (x : ℕ) : WordEvalOutput :=
  let q := P.G₀.order d
  let inv := powMod q (x % q) (q - 2)
  let piWord := P.G₀.smul (d, inv, pk.baseWord)
  let yWord := P.pairEncoded (d, piWord, P.G₁.encode d (P.G₁.generator d))
  ⟨yWord, piWord⟩

-- Universal zero-secret-key exclusion in `dyWordKeyGen`, completeness at `x = 0` on every
-- generated key pair, and universal rejection of `pk.pkWord = encode₁ d 0` (including
-- `publicForgeZeroKey`) and `sk.secretExp % order d = 0`.
example (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    let kp0 : WordKeyPair :=
      ⟨⟨1, 0⟩, ⟨P.G₀.encode d (P.G₀.generator d), P.G₁.encode d 0⟩⟩
    kp0 ∉ (ProbComp.eval (dyWordKeyGen P.toPairingGroupFamily n d)).support ∧
    (∀ kp ∈ (ProbComp.eval (dyWordKeyGen P.toPairingGroupFamily n d)).support,
      kp.pk.pkWord ≠ P.G₁.encode d 0 ∧
      ∃ out, dyWordEvalWithProof P.toPairingGroupFamily d kp.sk kp.pk 0 = some out ∧
        dyWordVerify P d kp.pk 0 out = true) ∧
    (∀ (pk : WordPublicKey) (x : ℕ) (out : WordEvalOutput),
      pk.pkWord = P.G₁.encode d 0 → dyWordVerify P d pk x out = false) ∧
    (∀ x : ℕ,
      dyWordVerify P d kp0.pk x (publicForgeZeroKey P.toPairingGroupFamily d kp0.pk x) = false) ∧
    (∀ (sk : WordSecretKey) (pk : WordPublicKey) (x : ℕ),
      sk.secretExp % P.G₀.order d = 0 →
      dyWordEvalWithProof P.toPairingGroupFamily d sk pk x = none) := by
  intro kp0
  have hrej_pk0 : ∀ (pk : WordPublicKey) (x : ℕ) (out : WordEvalOutput),
      pk.pkWord = P.G₁.encode d 0 → dyWordVerify P d pk x out = false := by
    intro pk x out hpk0
    simp [dyWordVerify, hpk0]
  refine ⟨fun hmem => Nat.not_succ_le_zero 0 (of_mem_support_dyWordKeyGen _ n d hmem).2.1.1,
    ?_, hrej_pk0, fun x => hrej_pk0 kp0.pk x _ rfl, fun sk pk x hs => ?_⟩
  · intro kp hkp
    obtain ⟨_, hsBnd, hpkEq, hbaseNe, hpkNe⟩ := of_mem_support_dyWordKeyGen _ n d hkp
    refine ⟨hpkNe, ?_⟩
    have hsNe : (kp.sk.secretExp : ZMod (P.G₀.order d)) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hsBnd.1 hsBnd.2
    have hg₀' : (kp.sk.baseExp : ZMod (P.G₀.order d)) • P.G₀.generator d ≠ 0 :=
      fun h0 => hbaseNe (by rw [hpkEq, h0])
    have hev := dyWordEvalWithProof_eq_evalWithProof P.toPairingGroupFamily d kp.sk
      ((kp.sk.baseExp : ZMod (P.G₀.order d)) • P.G₀.generator d)
      (P.G₁.encode d ((kp.sk.secretExp : ZMod (P.G₀.order d)) • P.G₁.generator d)) 0
    simp only [(P.G₀.prime_order d).pos, ne_eq, hsNe, not_false_eq_true, and_self, ↓reduceIte,
      Params.evalWithProof, Nat.cast_zero, add_zero, Option.map_some] at hev
    rw [← hpkEq] at hev
    refine ⟨_, hev, ?_⟩
    rw [hpkEq] at hev ⊢
    exact dyWordVerify_dyWordEvalWithProof P d kp.sk _ hg₀' 0 hev
  · simp [dyWordEvalWithProof, hs]

/-- Domain-aliasing distinguisher querying `0` and challenging `xStar = P.G₀.order d` (or `1` if
`pk.pkWord == P.G₁.encode d 0`). -/
private def aliasDistinguisher (P : PairingGroupFamily) : VRFAdversary P where
  choose _ d pk :=
    if pk.pkWord == P.G₁.encode d 0 then
      pure ⟨1, P.pairEncoded (d, pk.baseWord, P.G₁.encode d (P.G₁.generator d))⟩
    else do
      let reply ← ProbOracleComp.query ((), encNat 0)
      pure ⟨P.G₀.order d, undelimit reply⟩
  guess _ yStarWord stateWord := pure (yStarWord == stateWord)

-- Universal domain-aliasing rejection across every `PairingGroupFamily P`, `n`, `d`, and `B`
-- (including `P.G₀.order d < B`): `aliasDistinguisher` is rejected in both real and ideal
-- experiments with exact advantage `0`, and `dyVrfOracle` rejects every query `xq ≥ order d`.
example (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (B : ℕ) :
    ProbComp.eval (dyVrfRealExperiment P B n (aliasDistinguisher P) d) = PMF.pure false ∧
    ProbComp.eval (dyVrfIdealExperiment P B n (aliasDistinguisher P) d) = PMF.pure false ∧
    Game.advantage (ProbComp.eval (dyVrfRealExperiment P B n (aliasDistinguisher P) d))
      (ProbComp.eval (dyVrfIdealExperiment P B n (aliasDistinguisher P) d)) = 0 ∧
    ∀ (sk : WordSecretKey) (pk : WordPublicKey) (reqBits : List Bool) (queried : List ℕ),
      P.G₀.order d ≤ ofBits reqBits →
      dyVrfOracle P B d sk pk ((), reqBits) queried = pure ([], queried) := by
  have hreal :
      ProbComp.eval (dyVrfRealExperiment P B n (aliasDistinguisher P) d) = PMF.pure false := by
    rw [dyVrfRealExperiment, ProbComp.eval_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun kp hkp => ?_).trans
      (PMF.bind_const _ _)
    have hpkNe := (of_mem_support_dyWordKeyGen P n d hkp).2.2.2.2
    simp only [aliasDistinguisher, beq_eq_false_iff_ne.mpr hpkNe, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, lt_irrefl, decide_false, Bool.and_false, Bool.not_false, Bool.true_or,
      PMF.bind_const]
  have hideal :
      ProbComp.eval (dyVrfIdealExperiment P B n (aliasDistinguisher P) d) = PMF.pure false := by
    rw [dyVrfIdealExperiment, ProbComp.eval_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun kp hkp => ?_).trans
      (PMF.bind_const _ _)
    have hpkNe := (of_mem_support_dyWordKeyGen P n d hkp).2.2.2.2
    simp only [aliasDistinguisher, beq_eq_false_iff_ne.mpr hpkNe, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, lt_irrefl, decide_false, Bool.and_false, Bool.not_false, Bool.true_or,
      PMF.bind_const]
  refine ⟨hreal, hideal, by rw [hreal, hideal, Game.advantage_self], ?_⟩
  intro sk pk reqBits queried hge
  have hnot : ¬ (ofBits reqBits < P.G₀.order d) := Nat.not_lt.mpr hge
  simp [dyVrfOracle, hnot]

-- Shared cofactor-2 pairing subgroup completeness and non-subgroup rejection across every odd
-- prime `d : Cofactor2OddPrime` (`cofactor2PairingFamily`, `cofactor2TorsionWord`,
-- `cofactor2ShiftedWord` from `CslibFrontierTests.Crypto.Pairing`).
example (d : Cofactor2OddPrime) (u : ZMod d.val) (x : ℕ) (out : WordEvalOutput) :
    let P := cofactor2PairingFamily
    let g₀Word := P.G₀.encode d (P.G₀.generator d)
    let g₁Word := P.G₁.encode d (P.G₁.generator d)
    (∃ honestOut,
      dyWordEvalWithProof P.toPairingGroupFamily d ⟨1, 1⟩ ⟨g₀Word, g₁Word⟩ 1 = some honestOut ∧
      dyWordVerify P d ⟨g₀Word, g₁Word⟩ 1 honestOut = true) ∧
    dyWordVerify P d ⟨cofactor2TorsionWord d, g₁Word⟩ x out = false ∧
    dyWordVerify P d ⟨g₀Word, cofactor2TorsionWord d⟩ x out = false ∧
    dyWordVerify P d ⟨g₀Word, g₁Word⟩ x ⟨out.valueWord, cofactor2TorsionWord d⟩ = false ∧
    dyWordVerify P d ⟨cofactor2ShiftedWord d u, g₁Word⟩ x out = false ∧
    dyWordVerify P d ⟨g₀Word, cofactor2ShiftedWord d u⟩ x out = false ∧
    dyWordVerify P d ⟨g₀Word, g₁Word⟩ x ⟨out.valueWord, cofactor2ShiftedWord d u⟩ = false := by
  intro P g₀Word g₁Word
  have hTors1 : P.isElem₁ (d, cofactor2TorsionWord d) = false := (cofactor2TorsionWord_spec d).2
  have hTors0 : P.isElem₀ (d, cofactor2TorsionWord d) = false := hTors1
  have hShift1 : P.isElem₁ (d, cofactor2ShiftedWord d u) = false :=
    (cofactor2ShiftedWord_spec d u).2
  have hShift0 : P.isElem₀ (d, cofactor2ShiftedWord d u) = false := hShift1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hq2 : 2 < d.val := d.property.2
    have h1ne : ((1 : ℕ) : ZMod d.val) ≠ 0 := by
      have : Fact d.val.Prime := ⟨d.property.1⟩
      rw [Nat.cast_one]
      exact (one_ne_zero : (1 : ZMod d.val) ≠ 0)
    have h2ne : ((1 : ℕ) : ZMod d.val) + ((1 : ℕ) : ZMod d.val) ≠ 0 := by
      rw [← Nat.cast_add, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hq2
    have hg1 : g₁Word = P.G₁.encode d (((1 : ℕ) : ZMod d.val) • P.G₁.generator d) := by
      simp [g₁Word]
    have hev := dyWordEvalWithProof_eq_evalWithProof P.toPairingGroupFamily d ⟨1, 1⟩
      (P.G₀.generator d) g₁Word 1
    change _ = if 1 < d.val ∧ ((1 : ℕ) : ZMod d.val) ≠ 0 then _ else none at hev
    simp only [show 1 < d.val by omega, ne_eq, h1ne, not_false_eq_true, and_self, ↓reduceIte,
      Params.evalWithProof, h2ne, Option.map_some] at hev
    refine ⟨_, hev, ?_⟩
    rw [hg1] at hev ⊢
    exact dyWordVerify_dyWordEvalWithProof P d ⟨1, 1⟩ (P.G₀.generator d)
      (P.G₀.generator_ne_zero d) 1 hev
  · simp [dyWordVerify, hTors0]
  · simp [dyWordVerify, hTors1]
  · simp [dyWordVerify, hTors0]
  · simp [dyWordVerify, hShift0]
  · simp [dyWordVerify, hShift1]
  · simp [dyWordVerify, hShift0]

private abbrev d5Cof2 : Cofactor2OddPrime := ⟨5, by norm_num, by decide⟩

-- Concrete kernel-checked positive and negative checks on `biDecodablePrimePairing` (`d7`) and
-- `cofactor2PairingFamily` (`d5Cof2`): accepts honest evaluation while rejecting aliased inputs
-- `x = q`, `x + q`, `x + 2 * q`, zero-secret public keys, and cofactor-2 torsion/shifted words.
example :
    dyWordVerify biDecodablePrimePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1
      ⟨Nat.bits 4, Nat.bits 4⟩ = true ∧
    dyWordVerify biDecodablePrimePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 7
      ⟨Nat.bits 4, Nat.bits 4⟩ = false ∧
    dyWordVerify biDecodablePrimePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 8
      ⟨Nat.bits 4, Nat.bits 4⟩ = false ∧
    dyWordVerify biDecodablePrimePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 15
      ⟨Nat.bits 4, Nat.bits 4⟩ = false ∧
    dyWordVerify biDecodablePrimePairing d7 ⟨Nat.bits 2, []⟩ 1
      ⟨Nat.bits 2, Nat.bits 2⟩ = false ∧
    dyWordEvalWithProof primePairing d7 ⟨2, 3⟩ ⟨Nat.bits 2, Nat.bits 3⟩ 8 = none ∧
    dyWordEvalWithProof primePairing d7 ⟨2, 0⟩ ⟨Nat.bits 2, []⟩ 1 = none ∧
    dyWordVerify cofactor2PairingFamily d5Cof2 ⟨Nat.bits 2, Nat.bits 2⟩ 1
      ⟨Nat.bits 2, Nat.bits 6⟩ = true ∧
    dyWordVerify cofactor2PairingFamily d5Cof2 ⟨Nat.bits 2, Nat.bits 2⟩ 6
      ⟨Nat.bits 2, Nat.bits 6⟩ = false ∧
    dyWordVerify cofactor2PairingFamily d5Cof2 ⟨Nat.bits 2, []⟩ 1
      ⟨Nat.bits 4, Nat.bits 2⟩ = false ∧
    dyWordVerify cofactor2PairingFamily d5Cof2 ⟨Nat.bits 2, cofactor2TorsionWord d5Cof2⟩ 1
      ⟨Nat.bits 2, Nat.bits 6⟩ = false ∧
    dyWordVerify cofactor2PairingFamily d5Cof2
      ⟨Nat.bits 2, cofactor2ShiftedWord d5Cof2 (1 : ZMod 5)⟩ 1
      ⟨Nat.bits 2, Nat.bits 6⟩ = false :=
  ⟨dyWordVerify_d7_honest, by decide +kernel⟩

end CslibFrontierTests.Crypto.DodisYampolskiyVRFSecurity

end

end
