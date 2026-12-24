/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Regularity
import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Word
import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Checked witnesses for Micciancio–Peikert trapdoor CCA encryption

1. **Concrete parameter and smudging check (`exampleParams_valid`)**: instantiates
   `MP12Params.Valid` at `n = 2`, `f = X ^ 2 + X + 1`, `w = 12`, `mbar = 25 > n * w = 24`,
   `B_R = 1`, `B_e = 1`, `B₁ = 700`, and checks standalone `smudging_closeTo` bound
   `600 / 1401 < 1 / 2` (note `lhlBound 2 25 12 > 1`; full LHL + smudging `< 1 / 2` discharge is
   verified on `lhlParams` below).
2. **CHK-transformed MP12 correctness and signature-tamper rejection**: builds an injective
   verification-key map `encodeBoolTag : Bool → {u : Fin 2 → ZMod 2 // u ≠ 0}` and a correct
   `Signature.Scheme`, verifies `(mp12Scheme exampleParams).cca2Decrypt` recovers every honestly
   encrypted bit via `mp12_cca2_correct`, and checks that tampering with the signature causes
   `cca2Decrypt` to reject (`none`).
3. **Malformed-ciphertext rejection boundary**: on a zero trapdoor/public key under nonzero tag
   `![1, 0]`, a valid zero ciphertext decrypts to `some false`, whereas a ciphertext whose
   `e_bar` component violates `IsShortErr` (`200 > B_e = 1`) is rejected by `mp12Decrypt` (`none`).
4. **Discharged LHL + smudging concrete `< 1 / 2` regime (`lhlParams`)**: at `n = 2`, `w = 14`,
   `mbar = 42`, `B_R = 1`, `B_e = 1`, `B₁ = 2500`, checks `Valid 1`, discharged
   `CloseTo (lhlReal _) uniform (lhlBound 2 42 14)`, total non-LWE statistical error
   `2 * lhlBound 2 42 14 + 1176 / 5001 = 7 / 32 + 1176 / 5001 < 1 / 2` (strictly below the trivial
   guessing-advantage ceiling `1 / 2`), and direct instantiations of `mp12_selTagAdvantage_le` and
   `mp12_cca2Advantage_le` for both binary and centered-binomial (`η = 1`) trapdoors, alongside
   the forced interval-smudging modulus-to-noise lower bound `2 * mbar * BR * P.Be < smudge * 2 ^ w`
   and the linear-`b1` modulus bound `κ + 3 ≤ w κ`.
5. **Word-level MP12 growing-dimension non-vacuity, quasipolynomial smudging, toy `n = 2`
   correctness/boundary, and negative falsification witnesses (`MicciancioPeikertCCA.Word`)**:
   - Instantiates `selTagCCA_of_decisionLWE`, `indcca2_of_decisionLWE`, `word_cca2_correct_valid`,
     `isEfficient_wordTagPKE`, and `isPPT_wordReduction` on a growing-dimension cyclotomic
     trinomial schedule `n κ = 2 * 3 ^ t = Θ(κ ^ 2)`
     (`f = Φ_{3^(t+1)}(X) = X^(2*3^t) + X^(3^t) + 1`, `η κ = (κ + 1) ^ 2`, `b1 κ = κ`,
     `w κ = κ + 4`, `mbar κ = (κ + 4) * n κ + 2 * κ`, in the subexponential-in-`n` LWE regime
     `q = 2 ^ O(√n)`) and on a quasipolynomial smudging schedule
     `b1 κ = (Nat.log 2 (κ + 2)) ^ 2` (exercising relaxed `hSmudge` strictly outside `κ ≤ b1 κ`),
     paired with an input-reading oracle-querying strict-PPT `WordSelTagAdversary`, globally
     injective poly-time `growEncodeVK` accepting all `vk` with `vk.length < n κ`, and a
     growing-`vk` (`κ`-bit) `WordSignatureScheme` correctness witness.
   - Keeps the toy `n = 2` schedule strictly as an efficiency, correctness, and malformed-input
     boundary witness (without vacuous hardness implications), and adds unconditional negative
     falsification witnesses proving `¬ OTS.OneTimeSUFCMA` whenever `keys.1.length = 1` (via a
     0-query resampling forger with success probability `≥ 1 / 2`) and
     `¬ DecisionLWE (fun _ => 2) (fun κ => (4 * κ + 25) + 1) (fun κ => κ + 12)`
     `(fun κ => LWE.noiseLaw (κ + 12) 1)` (via a uniform strict-PPT 27-trial Cramer distinguisher
     with advantage `≥ 1509 / 4096`).
6. **Concrete trapdoor regularity bounds, recovery, and lower-bound witnesses
   (`LWE.Trapdoor.Regularity.Concrete`)**: checks `trapdoorPublicWord` length/uniformity at
   `(n, mbar, w) = (2, 42, 14)` alongside `lhlBound 2 42 14 = 7 / 64 < 1`, finite-control and
   asymptotic `ComputationallyIndistinguishable` recovery on `n = 2, w = κ + 12, mbar = 4 * κ + 25`,
   and concrete parameter/noise refutations (`1 - 1 / 16 = 15 / 16`, `1 - 1 / 4 = 3 / 4`,
   `1 - 2 / 4 = 1 / 2`, `1 - 3 / 8 = 5 / 8`, and `1 - 3 / 4 = 1 / 4`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MP12
  Cslib.Crypto.LWE.Trapdoor Cslib.Probability Polynomial Turing.MultiTapeTM
open scoped NNReal ENNReal _root_.Matrix

private theorem natDegree_X_sq_add_X_add_one : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 2
  · rw [natDegree_X_pow]
    exact (natDegree_add_le X 1).trans_lt (by simp)

private theorem irreducible_X_sq_add_X_add_one : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_X_sq_add_X_add_one]
    decide
  · intro x
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

private noncomputable def exampleParams : MP12Params 2 25 12 where
  f := X ^ 2 + X + 1
  Be := 1
  B1 := 700
  trapS := sampleTrapdoorMatrix 25 2 12 1
  ebarS := sampleBox (Fin 25) 1
  e0S := (fun e => e ()) <$> sampleBox Unit 1

private theorem exampleParams_valid : exampleParams.Valid 1 where
  hw := by norm_num
  irreducible := irreducible_X_sq_add_X_add_one
  natDegree := natDegree_X_sq_add_X_add_one
  trap_le R hR := (mem_support_sampleTrapdoorMatrix_iff 25 2 12 1 R).mp hR
  ebar_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 25) (B := 1) he
  e0_le e he := by
    simp only [exampleParams, ProbComp.eval_map, PMF.support_map, Set.mem_image] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact natAbs_le_of_mem_support_sampleBox (ι := Unit) (B := 1) hx ()
  e1_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 2 × Fin 12) (B := 700) he
  margin := by
    dsimp only [exampleParams]
    norm_num
  margin_e := by
    dsimp only [exampleParams]
    norm_num

/-- Concrete parameter and standalone smudging check: `n = 2`, `w = 12`, `mbar = 25 > n * w = 24`,
`B_R = 1`, `B_e = 1`, `B₁ = 700` satisfies `MP12Params.Valid 1` and gives standalone
`smudging_closeTo` bound `600 / 1401 < 1 / 2` (leftover-hash regularity is discharged separately on
`lhlParams`, since `lhlBound 2 25 12 > 1`). -/
example :
    exampleParams.Valid 1 ∧
    2 * 12 < 25 ∧
    (∀ t : Fin 2 × Fin 12 → ℤ, (∀ p, (t p).natAbs ≤ 25) →
      CloseTo ((ProbComp.eval exampleParams.e1S).map (· + t)) (ProbComp.eval exampleParams.e1S)
        ((((Fintype.card (Fin 2 × Fin 12) * 25 : ℕ) : ℝ≥0) / (2 * 700 + 1) : ℝ≥0))) ∧
    ((((Fintype.card (Fin 2 × Fin 12) * 25 : ℕ) : ℝ≥0) / (2 * 700 + 1) : ℝ≥0) : ℝ) = 600 / 1401 ∧
    ((((Fintype.card (Fin 2 × Fin 12) * 25 : ℕ) : ℝ≥0) / (2 * 700 + 1) : ℝ≥0) : ℝ) < 1 / 2 := by
  refine ⟨exampleParams_valid, by norm_num, fun t ht => smudging_closeTo 700 t ht, ?_, ?_⟩ <;>
  · simp only [Fintype.card_prod, Fintype.card_fin, NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num

private def encodeBoolTag (b : Bool) : {u : Fin 2 → ZMod 2 // u ≠ 0} :=
  if b then ⟨![0, 1], by decide⟩ else ⟨![1, 0], by decide⟩

private theorem encodeBoolTag_injective : Function.Injective encodeBoolTag := by
  intro a b hab
  cases a <;> cases b <;> simp [encodeBoolTag] at hab ⊢

private abbrev tagMatchOTS (n mbar w : ℕ) : Signature.Scheme Bool Bool (CtBody n mbar w) Bool where
  keyGen := pure (true, true)
  sign sk ct := pure (sk ^^ (ct.payload == 0))
  verify vk ct σ := σ == (vk ^^ (ct.payload == 0))

private theorem tagMatchOTS_correct (n mbar w : ℕ) : (tagMatchOTS n mbar w).Correct := by
  intro keys hkeys ct σ hσ
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hσ
  subst hkeys hσ
  cases h : (ct.payload == 0) <;> simp [h]

/-- CHK-transformed MP12 decryption correctness via `mp12_cca2_correct` (with an injective
verification-key map into nonzero tags) and signature-tamper rejection (`none`). -/
example :
    Function.Injective encodeBoolTag ∧
    (∀ keys ∈ (ProbComp.eval (mp12Scheme exampleParams).keyGen).support, ∀ μ,
      ∀ c ∈ (ProbComp.eval ((mp12Scheme exampleParams).cca2Encrypt
          (OTS := tagMatchOTS 2 25 12) encodeBoolTag keys.1 μ)).support,
      (mp12Scheme exampleParams).cca2Decrypt (OTS := tagMatchOTS 2 25 12) encodeBoolTag keys.2
          keys.1 c = some μ) ∧
    (mp12Scheme exampleParams).cca2Decrypt (OTS := tagMatchOTS 2 25 12) encodeBoolTag 0
      ⟨taggedMatrix 12 0 0 0, 0⟩ ⟨true, ⟨0, 0⟩, true⟩ = none :=
  ⟨encodeBoolTag_injective,
    fun _ hkeys μ _ hc => mp12_cca2_correct exampleParams exampleParams_valid encodeBoolTag
      (tagMatchOTS_correct 2 25 12) hkeys μ hc,
    by simp [TagPKE.cca2Decrypt]⟩

/-- Malformed-ciphertext boundary: on zero keys under nonzero tag `![1, 0]`, the valid zero
ciphertext decrypts to `some false`, whereas a ciphertext whose `e_bar` component equals `200`
(violating `IsShortErr` since `200 > B_e = 1`) is rejected with `none`. -/
example :
    let pk : PublicKey 2 25 12 := ⟨taggedMatrix 12 0 0 0, 0⟩
    let tag : Fin 2 → ZMod 2 := ![1, 0]
    mp12Decrypt exampleParams 0 pk tag ⟨0, 0⟩ = some false ∧
    mp12Decrypt exampleParams 0 pk tag ⟨Sum.elim (fun _ => 200) (fun _ => 0), 0⟩ = none := by
  have hu : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := by decide
  have hH : frdMatrix 12 exampleParams.f ![1, 0] *
      (frdMatrix 12 exampleParams.f ![1, 0])⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (frdMatrix_isUnit exampleParams_valid.irreducible exampleParams_valid.natDegree hu))
  have hcols : (taggedMatrix 12 (0 : Matrix (Fin 2) (Fin 25) (ZMod (2 ^ 12)))
      (0 : Matrix (Fin 25) (Fin 2 × Fin 12) ℤ) 0).toCols₁ = 0 := Matrix.toCols₁_fromCols _ _
  have htag : tagMatrix exampleParams.f
      (⟨taggedMatrix 12 0 0 0, 0⟩ : PublicKey 2 25 12) ![1, 0] =
      taggedMatrix 12 0 0 (frdMatrix 12 exampleParams.f ![1, 0]) := by
    simp only [tagMatrix, taggedMatrix, taggedRightBlock, Matrix.toCols₁_fromCols,
      Matrix.toCols₂_fromCols, Matrix.zero_mul, sub_zero, zero_add]
  refine ⟨?_, ?_⟩
  · have hvec0 : (0 : Fin 25 ⊕ (Fin 2 × Fin 12) → ZMod (2 ^ 12)) =
        trapdoorLWE 12 (taggedMatrix 12 0 0 (frdMatrix 12 exampleParams.f ![1, 0])) 0 0 := by
      ext k
      rcases k with j | p <;> simp [trapdoorLWE]
    have hinv0 : invertLWE 12 0 (0 : Matrix (Fin 25) (Fin 2 × Fin 12) ℤ)
        (frdMatrix 12 exampleParams.f ![1, 0])
        (frdMatrix 12 exampleParams.f ![1, 0])⁻¹ 0 = (0, 0) := by
      rw [hvec0]
      exact invertLWE_trapdoorLWE 12 0 0 hH 0 0
        (fun p => by simp [projectedError]) (fun k => by simp)
    have hshort0 : IsShortErr exampleParams.Be exampleParams.B1
        (0 : Fin 25 ⊕ (Fin 2 × Fin 12) → ℤ) :=
      ⟨fun _ => by simp, fun _ => by simp⟩
    unfold mp12Decrypt mp12DecryptWith
    simp only [hu, ite_false, zero_add, hcols, htag, hinv0, hshort0, ← hvec0, and_self, ite_true,
      zero_dotProduct, sub_zero]
    rfl
  · let ebad : Fin 25 ⊕ (Fin 2 × Fin 12) → ℤ := Sum.elim (fun _ => 200) (fun _ => 0)
    have hvec : (Sum.elim (fun _ => 200) (fun _ => 0) : Fin 25 ⊕ (Fin 2 × Fin 12) → ZMod (2 ^ 12)) =
        trapdoorLWE 12 (taggedMatrix 12 0 0 (frdMatrix 12 exampleParams.f ![1, 0])) 0 ebad := by
      ext k
      rcases k with j | p <;> simp [trapdoorLWE, ebad]
    have hinv : invertLWE 12 0 (0 : Matrix (Fin 25) (Fin 2 × Fin 12) ℤ)
        (frdMatrix 12 exampleParams.f ![1, 0])
        (frdMatrix 12 exampleParams.f ![1, 0])⁻¹
        (Sum.elim (fun _ => 200) (fun _ => 0)) = (0, ebad) := by
      rw [hvec]
      refine invertLWE_trapdoorLWE 12 0 0 hH 0 ebad (fun p => ?_) (fun k => ?_)
      · simp [projectedError, ebad]
      · rcases k with j | p <;> simp [ebad]
    have hnot : ¬ IsShortErr exampleParams.Be exampleParams.B1 ebad := by
      intro hshort
      have h0 := hshort.1 0
      simp [exampleParams, ebad] at h0
    unfold mp12Decrypt mp12DecryptWith
    simp only [hu, ite_false, zero_add, hcols, hinv, hnot, and_false]

private noncomputable def lhlParams
    (trapS : ProbComp (Matrix (Fin 42) (Fin 2 × Fin 14) ℤ)) : MP12Params 2 42 14 where
  f := X ^ 2 + X + 1
  Be := 1
  B1 := 2500
  trapS := trapS
  ebarS := sampleBox (Fin 42) 1
  e0S := (fun e => e ()) <$> sampleBox Unit 1

private theorem lhlParams_valid {trapS : ProbComp (Matrix (Fin 42) (Fin 2 × Fin 14) ℤ)}
    (htrap : ∀ R ∈ (ProbComp.eval trapS).support, ∀ j p, (R j p).natAbs ≤ 1) :
    (lhlParams trapS).Valid 1 where
  hw := by norm_num
  irreducible := irreducible_X_sq_add_X_add_one
  natDegree := natDegree_X_sq_add_X_add_one
  trap_le := htrap
  ebar_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 42) (B := 1) he
  e0_le e he := by
    simp only [lhlParams, ProbComp.eval_map, PMF.support_map, Set.mem_image] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact natAbs_le_of_mem_support_sampleBox (ι := Unit) (B := 1) hx ()
  e1_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 2 × Fin 14) (B := 2500) he
  margin := by
    dsimp only [lhlParams]
    norm_num
  margin_e := by
    dsimp only [lhlParams]
    norm_num

private theorem lhlBound_2_42_14 : (lhlBound 2 42 14 : ℝ) = 7 / 64 := by
  simp only [lhlBound, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat,
    Real.coe_sqrt, NNReal.coe_pow]
  have hsq : Real.sqrt ((2 : ℝ) ^ (14 * 2) / (2 : ℝ) ^ 42) = 1 / 128 := by
    rw [show (2 : ℝ) ^ (14 * 2) / (2 : ℝ) ^ 42 = (1 / 128 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

/-- Concrete LHL + smudging `< 1 / 2` witness: at `n = 2`, `w = 14`, `mbar = 42`, `B_R = 1`,
`B_e = 1`, `B₁ = 2500`, both binary and centered-binomial (`η = 1`) trapdoor samplers satisfy
`Valid 1`, `CloseTo (lhlReal _) uniform (lhlBound 2 42 14)`, total non-LWE statistical error
`2 * lhlBound 2 42 14 + 1176 / 5001 = 7 / 32 + 1176 / 5001 = 24213 / 53344 < 1 / 2` (strictly
below the trivial `guessingAdvantage` ceiling `1 / 2`), and directly instantiate
`mp12_selTagAdvantage_le` and `mp12_cca2Advantage_le`. -/
example
    (A₁ : TagPKE.SelTagAdversary (PublicKey 2 42 14) {u : Fin 2 → ZMod 2 // u ≠ 0}
      (CtBody 2 42 14))
    (A₂ : BitCCA2Adversary (PublicKey 2 42 14) (CHKCiphertext Bool (CtBody 2 42 14) Bool)) :
    let Pbin := lhlParams (sampleBinaryTrapdoor 42 2 14)
    let Pcbd := lhlParams (sampleTrapdoorMatrix 42 2 14 1)
    let sm : ℝ≥0 := ((Fintype.card (Fin 2 × Fin 14) * 42 : ℕ) : ℝ≥0) / (2 * 2500 + 1)
    Pbin.Valid 1 ∧ Pcbd.Valid 1 ∧
    CloseTo (lhlReal Pbin) (PMF.uniformOfFintype _) (lhlBound 2 42 14) ∧
    CloseTo (lhlReal Pcbd) (PMF.uniformOfFintype _) (lhlBound 2 42 14) ∧
    (2 * (lhlBound 2 42 14 : ℝ) + (sm : ℝ)) = 7 / 32 + 1176 / 5001 ∧
    (2 * (lhlBound 2 42 14 : ℝ) + (sm : ℝ)) < 1 / 2 ∧
    (mp12Scheme Pbin).selTagAdvantage A₁ ≤
      2 * lhlBound 2 42 14 + sm +
        LWE.advantage (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 14)))
          (ProbComp.eval (mp12ErrS Pbin)) (mp12Reduction Pbin A₁) ∧
    (mp12Scheme Pcbd).cca2Advantage (OTS := tagMatchOTS 2 42 14) encodeBoolTag A₂ ≤
      2 * lhlBound 2 42 14 + sm +
        LWE.advantage (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 14)))
          (ProbComp.eval (mp12ErrS Pcbd))
          (mp12Reduction Pcbd (TagPKE.cca2ToSelTag (OTS := tagMatchOTS 2 42 14) encodeBoolTag A₂)) +
        ((tagMatchOTS 2 42 14).oneTimeSufCmaExperiment
          ((mp12Scheme Pcbd).cca2ToForger
            (OTS := tagMatchOTS 2 42 14) encodeBoolTag A₂)).succProbability := by
  have hbin := lhlParams_valid (trapS := sampleBinaryTrapdoor 42 2 14)
    fun _ hR => natAbs_le_one_of_mem_support_sampleBinaryTrapdoor hR
  have hcbd := lhlParams_valid (trapS := sampleTrapdoorMatrix 42 2 14 1)
    fun R hR => (mem_support_sampleTrapdoorMatrix_iff 42 2 14 1 R).mp hR
  have hlhlBin := closeTo_lhlReal_of_binaryTrapdoor (lhlParams (sampleBinaryTrapdoor 42 2 14)) rfl
  have hlhlCbd := closeTo_lhlReal_of_sampleTrapdoorMatrix
    (lhlParams (sampleTrapdoorMatrix 42 2 14 1)) le_rfl rfl
  have hsm : ((((Fintype.card (Fin 2 × Fin 14) * 42 : ℕ) : ℝ≥0) / (2 * 2500 + 1) : ℝ≥0) : ℝ) =
      1176 / 5001 := by
    simp only [Fintype.card_prod, Fintype.card_fin, NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num
  have hsmudge {trapS : ProbComp (Matrix (Fin 42) (Fin 2 × Fin 14) ℤ)} :
      ∀ t : Fin 2 × Fin 14 → ℤ, (∀ p, (t p).natAbs ≤ 42 * 1 * (lhlParams trapS).Be) →
        CloseTo ((ProbComp.eval (lhlParams trapS).e1S).map (· + t))
          (ProbComp.eval (lhlParams trapS).e1S)
          ((((Fintype.card (Fin 2 × Fin 14) * 42 : ℕ) : ℝ≥0) / (2 * 2500 + 1) : ℝ≥0)) :=
    fun t ht => smudging_closeTo 2500 t (by simpa [lhlParams] using ht)
  refine ⟨hbin, hcbd, hlhlBin, hlhlCbd, ?_, ?_,
    mp12_selTagAdvantage_le _ hbin A₁ hlhlBin hsmudge,
    mp12_cca2Advantage_le _ hcbd encodeBoolTag encodeBoolTag_injective A₂ hlhlCbd hsmudge⟩ <;>
  · rw [lhlBound_2_42_14, hsm]
    norm_num

/-! ### Forced modulus-to-noise lower bounds from interval smudging -/

private theorem one_le_mul_tsum_tsub_shift {B1 T : ℕ} (hT : 1 ≤ T) (μ : PMF ℤ)
    (hsupp : ∀ x ∈ μ.support, x.natAbs ≤ B1) :
    (1 : ℝ≥0∞) ≤ ((2 * B1 / T + 1 : ℕ) : ℝ≥0∞) *
      ∑' y : ℤ, (μ y - (μ.map (· + (T : ℤ))) y) := by
  set L : ℕ := 2 * B1 / T + 1
  set S : Finset ℤ := Finset.Icc (-(B1 : ℤ)) (B1 : ℤ)
  have hmap (y : ℤ) : (μ.map (· + (T : ℤ))) y = μ (y - (T : ℤ)) := by
    rw [PMF.map_apply, tsum_eq_single (y - (T : ℤ))]
    · simp
    · intro z hz
      exact ite_eq_right (by omega)
  have htelesc (x : ℤ) (hx : x ∈ S) :
      μ x ≤ ∑ j ∈ Finset.range L, (μ (x - j * (T : ℤ)) - μ (x - (j + 1) * (T : ℤ))) := by
    have hstep (k : ℕ) :
        μ x ≤ μ (x - k * (T : ℤ)) +
          ∑ j ∈ Finset.range k, (μ (x - j * (T : ℤ)) - μ (x - (j + 1) * (T : ℤ))) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← add_assoc,
          add_right_comm (μ (x - ((k + 1 : ℕ) : ℤ) * (T : ℤ)))]
        refine ih.trans (add_le_add_left ?_ _)
        have htri : μ (x - (k : ℤ) * (T : ℤ)) ≤
            μ (x - ((k + 1 : ℕ) : ℤ) * (T : ℤ)) +
              (μ (x - (k : ℤ) * (T : ℤ)) - μ (x - ((k : ℤ) + 1) * (T : ℤ))) := by
          simpa [Nat.cast_add, add_comm] using
            le_tsub_add (a := μ (x - ((k : ℤ) + 1) * (T : ℤ))) (b := μ (x - (k : ℤ) * (T : ℤ)))
        exact htri
    have hzero : μ (x - (L : ℤ) * (T : ℤ)) = 0 := by
      by_contra hne
      have hle := hsupp _ ((PMF.mem_support_iff _ _).mpr hne)
      have hx_hi : x ≤ (B1 : ℤ) := (Finset.mem_Icc.mp hx).2
      have hdiv : 2 * B1 < L * T := by
        have := Nat.lt_div_mul_add (a := 2 * B1) (b := T) (by omega)
        dsimp only [L]
        nlinarith
      have hdivZ : (2 * B1 : ℤ) < (L : ℤ) * (T : ℤ) := by exact_mod_cast hdiv
      omega
    simpa [hzero] using hstep L
  have hsum_one : (1 : ℝ≥0∞) = ∑ x ∈ S, μ x := by
    rw [← μ.tsum_coe, tsum_eq_sum]
    intro x hx
    by_contra hne
    have hle := hsupp _ ((PMF.mem_support_iff _ _).mpr hne)
    exact hx (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  calc (1 : ℝ≥0∞) = ∑ x ∈ S, μ x := hsum_one
    _ ≤ ∑ x ∈ S, ∑ j ∈ Finset.range L, (μ (x - j * (T : ℤ)) - μ (x - (j + 1) * (T : ℤ))) :=
      Finset.sum_le_sum htelesc
    _ = ∑ j ∈ Finset.range L, ∑ x ∈ S, (μ (x - j * (T : ℤ)) - μ (x - (j + 1) * (T : ℤ))) :=
      Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.range L, ∑' y : ℤ, (μ y - (μ.map (· + (T : ℤ))) y) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hinj : Function.Injective (fun x : ℤ => x - j * (T : ℤ)) := fun a b h =>
        sub_left_inj.mp h
      have hrew : ∑ x ∈ S, (μ (x - j * (T : ℤ)) - μ (x - (j + 1) * (T : ℤ))) =
          ∑ y ∈ S.image (fun x : ℤ => x - j * (T : ℤ)), (μ y - (μ.map (· + (T : ℤ))) y) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hmap]
        congr 2
        ring
      rw [hrew]
      exact sum_le_tsum _
    _ = (L : ℝ≥0∞) * ∑' y : ℤ, (μ y - (μ.map (· + (T : ℤ))) y) := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Forced modulus-to-noise lower bounds from bounded interval smudging:
1. For any valid `MP12Params` with `mbar * BR * P.Be ≥ 1`, `P.Valid BR` and `hsmudge` force
   `2 * mbar * BR * P.Be < smudge * 2 ^ w` (so negligible `smudge` forces a superpolynomial
   modulus-to-noise ratio `2 ^ w / P.Be`).
2. Under linear smudging `κ ≤ b1 κ`, `hmargin` forces `κ + 3 ≤ w κ`
   (hence `2 ^ (κ + 3) ≤ 2 ^ w κ`). -/
example {n mbar w BR : ℕ} (P : MP12Params n mbar w) (hP : P.Valid BR)
    (hT : 1 ≤ mbar * BR * P.Be) {smudge : ℝ≥0}
    (hsmudge : ∀ t : Fin n × Fin w → ℤ, (∀ p, (t p).natAbs ≤ mbar * BR * P.Be) →
      CloseTo ((ProbComp.eval P.e1S).map (· + t)) (ProbComp.eval P.e1S) smudge) :
    (2 * (mbar * BR * P.Be : ℕ) : ℝ) < (smudge : ℝ) * (2 ^ w : ℕ) := by
  have hn : 0 < n := by
    rw [← hP.natDegree]
    exact hP.irreducible.natDegree_pos
  let p0 : Fin n × Fin w := (⟨0, hn⟩, ⟨0, by have := hP.hw; omega⟩)
  set T : ℕ := mbar * BR * P.Be
  let t : Fin n × Fin w → ℤ := fun p => if p = p0 then (T : ℤ) else 0
  have ht : ∀ p, (t p).natAbs ≤ T := fun p => by
    dsimp only [t]
    split_ifs <;> simp
  have hclose : CloseTo ((ProbComp.eval P.e1S).map (fun e => e p0))
      (((ProbComp.eval P.e1S).map (fun e => e p0)).map (· + (T : ℤ))) smudge := by
    rw [PMF.map_comp]
    have heq : ((· + (T : ℤ)) ∘ fun e : Fin n × Fin w → ℤ => e p0) =
        (fun e : Fin n × Fin w → ℤ => e p0) ∘ (· + t) := by
      funext e
      simp [t]
    rw [heq, ← PMF.map_comp]
    exact ((hsmudge t ht).symm).map (fun e => e p0)
  have h1 := one_le_mul_tsum_tsub_shift hT ((ProbComp.eval P.e1S).map (fun e => e p0))
    fun x hx => by
      rw [PMF.mem_support_map_iff] at hx
      obtain ⟨e, he, rfl⟩ := hx
      exact hP.e1_le e he p0
  have htsum : ∑' y : ℤ, ((ProbComp.eval P.e1S).map (fun e => e p0) y -
      (((ProbComp.eval P.e1S).map (fun e => e p0)).map (· + (T : ℤ))) y) ≤ smudge :=
    closeTo_iff_tsum_tsub_le.mp hclose
  have hL : (1 : ℝ≥0∞) ≤ ((2 * P.B1 / T + 1 : ℕ) : ℝ≥0∞) * (smudge : ℝ≥0∞) :=
    h1.trans (mul_le_mul_right htsum _)
  have hL_real : (1 : ℝ) ≤ ((2 * P.B1 / T + 1 : ℕ) : ℝ) * (smudge : ℝ) := by
    have hL' : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (((2 * P.B1 / T + 1 : ℕ) * smudge : ℝ≥0) : ℝ≥0∞) := by
      simpa [ENNReal.coe_mul, ENNReal.coe_natCast] using hL
    exact_mod_cast ENNReal.coe_le_coe.mp hL'
  have hLT : (2 * P.B1 / T + 1) * T ≤ 2 * P.B1 + T := by
    have := Nat.div_mul_le_self (2 * P.B1) T
    nlinarith
  have hmargin : 2 * (2 * P.B1 + T) < 2 ^ w := by
    have := hP.margin
    omega
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hmul : (T : ℝ) ≤ (2 * P.B1 + T : ℕ) * (smudge : ℝ) := by
    calc (T : ℝ) = (T : ℝ) * 1 := (mul_one _).symm
      _ ≤ (T : ℝ) * (((2 * P.B1 / T + 1 : ℕ) : ℝ) * (smudge : ℝ)) :=
        mul_le_mul_of_nonneg_left hL_real hTpos.le
      _ = (((2 * P.B1 / T + 1) * T : ℕ) : ℝ) * (smudge : ℝ) := by push_cast; ring
      _ ≤ ((2 * P.B1 + T : ℕ) : ℝ) * (smudge : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hLT) smudge.coe_nonneg
  have hsm_pos : (0 : ℝ) < (smudge : ℝ) := by
    by_contra hle
    have h0 : (smudge : ℝ) = 0 := le_antisymm (not_lt.mp hle) smudge.coe_nonneg
    rw [h0, mul_zero] at hmul
    linarith
  have hmarginR : (2 : ℝ) * ((2 * P.B1 + T : ℕ) : ℝ) < (2 ^ w : ℕ) := by exact_mod_cast hmargin
  nlinarith

example {b1 mbar η w : ℕ → ℕ} {κ : ℕ} (hlin : κ ≤ b1 κ)
    (hm : 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ) :
    κ + 3 ≤ w κ ∧ 2 ^ (κ + 3) ≤ 2 ^ w κ := by
  have hlt : 2 ^ (κ + 2) < 2 ^ w κ := by
    have hpow : 2 ^ κ ≤ 2 ^ b1 κ := Nat.pow_le_pow_right (by norm_num) hlin
    have h4 : 2 ^ (κ + 2) = 4 * 2 ^ κ := by rw [pow_add]; ring
    omega
  have hw : κ + 3 ≤ w κ := by
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
    omega
  exact ⟨hw, Nat.pow_le_pow_right (by norm_num) hw⟩

/-! ### Growing-dimension cyclotomic trinomial schedule and word-level MP12 witnesses -/

private def threePowGeStep (bound acc : ℕ) : ℕ :=
  if acc < bound then 3 * acc else acc

private def threePowGe (κ : ℕ) : ℕ :=
  (List.replicate (κ + 1) false).foldl (fun acc _ => threePowGeStep ((κ + 1) ^ 2) acc) 1

private theorem sq_succ_le_three_pow_succ (κ : ℕ) : (κ + 1) ^ 2 ≤ 3 ^ (κ + 1) := by
  induction κ with
  | zero => norm_num
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hsq : (k + 1 + 1) ^ 2 ≤ 3 * (k + 1) ^ 2 := by rw [sq, sq]; nlinarith
      rw [pow_succ' 3]
      exact hsq.trans (Nat.mul_le_mul_left 3 ih)

private theorem threePowGe_foldl_spec (b : ℕ) (m : ℕ) :
    ∀ a, (∃ t, a = 3 ^ t) → a < 3 * b →
      let r := (List.replicate m false).foldl (fun acc _ => threePowGeStep b acc) a
      (∃ t, r = 3 ^ t) ∧ min b (a * 3 ^ m) ≤ r ∧ r < 3 * b := by
  induction m with
  | zero =>
    intro a ht ha
    refine ⟨ht, ?_, ha⟩
    simp
  | succ m ih =>
    intro a ⟨t, ht⟩ ha
    subst ht
    simp only [List.replicate_succ, List.foldl_cons, threePowGeStep]
    split_ifs with hlt
    · have hrec := ih (3 * 3 ^ t) ⟨t + 1, by rw [pow_succ']⟩ (by omega)
      refine ⟨hrec.1, ?_, hrec.2.2⟩
      have heq : 3 * 3 ^ t * 3 ^ m = 3 ^ t * 3 ^ (m + 1) := by rw [pow_succ']; ring
      exact heq ▸ hrec.2.1
    · have hrec := ih (3 ^ t) ⟨t, rfl⟩ ha
      refine ⟨hrec.1, ?_, hrec.2.2⟩
      have hge : b ≤ 3 ^ t * 3 ^ m :=
        (not_lt.mp hlt).trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact (min_le_left _ _).trans ((min_eq_left hge).symm.trans_le hrec.2.1)

private theorem threePowGe_spec (κ : ℕ) :
    (∃ t, threePowGe κ = 3 ^ t) ∧ (κ + 1) ^ 2 ≤ threePowGe κ ∧ threePowGe κ < 3 * (κ + 1) ^ 2 := by
  have hb : 1 ≤ (κ + 1) ^ 2 := Nat.one_le_pow 2 (κ + 1) (Nat.succ_pos κ)
  have h := threePowGe_foldl_spec ((κ + 1) ^ 2) (κ + 1) 1 ⟨0, rfl⟩ (by omega)
  refine ⟨h.1, ?_, h.2.2⟩
  have hmin : min ((κ + 1) ^ 2) (1 * 3 ^ (κ + 1)) = (κ + 1) ^ 2 := by
    rw [one_mul, min_eq_left (sq_succ_le_three_pow_succ κ)]
  exact hmin ▸ h.2.1

private theorem computableInPolyTime_threePowGe :
    ComputableInPolyTime threePowGe encUnary encUnary := by
  have hbin : ComputableInPolyTime threePowGe encUnary encNat :=
    ComputableInPolyTime.foldlWith_nat_le (encA := encBool) (encL := encBits) (encP := encNat)
      (par := fun κ => (κ + 1) ^ 2) (list := fun κ => List.replicate (κ + 1) false)
      (init := fun _ => 1) (bound := fun κ => 3 * (κ + 1) ^ 2)
      (step := fun b acc _ => threePowGeStep b acc)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt [threePowGeStep])
      (fun κ => by have := Nat.one_le_pow 2 (κ + 1) (Nat.succ_pos κ); omega)
      (fun _ _ _ _ hacc => by unfold threePowGeStep; split_ifs <;> omega)
  exact ComputableInPolyTime.binary_to_unary_bounded hbin (by realize_ppt)
    fun κ => (threePowGe_spec κ).2.2.le

private def growN (κ : ℕ) : ℕ := 2 * threePowGe κ

private def growFCoeffs (κ : ℕ) : List Bool :=
  true :: List.replicate (threePowGe κ - 1) false ++
    true :: List.replicate (threePowGe κ - 1) false

private theorem growFCoeffs_length (κ : ℕ) : (growFCoeffs κ).length = growN κ := by
  have hpos : 1 ≤ threePowGe κ :=
    (Nat.one_le_pow 2 (κ + 1) (Nat.succ_pos κ)).trans (threePowGe_spec κ).2.1
  simp only [growFCoeffs, growN, List.length_append, List.length_cons, List.length_replicate]
  omega

private theorem polyOfBits_trinomial_bits {m : ℕ} (hm : 1 ≤ m) :
    polyOfBits (true :: List.replicate (m - 1) false ++ true :: List.replicate (m - 1) false) =
      (X ^ (2 * m) + X ^ m + 1 : (ZMod 2)[X]) := by
  set half : List Bool := true :: List.replicate (m - 1) false
  have hlen : half.length = m := by simp only [half, List.length_cons, List.length_replicate]; omega
  have hlen2 : (half ++ half).length = 2 * m := by rw [List.length_append, hlen]; omega
  have hget (i : ℕ) (hi : i < 2 * m) :
      (half ++ half).getD i false = decide (i = 0 ∨ i = m) := by
    by_cases hlt : i < m
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      cases i with
      | zero => simp [half]
      | succ k =>
        have hk : k < m - 1 := by omega
        simp only [half, List.getElem?_cons_succ, List.getElem?_replicate, hk, ↓reduceIte,
          Option.getD_some, Bool.false_eq, decide_eq_false_iff_not]
        omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
      rcases eq_or_ne i m with rfl | hne
      · simp [half]
      · have hk : i - m - 1 < m - 1 := by omega
        have him : i - m = (i - m - 1) + 1 := by omega
        rw [him]
        simp only [half, List.getElem?_cons_succ, List.getElem?_replicate, hk, ↓reduceIte,
          Option.getD_some, Bool.false_eq, decide_eq_false_iff_not]
        omega
  rw [polyOfBits, hlen2]
  have hsum : ∑ i ∈ Finset.range (2 * m),
      C (if (half ++ half).getD i false then (1 : ZMod 2) else 0) * X ^ i = 1 + X ^ m := by
    rw [Finset.sum_eq_add (a := 0) (b := m) (by omega)
      (fun i hi ⟨h0, hm'⟩ => by rw [hget i (Finset.mem_range.mp hi)]; simp [h0, hm'])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h)
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
    rw [hget 0 (by omega), hget m (by omega)]
    simp
  rw [hsum]
  ring

private theorem irreducible_polyOfBits_growFCoeffs (κ : ℕ) :
    Irreducible (polyOfBits (growFCoeffs κ)) := by
  obtain ⟨⟨t, ht⟩, hlo, -⟩ := threePowGe_spec κ
  have hm : 1 ≤ threePowGe κ := (Nat.one_le_pow 2 (κ + 1) (Nat.succ_pos κ)).trans hlo
  rw [growFCoeffs, polyOfBits_trinomial_bits hm, ht]
  exact Cslib.irreducible_trinomial t

private def growEta (κ : ℕ) : ℕ := (κ + 1) ^ 2
private def growB1 (κ : ℕ) : ℕ := κ
private def growW (κ : ℕ) : ℕ := κ + 4
private def growMbar (κ : ℕ) : ℕ := growW κ * growN κ + 2 * κ

private def qpolyB1 (κ : ℕ) : ℕ := (Nat.log 2 (κ + 2)) ^ 2
private def qpolyW (κ : ℕ) : ℕ := qpolyB1 κ + 4
private def qpolyMbar (κ : ℕ) : ℕ := qpolyW κ * growN κ + 2 * κ

private theorem computableInPolyTime_qpolyB1 :
    ComputableInPolyTime qpolyB1 encUnary encUnary := by
  have hlog : ComputableInPolyTime (fun κ => Nat.log 2 (κ + 2)) encUnary encUnary := by
    have hlen : ComputableInPolyTime (fun κ => (encNat (κ + 2)).length - 1) encUnary encUnary := by
      have h1 : ComputableInPolyTime (fun κ => (encNat (κ + 2)).length) encUnary encUnary :=
        (ComputableInPolyTime.encoding_length encNat).comp
          (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
      realize_ppt
    convert hlen using 1
    funext κ
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
    have hpos : 0 < (κ + 2).size := Nat.size_pos.mpr (by omega)
    exact ⟨Nat.lt_size.mp (by omega), Nat.size_le.mp (by omega)⟩
  unfold qpolyB1
  realize_ppt

private theorem negligible_one_div_two_pow_qpolyB1 :
    Negligible (fun κ => (1 : ℝ≥0) / 2 ^ qpolyB1 κ) := by
  rw [negligible_iff_coe]
  intro d
  have hlim : Filter.Tendsto (fun κ : ℕ => ((2 ^ (d + 1) : ℕ) : ℝ) * ((κ : ℝ) + 1)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop)).const_mul ((2 ^ (d + 1) : ℕ) : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (d + 1))] with κ hκ
  have hlog : d + 1 ≤ Nat.log 2 (κ + 2) :=
    Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hpow_le : (κ + 1) ^ (d + 1) ≤ 2 ^ (d + 1) * 2 ^ qpolyB1 κ := by
    have hlt : κ + 2 < 2 ^ (Nat.log 2 (κ + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h1 : κ + 1 ≤ 2 * 2 ^ Nat.log 2 (κ + 2) := by rw [pow_succ'] at hlt; omega
    calc (κ + 1) ^ (d + 1) ≤ (2 * 2 ^ Nat.log 2 (κ + 2)) ^ (d + 1) :=
          Nat.pow_le_pow_left h1 _
      _ = 2 ^ (d + 1) * 2 ^ (Nat.log 2 (κ + 2) * (d + 1)) := by
          rw [Nat.mul_pow, ← pow_mul]
      _ ≤ 2 ^ (d + 1) * 2 ^ qpolyB1 κ := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_right (by norm_num) (by unfold qpolyB1; nlinarith)
  have hpowR : (((κ : ℝ) + 1) ^ (d + 1)) ≤ ((2 ^ (d + 1) : ℕ) : ℝ) * (2 : ℝ) ^ qpolyB1 κ := by
    exact_mod_cast hpow_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ qpolyB1 κ := by positivity
  have hpos1 : (0 : ℝ) < (κ : ℝ) + 1 := by positivity
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [one_div, mul_inv_le_iff₀ hpos]
  calc (κ : ℝ) ^ d ≤ ((κ : ℝ) + 1) ^ d := by gcongr; linarith
    _ = ((κ : ℝ) + 1) ^ (d + 1) * ((κ : ℝ) + 1)⁻¹ := by
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ hpos1.ne', mul_one]
    _ ≤ ((2 ^ (d + 1) : ℕ) : ℝ) * (2 : ℝ) ^ qpolyB1 κ * ((κ : ℝ) + 1)⁻¹ :=
        mul_le_mul_of_nonneg_right hpowR (by positivity)
    _ = ((2 ^ (d + 1) : ℕ) : ℝ) * ((κ : ℝ) + 1)⁻¹ * (2 : ℝ) ^ qpolyB1 κ := by ring

private theorem not_eventually_le_qpolyB1 : ¬ (∀ᶠ κ in Filter.atTop, κ ≤ qpolyB1 κ) := by
  intro h
  rw [Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  have hsq (m : ℕ) : (m + 5) ^ 2 < 2 ^ (m + 5) := by
    induction m with
    | zero => norm_num
    | succ k ih =>
      have h1 : (k + 5 + 1) ^ 2 ≤ 2 * (k + 5) ^ 2 := by rw [sq, sq]; nlinarith
      rw [show k + 1 + 5 = (k + 5) + 1 by omega, pow_succ' 2]
      exact h1.trans_lt (by omega)
  have hge : N ≤ 2 ^ (N + 5) := by have := Nat.lt_two_pow_self (n := N + 5); omega
  have hle := hN (2 ^ (N + 5)) hge
  have hlt2 : 2 ^ (N + 5) + 2 < 2 ^ (N + 5 + 1) := by
    have h4 : 4 ≤ 2 ^ (N + 5) := by have := hsq N; rw [sq] at this; nlinarith
    have h2 : 2 ^ (N + 5 + 1) = 2 * 2 ^ (N + 5) := pow_succ' 2 (N + 5)
    omega
  have hlog : Nat.log 2 (2 ^ (N + 5) + 2) = N + 5 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) hlt2
  have := hsq N
  unfold qpolyB1 at hle
  rw [hlog] at hle
  omega

private theorem eventually_margin_of_smudge {b1 mbar η : ℕ → ℕ}
    (hmbar : PolynomiallyBounded mbar) (hη : PolynomiallyBounded η)
    (hSmudge : Negligible (fun κ => (1 : ℝ≥0) / 2 ^ b1 κ)) :
    ∀ᶠ κ in Filter.atTop, 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ (b1 κ + 4) := by
  have hp : PolynomiallyBounded (fun κ => 4 * (mbar κ * η κ)) :=
    (PolynomiallyBounded.const 4).mul (hmbar.mul hη)
  have ht := (hSmudge.polynomiallyBounded_mul hp) 0
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 12))] with κ hκ
  simp only [pow_zero, one_mul, one_div] at hκ
  have hmul : ((4 * (mbar κ * η κ) : ℕ) : ℝ≥0) < 12 * (2 : ℝ≥0) ^ b1 κ :=
    (mul_inv_lt_iff₀ (by positivity)).mp hκ
  have hnat : 4 * (mbar κ * η κ) < 12 * 2 ^ b1 κ := by exact_mod_cast hmul
  have hpow : 2 ^ (b1 κ + 4) = 16 * 2 ^ b1 κ := by rw [pow_add]; ring
  omega

private def growEncodeVK (n : ℕ → ℕ) (κ : ℕ) (vk : List Bool) : List Bool :=
  if vk.length < n κ then
    List.replicate (n κ - 1 - vk.length) false ++ true :: vk
  else
    List.replicate (n κ + 1) false ++ vk

private theorem growEncodeVK_injective (n : ℕ → ℕ) (κ : ℕ) :
    Function.Injective (growEncodeVK n κ) := by
  intro a b hab
  unfold growEncodeVK at hab
  split_ifs at hab with ha hb hb
  · have hlen := congrArg List.length hab
    simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
    by_cases hkeq : n κ - 1 - a.length = n κ - 1 - b.length
    · rw [hkeq] at hab
      exact (List.cons.inj (List.append_cancel_left hab)).2
    · exfalso
      rcases lt_or_gt_of_ne hkeq with hlt | hgt
      · have hidx := congrArg (fun l : List Bool => l[n κ - 1 - a.length]?) hab
        rw [List.getElem?_append_right (by simp),
          List.getElem?_append_left (by simp; omega)] at hidx
        simp [hlt] at hidx
      · have hidx := congrArg (fun l : List Bool => l[n κ - 1 - b.length]?) hab
        rw [List.getElem?_append_left (by simp; omega),
          List.getElem?_append_right (by simp)] at hidx
        simp [hgt] at hidx
  · have hlen := congrArg List.length hab
    simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
    omega
  · have hlen := congrArg List.length hab
    simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
    omega
  · exact List.append_cancel_left hab

private theorem isValidTagWord_growEncodeVK {n : ℕ → ℕ} {κ : ℕ} {vk : List Bool}
    (h : vk.length < n κ) :
    isValidTagWord (n κ) (growEncodeVK n κ vk) = true := by
  simp only [isValidTagWord, growEncodeVK, h, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
    List.length_append, List.length_replicate, List.length_cons, List.any_append, List.any_cons,
    id_eq, Bool.true_or, Bool.or_true, and_true]
  omega

private def growProbeSelTagAdv : WordSelTagAdversary where
  commit κ := pure (true :: List.replicate (growN κ - 1) false,
    false :: true :: List.replicate (growN κ - 2) false)
  phase1 κ st pk := do
    let r1 ← List.take 1 <$> ProbOracleComp.query ((),
      Cslib.Encoding.delimit (true :: List.replicate (growN κ - 1) false) ++ pk)
    let r2 ← List.take 1 <$> ProbOracleComp.query ((), Cslib.Encoding.delimit st ++ pk)
    return (r1 ++ r2 ++ pk.take 1)
  phase2 κ st ct := do
    let r ← List.take 1 <$> ProbOracleComp.query ((),
      Cslib.Encoding.delimit (false :: true :: List.replicate (growN κ - 2) false) ++ ct)
    return (((st.headD false) != (r.headD false)) != (ct.headD false))

private theorem isPPT_growProbeSelTagAdv : growProbeSelTagAdv.IsPPT where
  commit := by
    have := computableInPolyTime_threePowGe
    realize_ppt [growProbeSelTagAdv, growN]
  phase1 := by
    have := computableInPolyTime_threePowGe
    have := Turing.MultiTapeTM.ComputableInPolyTime.delimit
    realize_ppt [growProbeSelTagAdv, growN]
  phase2 := by
    have := computableInPolyTime_threePowGe
    have := Turing.MultiTapeTM.ComputableInPolyTime.delimit
    realize_ppt [growProbeSelTagAdv, growN]

private noncomputable def concreteGrowingOTS : WordSignatureScheme where
  keyGen κ := (fun vk => (vk, vk)) <$> BitString.sampleList κ
  sign sk msg := pure (sk ++ msg.take 1)
  verify vk msg sig := sig == vk ++ msg.take 1
  keyGen_ppt := by
    have := isPPTOn_sampleList
    realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign := by
    intro _ vk sk hkeys msg sig hsig
    simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.mem_support_map_iff,
      PMF.mem_support_pure_iff] at hkeys hsig
    obtain ⟨w, -, hpair⟩ := hkeys
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    subst hsig
    simp

/-- Growing-dimension non-vacuity witness for `selTagCCA_of_decisionLWE`,
`indcca2_of_decisionLWE`, `word_cca2_correct_valid`, `isEfficient_wordTagPKE`, and
`isPPT_wordReduction` on the cyclotomic trinomial schedule `n κ = 2 * 3 ^ t = Θ(κ ^ 2)`,
`f = Φ_{3^(t+1)}(X) = X^(2*3^t) + X^(3^t) + 1`, `η κ = (κ + 1) ^ 2` in the subexponential-in-`n`
linear-`b1` regime (`b1 κ = κ`, `w κ = κ + 4`), with globally injective `growEncodeVK` and
growing-`vk` (`κ`-bit) `concreteGrowingOTS`. -/
example :
    (∀ κ, 2 * (κ + 1) ^ 2 ≤ growN κ ∧ growN κ < 6 * (κ + 1) ^ 2) ∧
    (wordTagPKE growN growMbar growW growEta growB1 growFCoeffs).IsEfficient ∧
    IsPPT encBool (wordReduction growN growMbar growW growEta growB1 growFCoeffs
      growProbeSelTagAdv) ∧
    (DecisionLWE growN (fun κ => growMbar κ + 1) growW
        (fun κ => LWE.noiseLaw (growW κ) (growEta κ)) →
      (wordTagPKE growN growMbar growW growEta growB1 growFCoeffs).SelTagCCA) ∧
    (∀ κ, ∀ keys ∈ (ProbComp.eval (concreteGrowingOTS.keyGen κ)).support,
      keys.1.length = κ ∧ keys.1.length < growN κ) ∧
    (∀ OTS : WordSignatureScheme,
      (∀ κ, ∀ keys ∈ (ProbComp.eval (OTS.keyGen κ)).support, keys.1.length < growN κ) →
      (∀ᶠ κ in Filter.atTop,
        ∀ keys ∈ (ProbComp.eval
            (TagPKE.wordKeyGen (wordTagPKE growN growMbar growW growEta growB1 growFCoeffs)
              κ)).support,
          ∀ μ : Bool, ∀ cWord ∈ (ProbComp.eval
            (TagPKE.wordEncrypt (wordTagPKE growN growMbar growW growEta growB1 growFCoeffs)
              OTS (growEncodeVK growN) κ keys.1 μ)).support,
          TagPKE.wordDecrypt (wordTagPKE growN growMbar growW growEta growB1 growFCoeffs)
            OTS (growEncodeVK growN) κ keys.2 cWord = some μ) ∧
      (DecisionLWE growN (fun κ => growMbar κ + 1) growW
          (fun κ => LWE.noiseLaw (growW κ) (growEta κ)) →
        OTS.OneTimeSUFCMA →
        Encryption.INDCCA2
          (TagPKE.wordKeyGen (wordTagPKE growN growMbar growW growEta growB1 growFCoeffs))
          (TagPKE.wordEncrypt (wordTagPKE growN growMbar growW growEta growB1 growFCoeffs)
            OTS (growEncodeVK growN))
          (TagPKE.wordDecrypt (wordTagPKE growN growMbar growW growEta growB1 growFCoeffs)
            OTS (growEncodeVK growN)))) := by
  have h3 := computableInPolyTime_threePowGe
  have hn : ComputableInPolyTime growN encUnary encUnary := by realize_ppt [growN]
  have hw : ComputableInPolyTime growW encUnary encUnary := by realize_ppt [growW]
  have hmbar : ComputableInPolyTime growMbar encUnary encUnary := by
    realize_ppt [growMbar, growW, growN]
  have hη : ComputableInPolyTime growEta encUnary encUnary := by realize_ppt [growEta]
  have hb1 : ComputableInPolyTime growB1 encUnary encUnary := by realize_ppt [growB1]
  have hf : ComputableInPolyTime growFCoeffs encUnary encBits := by realize_ppt [growFCoeffs]
  have hencVK : ComputableInPolyTime
      (fun p : ℕ × List Bool => growEncodeVK growN p.1 p.2) (encProd encUnary encBits) encBits := by
    realize_ppt [growEncodeVK, growN]
  have hdeg : ∀ᶠ κ in Filter.atTop, (growFCoeffs κ).length = growN κ :=
    Filter.Eventually.of_forall growFCoeffs_length
  have hirr : ∀ᶠ κ in Filter.atTop, Irreducible (polyOfBits (growFCoeffs κ)) :=
    Filter.Eventually.of_forall irreducible_polyOfBits_growFCoeffs
  have hSmudge : Negligible (fun κ => (1 : ℝ≥0) / 2 ^ growB1 κ) := negligible_one_div_two_pow
  have hmargin : ∀ᶠ κ in Filter.atTop, 4 * (2 ^ growB1 κ + growMbar κ * growEta κ) < 2 ^ growW κ :=
    eventually_margin_of_smudge hmbar.polynomiallyBounded hη.polynomiallyBounded hSmudge
  have hLHL : ∀ᶠ κ in Filter.atTop, growW κ * growN κ + 2 * κ ≤ growMbar κ :=
    Filter.Eventually.of_forall fun _ => le_rfl
  refine ⟨fun κ => by have := threePowGe_spec κ; unfold growN; omega,
    isEfficient_wordTagPKE hn hmbar hw hη hb1 hf,
    isPPT_wordReduction hn hmbar hw hη hb1 hf isPPT_growProbeSelTagAdv,
    fun hLWE => selTagCCA_of_decisionLWE hn hmbar hw hη hb1 hf hdeg hirr hmargin hLHL hSmudge hLWE,
    fun κ keys hkeys => by
      simp only [concreteGrowingOTS, ProbComp.eval_map, BitString.eval_sampleList,
        PMF.mem_support_map_iff, BitString.mem_support_uniformList_iff] at hkeys
      obtain ⟨w, hwlen, rfl⟩ := hkeys
      have := (threePowGe_spec κ).2.1
      unfold growN
      exact ⟨hwlen, by nlinarith⟩,
    fun OTS hvkLen => ⟨?_, fun hLWE hOTS =>
      indcca2_of_decisionLWE hn hmbar hw hη hb1 hf hdeg hirr hmargin hLHL hSmudge hLWE hOTS
        hencVK (growEncodeVK_injective growN)⟩⟩
  filter_upwards [hmargin] with κ hm
  intro keys hkeys μ cWord hc
  have hmbar_pos : 1 ≤ growMbar κ := by
    have := (threePowGe_spec κ).2.1
    unfold growMbar growW growN
    nlinarith
  have hm_e : 4 * growEta κ < 2 ^ growW κ :=
    calc 4 * growEta κ ≤ 4 * (growMbar κ * growEta κ) :=
          Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ hmbar_pos)
      _ ≤ 4 * (2 ^ growB1 κ + growMbar κ * growEta κ) :=
          Nat.mul_le_mul_left 4 (Nat.le_add_left _ _)
      _ < 2 ^ growW κ := hm
  exact word_cca2_correct_valid (growFCoeffs_length κ) (irreducible_polyOfBits_growFCoeffs κ)
    hm hm_e (fun k hk => isValidTagWord_growEncodeVK (hvkLen κ k hk)) hkeys μ hc

/-- Quasipolynomial-smudging witness strictly outside the old `∀ᶠ κ, κ ≤ b1 κ` restriction:
`qpolyB1 κ = (Nat.log 2 (κ + 2)) ^ 2` satisfies `Negligible (1 / 2 ^ qpolyB1 κ)` and instantiates
`selTagCCA_of_decisionLWE` with quasipolynomial modulus `2 ^ (qpolyB1 κ + 4)`. -/
example :
    ¬ (∀ᶠ κ in Filter.atTop, κ ≤ qpolyB1 κ) ∧
    (DecisionLWE growN (fun κ => qpolyMbar κ + 1) qpolyW
        (fun κ => LWE.noiseLaw (qpolyW κ) (growEta κ)) →
      (wordTagPKE growN qpolyMbar qpolyW growEta qpolyB1 growFCoeffs).SelTagCCA) := by
  have h3 := computableInPolyTime_threePowGe
  have hn : ComputableInPolyTime growN encUnary encUnary := by realize_ppt [growN]
  have hqb1 := computableInPolyTime_qpolyB1
  have hqw : ComputableInPolyTime qpolyW encUnary encUnary := by realize_ppt [qpolyW]
  have hqmbar : ComputableInPolyTime qpolyMbar encUnary encUnary := by
    realize_ppt [qpolyMbar, qpolyW, growN]
  have hη : ComputableInPolyTime growEta encUnary encUnary := by realize_ppt [growEta]
  have hf : ComputableInPolyTime growFCoeffs encUnary encBits := by realize_ppt [growFCoeffs]
  have hqmargin : ∀ᶠ κ in Filter.atTop,
      4 * (2 ^ qpolyB1 κ + qpolyMbar κ * growEta κ) < 2 ^ qpolyW κ :=
    eventually_margin_of_smudge hqmbar.polynomiallyBounded hη.polynomiallyBounded
      negligible_one_div_two_pow_qpolyB1
  exact ⟨not_eventually_le_qpolyB1,
    fun hLWE => selTagCCA_of_decisionLWE hn hqmbar hqw hη hqb1 hf
      (Filter.Eventually.of_forall growFCoeffs_length)
      (Filter.Eventually.of_forall irreducible_polyOfBits_growFCoeffs) hqmargin
      (Filter.Eventually.of_forall fun _ => le_rfl) negligible_one_div_two_pow_qpolyB1 hLWE⟩

/-! ### Toy `n = 2` efficiency, correctness, and boundary checks plus negative falsifications -/

private theorem polyOfBits_true_true :
    polyOfBits [true, true] = (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  simp [polyOfBits, Finset.sum_range_succ]
  ring

private theorem concreteMargin (κ : ℕ) :
    4 * (2 ^ (κ + 4) + (4 * κ + 25) * 1) < 2 ^ (κ + 12) := by
  have hlt : κ < 2 ^ κ := Nat.lt_two_pow_self
  have hpos : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have h1 : 2 ^ (κ + 4) = 16 * 2 ^ κ := by
    rw [pow_add]
    ring
  have h2 : 2 ^ (κ + 12) = 4096 * 2 ^ κ := by
    rw [pow_add]
    ring
  omega

private def probeSelTagAdv : WordSelTagAdversary where
  commit _ := pure ([true, false], [false, true])
  phase1 _ st pk := do
    let r1 ← List.take 1 <$> ProbOracleComp.query ((), Cslib.Encoding.delimit [true, false] ++ pk)
    let r2 ← List.take 1 <$> ProbOracleComp.query ((), Cslib.Encoding.delimit st ++ pk)
    return (r1 ++ r2 ++ pk.take 1)
  phase2 _ st ct := do
    let r ← List.take 1 <$> ProbOracleComp.query ((), Cslib.Encoding.delimit [false, true] ++ ct)
    return (((st.headD false) != (r.headD false)) != (ct.headD false))

private theorem isPPT_probeSelTagAdv : probeSelTagAdv.IsPPT where
  commit := by realize_ppt [probeSelTagAdv]
  phase1 := by
    have := Turing.MultiTapeTM.ComputableInPolyTime.delimit
    realize_ppt [probeSelTagAdv]
  phase2 := by
    have := Turing.MultiTapeTM.ComputableInPolyTime.delimit
    realize_ppt [probeSelTagAdv]

private noncomputable def concreteBitOTS : WordSignatureScheme where
  keyGen _ := (fun b => ([b], [b])) <$> ProbComp.uniform Bool
  sign sk msg := pure (sk ++ msg.take 1)
  verify vk msg sig := sig == vk ++ msg.take 1
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign := by
    intro _ vk sk hkeys msg sig hsig
    simp only [ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hkeys hsig
    obtain ⟨b, -, hpair⟩ := hkeys
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    subst hsig
    simp

/-- Toy `n = 2` efficiency, correctness, and malformed-input boundary witness (not a hardness
witness: `DecisionLWE` at `n = 2, η = 1` and `OneTimeSUFCMA` at 1-bit `vk` are refuted below). -/
example :
    (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true])).IsEfficient ∧
    IsPPT encBool (wordReduction (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
      (fun _ => 1) (fun κ => κ + 4) (fun _ => [true, true]) probeSelTagAdv) ∧
    (∀ keys ∈ (ProbComp.eval (wordKeyGen (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
        0)).support, ∀ μ : Bool,
      ∀ ctWord ∈ (ProbComp.eval (wordEncrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
          (fun _ => 1) (fun κ => κ + 4) (fun _ => [true, true]) 0 keys.1 [true, false] μ)).support,
        wordDecrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
          (fun κ => κ + 4) (fun _ => [true, true]) 0 keys.2 keys.1 [true, false] ctWord =
          some μ) ∧
    (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
        (fun κ => κ + 4) (fun _ => [true, true])).selTagOracle 0 [] [] [true, false]
        ((), Cslib.Encoding.delimit [true, false] ++ [true, true]) () = pure ([], ()) ∧
    wordEncrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true]) 0 [] [false, false] true = pure [] ∧
    wordDecrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true]) 0 [] [] [false, false] [] = none ∧
    wordDecrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true]) 0 [] [] [true] [] = none ∧
    wordDecrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true]) 0 [] [] [true, false] [] = none := by
  have hn : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by realize_ppt
  have hmbar : ComputableInPolyTime (fun κ => 4 * κ + 25) encUnary encUnary := by realize_ppt
  have hw : ComputableInPolyTime (fun κ => κ + 12) encUnary encUnary := by realize_ppt
  have hη : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
  have hb1 : ComputableInPolyTime (fun κ => κ + 4) encUnary encUnary := by realize_ppt
  have hf : ComputableInPolyTime (fun _ : ℕ => [true, true]) encUnary encBits := by realize_ppt
  exact ⟨isEfficient_wordTagPKE hn hmbar hw hη hb1 hf,
    isPPT_wordReduction hn hmbar hw hη hb1 hf isPPT_probeSelTagAdv,
    fun _ hkeys μ _ hct => wordTagPKE_correct_valid rfl
      (polyOfBits_true_true ▸ irreducible_X_sq_add_X_add_one) (concreteMargin 0) (by norm_num)
      hkeys (by decide) μ hct,
    by simp [WordTagPKE.selTagOracle],
    wordEncrypt_of_isValidTagWord_eq_false _ _ _ _ _ _ 0 [] [false, false] true (by decide),
    wordDecrypt_of_isValidTagWord_eq_false _ _ _ _ _ _ 0 [] [] [false, false] [] (by decide),
    wordDecrypt_of_isValidTagWord_eq_false _ _ _ _ _ _ 0 [] [] [true] [] (by decide),
    wordDecrypt_of_length_ne _ _ _ _ _ _ 0 [] [] [true, false] [] (by decide)⟩

private noncomputable def resampleForger (OTS : WordSignatureScheme) : Forger := fun κ _ =>
  ProbOracleComp.sample do
    let keys ← OTS.keyGen κ
    let sig ← OTS.sign keys.2 []
    return ([], sig)

private theorem isOraclePPT_resampleForger (OTS : WordSignatureScheme) :
    IsOraclePPT (encProd encBits encBits) (resampleForger OTS) := by
  have := OTS.keyGen_ppt
  have := OTS.sign_ppt
  realize_ppt [resampleForger]

private theorem not_oneTimeSUFCMA_of_vk_len_one (OTS : WordSignatureScheme)
    (hvk : ∀ κ, ∀ keys ∈ (ProbComp.eval (OTS.keyGen κ)).support, keys.1.length = 1) :
    ¬ OTS.OneTimeSUFCMA := by
  intro hsec
  have hneg := hsec.negligible (resampleForger OTS) (isOraclePPT_resampleForger OTS)
  refine not_negligible_const (c := 1 / 2) (by norm_num) (negligible_of_le hneg fun κ => ?_)
  set P := ProbComp.eval (OTS.keyGen κ)
  set μ : PMF (List Bool) := P.map Prod.fst
  have hgame : ProbComp.eval (OTS.sufOneTimeGame (resampleForger OTS) κ) =
      P.bind fun keys => P.bind fun keys' =>
        (ProbComp.eval (OTS.sign keys'.2 [])).bind fun sig =>
          PMF.pure (OTS.verify keys.1 [] sig) := by
    simp only [P, WordSignatureScheme.sufOneTimeGame, resampleForger, ProbComp.eval_bind,
      ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_sample, pmf_norm,
      List.contains_nil, Bool.not_false, Bool.true_and]
  have hcoll : μ [false] * μ [false] + μ [true] * μ [true] ≤
      (ProbComp.eval (OTS.sufOneTimeGame (resampleForger OTS) κ)) true := by
    have hsq (v : List Bool) : μ v * μ v =
        ∑' keys, ∑' keys', (if v = keys.1 then P keys else 0) *
          (if v = keys'.1 then P keys' else 0) := by
      simp only [μ, PMF.map_apply]
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun keys => ?_
      rw [← ENNReal.tsum_mul_left]
      convert rfl
    rw [hsq [false], hsq [true], ← tsum_add, hgame, PMF.bind_apply]
    refine tsum_le_tsum fun keys => ?_
    rw [← tsum_add, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun keys' => ?_
    by_cases hmatch : keys.1 = keys'.1 ∧ (keys.1 = [false] ∨ keys.1 = [true])
    · by_cases h0 : P keys' = 0
      · simp [h0]
      · have hkeys' : keys' ∈ P.support := (PMF.mem_support_iff _ _).mpr h0
        have hpure : ((ProbComp.eval (OTS.sign keys'.2 [])).bind fun sig =>
            PMF.pure (OTS.verify keys.1 [] sig)) = PMF.pure true :=
          Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun sig hsig => by
            rw [hmatch.1]
            exact congrArg PMF.pure (OTS.verify_sign κ keys'.1 keys'.2 hkeys' [] sig hsig)
        rw [hpure, PMF.pure_apply_self, mul_one]
        rcases hmatch with ⟨heq, hval | hval⟩ <;> simp [← heq, hval]
    · have hz (v : List Bool) (hv : v = [false] ∨ v = [true]) :
          (if v = keys.1 then P keys else 0) * (if v = keys'.1 then P keys' else 0) = 0 := by
        by_cases ha : v = keys.1 <;> by_cases hb : v = keys'.1 <;> simp_all
      simp [hz [false] (Or.inl rfl), hz [true] (Or.inr rfl)]
  have hsum : μ [false] + μ [true] = 1 := by
    rw [← μ.tsum_coe, tsum_eq_sum (s := ({[false], [true]} : Finset (List Bool)))]
    · simp
    · intro v hv
      by_contra hne
      obtain ⟨keys, hkeys, rfl⟩ :=
        (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hne)
      have hlen := hvk κ keys hkeys
      rcases keys with ⟨_ | ⟨b, _ | ⟨_, _⟩⟩, _⟩
      · simp at hlen
      · cases b <;> simp at hv
      · simp at hlen
  have hfin0 : μ [false] ≠ ⊤ := μ.apply_ne_top _
  have hfin1 : μ [true] ≠ ⊤ := μ.apply_ne_top _
  have hsumR : (μ [false]).toReal + (μ [true]).toReal = 1 := by
    rw [← ENNReal.toReal_add hfin0 hfin1, hsum, ENNReal.toReal_one]
  have hto := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hcoll
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hfin0 hfin0) (ENNReal.mul_ne_top hfin1 hfin1),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hto
  exact_mod_cast (show (1 / 2 : ℝ) ≤
      (Game.succProbability (ProbComp.eval (OTS.sufOneTimeGame (resampleForger OTS) κ)) : ℝ) by
    rw [Game.coe_succProbability]
    nlinarith [sq_nonneg ((μ [false]).toReal - (μ [true]).toReal)])

private structure CramerInput where
  q : ℕ
  a00 : ℕ
  a01 : ℕ
  a10 : ℕ
  a11 : ℕ
  a20 : ℕ
  a21 : ℕ
  b0 : ℕ
  b1 : ℕ
  b2 : ℕ

private enc_structure encCramerInput : CramerInput where
  q : encNat, a00 : encNat, a01 : encNat, a10 : encNat, a11 : encNat,
  a20 : encNat, a21 : encNat, b0 : encNat, b1 : encNat, b2 : encNat

private def extractCramerInput (κ : ℕ) (word : List Bool) : CramerInput where
  q := 2 ^ (κ + 12)
  a00 := Cslib.Matrix.binaryEntry 3 (κ + 12) word 0 1
  a01 := Cslib.Matrix.binaryEntry 3 (κ + 12) word 0 2
  a10 := Cslib.Matrix.binaryEntry 3 (κ + 12) word 1 1
  a11 := Cslib.Matrix.binaryEntry 3 (κ + 12) word 1 2
  a20 := Cslib.Matrix.binaryEntry 3 (κ + 12) word 2 1
  a21 := Cslib.Matrix.binaryEntry 3 (κ + 12) word 2 2
  b0 := Cslib.Matrix.binaryEntry 3 (κ + 12) word 0 0
  b1 := Cslib.Matrix.binaryEntry 3 (κ + 12) word 1 0
  b2 := Cslib.Matrix.binaryEntry 3 (κ + 12) word 2 0

private def cramerEqCheck (inp : CramerInput) (c0 c1 c2 : ℕ) : Bool :=
  let x0 := inp.b0 + c0
  let x1 := inp.b1 + c1
  let x2 := inp.b2 + c2
  (inp.a00 * inp.a11 * x2 + inp.a20 * inp.a01 * x1 + inp.a21 * inp.a10 * x0) % inp.q ==
    (inp.a01 * inp.a10 * x2 + inp.a20 * inp.a11 * x0 + inp.a21 * inp.a00 * x1) % inp.q

private def cramerTripleCheck (inp : CramerInput) : Bool :=
  let offs : List ℕ := [0, 1, inp.q - 1]
  offs.any fun c0 => offs.any fun c1 => offs.any fun c2 => cramerEqCheck inp c0 c1 c2

private def cramerLWE2Bool (κ : ℕ) (word : List Bool) : Bool :=
  let inp := extractCramerInput κ word
  ((inp.a00 * inp.a11 + inp.a01 * inp.a10) % 2 == 1) && cramerTripleCheck inp

private def cramerLWE2Dist : Cslib.Crypto.Distinguisher :=
  fun κ word => pure (cramerLWE2Bool κ word)

private theorem isPPT_cramerLWE2Dist : IsPPT encBool cramerLWE2Dist := by
  have hextract : ComputableInPolyTime (fun p : ℕ × List Bool => extractCramerInput p.1 p.2)
      (encProd encUnary encBits) encCramerInput := by
    have := ComputableInPolyTime.binary_two_pow
    realize_ppt [extractCramerInput]
  have heq : ComputableInPolyTime
      (fun p : ((CramerInput × ℕ) × ℕ) × ℕ => cramerEqCheck p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encCramerInput encNat) encNat) encNat) encBool := by
    realize_ppt [cramerEqCheck]
  have hcheck : ComputableInPolyTime (fun inp : CramerInput =>
      ((inp.a00 * inp.a11 + inp.a01 * inp.a10) % 2 == 1) && cramerTripleCheck inp)
      encCramerInput encBool := by
    realize_ppt [cramerTripleCheck]
  exact (hcheck.comp hextract).isPPTOn

private theorem cramerLWE2Bool_of_augmented_gen {m w : ℕ} (hm : 3 ≤ m) (κ : ℕ) (hw : w = κ + 12)
    (M : Matrix (Fin m) (Fin 2) (ZMod (2 ^ w))) (b : Fin m → ZMod (2 ^ w)) :
    cramerLWE2Bool κ (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) = true ↔
      ((M ⟨0, by omega⟩ 0).val * (M ⟨1, by omega⟩ 1).val +
          (M ⟨0, by omega⟩ 1).val * (M ⟨1, by omega⟩ 0).val) % 2 = 1 ∧
        ∃ c0 ∈ ([0, 1, 2 ^ w - 1] : List ℕ),
        ∃ c1 ∈ ([0, 1, 2 ^ w - 1] : List ℕ),
        ∃ c2 ∈ ([0, 1, 2 ^ w - 1] : List ℕ),
          (M ⟨0, by omega⟩ 0 * M ⟨1, by omega⟩ 1 - M ⟨0, by omega⟩ 1 * M ⟨1, by omega⟩ 0) *
              (b ⟨2, by omega⟩ + (c2 : ZMod (2 ^ w))) =
            M ⟨2, by omega⟩ 0 * (M ⟨1, by omega⟩ 1 * (b ⟨0, by omega⟩ + (c0 : ZMod (2 ^ w))) -
              M ⟨0, by omega⟩ 1 * (b ⟨1, by omega⟩ + (c1 : ZMod (2 ^ w)))) +
            M ⟨2, by omega⟩ 1 * (M ⟨0, by omega⟩ 0 * (b ⟨1, by omega⟩ + (c1 : ZMod (2 ^ w))) -
              M ⟨1, by omega⟩ 0 * (b ⟨0, by omega⟩ + (c0 : ZMod (2 ^ w)))) := by
  have hb (i : Fin m) :
      Cslib.Matrix.binaryEntry 3 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) i.val 0 =
        (b i).val := by
    rw [← ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt 3 w _ i.val 0)]
    exact congrArg ZMod.val (LWE.binaryEntry_toBinary_augmentedMatrix_zero M b i)
  have ha (i : Fin m) (j : Fin 2) :
      Cslib.Matrix.binaryEntry 3 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b))
          i.val (j.val + 1) = (M i j).val := by
    rw [← ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt 3 w _ i.val (j.val + 1))]
    exact congrArg ZMod.val (LWE.binaryEntry_toBinary_augmentedMatrix_succ M b i j)
  have hb0 : Cslib.Matrix.binaryEntry 3 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) 0 0 =
      (b ⟨0, by omega⟩).val := hb ⟨0, by omega⟩
  have hb1 : Cslib.Matrix.binaryEntry 3 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) 1 0 =
      (b ⟨1, by omega⟩).val := hb ⟨1, by omega⟩
  have hb2 : Cslib.Matrix.binaryEntry 3 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) 2 0 =
      (b ⟨2, by omega⟩).val := hb ⟨2, by omega⟩
  have ha00 : Cslib.Matrix.binaryEntry 3 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) 0 1 =
      (M ⟨0, by omega⟩ 0).val := ha ⟨0, by omega⟩ 0
  have ha01 : Cslib.Matrix.binaryEntry 3 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) 0 2 =
      (M ⟨0, by omega⟩ 1).val := ha ⟨0, by omega⟩ 1
  have ha10 : Cslib.Matrix.binaryEntry 3 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) 1 1 =
      (M ⟨1, by omega⟩ 0).val := ha ⟨1, by omega⟩ 0
  have ha11 : Cslib.Matrix.binaryEntry 3 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) 1 2 =
      (M ⟨1, by omega⟩ 1).val := ha ⟨1, by omega⟩ 1
  have ha20 : Cslib.Matrix.binaryEntry 3 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) 2 1 =
      (M ⟨2, by omega⟩ 0).val := ha ⟨2, by omega⟩ 0
  have ha21 : Cslib.Matrix.binaryEntry 3 w (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) 2 2 =
      (M ⟨2, by omega⟩ 1).val := ha ⟨2, by omega⟩ 1
  simp only [cramerLWE2Bool, extractCramerInput, cramerTripleCheck, cramerEqCheck, ← hw, hb0, hb1,
    hb2, ha00, ha01, ha10, ha11, ha20, ha21, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  refine and_congr Iff.rfl (exists_congr fun c0 => and_congr Iff.rfl <|
    exists_congr fun c1 => and_congr Iff.rfl <| exists_congr fun c2 => and_congr Iff.rfl ?_)
  rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  constructor <;> intro h <;> linear_combination h

private theorem det_odd_uniform_prob {m w : ℕ} (hm : 2 ≤ m) (hw : 1 ≤ w) :
    ((PMF.uniformOfFintype (Matrix (Fin m) (Fin 2) (ZMod (2 ^ w)))).map
      fun M => decide (((M ⟨0, by omega⟩ 0).val * (M ⟨1, by omega⟩ 1).val +
        (M ⟨0, by omega⟩ 1).val * (M ⟨1, by omega⟩ 0).val) % 2 = 1)) true = 3 / 8 := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hdvd : 2 ∣ 2 ^ w := dvd_pow_self 2 (by omega)
  let f : Matrix (Fin m) (Fin 2) (ZMod (2 ^ w)) →+ (Fin 4 → ZMod 2) :=
    AddMonoidHom.mk' (fun M => ![ZMod.castHom hdvd (ZMod 2) (M i0 0),
      ZMod.castHom hdvd (ZMod 2) (M i0 1), ZMod.castHom hdvd (ZMod 2) (M i1 0),
      ZMod.castHom hdvd (ZMod 2) (M i1 1)]) fun A B => by
      ext k; fin_cases k <;> simp [map_add]
  let S : Finset (Fin 4 → ZMod 2) := Finset.univ.filter fun q => q 0 * q 3 + q 1 * q 2 = 1
  have hpred (M : Matrix (Fin m) (Fin 2) (ZMod (2 ^ w))) :
      (((M i0 0).val * (M i1 1).val + (M i0 1).val * (M i1 0).val) % 2 = 1) ↔ f M ∈ S := by
    have hmod (n : ℕ) : n % 2 = 1 ↔ (n : ZMod 2) = 1 := by
      rw [← Nat.mod_eq_of_lt (by norm_num : 1 < 2), ← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff,
        Nat.cast_one]
    have hc (x : ZMod (2 ^ w)) : ((x.val : ℕ) : ZMod 2) = ZMod.castHom hdvd (ZMod 2) x := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    simp [S, f, hmod, hc]
  have hsurj : Function.Surjective f := by
    intro q
    let M : Matrix (Fin m) (Fin 2) (ZMod (2 ^ w)) := fun i j =>
      if i = i0 ∧ j = 0 then ((q 0).val : ZMod (2 ^ w))
      else if i = i0 ∧ j = 1 then ((q 1).val : ZMod (2 ^ w))
      else if i = i1 ∧ j = 0 then ((q 2).val : ZMod (2 ^ w))
      else if i = i1 ∧ j = 1 then ((q 3).val : ZMod (2 ^ w))
      else 0
    refine ⟨M, ?_⟩
    have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)
    have h01' : (0 : Fin 2) ≠ 1 := by decide
    have h2 : (2 : ℕ) ≤ 2 ^ w := le_self_pow₀ (by norm_num) (by omega)
    have hcast2 (z : ZMod 2) : ((z.cast : ZMod (2 ^ w)).cast : ZMod 2) = z := by
      rw [ZMod.cast_eq_val, ZMod.cast_eq_val,
        ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt _) h2), ZMod.natCast_zmod_val]
    ext k
    fin_cases k <;> simp [f, M, h01.symm, h01', h01'.symm, hcast2]
  set k := (Finset.univ.filter fun M : Matrix (Fin m) (Fin 2) (ZMod (2 ^ w)) => f M = 0).card
  have hk_ne0 : (k : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨0, by simp [f]⟩ : 0 < k).ne'
  have hconst (q : Fin 4 → ZMod 2) : (Finset.univ.filter fun M => f M = q).card = k := by
    obtain ⟨M₀, rfl⟩ := hsurj q
    refine Finset.card_bij (fun M _ => M - M₀) (fun M hM => ?_)
      (fun _ _ _ _ h => sub_left_inj.mp h) (fun K hK => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      rw [map_sub, hM, sub_self]
    · refine ⟨K + M₀, ?_, add_sub_cancel_right K M₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
      rw [map_add, hK, zero_add]
  have hfibSum (T : Finset (Fin 4 → ZMod 2)) :
      (Finset.univ.filter fun M => f M ∈ T).card = T.card * k := by
    have hbi : Finset.univ.filter (fun M => f M ∈ T) =
        T.biUnion fun q => Finset.univ.filter fun M => f M = q := by
      ext M; simp
    rw [hbi, Finset.card_biUnion (fun a _ b _ hab =>
      Finset.disjoint_filter.mpr fun _ _ ha hb => hab (ha.symm.trans hb)),
      Finset.sum_congr rfl fun q _ => hconst q, Finset.sum_const, smul_eq_mul]
  have hS : S.card = 6 := by decide
  have htot : Fintype.card (Matrix (Fin m) (Fin 2) (ZMod (2 ^ w))) = 16 * k := by
    simpa [show (Finset.univ : Finset (Fin 4 → ZMod 2)).card = 16 by decide] using
      hfibSum Finset.univ
  have hgood : (Finset.univ.filter fun M : Matrix (Fin m) (Fin 2) (ZMod (2 ^ w)) =>
      ((M i0 0).val * (M i1 1).val + (M i0 1).val * (M i1 0).val) % 2 = 1).card = 6 * k := by
    simpa [← hpred, hS] using hfibSum S
  rw [PMF.map_apply, tsum_fintype]
  trans ((6 * k : ℕ) : ℝ≥0∞) * ((16 * k : ℕ) : ℝ≥0∞)⁻¹
  · rw [← hgood, ← htot, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases h : ((M i0 0).val * (M i1 1).val + (M i0 1).val * (M i1 0).val) % 2 = 1 <;>
      simp [h, PMF.uniformOfFintype_apply, i0, i1]
  · push_cast
    rw [show (16 : ℝ≥0∞) = 2 * 8 by norm_num, show (6 : ℝ≥0∞) = 3 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    calc (3 * 2 * (k : ℝ≥0∞)) * ((2 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)⁻¹)
        = 3 * (2 * (2 : ℝ≥0∞)⁻¹) * ((k : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹) * (8 : ℝ≥0∞)⁻¹ := by ring
      _ = 3 / 8 := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
            ENNReal.mul_inv_cancel hk_ne0 (ENNReal.natCast_ne_top _),
            mul_one, mul_one, ENNReal.div_eq_inv_mul, mul_comm]

private theorem cramer_random_card_le {m w : ℕ} (hm : 3 ≤ m) (κ : ℕ) (hwκ : w = κ + 12)
    (M : Matrix (Fin m) (Fin 2) (ZMod (2 ^ w))) :
    (Finset.univ.filter fun b : Fin m → ZMod (2 ^ w) =>
      cramerLWE2Bool κ (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) = true).card ≤
      27 * (2 ^ w) ^ (m - 1) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  by_cases hodd : ((M i0 0).val * (M i1 1).val + (M i0 1).val * (M i1 0).val) % 2 = 1
  · set Δ : ZMod (2 ^ w) := M i0 0 * M i1 1 - M i0 1 * M i1 0
    have hunit : IsUnit Δ := by
      rw [← ZMod.natCast_zmod_val Δ, ZMod.isUnit_iff_coprime]
      have hmod (n : ℕ) : n % 2 = 1 ↔ (n : ZMod 2) = 1 := by
        rw [← Nat.mod_eq_of_lt (by norm_num : 1 < 2), ← Nat.ModEq,
          ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
      have hc (x : ZMod (2 ^ w)) :
          ((x.val : ℕ) : ZMod 2) = ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) x := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      have hΔodd : Δ.val % 2 = 1 := by
        rw [hmod, hc Δ, map_sub, map_mul, map_mul, sub_eq_add_neg, CharTwo.neg_eq, ← hc, ← hc,
          ← hc, ← hc, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← hmod]
        exact hodd
      exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hΔodd)).symm.pow_right w
    obtain ⟨u, hu⟩ := hunit
    let offs : Fin 3 → ZMod (2 ^ w) := ![0, 1, ((2 ^ w - 1 : ℕ) : ZMod (2 ^ w))]
    let sol (bRest : {i : Fin m // i ≠ i2} → ZMod (2 ^ w)) (c : Fin 3 → Fin 3) :
        Fin m → ZMod (2 ^ w) :=
      let b0 := bRest ⟨i0, Fin.ne_of_val_ne (show (0 : ℕ) ≠ 2 by decide)⟩
      let b1 := bRest ⟨i1, Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by decide)⟩
      let rhs := M i2 0 * (M i1 1 * (b0 + offs (c 0)) - M i0 1 * (b1 + offs (c 1))) +
        M i2 1 * (M i0 0 * (b1 + offs (c 1)) - M i1 0 * (b0 + offs (c 0)))
      fun i => if hi : i = i2 then ↑u⁻¹ * rhs - offs (c 2) else bRest ⟨i, hi⟩
    have hsub : (Finset.univ.filter fun b : Fin m → ZMod (2 ^ w) =>
        cramerLWE2Bool κ (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) = true) ⊆
        Finset.univ.image (fun p : ({i : Fin m // i ≠ i2} → ZMod (2 ^ w)) × (Fin 3 → Fin 3) =>
          sol p.1 p.2) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        cramerLWE2Bool_of_augmented_gen hm κ hwκ] at hb
      obtain ⟨-, c0, hc0, c1, hc1, c2, hc2, heq⟩ := hb
      have hmem (c : ℕ) (hc : c ∈ ([0, 1, 2 ^ w - 1] : List ℕ)) :
          ∃ k : Fin 3, offs k = (c : ZMod (2 ^ w)) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact ⟨0, by simp [offs]⟩
        · exact ⟨1, by simp [offs]⟩
        · exact ⟨2, by simp [offs]⟩
      obtain ⟨k0, hk0⟩ := hmem c0 hc0
      obtain ⟨k1, hk1⟩ := hmem c1 hc1
      obtain ⟨k2, hk2⟩ := hmem c2 hc2
      refine Finset.mem_image.mpr ⟨(fun i => b i.val, ![k0, k1, k2]), Finset.mem_univ _, ?_⟩
      ext i
      dsimp only [sol]
      split_ifs with hi
      · subst hi
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk0, hk1, hk2]
        have hmul : (↑u : ZMod (2 ^ w)) * (b i2 + (c2 : ZMod (2 ^ w))) =
            M i2 0 * (M i1 1 * (b i0 + (c0 : ZMod (2 ^ w))) -
              M i0 1 * (b i1 + (c1 : ZMod (2 ^ w)))) +
            M i2 1 * (M i0 0 * (b i1 + (c1 : ZMod (2 ^ w))) -
              M i1 0 * (b i0 + (c0 : ZMod (2 ^ w)))) := by
          simpa [hu, Δ, i0, i1, i2] using heq
        rw [← hmul, ← mul_assoc, Units.inv_mul, one_mul, add_sub_cancel_right]
      · rfl
    calc _ ≤ (Finset.univ.image fun p : ({i : Fin m // i ≠ i2} → ZMod (2 ^ w)) ×
          (Fin 3 → Fin 3) => sol p.1 p.2).card := Finset.card_le_card hsub
      _ ≤ Fintype.card (({i : Fin m // i ≠ i2} → ZMod (2 ^ w)) × (Fin 3 → Fin 3)) :=
          Finset.card_image_le
      _ = 27 * (2 ^ w) ^ (m - 1) := by
          simp [Fintype.card_prod, ZMod.card, Fintype.card_subtype_compl, mul_comm]
  · have hempty : (Finset.univ.filter fun b : Fin m → ZMod (2 ^ w) =>
        cramerLWE2Bool κ (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) = true) = ∅ := by
      ext b
      simp [cramerLWE2Bool_of_augmented_gen hm κ hwκ, show ¬((M ⟨0, by omega⟩ 0).val *
        (M ⟨1, by omega⟩ 1).val + (M ⟨0, by omega⟩ 1).val * (M ⟨1, by omega⟩ 0).val) % 2 = 1 from
        hodd]
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

private theorem cramer_real_prob_ge {m w : ℕ} (hm : 3 ≤ m) (hw : 1 ≤ w) (κ : ℕ) (hwκ : w = κ + 12) :
    (3 / 8 : ℝ≥0∞) ≤
      ((PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ w))).bind fun s =>
        (PMF.pi fun _ : Fin m => LWE.noiseLaw w 1).bind fun e =>
          (PMF.uniformOfFintype (Matrix (Fin m) (Fin 2) (ZMod (2 ^ w)))).bind fun M =>
            PMF.pure (cramerLWE2Bool κ
              (Cslib.Matrix.toBinary (LWE.augmentedMatrix M (M *ᵥ s + e))))) true := by
  have hdet : ∀ (s : Fin 2 → ZMod (2 ^ w)) (M : Matrix (Fin m) (Fin 2) (ZMod (2 ^ w)))
      (e : Fin m → ZMod (2 ^ w)),
      e ∈ (PMF.pi fun _ : Fin m => LWE.noiseLaw w 1).support →
      ((M ⟨0, by omega⟩ 0).val * (M ⟨1, by omega⟩ 1).val +
        (M ⟨0, by omega⟩ 1).val * (M ⟨1, by omega⟩ 0).val) % 2 = 1 →
      cramerLWE2Bool κ (Cslib.Matrix.toBinary (LWE.augmentedMatrix M (M *ᵥ s + e))) = true := by
    intro s M e he hodd
    rw [cramerLWE2Bool_of_augmented_gen hm κ hwκ]
    have hcoord (i : Fin m) : ∃ c ∈ ([0, 1, 2 ^ w - 1] : List ℕ), (c : ZMod (2 ^ w)) = -e i := by
      have hei := (PMF.mem_support_pi_iff _ _).mp he i
      simp only [LWE.noiseLaw, PMF.mem_support_map_iff,
        ProbComp.mem_support_sampleCenteredBinomial_iff] at hei
      obtain ⟨z, hz, hez⟩ := hei
      rw [← hez]
      have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact ⟨1, by simp, by simp⟩
      · exact ⟨0, by simp, by simp⟩
      · refine ⟨2 ^ w - 1, by simp, ?_⟩
        rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ w), ZMod.natCast_self, zero_sub,
          Nat.cast_one, Int.cast_one]
    obtain ⟨c0, hc0, he0⟩ := hcoord ⟨0, by omega⟩
    obtain ⟨c1, hc1, he1⟩ := hcoord ⟨1, by omega⟩
    obtain ⟨c2, hc2, he2⟩ := hcoord ⟨2, by omega⟩
    refine ⟨hodd, c0, hc0, c1, hc1, c2, hc2, ?_⟩
    simp only [Pi.add_apply, he0, he1, he2, add_neg_cancel_right, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  have hsw : ((PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ w))).bind fun s =>
      (PMF.pi fun _ : Fin m => LWE.noiseLaw w 1).bind fun e =>
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin 2) (ZMod (2 ^ w)))).bind fun M =>
          PMF.pure (cramerLWE2Bool κ
            (Cslib.Matrix.toBinary (LWE.augmentedMatrix M (M *ᵥ s + e))))) true =
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin 2) (ZMod (2 ^ w)))).bind fun M =>
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ w))).bind fun s =>
          (PMF.pi fun _ : Fin m => LWE.noiseLaw w 1).bind fun e =>
            PMF.pure (cramerLWE2Bool κ
              (Cslib.Matrix.toBinary (LWE.augmentedMatrix M (M *ᵥ s + e))))) true := by
    congr 1; pmf_swap
  rw [hsw, ← det_odd_uniform_prob (m := m) (w := w) (by omega) hw, PMF.map_apply, PMF.bind_apply]
  refine tsum_le_tsum fun M => ?_
  by_cases hodd : ((M ⟨0, by omega⟩ 0).val * (M ⟨1, by omega⟩ 1).val +
      (M ⟨0, by omega⟩ 1).val * (M ⟨1, by omega⟩ 0).val) % 2 = 1
  · have hall : ((PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ w))).bind fun s =>
        (PMF.pi fun _ : Fin m => LWE.noiseLaw w 1).bind fun e =>
          PMF.pure (cramerLWE2Bool κ
            (Cslib.Matrix.toBinary (LWE.augmentedMatrix M (M *ᵥ s + e))))) = PMF.pure true :=
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
        Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he =>
          congrArg PMF.pure (hdet s M e he hodd)
    simp [hodd, hall]
  · simp [hodd]

private theorem cramer_rand_prob_le {m w : ℕ} (hm : 3 ≤ m) (κ : ℕ) (hwκ : w = κ + 12) :
    ((PMF.uniformOfFintype (Matrix (Fin m) (Fin 2) (ZMod (2 ^ w)))).bind fun M =>
      (PMF.uniformOfFintype (Fin m → ZMod (2 ^ w))).bind fun b =>
        PMF.pure (cramerLWE2Bool κ (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)))) true ≤
      (27 : ℝ≥0∞) / 2 ^ w := by
  rw [PMF.bind_apply]
  calc _ ≤ ∑' M : Matrix (Fin m) (Fin 2) (ZMod (2 ^ w)),
          (PMF.uniformOfFintype _) M * ((27 : ℝ≥0∞) / 2 ^ w) := by
        refine tsum_le_tsum fun M => mul_le_mul_right ?_ _
        rw [PMF.bind_apply, tsum_fintype]
        have hcard := cramer_random_card_le hm κ hwκ M
        have hsum_eq : ∑ b : Fin m → ZMod (2 ^ w),
            (PMF.uniformOfFintype (Fin m → ZMod (2 ^ w))) b *
              (PMF.pure (cramerLWE2Bool κ
                (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)))) true =
            ((Finset.univ.filter fun b : Fin m → ZMod (2 ^ w) =>
              cramerLWE2Bool κ (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) = true).card :
              ℝ≥0∞) * (Fintype.card (Fin m → ZMod (2 ^ w)) : ℝ≥0∞)⁻¹ := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : cramerLWE2Bool κ
              (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) = true <;>
            simp [hb, PMF.uniformOfFintype_apply]
        rw [hsum_eq, show Fintype.card (Fin m → ZMod (2 ^ w)) = 2 ^ w * (2 ^ w) ^ (m - 1) by
          rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_succ',
            Nat.sub_add_cancel (by omega : 1 ≤ m)]]
        calc _ ≤ ((27 * (2 ^ w) ^ (m - 1) : ℕ) : ℝ≥0∞) *
              ((2 ^ w * (2 ^ w) ^ (m - 1) : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
          _ = (27 : ℝ≥0∞) / 2 ^ w := by
              push_cast
              rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
                mul_comm ((2 : ℝ≥0∞) ^ w)⁻¹, ← mul_assoc, mul_assoc (27 : ℝ≥0∞),
                ENNReal.mul_inv_cancel (by positivity) (by finiteness), mul_one,
                ENNReal.div_eq_inv_mul, mul_comm]
    _ = (27 : ℝ≥0∞) / 2 ^ w := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem not_decisionLWE_n2_schedule :
    ¬ DecisionLWE (fun _ => 2) (fun κ => (4 * κ + 25) + 1) (fun κ => κ + 12)
      (fun κ => LWE.noiseLaw (κ + 12) 1) := by
  intro hLWE
  have hneg := hLWE.encoded cramerLWE2Dist isPPT_cramerLWE2Dist
  refine not_negligible_const (c := 1 / 4) (by norm_num) (negligible_of_le hneg fun κ => ?_)
  set gReal := distinguishingGame
    (LWE.realEnsemble (fun _ => 2) (fun k => (4 * k + 25) + 1) (fun k => k + 12)
      (fun k => LWE.noiseLaw (k + 12) 1) κ) (cramerLWE2Dist κ)
  set gRand := distinguishingGame
    (LWE.uniformEnsemble (fun _ => 2) (fun k => (4 * k + 25) + 1) (fun k => k + 12) κ)
    (cramerLWE2Dist κ)
  have hreal : (3 / 8 : ℝ≥0∞) ≤ gReal true := by
    dsimp only [gReal]
    rw [LWE.distinguishingGame_realEnsemble, LWE.realGame]
    simp only [LWE.eval_realExperiment, LWE.Distinguisher.ofWords, cramerLWE2Dist, pmf_norm]
    exact cramer_real_prob_ge (m := (4 * κ + 25) + 1) (w := κ + 12) (by omega) (by omega) κ rfl
  have hrand : gRand true ≤ (27 : ℝ≥0∞) / 2 ^ (κ + 12) := by
    dsimp only [gRand]
    rw [LWE.distinguishingGame_uniformEnsemble, LWE.randomGame]
    simp only [LWE.eval_randomExperiment, LWE.Distinguisher.ofWords, cramerLWE2Dist, pmf_norm]
    exact cramer_rand_prob_le (m := (4 * κ + 25) + 1) (w := κ + 12) (by omega) κ rfl
  have hrealR : (3 / 8 : ℝ) ≤ (Game.succProbability gReal : ℝ) := by
    rw [Game.coe_succProbability]
    simpa [ENNReal.toReal_div] using ENNReal.toReal_mono (PMF.apply_ne_top _ _) hreal
  have hrandR : (Game.succProbability gRand : ℝ) ≤ 27 / 4096 := by
    rw [Game.coe_succProbability]
    have h4096 : (27 : ℝ≥0∞) / 2 ^ (κ + 12) ≤ (27 : ℝ≥0∞) / 4096 :=
      ENNReal.div_le_div_left
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 12 ≤ κ + 12)) _
    simpa [ENNReal.toReal_div] using
      ENNReal.toReal_mono (ENNReal.div_ne_top (by norm_num) (by norm_num)) (hrand.trans h4096)
  have hadv : (1 / 4 : ℝ) ≤ (Game.advantage gReal gRand : ℝ) := by
    rw [Game.coe_advantage]
    calc (1 / 4 : ℝ) ≤ (Game.succProbability gReal : ℝ) - (Game.succProbability gRand : ℝ) := by
          linarith
      _ ≤ |(Game.succProbability gReal : ℝ) - (Game.succProbability gRand : ℝ)| := le_abs_self _
  exact_mod_cast hadv

/-- Negative falsification witnesses for the retired toy `n = 2` / 1-bit-`vk` hardness claims:
1. No `WordSignatureScheme` whose verification keys always have length `1` can satisfy
   `OneTimeSUFCMA` (and in particular `¬ concreteBitOTS.OneTimeSUFCMA`).
2. `DecisionLWE` fails unconditionally at constant dimension `n = 2`, `m = 4 * κ + 26`,
   `w = κ + 12`, `η = 1` via the uniform strict-PPT 27-trial Cramer distinguisher. -/
example :
    (∀ OTS : WordSignatureScheme,
      (∀ κ, ∀ keys ∈ (ProbComp.eval (OTS.keyGen κ)).support, keys.1.length = 1) →
      ¬ OTS.OneTimeSUFCMA) ∧
    ¬ concreteBitOTS.OneTimeSUFCMA ∧
    ¬ DecisionLWE (fun _ => 2) (fun κ => (4 * κ + 25) + 1) (fun κ => κ + 12)
      (fun κ => LWE.noiseLaw (κ + 12) 1) :=
  ⟨not_oneTimeSUFCMA_of_vk_len_one,
    not_oneTimeSUFCMA_of_vk_len_one concreteBitOTS fun _ keys hkeys => by
      simp only [concreteBitOTS, ProbComp.eval_map, ProbComp.eval_uniform,
        PMF.mem_support_map_iff] at hkeys
      obtain ⟨b, -, rfl⟩ := hkeys
      rfl,
    not_decisionLWE_n2_schedule⟩

/-- Concrete trapdoor regularity packaging checks: `lhlBound 2 42 14 = 7 / 64 < 1`,
`trapdoorPublicWord` length/uniformity, unbounded/finite-control `Game.IndistinguishableWithin`
bounds, and asymptotic uniform strict-PPT `ComputationallyIndistinguishable` recovery. -/
example (A : Matrix (Fin 2) (Fin 42 ⊕ (Fin 2 × Fin 14)) (ZMod (2 ^ 14))) :
    (lhlBound 2 42 14 = 7 / 64 ∧ (lhlBound 2 42 14 : ℝ≥0) < 1) ∧
    (trapdoorPublicWord A).length = 1960 ∧
    (PMF.uniformOfFintype
        (Matrix (Fin 2) (Fin 42 ⊕ (Fin 2 × Fin 14)) (ZMod (2 ^ 14)))).map
        trapdoorPublicWord = BitString.uniformList 1960 ∧
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, (Matrix (Fin 2) (Fin (4 * κ + 25)) (ZMod (2 ^ (κ + 12))) ×
            Matrix (Fin 2) (Fin 2 × Fin (κ + 12)) (ZMod (2 ^ (κ + 12)))) → Game) κ =>
        (mulTrapdoorLaw 2 (4 * κ + 25) (κ + 12)
          (sampleBinaryTrapdoor (4 * κ + 25) 2 (κ + 12))).bind (D κ))
      (fun D κ => (PMF.uniformOfFintype _).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => lhlBound 2 (4 * κ + 25) (κ + 12)) ∧
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, (Matrix (Fin 2) (Fin (4 * κ + 25)) (ZMod (2 ^ (κ + 12))) ×
            Matrix (Fin 2) (Fin 2 × Fin (κ + 12)) (ZMod (2 ^ (κ + 12)))) → Game) κ =>
        (mulTrapdoorLaw 2 (4 * κ + 25) (κ + 12)
          (sampleTrapdoorMatrix (4 * κ + 25) 2 (κ + 12) 1)).bind (D κ))
      (fun D κ => (PMF.uniformOfFintype _).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => lhlBound 2 (4 * κ + 25) (κ + 12)) ∧
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, Matrix (Fin 2) (Fin (4 * κ + 25) ⊕ (Fin 2 × Fin (κ + 12)))
            (ZMod (2 ^ (κ + 12))) → Game) κ =>
        ((ProbComp.eval (genTrap 2 (4 * κ + 25) (κ + 12) 1 1)).map Prod.fst).bind (D κ))
      (fun D κ => (ProbComp.eval (genTrapIdeal 2 (4 * κ + 25) (κ + 12) 1)).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => lhlBound 2 (4 * κ + 25) (κ + 12)) ∧
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame
          (mulTrapdoorWordLaw 2 (4 * κ + 25) (κ + 12)
            (sampleBinaryTrapdoor (4 * κ + 25) 2 (κ + 12))) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (2 * ((4 * κ + 25) + 2 * (κ + 12)) * (κ + 12)))
          (D κ))
      WithinDistinguisherControl (fun κ _ => lhlBound 2 (4 * κ + 25) (κ + 12)) ∧
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame
          (mulTrapdoorWordLaw 2 (4 * κ + 25) (κ + 12)
            (sampleTrapdoorMatrix (4 * κ + 25) 2 (κ + 12) 1)) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (2 * ((4 * κ + 25) + 2 * (κ + 12)) * (κ + 12)))
          (D κ))
      WithinDistinguisherControl (fun κ _ => lhlBound 2 (4 * κ + 25) (κ + 12)) ∧
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (genTrapPublicWordLaw 2 (4 * κ + 25) (κ + 12) 1 1) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (2 * ((4 * κ + 25) + 2 * (κ + 12)) * (κ + 12)))
          (D κ))
      WithinDistinguisherControl (fun κ _ => lhlBound 2 (4 * κ + 25) (κ + 12)) ∧
    ComputationallyIndistinguishable
      (fun κ =>
        mulTrapdoorWordLaw 2 (4 * κ + 25) (κ + 12)
          (sampleBinaryTrapdoor (4 * κ + 25) 2 (κ + 12)))
      (fun κ => BitString.uniformList (2 * ((4 * κ + 25) + 2 * (κ + 12)) * (κ + 12))) ∧
    ComputationallyIndistinguishable
      (fun κ =>
        mulTrapdoorWordLaw 2 (4 * κ + 25) (κ + 12)
          (sampleTrapdoorMatrix (4 * κ + 25) 2 (κ + 12) 1))
      (fun κ => BitString.uniformList (2 * ((4 * κ + 25) + 2 * (κ + 12)) * (κ + 12))) ∧
    ComputationallyIndistinguishable
      (fun κ => genTrapPublicWordLaw 2 (4 * κ + 25) (κ + 12) 1 1)
      (fun κ => BitString.uniformList (2 * ((4 * κ + 25) + 2 * (κ + 12)) * (κ + 12))) := by
  have hcount : PolynomiallyBounded (fun κ => 2 * (κ + 12)) :=
    ⟨2, Filter.eventually_atTop.mpr ⟨24, fun κ hκ => by nlinarith⟩⟩
  have hmargin : ∀ᶠ κ in Filter.atTop, (κ + 12) * 2 + 2 * κ ≤ 4 * κ + 25 :=
    Filter.Eventually.of_forall fun κ => by omega
  have hη : ∀ᶠ (_ : ℕ) in Filter.atTop, 1 ≤ 1 := Filter.Eventually.of_forall fun _ => le_rfl
  refine ⟨⟨NNReal.coe_injective (by simpa using lhlBound_2_42_14),
      NNReal.coe_lt_coe.mp (by rw [lhlBound_2_42_14]; norm_num)⟩,
    by rw [length_trapdoorPublicWord A],
    by simpa using map_trapdoorPublicWord_uniform 2 42 14,
    indistinguishableWithin_mulBinaryTrapdoor (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12),
    indistinguishableWithin_mulSampleTrapdoorMatrix (fun _ => 2) (fun κ => 4 * κ + 25)
      (fun κ => κ + 12) (fun _ => 1) (fun _ => le_rfl),
    indistinguishableWithin_genTrap (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
      (fun _ => 1) (fun _ => 1) (fun _ => le_rfl),
    indistinguishableWithin_mulBinaryTrapdoorWord_control (fun _ => 2) (fun κ => 4 * κ + 25)
      (fun κ => κ + 12),
    indistinguishableWithin_mulSampleTrapdoorWord_control (fun _ => 2) (fun κ => 4 * κ + 25)
      (fun κ => κ + 12) (fun _ => 1) (fun _ => le_rfl),
    indistinguishableWithin_genTrapWord_control (fun _ => 2) (fun κ => 4 * κ + 25)
      (fun κ => κ + 12) (fun _ => 1) (fun _ => 1) (fun _ => le_rfl),
    computationallyIndistinguishable_mulBinaryTrapdoorWord hcount hmargin,
    computationallyIndistinguishable_mulSampleTrapdoorWord hcount hmargin hη,
    computationallyIndistinguishable_genTrapWord (fun _ => 1) hcount hmargin hη⟩

/-- Concrete lower-bound and boundary refutation witnesses for trapdoor regularity: zero-noise
right-block collapse (`15 / 16` and `3 / 4` even under `w * n + 2 * κ ≤ mbar`), parameterized
column-range deficiency (`1 / 2` and `5 / 8`), and uniform strict-PPT `(n, mbar) = (1, 1)`
refutations (`1 / 2` binary, `1 / 4` and `5 / 8` centered binomial). -/
example :
    ((15 / 16 : ℝ≥0) ≤
        Game.advantage
          (((ProbComp.eval (genTrap 1 1 2 0 1)).map Prod.fst).bind (genTrapRightBlockDist 1 1 2 1))
          ((ProbComp.eval (genTrapIdeal 1 1 2 1)).bind (genTrapRightBlockDist 1 1 2 1))) ∧
    ¬ Game.IndistinguishableWithin
        (fun (D : ∀ _ : ℕ, Matrix (Fin 1) (Fin 1 ⊕ (Fin 1 × Fin 2)) (ZMod (2 ^ 2)) → Game) k =>
          ((ProbComp.eval (genTrap 1 1 2 0 1)).map Prod.fst).bind (D k))
        (fun D k => (ProbComp.eval (genTrapIdeal 1 1 2 1)).bind (D k))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 7 / 8) ∧
    IsPPT encBool (genTrapTagOneWordDist (fun _ => 2)) ∧
    ((3 / 4 : ℝ≥0) ≤
        Game.advantage
          (distinguishingGame (genTrapPublicWordLaw 1 4 2 0 1)
            (genTrapTagOneWordDist (fun _ => 2) 0))
          (distinguishingGame (BitString.uniformList (1 * (4 + 1 * 2) * 2))
            (genTrapTagOneWordDist (fun _ => 2) 0))) ∧
    (∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ ε : ℕ → ControlTime.ControlProfile → ℝ≥0, ε 0 B ≤ 1 / 2 →
        ¬ Game.IndistinguishableWithin
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (genTrapPublicWordLaw 1 (2 * k + 4) 2 0 1) (D k))
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (BitString.uniformList (1 * ((2 * k + 4) + 1 * 2) * 2)) (D k))
            WithinDistinguisherControl ε) ∧
    ¬ ComputationallyIndistinguishable
        (fun κ => genTrapPublicWordLaw 1 (2 * κ + 4) 2 0 1)
        (fun κ => BitString.uniformList (1 * ((2 * κ + 4) + 1 * 2) * 2)) ∧
    ((1 / 2 : ℝ≥0) ≤
        Game.advantage
          ((mulTrapdoorLaw 1 1 2 (sampleBinaryTrapdoor 1 1 2)).bind
            (binaryTrapdoorRangeDist 1 1 2 Nat.one_pos (by decide)))
          ((PMF.uniformOfFintype _).bind
            (binaryTrapdoorRangeDist 1 1 2 Nat.one_pos (by decide)))) ∧
    ¬ Game.IndistinguishableWithin
        (fun (D : ∀ _ : ℕ, (Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)) ×
              Matrix (Fin 1) (Fin 1 × Fin 2) (ZMod (2 ^ 2))) → Game) k =>
          (mulTrapdoorLaw 1 1 2 (sampleBinaryTrapdoor 1 1 2)).bind (D k))
        (fun D k => (PMF.uniformOfFintype _).bind (D k))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 4) ∧
    ((5 / 8 : ℝ≥0) ≤
        Game.advantage
          (((ProbComp.eval (genTrap 1 1 3 1 1)).map Prod.fst).bind
            (genTrapRangeDist 1 1 3 1 Nat.one_pos (by decide) 1))
          ((ProbComp.eval (genTrapIdeal 1 1 3 1)).bind
            (genTrapRangeDist 1 1 3 1 Nat.one_pos (by decide) 1))) ∧
    ¬ Game.IndistinguishableWithin
        (fun (D : ∀ _ : ℕ, Matrix (Fin 1) (Fin 1 ⊕ (Fin 1 × Fin 3)) (ZMod (2 ^ 3)) → Game) k =>
          ((ProbComp.eval (genTrap 1 1 3 1 1)).map Prod.fst).bind (D k))
        (fun D k => (ProbComp.eval (genTrapIdeal 1 1 3 1)).bind (D k))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 2) ∧
    IsPPT encBool binaryTrapdoorFixedRangeDist ∧
    ((1 / 2 : ℝ≥0) ≤
        Game.advantage
          (distinguishingGame (mulTrapdoorWordLaw 1 1 2 (sampleBinaryTrapdoor 1 1 2))
            (binaryTrapdoorFixedRangeDist 0))
          (distinguishingGame (BitString.uniformList (1 * (1 + 1 * 2) * 2))
            (binaryTrapdoorFixedRangeDist 0))) ∧
    (∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ ε : ℕ → ControlTime.ControlProfile → ℝ≥0, ε 0 B ≤ 1 / 4 →
        ¬ Game.IndistinguishableWithin
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (mulTrapdoorWordLaw 1 1 2 (sampleBinaryTrapdoor 1 1 2)) (D k))
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (BitString.uniformList (1 * (1 + 1 * 2) * 2)) (D k))
            WithinDistinguisherControl ε) ∧
    ¬ ComputationallyIndistinguishable
        (fun _ => mulTrapdoorWordLaw 1 1 2 (sampleBinaryTrapdoor 1 1 2))
        (fun _ => BitString.uniformList (1 * (1 + 1 * 2) * 2)) ∧
    IsPPT encBool genTrapFixedRangeDist ∧
    ((1 / 4 : ℝ≥0) ≤
        Game.advantage
          (distinguishingGame (genTrapPublicWordLaw 1 1 2 1 1)
            (genTrapFixedRangeDist 0))
          (distinguishingGame (BitString.uniformList (1 * (1 + 1 * 2) * 2))
            (genTrapFixedRangeDist 0))) ∧
    ((5 / 8 : ℝ≥0) ≤
        Game.advantage
          (distinguishingGame (genTrapPublicWordLaw 1 1 3 1 1)
            (genTrapFixedRangeDist 0))
          (distinguishingGame (BitString.uniformList (1 * (1 + 1 * 3) * 3))
            (genTrapFixedRangeDist 0))) ∧
    (∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ ε : ℕ → ControlTime.ControlProfile → ℝ≥0, ε 0 B ≤ 1 / 8 →
        ¬ Game.IndistinguishableWithin
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (genTrapPublicWordLaw 1 1 2 1 1) (D k))
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (BitString.uniformList (1 * (1 + 1 * 2) * 2)) (D k))
            WithinDistinguisherControl ε) ∧
    ¬ ComputationallyIndistinguishable
        (fun _ => genTrapPublicWordLaw 1 1 2 1 1)
        (fun _ => BitString.uniformList (1 * (1 + 1 * 2) * 2)) := by
  have h2 : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by realize_ppt
  obtain ⟨B0, hB0poly, hB0⟩ := exists_controlProfile_not_genTrap_controlWithin_of_zero h2
  obtain ⟨B1, hB1poly, hB1⟩ := exists_controlProfile_not_binaryTrapdoor_controlWithin_oneCol
  obtain ⟨B2, hB2poly, hB2⟩ := exists_controlProfile_not_genTrap_controlWithin_oneCol
  have hsub {a b c : ℝ≥0} (hb : (b : ℝ) ≤ a) (heq : (a : ℝ) - b = c) : c = a - b :=
    Eq.symm (NNReal.coe_injective (by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp hb)]
      exact heq))
  have hlt {a b c : ℝ≥0} (hb : (b : ℝ) ≤ a) (hclt : (c : ℝ) < a - b) : c < a - b :=
    NNReal.coe_lt_coe.mp (by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp hb)]
      exact hclt)
  refine ⟨?_, ?_, isPPT_genTrapTagOneWordDist h2, ?_,
    ⟨B0, hB0poly, fun ε hε =>
      hB0 0 (le_refl 1) (Or.inl rfl) (lt_of_le_of_lt hε (hlt (by norm_num) (by norm_num)))⟩,
    not_computationallyIndistinguishable_genTrapWord_of_zero
      (Filter.Eventually.of_forall fun _ => ⟨le_rfl, by decide, Or.inl rfl⟩).frequently,
    ?_, ?_, ?_, ?_,
    isPPT_binaryTrapdoorFixedRangeDist, ?_,
    ⟨B1, hB1poly, fun ε hε => hB1 0 (lt_of_le_of_lt hε (hlt (by norm_num) (by norm_num)))⟩,
    not_computationallyIndistinguishable_binaryTrapdoorWord_oneCol
      (Filter.Eventually.of_forall fun _ => le_rfl).frequently,
    isPPT_genTrapFixedRangeDist, ?_, ?_,
    ⟨B2, hB2poly, fun ε hε => hB2 0 (lt_of_le_of_lt hε (hlt (by norm_num) (by norm_num)))⟩,
    not_computationallyIndistinguishable_genTrapWord_oneCol
      (Filter.Eventually.of_forall fun _ => le_rfl).frequently⟩
  · have h := one_sub_le_advantage_genTrapRightBlockDist (n := 1) (mbar := 1) (w := 2) (η := 0)
      (Or.inl rfl) 1
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
  · exact not_genTrap_indistinguishableWithin_of_zero (n := fun _ => 1) (mbar := fun _ => 1)
      (w := fun _ => 2) (η := fun _ => 0) (H := fun _ => 1) 0 (Or.inl rfl)
      (hlt (by norm_num) (by norm_num))
  · have h := one_sub_le_advantage_genTrapTagOneWordDist (n := fun _ => 1)
      (mbar := fun κ => 2 * κ + 4) (w := fun _ => 2) (η := fun _ => 0) 0 (le_refl 1)
      (Or.inl rfl)
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
  · have h := one_sub_le_advantage_binaryTrapdoorRangeDist 1 1 2 Nat.one_pos (by decide)
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
  · exact not_mulBinaryTrapdoor_indistinguishableWithin_range (n := fun _ => 1)
      (mbar := fun _ => 1) (w := fun _ => 2) 0 (hlt (by norm_num) (by norm_num))
  · have h := one_sub_le_advantage_genTrapRangeDist 1 1 3 1 Nat.one_pos (by decide) 1
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
  · exact not_genTrap_indistinguishableWithin_range (n := fun _ => 1) (mbar := fun _ => 1)
      (w := fun _ => 3) (η := fun _ => 1) (H := fun _ => 1) 0 (hlt (by norm_num) (by norm_num))
  · have h := one_sub_le_advantage_binaryTrapdoorFixedRangeDist (w := fun _ => 2) 0
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
  · have h := one_sub_le_advantage_genTrapFixedRangeDist (w := fun _ => 2) 0
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
  · have h := one_sub_le_advantage_genTrapFixedRangeDist (w := fun _ => 3) 0
    exact le_trans (le_of_eq (hsub (by norm_num) (by norm_num))) h
