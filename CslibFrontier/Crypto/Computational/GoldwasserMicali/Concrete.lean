/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Security for Blum-Modulus and Multi-Bit Goldwasser–Micali Encryption

Complements `CslibFrontier/Crypto/Computational/GoldwasserMicali/TextbookKeyGen/Concrete.lean`
with finite-control concrete IND-CPA transfers and fixed-modulus / non-Blum necessity refutations
for Goldwasser–Micali encryption (`[KatzLindell2020]`, `[BonehShoup2023]`):

1. **Blum-modulus concrete IND-CPA (`blumKeyGen`, `blumQRDistinguisher`):**
   Certifies finite-control wrapper bounds (`exists_withinControlProfile_blumQRDistinguisher`)
   and transfers concrete `WithinQRControl` bounds to `Encryption.WithinStageControl` and scalar
   `WithinStageControlUpTo` on `(blumKeyGen gen, encrypt)` with **factor-`1`** QR loss plus
   `20 / 2 ^ n` (`indcpaControlWithin_blumGoldwasserMicali`,
   `indcpaControlWithin_upTo_blumGoldwasserMicali`), recovering asymptotic
   `Encryption.INDCPA` (`indcpa_blumGoldwasserMicali_of_controlWithin`).
2. **Multi-bit bitwise textbook concrete IND-CPA (`qrWordDistinguisher`, `encryptWord`):**
   Certifies finite-control wrapper bounds for `qrWordDistinguisher maxLen`
   (`exists_withinControlProfile_qrWordDistinguisher`), transfers `WithinQRControl` to bounded-word
   `WithinStageControl` / `WithinStageControlUpTo` with factor-`2` QR loss independent of message
   length plus `(10 * maxLen n + 2) / 2 ^ n` (`indcpaWordControlWithin_textbookGoldwasserMicali`,
   `indcpaWordControlWithin_upTo_textbookGoldwasserMicali`), and recovers asymptotic
   `Encryption.INDCPAOn (validBoundedWords maxLen)`
   (`indcpaOn_validBoundedWords_textbookGoldwasserMicali_of_controlWithin`).
3. **Fixed-modulus breaks and necessity of `IsBlumModulus` for `blumKeyGen`:**
   * Certified uniform strict-PPT fixed-modulus factor-decrypting adversary (`fixedModulusAdv`)
     achieving exact advantage `1` on `blumKeyGen (fun _ => pure d)` whenever
     `d.p % 4 = 3 ∨ d.q % 4 = 3` (`advantage_fixedModulusAdv_blum_eq_one`, refuting polynomial
     `WithinStageControl` bounds dropping below `1` via
     `not_indcpaControlWithin_blumGoldwasserMicali_fixedModulus`) and advantage at least
     `1 - 2 / 2 ^ n` on `textbookKeyGen (fun _ => pure d)` for every `d : ModulusDesc`
     (`advantage_fixedModulusAdv_textbook_ge`, `not_indcpa_textbookGoldwasserMicali_fixedModulus`).
   * Certified uniform strict-PPT constant-time adversary (`ctEqOneAdv`) exploiting non-unit
     mapping by `unitOrOne` to achieve advantage at least
     `(d.p + d.q - 1) / (d.p * d.q) - 2 / 2 ^ n` on `blumKeyGen (fun _ => pure d)`, refuting
     `Encryption.INDCPA (blumKeyGen fun _ => pure d) encrypt` for every `d : ModulusDesc`
     without assuming `IsBlumModulus` (`not_indcpa_blumGoldwasserMicali_fixedModulus`).
   * Non-Blum boundary refutations for `blumKeyGen`: when `d.p ≡ d.q ≡ 1 (mod 4)`, `-1` is a
     square modulo `d.p * d.q` and decryption fails with exact probability `1`
     (`succProbability_fixedBlumDecryptErrorGame_of_mod_four_one_one`); for any modulus generator
     `gen` supported on `{d | d.p % 4 ≠ d.q % 4}` (even growing/hard modulus generators),
     `jacobiAttackAdversary` breaks `(blumKeyGen gen, encrypt)` with exact advantage `1`
     (`advantage_blumGame_jacobiAttackAdversary_eq_one`,
     `not_indcpa_blumGoldwasserMicali_of_mod_four_ne`).

## Main definitions

* `Cslib.Crypto.GoldwasserMicali.fixedModulusAdv`: uniform strict-PPT adversary storing prime
  factors `(d.p, d.q)` and decrypting bit ciphertexts with `decrypt`.
* `Cslib.Crypto.GoldwasserMicali.ctEqOneAdv`: uniform strict-PPT adversary testing whether the
  challenge ciphertext equals `encNat 1`.

## Main results

* `Cslib.Crypto.GoldwasserMicali.exists_withinControlProfile_blumQRDistinguisher`,
  `Cslib.Crypto.GoldwasserMicali.indcpaControlWithin_blumGoldwasserMicali`,
  `Cslib.Crypto.GoldwasserMicali.indcpaControlWithin_upTo_blumGoldwasserMicali`,
  `Cslib.Crypto.GoldwasserMicali.indcpa_blumGoldwasserMicali_of_controlWithin`: finite-control
  concrete IND-CPA transfers and asymptotic recovery for `blumKeyGen`.
* `Cslib.Crypto.GoldwasserMicali.exists_withinControlProfile_qrWordDistinguisher`,
  `Cslib.Crypto.GoldwasserMicali.indcpaWordControlWithin_textbookGoldwasserMicali`,
  `Cslib.Crypto.GoldwasserMicali.indcpaWordControlWithin_upTo_textbookGoldwasserMicali`,
  `GoldwasserMicali.indcpaOn_validBoundedWords_textbookGoldwasserMicali_of_controlWithin`:
  concrete bounded-word IND-CPA transfers and asymptotic bounded-word recovery for
  `textbookKeyGen`.
* `Cslib.Crypto.GoldwasserMicali.advantage_fixedModulusAdv_blum_eq_one`,
  `Cslib.Crypto.GoldwasserMicali.not_indcpaControlWithin_blumGoldwasserMicali_fixedModulus`,
  `Cslib.Crypto.GoldwasserMicali.advantage_ctEqOneAdv_blum_ge`,
  `Cslib.Crypto.GoldwasserMicali.not_indcpa_blumGoldwasserMicali_fixedModulus`,
  `Cslib.Crypto.GoldwasserMicali.advantage_fixedModulusAdv_textbook_ge`,
  `Cslib.Crypto.GoldwasserMicali.not_indcpa_textbookGoldwasserMicali_fixedModulus`: fixed-modulus
  breaks for `blumKeyGen` and `textbookKeyGen`.
* `Cslib.Crypto.GoldwasserMicali.succProbability_fixedBlumDecryptErrorGame_of_mod_four_one_one`,
  `Cslib.Crypto.GoldwasserMicali.advantage_blumGame_jacobiAttackAdversary_eq_one`,
  `Cslib.Crypto.GoldwasserMicali.not_indcpa_blumGoldwasserMicali_of_mod_four_ne`: necessity of
  `IsBlumModulus` for `blumKeyGen` (correctness failure when `p ≡ q ≡ 1 (mod 4)` and generator-
  level advantage-`1` IND-CPA break whenever `p % 4 ≠ q % 4`).

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]
-/

public section

namespace Cslib.Crypto.GoldwasserMicali

open Cslib.ForMathlib.ZMod Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal

/-! ### 1. Finite-control concrete IND-CPA for Blum-modulus Goldwasser–Micali -/

section BlumConcreteTiming

private def blumPrepChoose : ℕ × ℕ × ℕ → ℕ × List Bool :=
  fun ⟨n, N, _⟩ => (n, blumPublicKey N)

private noncomputable def blumGlue :
    (ℕ × ℕ × ℕ) × Encryption.ChoiceOut Bool → ProbComp (List Bool) :=
  fun ⟨⟨n, N, y⟩, choice⟩ => do
    let ct ← encrypt n (blumPublicKey N) choice.msg₀
    return mulCiphertexts (blumPublicKey N) ct
      (encNat (if choice.msg₀ ^^ choice.msg₁ then y else 1))

private def blumPrepGuess :
    ((ℕ × ℕ × ℕ) × Encryption.ChoiceOut Bool) × List Bool → ℕ × List Bool × List Bool :=
  fun ⟨⟨⟨n, _, _⟩, choice⟩, ct⟩ => (n, choice.state, ct)

private def blumPost :
    (((ℕ × ℕ × ℕ) × Encryption.ChoiceOut Bool) × List Bool) × Bool → Bool :=
  fun ⟨_, b⟩ => b

end BlumConcreteTiming

/-- Explicit finite-control bound for `blumQRDistinguisher adversary`: fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of `adversary` and `n` lift any `WithinStageControl` adversary
to `WithinQRControl`. -/
theorem exists_withinControlProfile_blumQRDistinguisher :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : Encryption.Adversary) (B : Encryption.StageControlProfile),
        Encryption.WithinStageControl encBool n B adversary →
        WithinQRControl n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
          (blumQRDistinguisher adversary) := by
  have _ := isPPTOn_encrypt
  have _ := computableInPolyTime_blumPublicKey
  have _ := computableInPolyTime_mulCiphertexts
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := Encryption.exists_twoStageWrapper_controlTime
    (encX := encQRInput) (encΓ := encBits) (encOut := encBool) (encMsg := encBool)
    (prepChoose := blumPrepChoose) (glue := blumGlue)
    (prepGuess := blumPrepGuess) (post := blumPost)
    (by realize_ppt [blumPrepChoose]) (by realize_ppt [blumGlue])
    (by realize_ppt [blumPrepGuess]) (by realize_ppt [blumPost])
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n adversary B hA =>
    (h n adversary B hA).congr fun x => ?_⟩
  simp only [blumQRDistinguisher, blumPrepChoose, blumGlue, blumPrepGuess, blumPost, pmf_norm]

/-- **Finite conditional concrete IND-CPA transfer for Blum-modulus Goldwasser–Micali:** transfers
any finite-control concrete `WithinQRControl` bound `hQR` to `Encryption.WithinStageControl` on
`(blumKeyGen gen, encrypt)` with factor-`1` QR loss plus `20 / 2 ^ n`. -/
theorem indcpaControlWithin_blumGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen gen) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen gen) encrypt adversary true n))
      (Encryption.WithinStageControl encBool)
      fun n B => ε n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B) +
        20 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := exists_withinControlProfile_blumQRDistinguisher
  refine ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    (advantage_blumGame_le_qr (hblum n) (hsize n) adversary).trans ?_⟩
  exact add_le_add (hQR n _ _ (htime n adversary B hA)) le_rfl

/-- Scalar `(k, s, t, ε)` finite-control IND-CPA transfer for Blum-modulus Goldwasser–Micali with
separate `(choose, guess)` `StageControlBudget`s. -/
theorem indcpaControlWithin_upTo_blumGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    {maxLen : ℕ → ℕ} {ε : ℕ → Probability.StageControlBudget → ℝ≥0}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun n b D => Probability.ControlTime.WithinControlProfileUpTo encQRInput encBool maxLen n b
        fun x => D x.1 x.2) ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen gen) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen gen) encrypt adversary true n))
      (Encryption.WithinStageControlUpTo encBool
        (fun n => Probability.ControlTime.gluePoly c d (maxLen n))
        (fun n tChoose => Encryption.stageGuessControlLen c d tChoose (maxLen n)))
      fun n B => ε n (Encryption.twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) +
        20 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := exists_withinControlProfile_blumQRDistinguisher
  refine ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    (advantage_blumGame_le_qr (hblum n) (hsize n) adversary).trans ?_⟩
  exact add_le_add (hQR n _ _
    (Encryption.withinControlProfileUpTo_of_twoStageWrapperControl
      (fun B' hB' => htime n adversary B' hB') hA)) le_rfl

/-- Recover asymptotic single-bit `Encryption.INDCPA (blumKeyGen gen) encrypt` from finite-control
concrete `WithinQRControl` security and negligibility along polynomially bounded profiles. -/
theorem indcpa_blumGoldwasserMicali_of_controlWithin {gen : ℕ → ProbComp ModulusDesc}
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    Encryption.INDCPA (blumKeyGen gen) encrypt := by
  obtain ⟨kGlue, sGlue, c, d, hconc⟩ := indcpaControlWithin_blumGoldwasserMicali hblum hsize hQR
  intro adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinStageControl
  have _ := hneg (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
    (Encryption.polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂)
  negligible using fun n => hconc n B adversary (hwB n)

/-! ### 2. Finite-control concrete multi-bit IND-CPA for textbook Goldwasser–Micali -/

section WordConcreteTiming

private def qrWordPrepChoose : ℕ × ℕ × ℕ → ℕ × List Bool :=
  fun ⟨n, Ny⟩ => (n, encProd encNat encNat Ny)

private noncomputable def qrWordGlue (maxLen : ℕ → ℕ) :
    (ℕ × ℕ × ℕ) × Encryption.ChoiceOut (List Bool) → ProbComp (Bool × List Bool) :=
  fun ⟨⟨n, Ny⟩, choice⟩ => do
    let pk := encProd encNat encNat Ny
    let bit ← ProbComp.uniform Bool
    if validBoundedWords maxLen n pk choice.msg₀ choice.msg₁ then
      let ct ← encryptWord n pk (if bit then choice.msg₁ else choice.msg₀)
      return (bit, ct)
    else
      return (bit, [])

private def qrWordPrepGuess :
    ((ℕ × ℕ × ℕ) × Encryption.ChoiceOut (List Bool)) × (Bool × List Bool) →
      ℕ × List Bool × List Bool :=
  fun ⟨⟨⟨n, _⟩, choice⟩, ⟨_, ct⟩⟩ => (n, choice.state, ct)

private def qrWordPost (maxLen : ℕ → ℕ) :
    (((ℕ × ℕ × ℕ) × Encryption.ChoiceOut (List Bool)) × (Bool × List Bool)) × Bool → Bool :=
  fun ⟨⟨⟨⟨n, Ny⟩, choice⟩, ⟨bit, _⟩⟩, b⟩ =>
    if validBoundedWords maxLen n (encProd encNat encNat Ny) choice.msg₀ choice.msg₁ then
      b ^^ bit
    else
      false ^^ bit

end WordConcreteTiming

/-- Explicit finite-control bound for `qrWordDistinguisher maxLen adversary`: fixed reduction
overheads `(kGlue, sGlue, c, d)` independent of `adversary` and `n` lift any
`WithinStageControl encBits` word adversary to `WithinQRControl`. -/
theorem exists_withinControlProfile_qrWordDistinguisher {maxLen : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : Encryption.WordAdversary) (B : Encryption.StageControlProfile),
        Encryption.WithinStageControl encBits n B adversary →
        WithinQRControl n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
          (qrWordDistinguisher maxLen adversary) := by
  have _ := computableInPolyTime_validBoundedWords hmax
  have _ := isPPTOn_encryptWord
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := Encryption.exists_twoStageWrapper_controlTime
    (encX := encQRInput) (encΓ := encProd encBool encBits) (encOut := encBool) (encMsg := encBits)
    (prepChoose := qrWordPrepChoose) (glue := qrWordGlue maxLen)
    (prepGuess := qrWordPrepGuess) (post := qrWordPost maxLen)
    (by realize_ppt [qrWordPrepChoose]) (by realize_ppt [qrWordGlue])
    (by realize_ppt [qrWordPrepGuess]) (by realize_ppt [qrWordPost])
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n adversary B hA =>
    (h n adversary B hA).congr fun x => ?_⟩
  simp only [qrWordDistinguisher, Encryption.keyDistinguisherOn, qrWordPrepChoose, qrWordGlue,
    qrWordPrepGuess, qrWordPost, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  by_cases hv : validBoundedWords maxLen x.1 (encProd encNat encNat x.2)
      choice.msg₀ choice.msg₁ = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_const]

/-- **Finite conditional concrete bounded-word IND-CPA transfer for textbook Goldwasser–Micali:**
transfers any finite-control concrete `WithinQRControl` bound `hQR` to `WithinStageControl encBits`
on `(textbookKeyGen gen, encryptWord)` over `validBoundedWords maxLen`, with factor-`2` QR loss
independent of `maxLen` plus `(10 * maxLen n + 2) / 2 ^ n`. -/
theorem indcpaWordControlWithin_textbookGoldwasserMicali (maxLen : ℕ → ℕ)
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    {gen : ℕ → ProbComp ModulusDesc} {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval
        (Encryption.gameOn (validBoundedWords maxLen) (textbookKeyGen gen) encryptWord
          adversary false n))
      (fun adversary n => ProbComp.eval
        (Encryption.gameOn (validBoundedWords maxLen) (textbookKeyGen gen) encryptWord
          adversary true n))
      (Encryption.WithinStageControl encBits)
      fun n B => 2 * ε n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B) +
        (10 * maxLen n + 2 : ℝ≥0) / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := exists_withinControlProfile_qrWordDistinguisher hmax
  refine ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    (advantage_textbookWordGame_le_qr maxLen (hsize n) adversary).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hQR n _ _ (htime n adversary B hA)) zero_le)
    le_rfl

/-- Scalar `(k, s, t, ε)` finite-control bounded-word IND-CPA transfer for textbook
Goldwasser–Micali over `validBoundedWords maxLen`. -/
theorem indcpaWordControlWithin_upTo_textbookGoldwasserMicali (maxLen : ℕ → ℕ)
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    {gen : ℕ → ProbComp ModulusDesc} {qrLen : ℕ → ℕ}
    {ε : ℕ → Probability.StageControlBudget → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun n b D => Probability.ControlTime.WithinControlProfileUpTo encQRInput encBool qrLen n b
        fun x => D x.1 x.2) ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval
        (Encryption.gameOn (validBoundedWords maxLen) (textbookKeyGen gen) encryptWord
          adversary false n))
      (fun adversary n => ProbComp.eval
        (Encryption.gameOn (validBoundedWords maxLen) (textbookKeyGen gen) encryptWord
          adversary true n))
      (Encryption.WithinStageControlUpTo encBits
        (fun n => Probability.ControlTime.gluePoly c d (qrLen n))
        (fun n tChoose => Encryption.stageGuessControlLen c d tChoose (qrLen n)))
      fun n B => 2 * ε n (Encryption.twoStageWrapperControlBudget kGlue sGlue c d B (qrLen n)) +
        (10 * maxLen n + 2 : ℝ≥0) / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := exists_withinControlProfile_qrWordDistinguisher hmax
  refine ⟨kGlue, sGlue, c, d, fun n B adversary hA =>
    (advantage_textbookWordGame_le_qr maxLen (hsize n) adversary).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hQR n _ _
    (Encryption.withinControlProfileUpTo_of_twoStageWrapperControl
      (fun B' hB' => htime n adversary B' hB') hA)) zero_le) le_rfl

/-- Recover asymptotic length-bounded `Encryption.INDCPAOn (validBoundedWords maxLen)` for
`(textbookKeyGen gen, encryptWord)` from finite-control `WithinQRControl` bounds. -/
theorem indcpaOn_validBoundedWords_textbookGoldwasserMicali_of_controlWithin
    {gen : ℕ → ProbComp ModulusDesc} {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b)
    {maxLen : ℕ → ℕ} (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    Encryption.INDCPAOn (Encryption.validBoundedWords maxLen) encBits
      (textbookKeyGen gen) encryptWord := by
  obtain ⟨kGlue, sGlue, c, d, hconc⟩ :=
    indcpaWordControlWithin_textbookGoldwasserMicali maxLen hmax hsize hQR
  intro adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinStageControl
  have _ := hneg (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
    (Encryption.polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂)
  have hpow : Negligible fun n => (10 * maxLen n + 2 : ℝ≥0) / 2 ^ n := by
    have _ : PolynomiallyBounded maxLen := hmax.polynomiallyBounded
    have hpoly : Negligible fun n => ((10 * maxLen n + 2 : ℕ) : ℝ≥0) * 2⁻¹ ^ n := by
      negligible
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, inv_pow] using hpoly
  negligible using fun n => hconc n B adversary (hwB n)

/-! ### 3. Fixed-modulus breaks and necessity of `IsBlumModulus` for `blumKeyGen` -/

private theorem isSquare_neg_one_zmod_prime_iff {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    IsSquare (-1 : (ZMod p)ˣ) ↔ p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hsq : IsSquare (-1 : (ZMod p)ˣ) ↔ IsSquare (-1 : ZMod p) :=
    ⟨fun ⟨u, hu⟩ => ⟨u, by rw [← Units.val_mul, ← hu, Units.val_neg, Units.val_one]⟩,
     fun ⟨x, hx⟩ =>
       ⟨Units.mk0 x fun h0 => neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0) (by simp [h0] at hx),
        Units.ext hx⟩⟩
  rw [hsq, ZMod.exists_sq_eq_neg_one_iff]
  omega

private theorem isSquare_neg_one_zmod_mul_iff (d : ModulusDesc) :
    IsSquare (-1 : (ZMod (d.p * d.q))ˣ) ↔ d.p % 4 = 1 ∧ d.q % 4 = 1 := by
  have hcop : Nat.Coprime d.p d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  have hfst : (unitsChineseRemainder hcop (-1)).1 = (-1 : (ZMod d.p)ˣ) :=
    Units.ext (by
      change (ZMod.chineseRemainder hcop (-1 : ZMod (d.p * d.q))).1 = (-1 : ZMod d.p)
      rw [map_neg, map_one]; rfl)
  have hsnd : (unitsChineseRemainder hcop (-1)).2 = (-1 : (ZMod d.q)ˣ) :=
    Units.ext (by
      change (ZMod.chineseRemainder hcop (-1 : ZMod (d.p * d.q))).2 = (-1 : ZMod d.q)
      rw [map_neg, map_one]; rfl)
  rw [isSquare_iff_unitsChineseRemainder hcop, hfst, hsnd,
    isSquare_neg_one_zmod_prime_iff d.prime_p d.two_lt_p,
    isSquare_neg_one_zmod_prime_iff d.prime_q d.two_lt_q]

private theorem sub_two_div_pow_le_advantage {g₀ g₁ h₀ h₁ : Game} {c : ℝ≥0} {n : ℕ}
    (h0 : Game.advantage g₀ h₀ ≤ 1 / 2 ^ n) (h1 : Game.advantage g₁ h₁ ≤ 1 / 2 ^ n)
    (hc : c ≤ Game.advantage h₀ h₁) :
    c - 2 / 2 ^ n ≤ Game.advantage g₀ g₁ := by
  have htri : Game.advantage h₀ h₁ ≤ Game.advantage g₀ g₁ + 2 / 2 ^ n := by
    game_trans [g₀, g₁] using [h0, le_rfl, h1]
  exact tsub_le_iff_right.mpr (hc.trans htri)

private theorem not_negligible_of_sub_two_div_pow_le {f : ℕ → ℝ≥0} {c : ℝ≥0} (hc : 0 < c)
    (hle : ∀ n, c - 2 / 2 ^ n ≤ f n) : ¬ Negligible f := by
  intro hneg
  have hpow : Negligible fun n => (2 : ℝ≥0) / 2 ^ n := by
    simpa only [Nat.cast_ofNat] using negligible_const_div_two_pow 2
  exact not_negligible_const hc.ne'
    (negligible_of_le (hneg.add hpow) fun n => tsub_le_iff_right.mp (hle n))

/-- Uniform strict-PPT adversary storing prime factors `(d.p, d.q)` for a fixed modulus
`d : ModulusDesc` and decrypting challenge ciphertexts via `decrypt`. -/
@[expose] def fixedModulusAdv (d : ModulusDesc) : Encryption.Adversary where
  choose := fun _ _ =>
    pure { msg₀ := false, msg₁ := true, state := encProd encNat encNat (d.p, d.q) }
  guess := fun _ sk ct => pure (decrypt sk ct)

/-- `fixedModulusAdv d` is uniform strict PPT. -/
theorem isPPT_fixedModulusAdv (d : ModulusDesc) : (fixedModulusAdv d).IsPPT where
  choose := (ComputableInPolyTime.const _).isPPT
  guess := by
    have _ := computableInPolyTime_decrypt
    realize_ppt [fixedModulusAdv]

private theorem eval_game_fixedModulusAdv_blum {d : ModulusDesc}
    (h : d.p % 4 = 3 ∨ d.q % 4 = 3) (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d) encrypt
      (fixedModulusAdv d) bit n) = PMF.pure bit := by
  have hnsq : ¬ IsSquare (-1 : (ZMod (d.p * d.q))ˣ) := by
    rw [isSquare_neg_one_zmod_mul_iff]; omega
  have hdec {ct : List Bool}
      (hct : ct ∈ (ProbComp.eval (encrypt n (blumPublicKey (d.p * d.q)) bit)).support) :
      decrypt (encProd encNat encNat (d.p, d.q)) ct = bit := by
    obtain ⟨r, hr, rfl⟩ := exists_of_mem_support_encrypt (blumPublicKey_eq d) hct
    rw [decrypt_encProd]
    exact decryptNat_ciphertext d (ZMod.val_coe_unit_coprime (-1))
      (by simpa only [ZMod.unitOfCoprime_val] using hnsq) hr bit
  cases bit <;>
    simp only [Encryption.game, Encryption.gameOn, blumKeyGen, fixedModulusAdv, pmf_norm,
      Bool.false_eq_true, ↓reduceIte] <;>
    exact (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure _)
      fun _ hct => congrArg PMF.pure (hdec hct)).trans (PMF.bind_const _ _)

/-- **Exact `= 1` fixed-modulus break for `blumKeyGen`:** `fixedModulusAdv d` achieves advantage
`1` at every security parameter `n` whenever `-1` is a non-square modulo `d.p * d.q`
(`d.p % 4 = 3 ∨ d.q % 4 = 3`). Callers obtain pointwise `Game.IndistinguishableWithin` refutations
via `Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_fixedModulusAdv_blum_eq_one {d : ModulusDesc}
    (h : d.p % 4 = 3 ∨ d.q % 4 = 3) (n : ℕ) :
    Encryption.advantage (Encryption.game (blumKeyGen fun _ => pure d) encrypt
      (fixedModulusAdv d)) n = 1 := by
  rw [Encryption.advantage, eval_game_fixedModulusAdv_blum h false n,
    eval_game_fixedModulusAdv_blum h true n]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

/-- Concrete finite-control refutation: when `d.p % 4 = 3 ∨ d.q % 4 = 3`, no
`Game.IndistinguishableWithin` bound over `WithinStageControl encBool` that drops below `1` at some
security parameter `n` for each polynomially bounded `StageControlProfile` can hold for
`blumKeyGen (fun _ => pure d)`. -/
theorem not_indcpaControlWithin_blumGoldwasserMicali_fixedModulus {d : ModulusDesc}
    (h : d.p % 4 = 3 ∨ d.q % 4 = 3) {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hε : ∀ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      ∃ n, ε n B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d) encrypt adversary true n))
      (Encryption.WithinStageControl encBool) ε := by
  obtain ⟨B, hB₁, hB₂, hwB⟩ := (isPPT_fixedModulusAdv d).exists_withinStageControl
  obtain ⟨n, hn⟩ := hε B hB₁ hB₂
  exact Game.IndistinguishableWithin.not_of_lt n B (fixedModulusAdv d) (hwB n)
    (by simpa only [Encryption.advantage] using
      hn.trans_eq (advantage_fixedModulusAdv_blum_eq_one h n).symm)

/-- Uniform strict-PPT constant-time adversary testing whether the challenge ciphertext equals
`encNat 1`. On `blumKeyGen (fun _ => pure d)`, `unitOrOne` maps all `d.p + d.q - 1` non-units in
`ZMod (d.p * d.q)` to `1`, producing `encNat 1` on `false` and `encNat (d.p * d.q - 1) ≠ encNat 1`
on `true` regardless of `d.p % 4` and `d.q % 4`. -/
@[expose] def ctEqOneAdv : Encryption.Adversary where
  choose := fun _ _ => pure { msg₀ := false, msg₁ := true, state := [] }
  guess := fun _ _ ct => pure (ct == encNat 1)

/-- `ctEqOneAdv` is uniform strict PPT. -/
theorem isPPT_ctEqOneAdv : ctEqOneAdv.IsPPT where
  choose := (ComputableInPolyTime.const _).isPPT
  guess := by
    have hct : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2)
        (encProd encUnary (encProd encBits encBits)) encBits := by fun_prop
    exact (hct.beq (ComputableInPolyTime.const (encNat 1))).isPPTOn

private theorem card_ctEqOne_blum_le (d : ModulusDesc) [NeZero (d.p * d.q)] :
    let N := d.p * d.q
    d.p + d.q - 1 +
      (Finset.univ.filter fun x : ZMod N => ciphertext N (N - 1) true (unitOrOne N x.val) = 1).card
      ≤ (Finset.univ.filter fun x : ZMod N =>
          ciphertext N (N - 1) false (unitOrOne N x.val) = 1).card := by
  classical
  intro N
  have hN0 : N ≠ 0 := NeZero.ne N
  have : Fact (1 < N) := ⟨d.one_lt_mul⟩
  let S (bit : Bool) : Finset (ZMod N) :=
    Finset.univ.filter fun x => ciphertext N (N - 1) bit (unitOrOne N x.val) = 1
  let NU : Finset (ZMod N) := Finset.univ.filter fun x => ¬ x.val.Coprime N
  have hS0 {x : ZMod N} (h : ((unitOrOne N x.val : ℕ) : ZMod N) ^ 2 = 1) : x ∈ S false := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← ZMod.val_natCast_of_lt (a := ciphertext N (N - 1) false (unitOrOne N x.val))
      (Nat.mod_lt _ (Nat.pos_of_ne_zero hN0)),
      natCast_ciphertext hN0, ite_eq_right Bool.false_ne_true, one_mul, h, ZMod.val_one]
  have hS1 {x : ZMod N} (hx : x ∈ S true) :
      (-1 : ZMod N) * ((unitOrOne N x.val : ℕ) : ZMod N) ^ 2 = 1 := by
    simpa only [natCast_ciphertext hN0, ↓reduceIte, N, ← d.val_neg_one, ZMod.natCast_zmod_val,
      Units.val_neg, Units.val_one, Nat.cast_one] using
      congrArg (Nat.cast (R := ZMod N)) (Finset.mem_filter.mp hx).2
  have hNU_sub : NU ⊆ S false := fun x hx =>
    hS0 (by simp only [unitOrOne, ite_eq_right (Finset.mem_filter.mp hx).2, Nat.cast_one, one_pow])
  have hS1_cop {z : ZMod N} (hz : z ∈ S true) : z.val.Coprime N := by
    by_contra hnc
    have hv := congrArg ZMod.val (by
      simpa only [unitOrOne, ite_eq_right hnc, Nat.cast_one, one_pow, mul_one] using hS1 hz)
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_one] at hv
    have h2N : 2 < d.p * d.q := by nlinarith [d.two_lt_p, d.two_lt_q]
    omega
  have hNU_card : NU.card = d.p + d.q - 1 := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod N))) (fun x : ZMod N => x.val.Coprime N)
    rw [← Fintype.card_subtype, ← Fintype.card_congr ZMod.unitsEquivCoprime,
      ZMod.card_units_eq_totient,
      Nat.totient_mul ((Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq),
      Nat.totient_prime d.prime_p, Nat.totient_prime d.prime_q, Finset.card_univ, ZMod.card]
      at hsum
    change (d.p - 1) * (d.q - 1) + NU.card = d.p * d.q at hsum
    have hpq1 : 1 ≤ d.p + d.q := Nat.le_add_right_of_le d.prime_p.one_le
    zify [d.prime_p.one_le, d.prime_q.one_le, hpq1] at hsum ⊢
    nlinarith
  change d.p + d.q - 1 + (S true).card ≤ (S false).card
  rw [← hNU_card]
  rcases (S true).eq_empty_or_nonempty with hemp | ⟨y, hy⟩
  · simp [hemp, Finset.card_le_card hNU_sub]
  · have hisU {z : ZMod N} : z.val.Coprime N ↔ IsUnit z := by
      simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime z.val N).symm
    have hsq {z : ZMod N} (hz : z ∈ S true) : z ^ 2 = -1 := neg_eq_iff_eq_neg.mp (by
      simpa only [unitOrOne, ite_eq_left (hS1_cop hz), ZMod.natCast_zmod_val,
        neg_one_mul] using hS1 hz)
    have hyU : IsUnit y := hisU.mp (hS1_cop hy)
    have himg {x : ZMod N} (hx : x ∈ S true) : (y * x).val.Coprime N :=
      hisU.mpr (hyU.mul (hisU.mp (hS1_cop hx)))
    rw [← Finset.card_image_of_injective (S true) (fun _ _ h => hyU.mul_left_cancel h),
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
        exact (Finset.mem_filter.mp h1).2 (himg hx))]
    refine Finset.card_le_card (Finset.union_subset hNU_sub fun z hz => ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hS0 (by simp only [unitOrOne, ite_eq_left (himg hx), ZMod.natCast_zmod_val, mul_pow,
      hsq hy, hsq hx, neg_mul_neg, one_mul])

/-- **Unconditional fixed-modulus break for `blumKeyGen`:** `ctEqOneAdv` achieves IND-CPA advantage
at least `(d.p + d.q - 1) / (d.p * d.q) - 2 / 2 ^ n` against `blumKeyGen (fun _ => pure d)` for
*every* `d : ModulusDesc` (including `d.p ≡ d.q ≡ 1 (mod 4)`). -/
theorem advantage_ctEqOneAdv_blum_ge (d : ModulusDesc) (n : ℕ) :
    ((d.p + d.q - 1 : ℕ) : ℝ≥0) / (d.p * d.q) - 2 / 2 ^ n ≤
      Encryption.advantage (Encryption.game (blumKeyGen fun _ => pure d) encrypt ctEqOneAdv) n := by
  have : NeZero (d.p * d.q) := ⟨Nat.mul_ne_zero d.prime_p.ne_zero d.prime_q.ne_zero⟩
  let N := d.p * d.q
  let pred (bit : Bool) (r : ℕ) : Bool := decide (ciphertext N (N - 1) bit (unitOrOne N r) = 1)
  let ideal (bit : Bool) : Game := (PMF.uniformOfFintype (ZMod N)).map fun x => pred bit x.val
  have hbeq (a : ℕ) : (encNat a == encNat 1) = decide (a = 1) :=
    Bool.eq_iff_iff.mpr (by
      simp only [beq_iff_eq, decide_eq_true_eq, EmbeddingLike.apply_eq_iff_eq])
  have hhop (bit : Bool) :
      Game.advantage
        (ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d) encrypt ctEqOneAdv bit n))
        (ideal bit) ≤ 1 / 2 ^ n := by
    rw [show ProbComp.eval (Encryption.game (blumKeyGen fun _ => pure d) encrypt ctEqOneAdv bit n) =
        (ProbComp.eval (ProbComp.sampleModNat (n + (encNat N).length) N)).bind
          fun r => PMF.pure (pred bit r) by
      cases bit <;>
        simp only [Encryption.game, Encryption.gameOn, blumKeyGen, blumPublicKey, ctEqOneAdv,
          encrypt, undelimit_encProd, dropDelimited_encProd, ofBits_encNat, pmf_norm,
          Bool.false_eq_true, ↓reduceIte, hbeq, pred, N]]
    simpa only [ideal, PMF.map, Function.comp_def] using
      Game.advantage_sampleModNat_zmod_le N n fun r => PMF.pure (pred bit r)
  have hsucc (bit : Bool) :
      Game.succProbability (ideal bit) =
        ((Finset.univ.filter fun x : ZMod N =>
          ciphertext N (N - 1) bit (unitOrOne N x.val) = 1).card : ℝ≥0) / N := by
    have hmeas : (ideal bit).toOuterMeasure {true} =
        ((Finset.univ.filter fun x : ZMod N =>
          ciphertext N (N - 1) bit (unitOrOne N x.val) = 1).card : ℝ≥0∞) / N := by
      classical
      dsimp only [ideal]
      rw [PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype,
        ZMod.card, div_eq_mul_inv]
      exact congrArg (fun s : Finset (ZMod N) => (s.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹)
        (Finset.ext fun x => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
            Set.mem_singleton_iff, pred, decide_eq_true_eq])
    ennreal_to_nnreal [Game.succProbability, ← PMF.toOuterMeasure_apply_singleton] using hmeas
  refine sub_two_div_pow_le_advantage (hhop false) (hhop true) ?_
  rw [Game.advantage, NNReal.nnDist_eq]
  refine le_trans (le_tsub_of_add_le_right ?_) (le_max_left _ _)
  rw [hsucc false, hsucc true, ← Nat.cast_mul, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_ctEqOne_blum_le d)) (by positivity)

/-- Constant-modulus `blumKeyGen (fun _ => pure d)` fails asymptotic `Encryption.INDCPA` for
*every* `d : ModulusDesc` (without assuming `IsBlumModulus`). -/
theorem not_indcpa_blumGoldwasserMicali_fixedModulus (d : ModulusDesc) :
    ¬ Encryption.INDCPA (blumKeyGen fun _ => pure d) encrypt := by
  intro hind
  have hneg := hind ctEqOneAdv isPPT_ctEqOneAdv
  have hadv := advantage_ctEqOneAdv_blum_ge d
  dsimp only at hneg
  dsimp only [Encryption.advantage, Encryption.game] at hadv
  have hpq : 0 < d.p + d.q - 1 := by have := d.two_lt_p; have := d.two_lt_q; omega
  have hpos : (0 : ℝ≥0) < ((d.p + d.q - 1 : ℕ) : ℝ≥0) / (d.p * d.q) :=
    div_pos (Nat.cast_pos.mpr hpq)
      (mul_pos (Nat.cast_pos.mpr d.prime_p.pos) (Nat.cast_pos.mpr d.prime_q.pos))
  exact not_negligible_of_sub_two_div_pow_le hpos hadv hneg

private theorem eval_game_fixedTextbookModulusAdv_eq (d : ModulusDesc) (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game (textbookKeyGen fun _ => pure d) encrypt
      (fixedModulusAdv d) bit n) =
      ProbComp.eval (do
        let keys ← textbookKeyGen (fun _ => pure d) n
        let ct ← encrypt n keys.1 bit
        return decrypt keys.2 ct) := by
  simp only [Encryption.game, Encryption.gameOn, fixedModulusAdv, pmf_norm, ↓reduceIte]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  obtain ⟨d', hd', _, _, rfl⟩ := exists_of_mem_support_textbookKeyGen hkeys
  simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd'
  subst hd'
  cases bit <;> rfl

/-- **Fixed-modulus break for `textbookKeyGen` even with fresh `QNR_N^{+1}` sampling:**
`fixedModulusAdv d` achieves IND-CPA advantage at least `1 - 2 / 2 ^ n` against
`textbookKeyGen (fun _ => pure d)` for any `d : ModulusDesc`. -/
theorem advantage_fixedModulusAdv_textbook_ge (d : ModulusDesc) (n : ℕ) :
    (1 : ℝ≥0) - 2 / 2 ^ n ≤
      Encryption.advantage (Encryption.game (textbookKeyGen fun _ => pure d) encrypt
        (fixedModulusAdv d)) n := by
  have hclose (bit : Bool) :
      Game.advantage
        (ProbComp.eval (Encryption.game (textbookKeyGen fun _ => pure d) encrypt
          (fixedModulusAdv d) bit n))
        (PMF.pure bit) ≤ 1 / 2 ^ n := by
    rw [← Game.closeTo_iff_advantage_le, eval_game_fixedTextbookModulusAdv_eq]
    exact closeTo_decrypt_encrypt_textbookKeyGen (fun _ => pure d) n bit
  exact sub_two_div_pow_le_advantage (hclose false) (hclose true)
    (Game.advantage_pure_of_ne Bool.false_ne_true).ge

/-- Randomizing `z` alone cannot save a fixed modulus: `textbookKeyGen (fun _ => pure d)` fails
asymptotic `Encryption.INDCPA` for every `d : ModulusDesc`. -/
theorem not_indcpa_textbookGoldwasserMicali_fixedModulus (d : ModulusDesc) :
    ¬ Encryption.INDCPA (textbookKeyGen fun _ => pure d) encrypt := fun hind =>
  not_negligible_of_sub_two_div_pow_le one_pos (advantage_fixedModulusAdv_textbook_ge d)
    (hind (fixedModulusAdv d) (isPPT_fixedModulusAdv d))

/-- When `d.p ≡ 1 (mod 4)` and `d.q ≡ 1 (mod 4)`, `-1` is a quadratic residue modulo `d.p * d.q`,
so `alwaysTrueMsg` causes `blumPublicKey (d.p * d.q)` decryption to fail with probability `1`. -/
theorem succProbability_fixedBlumDecryptErrorGame_of_mod_four_one_one (d : ModulusDesc)
    (hp : d.p % 4 = 1) (hq : d.q % 4 = 1) (n : ℕ) :
    Game.succProbability (fixedKeyDecryptErrorGame d (d.p * d.q - 1) alwaysTrueMsg n) = 1 := by
  have hz : (d.p * d.q - 1).Coprime (d.p * d.q) := by
    rw [← d.val_neg_one]
    exact ZMod.val_coe_unit_coprime _
  have hsq : IsSquare (ZMod.unitOfCoprime (d.p * d.q - 1) hz) := by
    have hu : ZMod.unitOfCoprime (d.p * d.q - 1) hz = (-1 : (ZMod (d.p * d.q))ˣ) :=
      Units.ext (by rw [ZMod.coe_unitOfCoprime, ← d.val_neg_one, ZMod.natCast_zmod_val])
    rw [hu, isSquare_neg_one_zmod_mul_iff]
    exact ⟨hp, hq⟩
  exact succProbability_fixedKeyDecryptErrorGame_of_isSquare d hz hsq n

private theorem neg_one_mem_jacobiNegSet_of_mod_four_ne (d : ModulusDesc)
    (hne : d.p % 4 ≠ d.q % 4) :
    (-1 : (ZMod (d.p * d.q))ˣ) ∈ jacobiNegSet d.p d.q := by
  have hodd_p := d.prime_p.eq_two_or_odd.resolve_left (by have := d.two_lt_p; omega)
  have hodd_q := d.prime_q.eq_two_or_odd.resolve_left (by have := d.two_lt_q; omega)
  have hp4 : d.p % 4 = 1 ∨ d.p % 4 = 3 := by omega
  have hq4 : d.q % 4 = 1 ∨ d.q % 4 = 3 := by omega
  have hmod3 : (d.p * d.q) % 4 = 3 := by
    rcases hp4 with hp4 | hp4 <;> rcases hq4 with hq4 | hq4 <;>
      simp [Nat.mul_mod, hp4, hq4] at hne ⊢
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [jacobiSymbol_eq_jacobiSym, d.val_neg_one]
  have hmod : ((d.p * d.q - 1 : ℕ) : ℤ) ≡ (-1 : ℤ) [ZMOD (d.p * d.q : ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ← d.val_neg_one, ZMod.natCast_zmod_val,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left,
    jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega))]
  exact ZMod.χ₄_nat_three_mod_four hmod3

/-- **Generator-level Jacobi attack on non-Blum `blumKeyGen`:** for any modulus generator `gen`
supported at parameter `n` on `{d | d.p % 4 ≠ d.q % 4}` (even growing/hard modulus generators),
`jacobiAttackAdversary` breaks `(blumKeyGen gen, encrypt)` with exact advantage `1`. Callers
obtain pointwise `Game.IndistinguishableWithin` refutations via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_blumGame_jacobiAttackAdversary_eq_one {gen : ℕ → ProbComp ModulusDesc}
    {n : ℕ} (hne : ∀ d ∈ (ProbComp.eval (gen n)).support, d.p % 4 ≠ d.q % 4) :
    Encryption.advantage (Encryption.game (blumKeyGen gen) encrypt jacobiAttackAdversary) n =
      1 := by
  have hsingle (d : ModulusDesc) (hd : d ∈ (ProbComp.eval (gen n)).support) (bit : Bool) :
      Encryption.publicKeyGame (PMF.pure (blumPublicKey (d.p * d.q))) encrypt
        jacobiAttackAdversary bit n = PMF.pure bit := by
    have hfalse : Encryption.publicKeyGame (PMF.pure (blumPublicKey (d.p * d.q))) encrypt
        jacobiAttackAdversary false n = PMF.pure false := by
      simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, ↓reduceIte,
        jacobiAttackAdversary, blumPublicKey, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
        PMF.pure_bind]
      rw [encrypt, undelimit_encProd, dropDelimited_encProd, ofBits_encNat, ofBits_encNat]
      simp only [ofBits_encNat, Bool.false_eq_true, ↓reduceIte, pmf_norm]
      have hstep (r : ℕ) :
          decide (jacobiSym (ciphertext (d.p * d.q) (d.p * d.q - 1) false
            (unitOrOne (d.p * d.q) r) : ℤ) (d.p * d.q) = -1) = false := by
        let u := ZMod.unitOfCoprime (unitOrOne (d.p * d.q) r) (coprime_unitOrOne (d.p * d.q) r)
        rw [ciphertext_eq_unit_val (by rw [← d.val_neg_one]; exact ZMod.val_coe_unit_coprime _)
          (coprime_unitOrOne (d.p * d.q) r) false]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        change decide (jacobiSym ((u ^ 2).val.val : ℤ) (d.p * d.q) = -1) = false
        rw [← jacobiSymbol_eq_jacobiSym d.p d.q (u ^ 2),
          jacobiSymbol_eq_one_of_isSquare d.p d.q ⟨u, pow_two u⟩]
        decide
      simp only [hstep, PMF.bind_const]
    cases bit
    · exact hfalse
    · have hadv := advantage_jacobiAttackAdversary_eq_one d (-1)
        (neg_one_mem_jacobiNegSet_of_mod_four_ne d (hne d hd)) n
      dsimp only at hadv
      rw [← blumPublicKey_eq d, hfalse, Game.advantage_pure_false_left] at hadv
      exact Game.succProbability_eq_one_iff.mp hadv
  have hgame (bit : Bool) :
      ProbComp.eval (Encryption.game (blumKeyGen gen) encrypt jacobiAttackAdversary bit n) =
        PMF.pure bit := by
    rw [Encryption.eval_game_eq_publicKeyGame]
    have hsplit : Encryption.publicKeyGame ((ProbComp.eval (blumKeyGen gen n)).map Prod.fst)
        encrypt jacobiAttackAdversary bit n =
        (ProbComp.eval (gen n)).bind fun d =>
          Encryption.publicKeyGame (PMF.pure (blumPublicKey (d.p * d.q))) encrypt
            jacobiAttackAdversary bit n := by
      simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, blumKeyGen, pmf_norm]
    rw [hsplit]
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun d hd => hsingle d hd bit
  rw [Encryption.advantage, hgame false, hgame true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

/-- **Necessity of `IsBlumModulus` for `blumKeyGen`:** for any modulus generator `gen` supported
on `{d | d.p % 4 ≠ d.q % 4}`, `(blumKeyGen gen, encrypt)` fails `Encryption.INDCPA`. -/
theorem not_indcpa_blumGoldwasserMicali_of_mod_four_ne {gen : ℕ → ProbComp ModulusDesc}
    (hne : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p % 4 ≠ d.q % 4) :
    ¬ Encryption.INDCPA (blumKeyGen gen) encrypt :=
  fun hind => not_negligible_const one_ne_zero
    (by simpa only [advantage_blumGame_jacobiAttackAdversary_eq_one (hne _)] using
      hind jacobiAttackAdversary jacobiAttackAdversary_isPPT)

end Cslib.Crypto.GoldwasserMicali
