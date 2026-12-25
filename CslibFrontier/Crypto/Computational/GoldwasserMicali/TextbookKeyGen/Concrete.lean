/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete error bounds and parameter attacks for textbook Goldwasser–Micali

Concrete error-bound and attack counterparts to
`CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen` using `Cslib.Crypto.Game`:

* statistical nonresidue rejection failure and adaptive single-bit and bitwise multi-bit
  decryption-error games (`qnrSampleFailGame`, `textbookDecryptErrorGame`,
  `textbookWordDecryptErrorGame`) bounded by `1 / 2 ^ (n + 1)` and `1 / 2 ^ n` over arbitrary
  resource predicates `Within`, modeling [KatzLindell2020], Construction 15.28 (p. 555) and its
  bitwise extension via Claim 12.7 and Eq. (12.1) (p. 408), with the concrete capped-sampling error
  bounds attributed to the library adaptation;
* exact `= 1` attacks when key generation uses a quadratic residue `z` (`alwaysTrueMsg` in
  `fixedKeyDecryptErrorGame`) or a `jacobiNegSet` unit `z` (`wordJacobiAttackAdversary` on
  `Encryption.publicKeyGameOn` with `Encryption.validBoundedWords maxLen`, illustrating necessity
  of the QR condition in [KatzLindell2020], Theorem 15.29, pp. 554–556, for bitwise encryption).

Both statistical/structural attacks and finite-control concrete QR-to-IND-CPA transfers are included
over parameterized modulus generators `gen` (`#5293` §3, `#5285`, `#11120`), building on the shared
`WithinQRControl` interface in `CslibFrontier.Crypto.Computational.QuadraticResiduosity.Concrete`
and recovering uniform strict-PPT asymptotic `Encryption.INDCPA` when QR control bounds are
negligible; factor-2 bounded-word transfer wrappers over `advantage_textbookWordGame_le_qr` are not
included here (and Exercise 15.12 on p. 568 treats a distinct Blum-modulus `-1` single-bit variant).

## Main definitions

* `Cslib.Crypto.GoldwasserMicali.qnrSampleFailGame`: rejection-failure game for
  `sampleNonresidueModPrime`.
* `Cslib.Crypto.GoldwasserMicali.textbookDecryptErrorGame`,
  `Cslib.Crypto.GoldwasserMicali.textbookWordDecryptErrorGame`,
  `Cslib.Crypto.GoldwasserMicali.fixedKeyDecryptErrorGame`: concrete single-bit and bitwise
  word decryption-error games.
* `Cslib.Crypto.GoldwasserMicali.alwaysTrueMsg`: constant `true` plaintext chooser for invalid-key
  decryption breaks.
* `Cslib.Crypto.GoldwasserMicali.wordJacobiAttackAdversary`: uniform strict-PPT multi-bit Jacobi
  IND-CPA adversary.

## Main results

* `Cslib.Crypto.GoldwasserMicali.succProbability_qnrSampleFailGame_le`,
  `Cslib.Crypto.GoldwasserMicali.succWithin_textbookDecryptErrorGame`,
  `Cslib.Crypto.GoldwasserMicali.succWithin_textbookWordDecryptErrorGame`: concrete statistical
  key-generation and adaptive decryption-correctness bounds for [KatzLindell2020], Construction
  15.28 (p. 555) and Claim 12.7 / Eq. (12.1) (p. 408), with capped-sampling error bounds
  attributed to the library adaptation.
* `Cslib.Crypto.GoldwasserMicali.succProbability_fixedKeyDecryptErrorGame_of_isSquare`,
  `Cslib.Crypto.GoldwasserMicali.advantage_wordJacobiAttackAdversary_eq_one`: exact `= 1`
  concrete attacks on quadratic-residue and Jacobi-negative public parameters (necessity of QR in
  [KatzLindell2020], Theorem 15.29, pp. 554–556, under Claim 12.7 / Eq. (12.1), p. 408).
* `Cslib.Crypto.GoldwasserMicali.exists_withinControlProfile_qrDistinguisher`,
  `Cslib.Crypto.GoldwasserMicali.indcpaControlWithin_textbookGoldwasserMicali`,
  `Cslib.Crypto.GoldwasserMicali.indcpaControlWithin_upTo_textbookGoldwasserMicali`: finite-control
  concrete QR-to-IND-CPA transfers under `ControlProfile` and scalar `StageControlBudget`.
* `Cslib.Crypto.GoldwasserMicali.indcpa_textbookGoldwasserMicali_of_controlWithin`: asymptotic
  uniform strict-PPT recovery from negligible finite-control QR bounds.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Construction 15.28 (p. 555) and Theorem 15.29 (pp. 554–556) for the single-bit scheme and QR
  reduction argument, and Claim 12.7 and Eq. (12.1) (p. 408) for the bitwise multi-bit extension
  (concrete capped-sampling errors `1 / 2 ^ (n + 1)` and `1 / 2 ^ n` and any factor-2 bounded-word
  transfer are library adaptations).
-/

public section

namespace Cslib.Crypto.GoldwasserMicali

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal

/-! ### Concrete failure and adaptive decryption-correctness bounds -/

/-- Event game that outputs `true` iff `sampleNonresidueModPrime n p` returns a value failing
`isNonresidueModPrime p`. -/
@[expose] noncomputable def qnrSampleFailGame (p n : ℕ) : Game :=
  (ProbComp.eval (sampleNonresidueModPrime n p)).map fun a => !isNonresidueModPrime p a

/-- For any odd prime `p > 2`, `sampleNonresidueModPrime n p` fails `isNonresidueModPrime p` with
probability at most `1 / 2 ^ (n + 1)` (library-adapted capped rejection sampling for
[KatzLindell2020], Construction 15.28, p. 555). -/
theorem succProbability_qnrSampleFailGame_le {p : ℕ} [Fact p.Prime] (hp : 2 < p) (n : ℕ) :
    Game.succProbability (qnrSampleFailGame p n) ≤ (1 : ℝ≥0) / 2 ^ (n + 1) := by
  refine Game.succProbability_map_le_iff_toOuterMeasure_le.mpr ?_
  simpa only [Bool.not_eq_true', one_div, ENNReal.coe_inv (pow_ne_zero _ two_ne_zero),
    ENNReal.coe_pow, ENNReal.coe_ofNat, ← one_div] using
    toOuterMeasure_not_isNonresidueModPrime_le hp n

/-- Concrete single-bit decryption-error game for `textbookKeyGen gen`: run a plaintext-choosing
program `chooseMsg n pk` to select `m`, encrypt `m`, and accept iff `decrypt sk ct ≠ m`. -/
@[expose] noncomputable def textbookDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc)
    (chooseMsg : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let keys ← textbookKeyGen gen n
    let m ← chooseMsg n keys.1
    let ct ← encrypt n keys.1 m
    return decrypt keys.2 ct != m

/-- Concrete multi-bit decryption-error game for `textbookKeyGen gen`: run a word-choosing program
`chooseWord n pk` to select `bits`, encrypt via `encryptWord`, and accept iff
`decryptWord sk ct ≠ bits`. -/
@[expose] noncomputable def textbookWordDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc)
    (chooseWord : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  ProbComp.eval do
    let keys ← textbookKeyGen gen n
    let bits ← chooseWord n keys.1
    let ct ← encryptWord n keys.1 bits
    return decide (decryptWord keys.2 ct ≠ bits)

private theorem succWithin_roundTripErrorGame {Msg : Type} [DecidableEq Msg]
    (encProg : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decFn : List Bool → List Bool → Msg)
    (gen : ℕ → ProbComp ModulusDesc)
    (hcorrect : ∀ {n : ℕ} (k : KeyDesc) (m : Msg) {ct : List Bool},
      ct ∈ (ProbComp.eval (encProg n (encProd encNat encNat (k.modulus, k.z)) m)).support →
      decFn (encProd encNat encNat (k.p, k.q)) ct = m)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Msg) → Prop) :
    Game.SuccWithin
      (fun chooseMsg n =>
        ProbComp.eval do
          let keys ← textbookKeyGen gen n
          let msg ← chooseMsg n keys.1
          let ct ← encProg n keys.1 msg
          return decide (decFn keys.2 ct ≠ msg))
      Within (fun n _ => (1 : ℝ≥0) / 2 ^ n) := by
  intro n _ chooseMsg _
  have hbind :
      ((ProbComp.eval (textbookKeyGen gen n)).bind fun keys =>
        (ProbComp.eval (chooseMsg n keys.1)).bind fun msg =>
          (ProbComp.eval (encProg n keys.1 msg)).bind fun ct =>
            PMF.pure (decide (decFn keys.2 ct ≠ msg))).toOuterMeasure {true} ≤
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add
      (ProbComp.eval (textbookKeyGen gen n)) _
      {keys | ¬ ∃ k : KeyDesc,
        keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))}
      {true} 0 fun keys _ hvalid => ?_).trans
      (by simpa only [add_zero] using toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le gen n)
    rw [Set.mem_ofPred_eq, not_not] at hvalid
    obtain ⟨k, rfl⟩ := hvalid
    rw [PMF.toOuterMeasure_apply_singleton]
    refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun msg _ =>
      Cslib.Probability.PMF.bind_apply_le_on_support _ fun ct hct => ?_
    dsimp only at hct ⊢
    rw [hcorrect k msg hct]
    simp only [ne_eq, not_true_eq_false, decide_false,
      PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, le_rfl]
  ennreal_to_nnreal [Game.succProbability, ← PMF.toOuterMeasure_apply_singleton,
    ProbComp.eval_bind, ProbComp.eval_pure] using hbind

/-- Concrete single-bit adaptive decryption-error bound for `textbookKeyGen gen` ([KatzLindell2020],
Construction 15.28, p. 555, with library-adapted capped sampling error): for any resource
predicate `Within` and any plaintext-choosing program `chooseMsg`, decryption error is at most
`1 / 2 ^ n`. -/
theorem succWithin_textbookDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop) :
    Game.SuccWithin (textbookDecryptErrorGame gen) Within (fun n _ => (1 : ℝ≥0) / 2 ^ n) := by
  intro n r chooseMsg hw
  have hbne : ∀ a b : Bool, (a != b) = decide (a ≠ b) := by decide
  simpa only [textbookDecryptErrorGame, hbne] using
    succWithin_roundTripErrorGame encrypt decrypt gen
      (fun k m _ hct => k.decrypt_encrypt m hct) Within n r chooseMsg hw

/-- Concrete bitwise multi-bit adaptive decryption-error bound for `textbookKeyGen gen`
([KatzLindell2020], Construction 15.28, p. 555, with bitwise extension per Claim 12.7 and
Eq. (12.1), p. 408, and library-adapted capped sampling error): for any resource predicate `Within`
and any word-choosing program `chooseWord`, decryption error is at most `1 / 2 ^ n`. -/
theorem succWithin_textbookWordDecryptErrorGame (gen : ℕ → ProbComp ModulusDesc)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → List Bool → ProbComp (List Bool)) → Prop) :
    Game.SuccWithin (textbookWordDecryptErrorGame gen) Within
      (fun n _ => (1 : ℝ≥0) / 2 ^ n) :=
  succWithin_roundTripErrorGame encryptWord decryptWord gen
    (fun k bits _ hct =>
      Encryption.bitwiseDecrypt_bitwiseEncrypt (fun b _ h => k.decrypt_encrypt b h) bits hct)
    Within

/-! ### Exact `= 1` attacks on quadratic-residue and `QNR_N^{-1}` public parameters -/

/-- Decryption-error game for a fixed key pair `(⟨p * q, z⟩, ⟨p, q⟩)` and plaintext chooser
`chooseMsg`. -/
@[expose] noncomputable def fixedKeyDecryptErrorGame (d : ModulusDesc) (z : ℕ)
    (chooseMsg : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let pk := encProd encNat encNat (d.p * d.q, z)
    let sk := encProd encNat encNat (d.p, d.q)
    let m ← chooseMsg n pk
    let ct ← encrypt n pk m
    return decrypt sk ct != m

/-- Plaintext chooser returning `true` deterministically. -/
@[expose] def alwaysTrueMsg : ℕ → List Bool → ProbComp Bool :=
  fun _ _ => pure true

/-- `alwaysTrueMsg` is a uniform strict-PPT plaintext chooser. -/
@[program_certificate]
theorem isPPT_alwaysTrueMsg : Probability.IsPPT encBool alwaysTrueMsg :=
  (ComputableInPolyTime.const true).isPPT

/-- If `z` is a quadratic residue modulo `N = d.p * d.q`, then encrypting `m` under
`⟨N, z⟩` always decrypts to `false` under `⟨d.p, d.q⟩`. -/
theorem decrypt_encrypt_eq_false_of_isSquare (d : ModulusDesc) {z : ℕ}
    (hz : z.Coprime (d.p * d.q)) (hsq : IsSquare (ZMod.unitOfCoprime z hz))
    {n : ℕ} (m : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encProd encNat encNat (d.p * d.q, z)) m)).support) :
    decrypt (encProd encNat encNat (d.p, d.q)) ct = false := by
  obtain ⟨r, hr, rfl⟩ := exists_of_mem_support_encrypt rfl hct
  rw [decrypt_encProd, ciphertext_eq_unit_val hz hr m, decryptNat_unit_eq]
  have hunitSq : IsSquare ((if m then ZMod.unitOfCoprime z hz else 1) *
      (ZMod.unitOfCoprime r hr) ^ 2) := by
    cases m
    · exact ⟨ZMod.unitOfCoprime r hr, by
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, pow_two]⟩
    · exact hsq.mul ⟨ZMod.unitOfCoprime r hr, pow_two _⟩
  simp only [hunitSq, not_true_eq_false, decide_false]

/-- Whenever `z` is a quadratic residue unit modulo `d.p * d.q`, `alwaysTrueMsg` triggers a
decryption failure in `fixedKeyDecryptErrorGame` with exact probability `1`. -/
theorem succProbability_fixedKeyDecryptErrorGame_of_isSquare (d : ModulusDesc) {z : ℕ}
    (hz : z.Coprime (d.p * d.q)) (hsq : IsSquare (ZMod.unitOfCoprime z hz)) (n : ℕ) :
    Game.succProbability (fixedKeyDecryptErrorGame d z alwaysTrueMsg n) = 1 := by
  dsimp only [fixedKeyDecryptErrorGame, alwaysTrueMsg]
  simp only [pmf_norm]
  refine Game.succProbability_bind_eq_of_support _ fun ct hct =>
    Game.succProbability_eq_one_iff.mpr ?_
  rw [decrypt_encrypt_eq_false_of_isSquare d hz hsq true hct, Bool.false_bne]

/-- Bitwise multi-bit chosen-message adversary exploiting a public parameter `z ∈ jacobiNegSet`:
submits `([false], [true])` and checks `jacobiSym` on the first ciphertext frame. -/
@[expose] def wordJacobiAttackAdversary : Encryption.WordAdversary where
  choose _ pk := pure { msg₀ := [false], msg₁ := [true], state := undelimit pk }
  guess _ state ct :=
    pure (decide (jacobiSym (ofBits ((frames ct).headD []) : ℤ) (ofBits state) = -1))

/-- `wordJacobiAttackAdversary` is a certified uniform strict-PPT `Encryption.WordAdversary`. -/
theorem isPPT_wordJacobiAttackAdversary : wordJacobiAttackAdversary.IsPPT where
  choose := by realize_ppt [wordJacobiAttackAdversary]
  guess := by
    have _ := ComputableInPolyTime.binary_jacobiSym'
      (input := encProd encNat encNat) (.fst _ _) (.snd _ _)
    realize_ppt [wordJacobiAttackAdversary]

/-- Whenever `1 ≤ maxLen n` and `z ∈ jacobiNegSet d.p d.q`, `wordJacobiAttackAdversary` achieves
exact multi-bit IND-CPA advantage `1` at parameter `n` under `Encryption.publicKeyGameOn` on the
pure public key `⟨d.p * d.q, z⟩` (showing necessity of the QR condition from [KatzLindell2020],
Theorem 15.29, pp. 554–556, under the bitwise extension of Claim 12.7 and Eq. (12.1), p. 408). -/
theorem advantage_wordJacobiAttackAdversary_eq_one (maxLen : ℕ → ℕ) (d : ModulusDesc)
    (z : (ZMod (d.p * d.q))ˣ) (hz : z ∈ jacobiNegSet d.p d.q) (n : ℕ) (hlen : 1 ≤ maxLen n) :
    let pk := encProd encNat encNat (d.p * d.q, z.val.val)
    Game.advantage
      (Encryption.publicKeyGameOn (Encryption.validBoundedWords maxLen)
        (PMF.pure pk) encryptWord wordJacobiAttackAdversary false n)
      (Encryption.publicKeyGameOn (Encryption.validBoundedWords maxLen)
        (PMF.pure pk) encryptWord wordJacobiAttackAdversary true n) =
      1 := by
  intro pk
  have hrel (bit : Bool) :
      Encryption.publicKeyGameOn (Encryption.validBoundedWords maxLen)
        (PMF.pure pk) encryptWord wordJacobiAttackAdversary bit n =
      Encryption.publicKeyGame (PMF.pure pk) encrypt jacobiAttackAdversary bit n := by
    rw [Encryption.publicKeyGameOn, Encryption.publicKeyGame, Encryption.publicKeyGameOn]
    cases bit <;>
      simp only [pmf_norm, wordJacobiAttackAdversary, jacobiAttackAdversary,
        Encryption.validBoundedWords, List.length_singleton, beq_self_eq_true,
        decide_eq_true hlen, Bool.true_and, Bool.false_eq_true, ↓reduceIte, encryptWord,
        encryptBits, List.mapM_cons, List.mapM_nil, frames_encList, List.map_cons, List.map_nil,
        List.headD_cons, encBits_apply]
  rw [hrel false, hrel true]
  exact advantage_jacobiAttackAdversary_eq_one d z hz n

/-! ### Finite-control concrete IND-CPA transfers -/

section ConcreteTiming

open Turing.MultiTapeTM Probability Encryption

private def qrPrepChoose : ℕ × ℕ × ℕ → ℕ × List Bool :=
  fun ⟨n, Ny⟩ => (n, encProd encNat encNat Ny)

private noncomputable def qrGlue :
    (ℕ × ℕ × ℕ) × Encryption.ChoiceOut Bool → ProbComp (Bool × List Bool) :=
  fun ⟨⟨n, Ny⟩, choice⟩ => do
    let bit ← ProbComp.uniform Bool
    (fun ct => (bit, ct)) <$> encrypt n (encProd encNat encNat Ny)
      (if bit then choice.msg₁ else choice.msg₀)

private def qrPrepGuess :
    ((ℕ × ℕ × ℕ) × Encryption.ChoiceOut Bool) × (Bool × List Bool) →
      ℕ × List Bool × List Bool :=
  fun ⟨⟨⟨n, _⟩, choice⟩, ⟨_, ct⟩⟩ => (n, choice.state, ct)

private def qrPost :
    (((ℕ × ℕ × ℕ) × Encryption.ChoiceOut Bool) × (Bool × List Bool)) × Bool → Bool :=
  fun ⟨⟨⟨_, _⟩, ⟨b₀, _⟩⟩, b⟩ => b ^^ b₀

end ConcreteTiming

/-- Finite-control bound for `qrDistinguisher adversary`: existential reduction overheads
`(kGlue, sGlue, c, d)` with `1 ≤ c ∧ 1 ≤ d` (independent of `adversary` and `n`) lift any
`WithinStageControl` adversary to `WithinQRControl` via the explicit
`twoStageWrapperControlProfile` formula. -/
theorem exists_withinControlProfile_qrDistinguisher :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : Encryption.Adversary) (B : Encryption.StageControlProfile),
        Encryption.WithinStageControl encBool n B adversary →
        WithinQRControl n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
          (qrDistinguisher adversary) := by
  have _ := isPPTOn_encrypt
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := Encryption.exists_twoStageWrapper_controlTime
    (encX := encQRInput) (encΓ := encProd encBool encBits) (encOut := encBool) (encMsg := encBool)
    (prepChoose := qrPrepChoose) (glue := qrGlue)
    (prepGuess := qrPrepGuess) (post := qrPost)
    (by realize_ppt [qrPrepChoose]) (by realize_ppt [qrGlue])
    (by realize_ppt [qrPrepGuess]) (by realize_ppt [qrPost])
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n adversary B hA =>
    (h n adversary B hA).congr fun x => ?_⟩
  simp only [qrDistinguisher, Encryption.keyDistinguisher, Encryption.keyDistinguisherOn,
    qrPrepChoose, qrGlue, qrPrepGuess, qrPost, ↓reduceIte, bind_assoc, bind_map_left]

/-- **Finite conditional concrete IND-CPA transfer for textbook Goldwasser–Micali encryption**
(formal adaptation of [KatzLindell2020], Definition 15.27, Construction 15.28, and Theorem 15.29,
locators not verified). Hoists universal reduction overheads `(kGlue, sGlue, c, d)` (with
`1 ≤ c ∧ 1 ≤ d`) ahead of `gen`, `ε`, `hsize`, and `hQR`, transferring any finite-control concrete
QR bound `hQR` to a finite-control IND-CPA bound with factor-`2` QR loss and `12 / 2 ^ n`
statistical tail. Because `WithinQRControl` bounds fixed `(tapes, states)` independent of `n`
(`#5285`, `#11120`), this concrete transfer also recovers uniform strict-PPT asymptotic security
(`indcpa_textbookGoldwasserMicali_of_controlWithin`). -/
theorem indcpaControlWithin_textbookGoldwasserMicali :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {gen : ℕ → ProbComp ModulusDesc}
        {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        (∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) →
        Game.IndistinguishableWithin
          (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
          (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε →
        Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval (Encryption.game (textbookKeyGen gen) encrypt adversary false n))
          (fun adversary n =>
            ProbComp.eval (Encryption.game (textbookKeyGen gen) encrypt adversary true n))
          (Encryption.WithinStageControl encBool)
          fun n B => 2 * ε n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B) +
            12 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ := exists_withinControlProfile_qrDistinguisher
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {_} {_} hsize hQR n B adversary hA =>
    (advantage_textbookGame_le_qr (hsize n) adversary).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hQR n _ _ (htime n adversary B hA)) zero_le)
    le_rfl

/-- **Finite conditional scalar `(k, s, t, ε)` IND-CPA transfer for textbook Goldwasser–Micali
encryption** (formal adaptation of [KatzLindell2020], Definition 15.27 and Theorem 15.29, locators
not verified), hoisting universal reduction overheads `(kGlue, sGlue, c, d)` (with `1 ≤ c ∧ 1 ≤ d`)
ahead of `gen`, `maxLen`, `ε`, `hsize`, and `hQR` with separate `(choose, guess)` finite-control
`StageControlBudgets`. -/
theorem indcpaControlWithin_upTo_textbookGoldwasserMicali :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {gen : ℕ → ProbComp ModulusDesc} {maxLen : ℕ → ℕ}
        {ε : ℕ → Probability.StageControlBudget → ℝ≥0},
        (∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) →
        Game.IndistinguishableWithin
          (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
          (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n)
          (fun n b D => Probability.ControlTime.WithinControlProfileUpTo encQRInput encBool maxLen
            n b fun x => D x.1 x.2) ε →
        Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval (Encryption.game (textbookKeyGen gen) encrypt adversary false n))
          (fun adversary n =>
            ProbComp.eval (Encryption.game (textbookKeyGen gen) encrypt adversary true n))
          (Encryption.WithinStageControlUpTo encBool
            (fun n => Probability.ControlTime.gluePoly c d (maxLen n))
            (fun n tChoose => Encryption.stageGuessControlLen c d tChoose (maxLen n)))
          fun n B =>
            2 * ε n (Encryption.twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) +
              12 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ := exists_withinControlProfile_qrDistinguisher
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {_} {_} {_} hsize hQR n B adversary hA =>
    (advantage_textbookGame_le_qr (hsize n) adversary).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hQR n _ _
    (Encryption.withinControlProfileUpTo_of_twoStageWrapperControl
      (fun B' hB' => htime n adversary B' hB') hA)) zero_le) le_rfl

/-- Recover asymptotic `Encryption.INDCPA` for textbook Goldwasser–Micali encryption directly
from finite-control concrete QR security `hQR` (`indcpaControlWithin_textbookGoldwasserMicali`)
and negligibility along polynomially bounded `ControlProfile`s. -/
theorem indcpa_textbookGoldwasserMicali_of_controlWithin {gen : ℕ → ProbComp ModulusDesc}
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) WithinQRControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    Encryption.INDCPA (textbookKeyGen gen) encrypt := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hconc⟩ := indcpaControlWithin_textbookGoldwasserMicali
  intro adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinStageControl
  have _ := hneg (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
    (Encryption.polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂)
  negligible using fun n => hconc hsize hQR n B adversary (hwB n)

end Cslib.Crypto.GoldwasserMicali
