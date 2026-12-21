/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.LWE.Concrete
public import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete finite-control IND-CPA transfers and parameter breaks for dual-Regev encryption

Complements `CslibFrontier.Crypto.Computational.LWE.DualRegev.Security` (the dual-Regev PKE scheme
of [GentryPeikertVaikuntanathan2008] via [Peikert2016], Section 5.2.2) with:

* **Finite-control concrete IND-CPA transfers:** tracks exact
  machine-dimension overheads `(kGlue, sGlue, c, d)` for `DualRegev.lweDistinguisher` via
  `Encryption.exists_twoStageWrapper_controlTime`
  (`exists_withinControlProfile_lweDistinguisher`), lifts word-level
  (`WithinDistinguisherControl`) and
  typed (`LWE.WithinLWEControl`) finite-control concrete `(m + 1)`-sample `DecisionLWE` bounds to
  `Encryption.WithinStageControl` and scalar `Encryption.WithinStageControlUpTo` concrete IND-CPA
  bounds with additive error `dualRegevConcreteError (n k) (m k) (w k) ε = 2 * ε + hidingError`,
  and recovers uniform strict-PPT asymptotic `Encryption.INDCPA` (using
  `Cslib.Crypto.decisionLWE_of_controlWithin`).
* **Non-vacuous parameter-regime bounds:** derives `hidingError < 1` whenever `w * n < m` and
  `hidingError ≤ 1 / 2 ^ s` whenever `w * n + 2 * s ≤ m`.
* **Unconditional parameter-necessity breaks and refutations:**
  * `w = 0` decryption collapse (`decryptSerialized_width_zero`,
    `eval_decrypt_encrypt_true_width_zero`);
  * `trivialScalarAdversary`: uniform strict-PPT `advantage = 1` attack when `m = 0 ∨ n = 0` and
    `4 * η < 2 ^ w`, refuting both concrete finite-control bounds `< 1` and asymptotic
    `Encryption.INDCPA` (necessity of `0 < n` and `0 < m`);
  * `keySearchAdversary`: computable `2 ^ m`-candidate binary-secret search achieving exact
    `advantage = 1` whenever decryption works (`0 < w`, `4 * (m * η + η) < 2 ^ w`), refuting any
    statistical or sub-exponential `IndistinguishableWithin` bound `< 1` even when `m ≫ w * n`;
  * `noiselessLinearCheckAdversary`: exact `advantage = 1` linear-consistency attack at `η = 0`,
    `0 < w` for arbitrary `(n, m)`, refuting any statistical/unbounded IND-CPA bound `< 1`.

## Main definitions

* `Cslib.Crypto.DualRegev.dualRegevConcreteError`: total concrete IND-CPA advantage bound.
* `Cslib.Crypto.DualRegev.trivialScalarAdversary`: uniform strict-PPT attack at `m = 0` or `n = 0`.
* `Cslib.Crypto.DualRegev.keySearchAdversary`: computable `2 ^ m` binary-secret recovery attack.
* `Cslib.Crypto.DualRegev.noiselessLinearCheckAdversary`: noiseless dual-Regev IND-CPA attack.

## Main results

* `Cslib.Crypto.DualRegev.hidingError_lt_one`,
  `Cslib.Crypto.DualRegev.hidingError_le_inv_two_pow`: non-vacuous parameter-regime bounds.
* `Cslib.Crypto.DualRegev.exists_withinControlProfile_lweDistinguisher`,
  `Cslib.Crypto.DualRegev.indcpaControlWithin_of_distinguisherControl`,
  `Cslib.Crypto.DualRegev.indcpaControlWithin_upTo_of_distinguisherControl`,
  `Cslib.Crypto.DualRegev.indcpaControlWithin`, `Cslib.Crypto.DualRegev.indcpaControlWithin_upTo`:
  finite-control concrete IND-CPA transfers.
* `Cslib.Crypto.DualRegev.indcpa_of_distinguisherControlWithin`,
  `Cslib.Crypto.DualRegev.indcpa_of_controlWithin`: asymptotic recovery from finite-control bounds.
* `Cslib.Crypto.DualRegev.not_indCPA_of_zeroDimOrSamples`,
  `Cslib.Crypto.DualRegev.not_indcpaWithin_keySearch`,
  `Cslib.Crypto.DualRegev.not_indcpaWithin_noiseless`: unconditional concrete and asymptotic
  refutations showing parameter necessity.

## References

* [C. Gentry, C. Peikert, V. Vaikuntanathan, *Trapdoors for Hard Lattices and New Cryptographic
  Constructions*][GentryPeikertVaikuntanathan2008]
* [C. Peikert, *A Decade of Lattice Cryptography*, Section 5.2.2][Peikert2016]
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.11
  and 11.2 (concrete game-based framework).
-/

public section

namespace Cslib.Crypto.DualRegev

open Probability BitString Turing.MultiTapeTM Encryption
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Concrete advantage surface -/

/-- Total concrete single-challenge dual-Regev IND-CPA advantage bound `2 * ε + hidingError n m w`
at LWE error `ε`. -/
noncomputable abbrev dualRegevConcreteError (n m w : ℕ) (ε : ℝ≥0) : ℝ≥0 :=
  2 * ε + hidingError n m w

/-- Whenever `w * n < m`, the dual-Regev leftover-hash error is strictly below `1`. -/
theorem hidingError_lt_one {n m w : ℕ} (h : w * n < m) :
    hidingError n m w < 1 := by
  rw [hidingError, ← pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ≥0) ≤ _) (by norm_num) two_ne_zero,
    NNReal.sq_sqrt, one_pow, div_lt_one (by positivity)]
  exact pow_lt_pow_right₀ (by norm_num) h

/-- Whenever `w * n + 2 * s ≤ m`, `hidingError n m w ≤ 1 / 2 ^ s`. -/
theorem hidingError_le_inv_two_pow {n m w s : ℕ} (h : w * n + 2 * s ≤ m) :
    hidingError n m w ≤ (1 : ℝ≥0) / 2 ^ s :=
  (Cslib.Crypto.sqrt_pow_two_div_pow_two_le h).trans_eq (by simp)

/-! ### Finite-control wrapper timing for `lweDistinguisher` -/

section Timing

private def lwePrepChoose (n m w : ℕ → ℕ) : ℕ × List Bool → ℕ × List Bool :=
  fun ⟨security, lweWord⟩ =>
    (security, lweExtractPublicKey (n security) (m security) (w security) lweWord)

private noncomputable def lweGlue : (ℕ × List Bool) × ChoiceOut Bool → ProbComp Bool :=
  fun _ => ProbComp.uniform Bool

private def lwePrepGuess (n m w : ℕ → ℕ) :
    ((ℕ × List Bool) × ChoiceOut Bool) × Bool → ℕ × List Bool × List Bool :=
  fun ⟨⟨⟨security, lweWord⟩, choice⟩, bit⟩ =>
    (security, choice.state,
      lweExtractChallenge (m security) (n security) (w security) lweWord
        (if bit then choice.msg₁ else choice.msg₀))

private def lwePost :
    (((ℕ × List Bool) × ChoiceOut Bool) × Bool) × Bool → Bool :=
  fun ⟨⟨_, bit⟩, guess⟩ => guess ^^ bit

/-- Explicit finite-control bound for `lweDistinguisher n m w adversary`: fixed reduction
overheads `(kGlue, sGlue, c, d)` independent of `adversary` and `security` lift any
`WithinStageControl` adversary to `WithinDistinguisherControl`. -/
theorem exists_withinControlProfile_lweDistinguisher {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (security : ℕ) (adversary : Encryption.Adversary) (B : StageControlProfile),
        WithinStageControl encBool security B adversary →
        WithinDistinguisherControl security
          (twoStageWrapperControlProfile kGlue sGlue c d B)
          (lweDistinguisher n m w adversary) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := exists_twoStageWrapper_controlTime
    (encX := encProd encUnary encBits) (encΓ := encBool) (encOut := encBool) (encMsg := encBool)
    (prepChoose := lwePrepChoose n m w) (glue := lweGlue)
    (prepGuess := lwePrepGuess n m w) (post := lwePost)
    (by realize_ppt [lwePrepChoose]) (by realize_ppt [lweGlue])
    (by realize_ppt [lwePrepGuess]) (by realize_ppt [lwePost])
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun security adversary B hA =>
    (h security adversary B hA).congr fun _ => by
      simp only [lweDistinguisher, lwePrepChoose, lweGlue, lwePrepGuess, lwePost, pmf_norm]⟩

end Timing

/-! ### Finite-control concrete IND-CPA transfers and asymptotic recovery -/

/-- **Finite-control concrete IND-CPA transfer from word-level LWE**: lifts any
`WithinDistinguisherControl` concrete bound `ε` on `(m + 1)`-sample `LWE.realEnsemble` vs.
`LWE.uniformEnsemble` to `WithinStageControl` IND-CPA security for dual-Regev encryption. -/
theorem indcpaControlWithin_of_distinguisherControl {n m w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D security => distinguishingGame
        (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
        (D security))
      (fun D security =>
        distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w security) (D security))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary false security))
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary true security))
      (WithinStageControl encBool)
      fun security B => dualRegevConcreteError (n security) (m security) (w security)
        (ε security (twoStageWrapperControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ :=
    exists_withinControlProfile_lweDistinguisher hn hm hw
  exact ⟨kGlue, sGlue, c, d, fun security B adversary hA =>
    (advantage_game_le n m w η adversary security).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hLWE security _ _ (htime security adversary B hA))
        zero_le) le_rfl)⟩

/-- Scalar `StageControlBudget` variant of `indcpaControlWithin_of_distinguisherControl`. -/
theorem indcpaControlWithin_upTo_of_distinguisherControl {n m w η maxLen : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    {ε : ℕ → Probability.StageControlBudget → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : Crypto.Distinguisher) security => distinguishingGame
        (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
        (D security))
      (fun (D : Crypto.Distinguisher) security =>
        distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w security) (D security))
      (fun security b (D : Crypto.Distinguisher) => Probability.ControlTime.WithinControlProfileUpTo
        (encProd encUnary encBits) encBool maxLen security b fun x => D x.1 x.2)
      ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary false security))
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary true security))
      (WithinStageControlUpTo encBool
        (fun k => Probability.ControlTime.gluePoly c d (maxLen k))
        (fun k tChoose => stageGuessControlLen c d tChoose (maxLen k)))
      fun security B => dualRegevConcreteError (n security) (m security) (w security)
        (ε security (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen security))) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ :=
    exists_withinControlProfile_lweDistinguisher hn hm hw
  exact ⟨kGlue, sGlue, c, d, fun security B adversary hA =>
    (advantage_game_le n m w η adversary security).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hLWE security _ _
        (withinControlProfileUpTo_of_twoStageWrapperControl
          (fun B' hB' => htime security adversary B' hB') hA)) zero_le) le_rfl)⟩

/-- **Finite-control concrete `(k, s, t, ε)` IND-CPA transfer for dual-Regev encryption**
(formal adaptation of [GentryPeikertVaikuntanathan2008] / [Peikert2016], Section 5.2.2): transfers
any typed `LWE.WithinLWEControl` bound on `(m + 1)`-sample `LWE.realGame` vs. `LWE.randomGame` to
`WithinStageControl` IND-CPA security with bound `2 * ε + hidingError`. -/
theorem indcpaControlWithin {n m w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D security => LWE.realGame
        (PMF.uniformOfFintype (Fin (n security) → ZMod (2 ^ w security)))
        (PMF.pi fun _ : Fin (m security + 1) => LWE.noiseLaw (w security) (η security))
        (D security))
      (fun D security => LWE.randomGame (D security))
      (LWE.WithinLWEControl n (fun k => m k + 1) w) ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary false security))
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary true security))
      (WithinStageControl encBool)
      fun security B => dualRegevConcreteError (n security) (m security) (w security)
        (ε security (twoStageWrapperControlProfile kGlue sGlue c d B)) :=
  indcpaControlWithin_of_distinguisherControl hn hm hw fun security B W hW => by
    simpa only [LWE.distinguishingGame_realEnsemble, LWE.distinguishingGame_uniformEnsemble] using
      hLWE security B (LWE.Distinguisher.ofWords W) (LWE.withinLWEControl_ofWords hW)

/-- Scalar `StageControlBudget` variant of `indcpaControlWithin`. -/
theorem indcpaControlWithin_upTo {n m w η maxLen : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    {ε : ℕ → Probability.StageControlBudget → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : LWE.Distinguisher n (fun k => m k + 1) w) security => LWE.realGame
        (PMF.uniformOfFintype (Fin (n security) → ZMod (2 ^ w security)))
        (PMF.pi fun _ : Fin (m security + 1) => LWE.noiseLaw (w security) (η security))
        (D security))
      (fun (D : LWE.Distinguisher n (fun k => m k + 1) w) security =>
        LWE.randomGame (D security))
      (fun security b (D : LWE.Distinguisher n (fun k => m k + 1) w) =>
        Probability.ControlTime.WithinControlProfileUpTo
          (LWE.encInput n (fun k => m k + 1) w) encBool maxLen security b
          fun x => D x.secParam x.matrix x.target)
      ε) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary false security))
      (fun adversary security => ProbComp.eval (Encryption.game
        (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary true security))
      (WithinStageControlUpTo encBool
        (fun k => Probability.ControlTime.gluePoly c d (maxLen k))
        (fun k tChoose => stageGuessControlLen c d tChoose (maxLen k)))
      fun security B => dualRegevConcreteError (n security) (m security) (w security)
        (ε security (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen security))) :=
  indcpaControlWithin_upTo_of_distinguisherControl hn hm hw fun security b W hW => by
    simpa only [LWE.distinguishingGame_realEnsemble, LWE.distinguishingGame_uniformEnsemble] using
      hLWE security b (LWE.Distinguisher.ofWords W) (LWE.withinControlProfileUpTo_lwe_ofWords hW)

open Filter in
/-- Recover asymptotic `Encryption.INDCPA` directly from finite-control `WithinDistinguisherControl`
bounds on `(m + 1)`-sample LWE and an eventual entropy margin `w * n + 2 * security ≤ m`. -/
theorem indcpa_of_distinguisherControlWithin {n m w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hmargin : ∀ᶠ security in atTop, w security * n security + 2 * security ≤ m security)
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D security => distinguishingGame
        (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
        (D security))
      (fun D security =>
        distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w security) (D security))
      WithinDistinguisherControl ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun security => ε security b) :
    Encryption.INDCPA (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) :=
  indCPA_of_decisionLWE hn hm hw hmargin
    ((decisionLWE_iff_encoded _ _ _ _).mpr (indistinguishable_of_controlWithin hLWE hneg))

open Filter in
/-- Recover asymptotic `Encryption.INDCPA` directly from typed `LWE.WithinLWEControl` concrete
bounds and an eventual entropy margin `w * n + 2 * security ≤ m`. -/
theorem indcpa_of_controlWithin {n m w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hmargin : ∀ᶠ security in atTop, w security * n security + 2 * security ≤ m security)
    {ε : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D security => LWE.realGame
        (PMF.uniformOfFintype (Fin (n security) → ZMod (2 ^ w security)))
        (PMF.pi fun _ : Fin (m security + 1) => LWE.noiseLaw (w security) (η security))
        (D security))
      (fun D security => LWE.randomGame (D security))
      (LWE.WithinLWEControl n (fun k => m k + 1) w) ε)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun security => ε security b) :
    Encryption.INDCPA (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) :=
  indCPA_of_decisionLWE hn hm hw hmargin (decisionLWE_of_controlWithin hLWE hneg)

/-! ### Unconditional width-zero decryption collapse -/

/-- At width zero, `decryptSerialized` collapses to `false` on every secret and ciphertext. -/
@[simp] theorem decryptSerialized_width_zero (m : ℕ) (secretWord ciphertextWord : List Bool) :
    decryptSerialized m 0 secretWord ciphertextWord = false := by
  simp [decryptSerialized]

/-- At width zero, encrypting `true` and decrypting always outputs `false` (decryption
correctness fails with probability `1`). -/
theorem eval_decrypt_encrypt_true_width_zero (n m η : ℕ) (publicWord secretWord : List Bool) :
    ProbComp.eval (do
      let ct ← encryptSerialized n m 0 η publicWord true
      return decryptSerialized m 0 secretWord ct) = PMF.pure false := by
  simpa only [ProbComp.eval_bind, ProbComp.eval_pure, decryptSerialized_width_zero] using
    PMF.bind_const (ProbComp.eval (encryptSerialized n m 0 η publicWord true)) (PMF.pure false)

/-! ### Common concrete game-evaluation helpers for `advantage = 1` attacks -/

private theorem eval_game_pure_of_recovery {n m w η : ℕ → ℕ} {security : ℕ}
    {st : ℕ → List Bool → List Bool} {g : ℕ → List Bool → List Bool → Bool} {bit : Bool}
    (hrec : ∀ {pk e},
      (pk, e) ∈ (ProbComp.eval (keyGen (n security) (m security) (w security))).support →
      ∀ {s x x₀}, (∀ i, (x i).natAbs ≤ η security) → x₀.natAbs ≤ η security →
        g security (st security (serializePublicKey pk))
          (serializeCiphertext (encryptWithCoins pk bit s x x₀)) = bit) :
    ProbComp.eval (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k))
      { choose := fun k pkWord => pure { msg₀ := false, msg₁ := true, state := st k pkWord }
        guess := fun k state ctWord => pure (g k state ctWord) } bit security) = PMF.pure bit := by
  simp only [Encryption.eval_game, eval_keyGenSerialized_fst, pmf_norm,
    eval_encryptSerialized_serializePublicKey]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, e⟩ hkeys =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun c hc => ?_
  obtain ⟨s, x, x₀, hx, hx₀, rfl⟩ := mem_support_encrypt hc
  cases bit <;>
    simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg PMF.pure (hrec hkeys hx hx₀)

private theorem advantage_eq_one_of_eval_pure {experiment : Bool → ℕ → ProbComp Bool}
    {security : ℕ} (h : ∀ bit, ProbComp.eval (experiment bit security) = PMF.pure bit) :
    Encryption.advantage experiment security = 1 := by
  rw [Encryption.advantage, h false, h true, Game.advantage_pure_of_ne Bool.false_ne_true]

/-! ### Strict-PPT attack for degenerate `m = 0` or `n = 0` -/

/-- Uniform adversary reading only the leading ciphertext scalar `c₀` and rounding via
`LWE.decodeResidue`. When `m = 0` or `n = 0`, `pk.syndrome ⬝ᵥ s = 0` so `c₀` encrypts `bit`
without masking and this adversary recovers `bit` with probability `1`. -/
@[expose] def trivialScalarAdversary (w : ℕ → ℕ) : Encryption.Adversary where
  choose _ _ := pure { msg₀ := false, msg₁ := true, state := [] }
  guess security _ ctWord :=
    pure (LWE.decodeResidue (w security) (Cslib.Matrix.binaryEntry 1 (w security) ctWord 0 0))

/-- Whenever `w` is computable in polynomial time in unary, `trivialScalarAdversary w` is uniform
strict PPT. -/
theorem isPPT_trivialScalarAdversary {w : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary) :
    (trivialScalarAdversary w).IsPPT where
  choose := by realize_ppt [trivialScalarAdversary]
  guess := by realize_ppt [trivialScalarAdversary]

/-- Under `m k = 0 ∨ n k = 0`, `0 < w k`, and `4 * η k < 2 ^ w k`, the IND-CPA experiment against
`trivialScalarAdversary w` outputs the exact challenge bit `bit` with probability `1`. -/
theorem eval_game_trivialScalarAdversary {n m w η : ℕ → ℕ} {security : ℕ}
    (hdeg : m security = 0 ∨ n security = 0) (hw : 0 < w security)
    (hmargin : 4 * η security < 2 ^ w security) (bit : Bool) :
    ProbComp.eval (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) (trivialScalarAdversary w) bit
      security) = PMF.pure bit := by
  refine eval_game_pure_of_recovery fun {pk e} hkeys {s x x₀} _ hx₀ => ?_
  have hdot : pk.syndrome ⬝ᵥ s = 0 := by
    rcases hdeg with hm0 | hn0
    · rw [(mem_support_keyGen hkeys).1, publicKeyOf]
      have : IsEmpty (Fin (m security)) := hm0 ▸ Fin.isEmpty
      simp [dotProduct, _root_.Matrix.vecMul]
    · have : IsEmpty (Fin (n security)) := hn0 ▸ Fin.isEmpty
      simp [dotProduct]
  set c := encryptWithCoins pk bit s x x₀
  have hbin : Cslib.Matrix.binaryEntry 1 (w security) (serializeCiphertext c) 0 0 =
      c.scalar.val := by
    rw [show Cslib.Matrix.binaryEntry 1 (w security) (serializeCiphertext c) 0 0 =
        Cslib.Matrix.binaryEntry (m security + 1) (w security) (serializeCiphertext c) 0 0 by
          simp [Cslib.Matrix.binaryEntry],
      ← ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt (m security + 1) (w security) _ 0 0)]
    simpa [serializeCiphertext] using congrArg ZMod.val (Cslib.Matrix.binaryEntry_toBinary
      (_root_.Matrix.of fun _ : Fin 1 => Fin.cons c.scalar c.vector) 0 0)
  rw [hbin, ← LWE.decode]
  simpa [c, encryptWithCoins, hdot, LWE.encodeBit, add_comm] using
    LWE.decode_eq_of_error hw bit x₀ ((Nat.mul_le_mul_left 4 hx₀).trans_lt hmargin)

/-- Exact `advantage = 1` under `m k = 0 ∨ n k = 0`, `0 < w k`, and `4 * η k < 2 ^ w k`. -/
theorem advantage_game_trivialScalarAdversary_eq_one {n m w η : ℕ → ℕ} {security : ℕ}
    (hdeg : m security = 0 ∨ n security = 0) (hw : 0 < w security)
    (hmargin : 4 * η security < 2 ^ w security) :
    Encryption.advantage (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) (trivialScalarAdversary w)) security =
      1 :=
  advantage_eq_one_of_eval_pure (eval_game_trivialScalarAdversary hdeg hw hmargin)

/-- Concrete refutation for any resource predicate `Within` admitting `trivialScalarAdversary w`
at `(security, r)` with budget `ε security r < 1`. -/
theorem not_indcpaWithin_of_zeroDimOrSamples {Resource : Type*} {n m w η : ℕ → ℕ}
    {Within : ℕ → Resource → Encryption.Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {security : ℕ} {r : Resource}
    (hwWithin : Within security r (trivialScalarAdversary w))
    (hdeg : m security = 0 ∨ n security = 0) (hw : 0 < w security)
    (hmargin : 4 * η security < 2 ^ w security) (hε : ε security r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => keyGenSerialized (n j) (m j) (w j))
        (fun j => encryptSerialized (n j) (m j) (w j) (η j)) adversary false k))
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => keyGenSerialized (n j) (m j) (w j))
        (fun j => encryptSerialized (n j) (m j) (w j) (η j)) adversary true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt security r (trivialScalarAdversary w) hwWithin
    (hε.trans_eq (advantage_game_trivialScalarAdversary_eq_one hdeg hw hmargin).symm)

/-- Asymptotic `¬ Encryption.INDCPA` whenever `w` is unary polynomial-time computable and
`(m k = 0 ∨ n k = 0) ∧ 0 < w k ∧ 4 * η k < 2 ^ w k` holds infinitely often (strict necessity of
both `0 < n` and `0 < m`). -/
theorem not_indCPA_of_zeroDimOrSamples {n m w η : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hfreq : ∃ᶠ security in Filter.atTop,
      (m security = 0 ∨ n security = 0) ∧ 0 < w security ∧ 4 * η security < 2 ^ w security) :
    ¬ Encryption.INDCPA (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) := fun hind =>
  not_negligible_of_frequently_ge one_ne_zero
    (hfreq.mono fun _ ⟨hdeg, hwPos, hm⟩ =>
      (advantage_game_trivialScalarAdversary_eq_one hdeg hwPos hm).symm.le)
    (hind (trivialScalarAdversary w) (isPPT_trivialScalarAdversary hw))

/-! ### Computable `2 ^ m` binary-secret search (necessity of computational bounds) -/

/-- Search `BitString.enumList m` for a binary vector `bits` whose syndrome matches `pkWord`
(`castVector w (decodeSecret m bits) ᵥ* pk.matrix = pk.syndrome`). -/
@[expose] def findBinarySecret (n m w : ℕ) (pkWord : List Bool) : List Bool :=
  let pk := decodePublicKey n m w pkWord
  ((BitString.enumList m).find? fun bits =>
    decide ((publicKeyOf pk.matrix (decodeSecret m bits)).syndrome = pk.syndrome)).getD []

/-- Computable `2 ^ m`-candidate brute-force IND-CPA adversary: recovers an equivalent binary
decryption key via `findBinarySecret` and decrypts the challenge ciphertext with
`decryptSerialized`. -/
@[expose] def keySearchAdversary (n m w : ℕ → ℕ) : Encryption.Adversary where
  choose security pkWord :=
    pure { msg₀ := false, msg₁ := true,
           state := findBinarySecret (n security) (m security) (w security) pkWord }
  guess security skFound ctWord :=
    pure (decryptSerialized (m security) (w security) skFound ctWord)

/-- Whenever zero-error decryption holds (`0 < w k`, `4 * (m k * η k + η k) < 2 ^ w k`), the
computable `2 ^ m` search adversary `keySearchAdversary n m w` recovers `bit` with probability
`1`. -/
theorem eval_game_keySearchAdversary {n m w η : ℕ → ℕ} {security : ℕ}
    (hw : 0 < w security)
    (hmargin : 4 * (m security * η security + η security) < 2 ^ w security) (bit : Bool) :
    ProbComp.eval (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) (keySearchAdversary n m w) bit
      security) = PMF.pure bit := by
  refine eval_game_pure_of_recovery fun {pk e} hkeys {s x x₀} hx hx₀ => ?_
  supp_cases hkeys [keyGen] with ⟨A, -, bits, -, rfl, -⟩
  set pk := publicKeyOf A fun i => ((bits i).toNat : ℤ)
  obtain ⟨bits', hfind⟩ := Option.isSome_iff_exists.mp <|
    (List.find?_isSome (xs := BitString.enumList (m security)) (p := fun bs =>
      decide ((publicKeyOf pk.matrix (decodeSecret (m security) bs)).syndrome = pk.syndrome))).mpr
      ⟨List.ofFn bits, by simp [BitString.mem_enumList], by
        simp [pk, publicKeyOf, show decodeSecret (m security) (List.ofFn bits) =
          fun i => ((bits i).toNat : ℤ) from funext fun i => by simp [decodeSecret]]⟩
  rw [decryptSerialized_eq, decodeCiphertext_serializeCiphertext,
    show findBinarySecret (n security) (m security) (w security) (serializePublicKey pk) = bits' by
      simp [findBinarySecret, hfind],
    (PublicKey.ext rfl (by simpa [eq_comm] using List.find?_some hfind) :
      pk = publicKeyOf pk.matrix (decodeSecret (m security) bits'))]
  exact decrypt_encryptWithCoins _ _ _ s x x₀ hw
    (fun i => by simpa [decodeSecret] using Bool.toNat_le _) hx hx₀ (by simpa using hmargin)

/-- Exact `advantage = 1` for `keySearchAdversary n m w` whenever decryption works. -/
theorem advantage_game_keySearchAdversary_eq_one {n m w η : ℕ → ℕ} {security : ℕ}
    (hw : 0 < w security)
    (hmargin : 4 * (m security * η security + η security) < 2 ^ w security) :
    Encryption.advantage (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) (keySearchAdversary n m w)) security =
      1 :=
  advantage_eq_one_of_eval_pure (eval_game_keySearchAdversary hw hmargin)

/-- Concrete refutation showing computational hardness is necessary even when `m ≫ w * n`: any
`(Within, ε)` admitting `keySearchAdversary n m w` with `ε security r < 1` fails. -/
theorem not_indcpaWithin_keySearch {Resource : Type*} {n m w η : ℕ → ℕ}
    {Within : ℕ → Resource → Encryption.Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {security : ℕ} {r : Resource}
    (hwWithin : Within security r (keySearchAdversary n m w))
    (hw : 0 < w security)
    (hmargin : 4 * (m security * η security + η security) < 2 ^ w security)
    (hε : ε security r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => keyGenSerialized (n j) (m j) (w j))
        (fun j => encryptSerialized (n j) (m j) (w j) (η j)) adversary false k))
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => keyGenSerialized (n j) (m j) (w j))
        (fun j => encryptSerialized (n j) (m j) (w j) (η j)) adversary true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt security r (keySearchAdversary n m w) hwWithin
    (hε.trans_eq (advantage_game_keySearchAdversary_eq_one hw hmargin).symm)

/-! ### General noiseless IND-CPA break -/

open Classical in
/-- Linear-consistency IND-CPA adversary against noiseless dual-Regev encryption (`η = 0`,
`0 < w`): tests whether `(ct.vector, ct.scalar)` lies in the column span of
`(pk.matrix, pk.syndrome)` over `ZMod (2 ^ w)`. -/
@[expose] noncomputable def noiselessLinearCheckAdversary (n m w : ℕ → ℕ) :
    Encryption.Adversary where
  choose _ pkWord := pure { msg₀ := false, msg₁ := true, state := pkWord }
  guess security pkWord ctWord :=
    let pk := decodePublicKey (n security) (m security) (w security) pkWord
    let ct := decodeCiphertext (m security) (w security) ctWord
    pure (!decide (∃ s : Fin (n security) → ZMod (2 ^ w security),
      pk.matrix *ᵥ s = ct.vector ∧ pk.syndrome ⬝ᵥ s = ct.scalar))

/-- At `0 < w security` and `η security = 0`, `noiselessLinearCheckAdversary` recovers `bit` with
probability `1` for arbitrary `(n, m)`. -/
theorem eval_game_noiselessLinearCheckAdversary {n m w η : ℕ → ℕ} {security : ℕ}
    (hw : 0 < w security) (hη : η security = 0) (bit : Bool) :
    ProbComp.eval (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k))
      (noiselessLinearCheckAdversary n m w) bit security) = PMF.pure bit := by
  refine eval_game_pure_of_recovery fun {pk e} hkeys {s x x₀} hx hx₀ => ?_
  obtain ⟨hpk, -⟩ := mem_support_keyGen hkeys
  have hx' : x = 0 := funext fun i => Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hη ▸ hx i))
  have hx₀' : x₀ = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hη ▸ hx₀))
  subst hx' hx₀'
  have hzero : castVector (w security) (0 : Fin (m security) → ℤ) = 0 :=
    funext fun _ => Int.cast_zero
  rw [decodePublicKey_serializePublicKey, decodeCiphertext_serializeCiphertext]
  cases bit
  · simp only [Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨s, by simp [encryptWithCoins, hzero], by simp [encryptWithCoins, LWE.encodeBit]⟩
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    rintro ⟨s', hvec, hsc⟩
    have hvec' : pk.matrix *ᵥ s' = pk.matrix *ᵥ s := by simpa [encryptWithCoins, hzero] using hvec
    rw [hpk] at hsc
    simp only [encryptWithCoins, publicKeyOf, Int.cast_zero, add_zero,
      ← _root_.Matrix.dotProduct_mulVec, hvec'] at hsc
    exact LWE.encodeBit_true_ne_zero hw (add_eq_left.mp hsc.symm)

/-- Exact `advantage = 1` for `noiselessLinearCheckAdversary n m w` when `0 < w` and `η = 0`. -/
theorem advantage_game_noiselessLinearCheckAdversary_eq_one {n m w η : ℕ → ℕ} {security : ℕ}
    (hw : 0 < w security) (hη : η security = 0) :
    Encryption.advantage (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k))
      (noiselessLinearCheckAdversary n m w)) security = 1 :=
  advantage_eq_one_of_eval_pure (eval_game_noiselessLinearCheckAdversary hw hη)

/-- Concrete refutation showing nonzero noise (`0 < η`) is necessary even when `m ≫ w * n`: any
`(Within, ε)` admitting `noiselessLinearCheckAdversary n m w` with `ε security r < 1` fails. -/
theorem not_indcpaWithin_noiseless {Resource : Type*} {n m w η : ℕ → ℕ}
    {Within : ℕ → Resource → Encryption.Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {security : ℕ} {r : Resource}
    (hwWithin : Within security r (noiselessLinearCheckAdversary n m w))
    (hw : 0 < w security) (hη : η security = 0) (hε : ε security r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => keyGenSerialized (n j) (m j) (w j))
        (fun j => encryptSerialized (n j) (m j) (w j) (η j)) adversary false k))
      (fun adversary k => ProbComp.eval (Encryption.game
        (fun j => keyGenSerialized (n j) (m j) (w j))
        (fun j => encryptSerialized (n j) (m j) (w j) (η j)) adversary true k))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt security r (noiselessLinearCheckAdversary n m w) hwWithin
    (hε.trans_eq (advantage_game_noiselessLinearCheckAdversary_eq_one hw hη).symm)

end Cslib.Crypto.DualRegev
