/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Sloppy
public import CslibFrontier.Crypto.Computational.Encryption.KEMFromPKE.CCA
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Finite-Control Security, Query Bounds, and Tightness for `KEMFromPKE`

Concrete finite-control IND-CPA transfers, global (`∀ n`) query-count preservation across the CCA2
reduction, unconditional `1 - 2^(-keyLen n)` information-theoretic upper bounds (with real/ideal
distributions equal when `keyLen n = 0`), asymptotic `KEMINDCPA` recovery, and sharpness and
malleability refutations for `Cslib.Crypto.Encryption.encryptKeyEncaps`
(`CslibFrontier/Crypto/Computational/Encryption/KEMFromPKE.lean` and
`CslibFrontier/Crypto/Computational/Encryption/KEMFromPKE/CCA.lean`, [BonehShoup2023],
Exercises 11.9(e) and 12.5(f)).

## Scope and limitations

1. **Step toward `[BonehShoup2023]`, Exercise 11.9(e) (`#5293`):** like `KEMFromPKE`, the concrete
   and asymptotic IND-CPA PKE premises (`gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)`)
   quantify over all equal-length bit-string messages rather than only `keyLen n`-bit keys, and
   `kemRealGame` / `kemIdealGame` supply `(pk, (k, ct))` to the distinguisher rather than only
   `(k, ct)`.
2. **Global (`∀ n`) query-count preservation (`#4088`):**
   `Cslib.Crypto.Encryption.isQueryBounded_kemToCCAAdversary` transfers
   `∀ n, Game.WithinAllQueries n (Q n)` to `CCA2AdversaryOf.IsQueryBounded (fun _ => 0) Q` without
   an algorithmic or circuit bound. Because `Game.WithinAllQueries` imposes no runtime,
   computability, or control-size limit, query-only indistinguishability does not give non-trivial
   (`ε < 1`) security for correct PKE schemes; `not_kemCCA_withinAllQueries_plainKeyEncrypt`
   exhibits runtime-unbounded `Game.WithinAllQueries` ceiling sharpness for every `q : ℕ`, whereas
   asymptotic computational CCA2 security is
   `Cslib.Crypto.Encryption.WordINDCCA2.indistinguishable_encryptKeyEncaps`.
3. **Unconditional `1 - 2^(-keyLen n)` ceiling:**
   `Cslib.Crypto.Encryption.advantage_kemRealGameWith_kemIdealGameWith_encryptKeyEncaps_le` holds
   for `encryptKeyEncaps keyLen encrypt` with arbitrary unbounded `keyGen`, `encrypt`, and
   continuation `next` (no computational or correctness assumptions), and
   `Cslib.Crypto.Encryption.eval_kemRealGameWith_eq_kemIdealGameWith_of_keyLen_zero` collapses real
   and ideal distributions whenever `keyLen n = 0`. Both specialize directly to `kemRealGame` /
   `kemIdealGame` and `kemCCARealGame` / `kemCCAIdealGame`.
4. **Sloppy-encryption scope (`Cslib.Crypto.Encryption.sloppyEncrypt`):**
   `Cslib.Crypto.Encryption.indcpaControlWithin_sloppyEncrypt` stays here rather than modifying
   `CslibFrontier/Crypto/Computational/Encryption/CCA/Sloppy.lean`; `not_kemCCA_of_sloppyEncrypt`
   narrows `ctSpace` to supported honest ciphertexts of `keyLen n`-bit keys (`C_a × {0, 1}`);
   and `properSloppySpace` rejects `sloppyFlipDistinguisher`'s flipped-bit query with `0` advantage
   without proving completeness, polytime decidability, or general KEM-CCA2 security.

## Main definitions

* `Cslib.Crypto.Encryption.kemFromPKEControlProfile`,
  `Cslib.Crypto.Encryption.kemFromPKEChooseBudget`,
  `Cslib.Crypto.Encryption.kemFromPKEControlBudgets`: adversary-independent finite-control
  `StageControlProfile` and scalar `StageControlBudgets` lifts across `kemToPKEAdversary`.
* `Cslib.Crypto.Encryption.plainKeyEncrypt`, `Cslib.Crypto.Encryption.keyMatchDistinguisher`,
  `Cslib.Crypto.Encryption.keyMatchOracleDistinguisher`: `0`-query witness achieving exact
  CPA and CCA2 distinguishing advantage `1 - (2 ^ keyLen n)⁻¹`.
* `Cslib.Crypto.Encryption.properSloppySpace`, `Cslib.Crypto.Encryption.sloppyFlipDistinguisher`:
  canonical ciphertext guard (`ct.getLast? == some false`) and `1`-query KEM-CCA2 distinguisher
  for `Cslib.Crypto.Encryption.sloppyEncrypt` / `Cslib.Crypto.Encryption.sloppyDecrypt`, achieving
  advantage `1 - (2 ^ keyLen n)⁻¹` on supported honest ciphertext spaces admitting `_ ++ [true]`
  and `0` against `sloppyFlipDistinguisher` under `properSloppySpace`.

## Main results

* `Cslib.Crypto.Encryption.polynomiallyBounded_kemFromPKEChooseBudget`: polynomial closure for
  `kemFromPKEChooseBudget`.
* `Cslib.Crypto.Encryption.exists_withinStageControl_kemToPKEAdversary`: unified finite-control
  (`ControlProfile` and scalar `UpTo`) transfer across `kemToPKEAdversary` with fixed overheads.
* `Cslib.Crypto.Encryption.kemINDCPA_controlWithin_encryptKeyEncaps`,
  `Cslib.Crypto.Encryption.kemINDCPA_controlWithinUpTo_encryptKeyEncaps`,
  `Cslib.Crypto.Encryption.kemINDCPA_of_controlWithin_encryptKeyEncaps`: concrete finite-control
  IND-CPA transfers (`WithinStageControl` → `WithinDistinguisherControl`, both profile and `UpTo`)
  and asymptotic `KEMINDCPA` recovery (steps toward Exercise 11.9(e), `#5293`).
* `Cslib.Crypto.Encryption.isQueryBounded_kemToCCAAdversary`: global (`∀ n`) external
  decapsulation query-count preservation (`Game.WithinAllQueries` →
  `CCA2AdversaryOf.IsQueryBounded (fun _ => 0) Q`) across `kemToCCAAdversary`.
* `Cslib.Crypto.Encryption.advantage_kemRealGameWith_kemIdealGameWith_encryptKeyEncaps_le`,
  `Cslib.Crypto.Encryption.eval_kemRealGameWith_eq_kemIdealGameWith_of_keyLen_zero`:
  unconditional `≤ 1 - (2 ^ keyLen n)⁻¹` upper bound and `keyLen n = 0` real/ideal distribution
  identity across arbitrary unbounded continuations (`kemRealGame`/`kemIdealGame` and
  `kemCCARealGame`/`kemCCAIdealGame`).
* `Cslib.Crypto.Encryption.isPPTOn_plainKeyEncrypt`,
  `Cslib.Crypto.Encryption.exists_withinControlProfile_keyMatchDistinguisher`,
  `Cslib.Crypto.Encryption.isOraclePPT_keyMatchOracleDistinguisher`,
  `Cslib.Crypto.Encryption.withinAllQueries_keyMatchOracleDistinguisher`,
  `Cslib.Crypto.Encryption.advantage_kemRealGame_plainKeyEncrypt_eq`,
  `Cslib.Crypto.Encryption.advantage_kemCCARealGame_plainKeyEncrypt_eq`: efficiency/query bounds
  and exact `1 - (2 ^ keyLen n)⁻¹` CPA and `0`-query CCA2 advantage witnesses for
  `plainKeyEncrypt`.
* `Cslib.Crypto.Encryption.not_kemCPA_controlWithin_plainKeyEncrypt`,
  `Cslib.Crypto.Encryption.not_kemCCA_withinAllQueries_plainKeyEncrypt`: exact
  `1 - (2 ^ keyLen n)⁻¹` concrete sharpness refutations via `Game.IndistinguishableWithin.not_of_lt`
  (with `not_kemCCA_withinAllQueries_plainKeyEncrypt` explicitly runtime-unbounded across all
  `q : ℕ`).
* `Cslib.Crypto.Encryption.indcpaControlWithin_sloppyEncrypt`: adversary-independent finite-control
  IND-CPA preservation under `sloppyEncrypt` for general `(Msg, encMsg, valid)`.
* `Cslib.Crypto.Encryption.isOraclePPT_sloppyFlipDistinguisher`,
  `Cslib.Crypto.Encryption.withinAllQueries_sloppyFlipDistinguisher`,
  `Cslib.Crypto.Encryption.advantage_kemCCARealGame_sloppyEncrypt_eq`,
  `Cslib.Crypto.Encryption.not_kemCCA_of_sloppyEncrypt`,
  `Cslib.Crypto.Encryption.advantage_kemCCARealGame_properSloppySpace_sloppyFlip_zero`: `1`-query
  oracle-PPT certificates, exact `1 - (2 ^ keyLen n)⁻¹` malleable-bit CCA2 break and asymptotic
  `IsOraclePPT encBool` refutation over supported honest ciphertext spaces, and `properSloppySpace`
  `0`-advantage contrast for `sloppyFlipDistinguisher`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Exercise 11.9(e) (p. 461), Exercise 12.2 (p. 512), and
  Exercise 12.5(f) (p. 514).
-/

public section

namespace Cslib.Crypto.Encryption

open Filter Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Finite-control IND-CPA transfers and asymptotic recovery -/

section ConcreteCPA

/-- Finite-control `StageControlProfile` lifted across `kemToPKEAdversary`: Stage 1 uses the
fixed `kemToPKEChoose` profile `bChoose`, and Stage 2 wraps the KEM distinguisher with deterministic
preparation overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def kemFromPKEControlProfile (bChoose : ControlProfile)
    (kGlue sGlue c d : ℕ) (B : ControlProfile) : StageControlProfile where
  choose := bChoose
  guess := prepareControlProfile kGlue sGlue c d B

/-- Scalar `StageControlBudget` for `kemToPKEChoose` up to input length cap `chooseLen n`. -/
@[expose] def kemFromPKEChooseBudget (bChoose : ControlProfile) (chooseLen : ℕ → ℕ)
    (n : ℕ) : StageControlBudget where
  tapes := bChoose.tapes
  states := bChoose.states
  steps := stepEnvelope bChoose.profile (chooseLen n)

/-- Scalar `StageControlBudgets` lifted across `kemToPKEAdversary` up to `(chooseLen, guessLen)`.
-/
@[expose] def kemFromPKEControlBudgets (bChoose : ControlProfile) (kGlue sGlue c d : ℕ)
    (chooseLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (b : StageControlBudget)
    (n : ℕ) : StageControlBudgets where
  choose := kemFromPKEChooseBudget bChoose chooseLen n
  guess := prepareControlBudget kGlue sGlue c d
    (fun k => guessLen k (stepEnvelope bChoose.profile (chooseLen k))) b n

/-- `kemFromPKEChooseBudget` is polynomial whenever `bChoose.profile` and `chooseLen` are
polynomially bounded. -/
theorem polynomiallyBounded_kemFromPKEChooseBudget {bChoose : ControlProfile}
    {chooseLen : ℕ → ℕ} (hb : PolynomiallyBounded bChoose.profile)
    (hlen : PolynomiallyBounded chooseLen) :
    StageControlBudget.IsPolynomial (kemFromPKEChooseBudget bChoose chooseLen) :=
  ⟨fun _ => rfl, fun _ => rfl, (polynomiallyBounded_stepEnvelope hb).comp hlen⟩

private noncomputable def kemToPKEGuessPrep (p : ℕ × List Bool × List Bool) :
    ℕ × List Bool :=
  (p.1, encKEMChallenge (undelimit p.2.1, (dropDelimited p.2.1, p.2.2)))

private theorem kemToPKEGuessPrep_polytime :
    ComputableInPolyTime kemToPKEGuessPrep encGuessInput (encProd encUnary encBits) := by
  realize_ppt [kemToPKEGuessPrep]

/-- **Unified finite-control transfer across `kemToPKEAdversary`** (covering both `ControlProfile`
and length-capped scalar `StageControlBudgets`): given `ComputableInPolyTime keyLen`, fixed
overheads `(bChoose, kGlue, sGlue, c, d)` independent of the distinguisher and `n` lift
`WithinDistinguisherControl` to `WithinStageControl encBits` and `WithinDistinguisherControlUpTo`
to `WithinStageControlUpTo encBits`. -/
theorem exists_withinStageControl_kemToPKEAdversary {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    ∃ (bChoose : ControlProfile) (kGlue sGlue c d : ℕ),
      PolynomiallyBounded bChoose.profile ∧ 1 ≤ c ∧ 1 ≤ d ∧
        (∀ (n : ℕ) (B : ControlProfile) (distinguisher : Distinguisher),
          WithinDistinguisherControl n B distinguisher →
          WithinStageControl encBits n
            (kemFromPKEControlProfile bChoose kGlue sGlue c d B)
            (kemToPKEAdversary keyLen distinguisher)) ∧
        (∀ (chooseLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (n : ℕ)
          (b : StageControlBudget) (distinguisher : Distinguisher),
          WithinDistinguisherControlUpTo
            (fun k => gluePoly c d (guessLen k (stepEnvelope bChoose.profile (chooseLen k))))
            n b distinguisher →
          WithinStageControlUpTo encBits chooseLen guessLen n
            (kemFromPKEControlBudgets bChoose kGlue sGlue c d chooseLen guessLen b n)
            (kemToPKEAdversary keyLen distinguisher)) := by
  obtain ⟨bChoose, hbChoose, hchoose⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPTOn_kemToPKEChoose hkeyLen)
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprof, hup⟩ :=
    exists_withinControlProfile_prepare_upTo (output := encBool) kemToPKEGuessPrep_polytime
  refine ⟨bChoose, kGlue, sGlue, c, d, hbChoose, hc, hd,
    fun n B D hD => ⟨hchoose n, (hprof n B (fun x => D x.1 x.2) hD).congr fun _ => rfl⟩,
    fun chooseLen guessLen n b D hD =>
      ⟨⟨bChoose.profile, fun _ => le_stepEnvelope bChoose.profile, hchoose n⟩,
        let ⟨T, hT, hctrl⟩ := hup _ n b (fun x => D x.1 x.2) hD
        ⟨T, hT, hctrl.congr fun _ => rfl⟩⟩⟩

/-- **Finite-control concrete IND-CPA transfer for `encryptKeyEncaps` (`ControlProfile`):**
lifts concrete `WithinStageControl encBits` equal-length PKE security at error `ε` to concrete
`WithinDistinguisherControl` KEM-CPA security with upper-bound error
`ε n (kemFromPKEControlProfile bChoose kGlue sGlue c d B)`.

A step toward [BonehShoup2023], Exercise 11.9(e) (`#5293`), not the cited result: `hPKE` admits
all equal-length bit-string challenge pairs rather than only `keyLen n`-bit keys, and
`kemRealGame` / `kemIdealGame` give the distinguisher `pk` alongside `(k, ct)`. -/
theorem kemINDCPA_controlWithin_encryptKeyEncaps {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {ε : ℕ → StageControlProfile → ℝ≥0}
    (hPKE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A false n))
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A true n))
      (WithinStageControl encBits) ε)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    ∃ (bChoose : ControlProfile) (kGlue sGlue c d : ℕ),
      PolynomiallyBounded bChoose.profile ∧ 1 ≤ c ∧ 1 ≤ d ∧
        Game.IndistinguishableWithin
          (fun D n => ProbComp.eval (kemRealGame keyGen (encryptKeyEncaps keyLen encrypt) D n))
          (fun D n =>
            ProbComp.eval (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen encrypt) D n))
          WithinDistinguisherControl
          (fun n B => ε n (kemFromPKEControlProfile bChoose kGlue sGlue c d B)) := by
  obtain ⟨bChoose, kGlue, sGlue, c, d, hbChoose, hc, hd, hctrl, -⟩ :=
    exists_withinStageControl_kemToPKEAdversary hkeyLen
  exact ⟨bChoose, kGlue, sGlue, c, d, hbChoose, hc, hd, fun n B D hD =>
    (advantage_encryptKeyEncaps_eq ..).trans_le (hPKE n _ _ (hctrl n B D hD))⟩

/-- **Scalar length-capped finite-control IND-CPA transfer (`WithinStageControlUpTo` →
`WithinDistinguisherControlUpTo`):** lifts equal-length scalar budget PKE security into KEM-CPA
security with `stepEnvelope`-and-`gluePoly`-padded budget `kemFromPKEControlBudgets` and upper
bound `ε n (kemFromPKEControlBudgets ...)`. The conclusion constrains `D` on real game inputs when
`chooseLen` and `guessLen` cover the encoded PKE inputs `(n, pk)` and `(n, state, ct)`, and
requires `D`'s `b.steps` to cover `gluePoly c d (guessLen n (stepEnvelope bChoose.profile
(chooseLen n)))`.

A step toward [BonehShoup2023], Exercise 11.9(e) (`#5293`), not the cited result: `hPKE` admits
all equal-length bit-string challenge pairs rather than only `keyLen n`-bit keys. -/
theorem kemINDCPA_controlWithinUpTo_encryptKeyEncaps {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {chooseLen : ℕ → ℕ} {guessLen : ℕ → ℕ → ℕ} {ε : ℕ → StageControlBudgets → ℝ≥0}
    (hPKE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A false n))
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A true n))
      (WithinStageControlUpTo encBits chooseLen guessLen) ε)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    ∃ (bChoose : ControlProfile) (kGlue sGlue c d : ℕ),
      PolynomiallyBounded bChoose.profile ∧ 1 ≤ c ∧ 1 ≤ d ∧
        Game.IndistinguishableWithin
          (fun D n => ProbComp.eval (kemRealGame keyGen (encryptKeyEncaps keyLen encrypt) D n))
          (fun D n =>
            ProbComp.eval (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen encrypt) D n))
          (fun n b D => WithinDistinguisherControlUpTo
            (fun k => gluePoly c d (guessLen k (stepEnvelope bChoose.profile (chooseLen k))))
            n b D)
          (fun n b => ε n
            (kemFromPKEControlBudgets bChoose kGlue sGlue c d chooseLen guessLen b n)) := by
  obtain ⟨bChoose, kGlue, sGlue, c, d, hbChoose, hc, hd, -, hup⟩ :=
    exists_withinStageControl_kemToPKEAdversary hkeyLen
  exact ⟨bChoose, kGlue, sGlue, c, d, hbChoose, hc, hd, fun n b D hD =>
    (advantage_encryptKeyEncaps_eq ..).trans_le (hPKE n _ _ (hup chooseLen guessLen n b D hD))⟩

/-- **Asymptotic `KEMINDCPA` recovery from finite-control PKE security:** whenever the PKE scheme
satisfies `WithinStageControl encBits` equal-length IND-CPA with error negligible on every pair
of polynomially bounded stage profiles, `encryptKeyEncaps keyLen encrypt` satisfies `KEMINDCPA`.

A step toward [BonehShoup2023], Exercise 11.9(e) (`#5293`), not the cited result, because `hPKE`
covers all equal-length bit-string challenge pairs rather than only `keyLen n`-bit keys. -/
theorem kemINDCPA_of_controlWithin_encryptKeyEncaps {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {ε : ℕ → StageControlProfile → ℝ≥0}
    (hPKE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A false n))
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A true n))
      (WithinStageControl encBits) ε)
    (hneg : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
        Negligible fun n => ε n B)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    KEMINDCPA keyLen keyGen (encryptKeyEncaps keyLen encrypt) := by
  obtain ⟨bChoose, kGlue, sGlue, c, d, hbChoose, -, -, hconc⟩ :=
    kemINDCPA_controlWithin_encryptKeyEncaps hPKE hkeyLen
  intro D hD
  obtain ⟨B, hB, hwB⟩ := exists_withinControlProfile_of_isPPTOn hD
  have := hneg (kemFromPKEControlProfile bChoose kGlue sGlue c d B) hbChoose
    (polynomiallyBounded_prepareSteps hB)
  negligible using fun n => hconc n B D (hwB n)

end ConcreteCPA

/-! ### Query-count preservation and unconditional `1 - 2^(-keyLen n)` ceiling -/

section ConcreteCCAAndInformationTheoretic

/-- External decapsulation query-count preservation across `kemToCCAAdversary`: when
`distinguisher` satisfies `Game.WithinAllQueries n (Q n)` at every security parameter `n`,
`kemToCCAAdversary keyLen distinguisher` satisfies `CCA2AdversaryOf.IsQueryBounded (fun _ => 0) Q`
(`0` Phase-1 queries and at most `Q n` Phase-2 queries). -/
theorem isQueryBounded_kemToCCAAdversary (keyLen : ℕ → ℕ)
    {distinguisher : OracleDistinguisher} {Q : ℕ → ℕ}
    (hq : ∀ n, Game.WithinAllQueries n (Q n) distinguisher) :
    (kemToCCAAdversary keyLen distinguisher).IsQueryBounded (fun _ => 0) Q :=
  ⟨fun n pk => kemToCCAAdversary_choose_isQueryBounded keyLen distinguisher n pk,
    fun n _ _ => hq n _⟩

/-- **Unconditional `1 - 2^(-keyLen n)` information-theoretic upper bound** for
`encryptKeyEncaps keyLen encrypt` with arbitrary unbounded `keyGen`, `encrypt`, and continuation
`next` (no computational or correctness assumptions): because `kIdeal = k` occurs with
probability `2^(-keyLen n)` in the ideal experiment, no continuation separates `kemRealGameWith`
from `kemIdealGameWith` by more than `1 - (2 ^ keyLen n)⁻¹` (specializing directly to
`kemRealGame`/`kemIdealGame` and `kemCCARealGame`/`kemCCAIdealGame`). -/
theorem advantage_kemRealGameWith_kemIdealGameWith_encryptKeyEncaps_le
    (keyLen : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (next : ℕ → List Bool → List Bool → List Bool → List Bool → ProbComp Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemRealGameWith keyGen (encryptKeyEncaps keyLen encrypt) next n))
        (ProbComp.eval
          (kemIdealGameWith keyLen keyGen (encryptKeyEncaps keyLen encrypt) next n)) ≤
      1 - (2 ^ keyLen n : ℝ≥0)⁻¹ := by
  simp only [kemIdealGameWith, kemRealGameWith, encryptKeyEncaps, pmf_norm,
    BitString.eval_sampleList]
  refine Game.advantage_bind_le_nnreal _ _ _ fun keys =>
    Game.advantage_bind_le_of_support _ _ _ fun k hk =>
      Game.advantage_bind_le_nnreal _ _ _ fun ct => ?_
  simpa only [PMF.pure_bind] using Game.advantage_bind_le_of_closeTo (CloseTo.symm <|
    closeTo_pure_iff.mpr <| by
      simp [Probability.PMF.toOuterMeasure_compl, PMF.toOuterMeasure_apply_singleton,
        BitString.uniformList_apply, BitString.length_of_mem_support_uniformList hk,
        ENNReal.coe_sub, ENNReal.coe_inv (by positivity : (2 ^ keyLen n : ℝ≥0) ≠ 0)])
    (fun kIdeal => ProbComp.eval (next n keys.2 keys.1 kIdeal ct))

/-- Whenever `keyLen n = 0`, the real and ideal KEM experiments have identical distributions for
every continuation `next` (specializing directly to `kemRealGame`/`kemIdealGame` and
`kemCCARealGame`/`kemCCAIdealGame`). -/
theorem eval_kemRealGameWith_eq_kemIdealGameWith_of_keyLen_zero {keyLen : ℕ → ℕ} {n : ℕ}
    (hzero : keyLen n = 0) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (next : ℕ → List Bool → List Bool → List Bool → List Bool → ProbComp Bool) :
    ProbComp.eval (kemRealGameWith keyGen (encryptKeyEncaps keyLen encrypt) next n) =
      ProbComp.eval
        (kemIdealGameWith keyLen keyGen (encryptKeyEncaps keyLen encrypt) next n) := by
  simp [kemIdealGameWith, kemRealGameWith, encryptKeyEncaps,
    BitString.eval_sampleList, hzero, BitString.uniformList_zero]

end ConcreteCCAAndInformationTheoretic

/-! ### Sharpness and concrete break refutations -/

section SharpnessAndBreaks

/-- Plaintext-revealing encryption `plainKeyEncrypt _ _ m = pure m`: satisfies uniform strict PPT
and correctness (`decrypt _ _ c = some c`), while achieving the exact `1 - 2^(-keyLen n)` ceiling
with `0` queries. -/
@[expose] def plainKeyEncrypt (_ : ℕ) (_ : List Bool) (m : List Bool) : ProbComp (List Bool) :=
  pure m

/-- `plainKeyEncrypt` is uniformly strict PPT. -/
@[fun_prop] theorem isPPTOn_plainKeyEncrypt :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun p => plainKeyEncrypt p.1 p.2.1 p.2.2) := by
  ppt [plainKeyEncrypt]

/-- `0`-query closed distinguisher checking whether the KEM ciphertext equals the shown key. -/
def keyMatchDistinguisher : Distinguisher := fun _ input =>
  let key := undelimit (dropDelimited input)
  let ct := dropDelimited (dropDelimited input)
  pure (key == ct)

/-- Oracle-level lift of `keyMatchDistinguisher` making `0` decapsulation queries on all inputs. -/
def keyMatchOracleDistinguisher : OracleDistinguisher := fun n input =>
  ProbOracleComp.sample (keyMatchDistinguisher n input)

private theorem isPPT_keyMatchDistinguisher : IsPPT encBool keyMatchDistinguisher := by
  ppt [keyMatchDistinguisher]

/-- `keyMatchDistinguisher` runs within a single fixed polynomially bounded `ControlProfile`. -/
theorem exists_withinControlProfile_keyMatchDistinguisher :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B keyMatchDistinguisher :=
  exists_withinControlProfile_of_isPPTOn isPPT_keyMatchDistinguisher

/-- `keyMatchOracleDistinguisher` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_keyMatchOracleDistinguisher :
    IsOraclePPT encBool keyMatchOracleDistinguisher :=
  isPPT_keyMatchDistinguisher.isOraclePPTOn.isOraclePPT

/-- `keyMatchOracleDistinguisher` makes `0` external queries on every input, so it satisfies
`Game.WithinAllQueries n q` for every `n, q : ℕ`. -/
theorem withinAllQueries_keyMatchOracleDistinguisher (n q : ℕ) :
    Game.WithinAllQueries n q keyMatchOracleDistinguisher :=
  fun _ => (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le q)

private theorem succProbability_uniformList_eq_pure {m : ℕ} {k : List Bool} (hk : k.length = m) :
    Game.succProbability
        ((BitString.uniformList m).bind fun shown => PMF.pure (decide (shown = k))) =
      (2 ^ m : ℝ≥0)⁻¹ := by
  rw [Game.succProbability_eq_iff_apply_true_eq,
    Probability.PMF.bind_pure_decide_eq_apply_true', BitString.uniformList_apply, hk,
    ite_eq_left rfl, ENNReal.coe_inv (by positivity), ENNReal.coe_pow]
  rfl

/-- Against `plainKeyEncrypt`, `keyMatchDistinguisher` achieves exact KEM-CPA advantage
`1 - (2 ^ keyLen n)⁻¹`, matching `advantage_kemRealGameWith_kemIdealGameWith_encryptKeyEncaps_le`.
-/
theorem advantage_kemRealGame_plainKeyEncrypt_eq (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (n : ℕ) :
    Game.advantage
        (ProbComp.eval
          (kemRealGame keyGen (encryptKeyEncaps keyLen plainKeyEncrypt)
            keyMatchDistinguisher n))
        (ProbComp.eval
          (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen plainKeyEncrypt)
            keyMatchDistinguisher n)) =
      1 - (2 ^ keyLen n : ℝ≥0)⁻¹ := by
  simp only [kemRealGame, kemIdealGame, kemIdealGameWith, kemRealGameWith, encryptKeyEncaps,
    plainKeyEncrypt, keyMatchDistinguisher, encKEMChallenge, encProd_apply, encBits_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, pmf_norm, BitString.eval_sampleList,
    PMF.bind_const, Bool.beq_eq_decide_eq, decide_true]
  rw [Game.advantage_pure_true_left, Game.failProbability_eq]
  exact congrArg (1 - ·) (Game.succProbability_bind_eq_of_support _ fun _ hk =>
    succProbability_uniformList_eq_pure (BitString.length_of_mem_support_uniformList hk))

/-- Against `plainKeyEncrypt`, `keyMatchOracleDistinguisher` achieves the same exact KEM-CCA2
advantage `1 - (2 ^ keyLen n)⁻¹` with `0` decapsulation queries (and is `IsOraclePPT encBool` via
`isOraclePPT_keyMatchOracleDistinguisher`). -/
theorem advantage_kemCCARealGame_plainKeyEncrypt_eq (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemCCARealGame ctSpace keyGen
          (encryptKeyEncaps keyLen plainKeyEncrypt) decrypt keyMatchOracleDistinguisher n))
        (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
          (encryptKeyEncaps keyLen plainKeyEncrypt) decrypt keyMatchOracleDistinguisher n)) =
      1 - (2 ^ keyLen n : ℝ≥0)⁻¹ := by
  unfold keyMatchOracleDistinguisher
  rw [eval_kemCCARealGame_sample, eval_kemCCAIdealGame_sample]
  exact advantage_kemRealGame_plainKeyEncrypt_eq keyLen keyGen n

/-- **Concrete CPA sharpness refutation (`Game.IndistinguishableWithin.not_of_lt`):**
there exists a fixed polynomial `ControlProfile` `B` refuting any concrete finite-control KEM-CPA
bound `ε` with `ε n B < 1 - (2 ^ keyLen n)⁻¹` on `plainKeyEncrypt` (for instance `ε n B < 1/2`
whenever `1 ≤ keyLen n`). -/
theorem not_kemCPA_controlWithin_plainKeyEncrypt (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} {n : ℕ},
        ε n B < 1 - (2 ^ keyLen n : ℝ≥0)⁻¹ →
        ¬ Game.IndistinguishableWithin
          (fun D n => ProbComp.eval
            (kemRealGame keyGen (encryptKeyEncaps keyLen plainKeyEncrypt) D n))
          (fun D n => ProbComp.eval
            (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen plainKeyEncrypt) D n))
          WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hwB⟩ := exists_withinControlProfile_keyMatchDistinguisher
  refine ⟨B, hB, fun {ε} {n} hlt => Game.IndistinguishableWithin.not_of_lt n B
    keyMatchDistinguisher (hwB n) ?_⟩
  simpa [advantage_kemRealGame_plainKeyEncrypt_eq] using hlt

/-- **Runtime-unbounded all-`q` CCA2 ceiling sharpness (`Game.WithinAllQueries`):**
any `Game.WithinAllQueries` KEM-CCA2 bound `ε` on `plainKeyEncrypt` with
`ε n q < 1 - (2 ^ keyLen n)⁻¹` at some `(n, q)` is false, witnessed by the `0`-query
`IsOraclePPT encBool` distinguisher `keyMatchOracleDistinguisher`. Note that `Game.WithinAllQueries`
bounds only external query count with no runtime or control-size constraint. -/
theorem not_kemCCA_withinAllQueries_plainKeyEncrypt (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    {ε : ℕ → ℕ → ℝ≥0} {n q : ℕ} (hlt : ε n q < 1 - (2 ^ keyLen n : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (kemCCARealGame ctSpace keyGen
        (encryptKeyEncaps keyLen plainKeyEncrypt) decrypt D n))
      (fun D n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
        (encryptKeyEncaps keyLen plainKeyEncrypt) decrypt D n))
      Game.WithinAllQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n q keyMatchOracleDistinguisher
    (withinAllQueries_keyMatchOracleDistinguisher n q)
    (by simpa [advantage_kemCCARealGame_plainKeyEncrypt_eq] using hlt)

/-- Canonical ciphertext space `properSloppySpace` for `sloppyEncrypt`: ciphertexts whose
trailing bit is `false` (`ct.getLast? == some false`). Note that no completeness or
polytime-recognition lemma is proved here, and guarding against `sloppyFlipDistinguisher` alone does
not establish general KEM-CCA2 security. -/
@[expose] def properSloppySpace (_ : ℕ) (ct : List Bool) : Bool :=
  ct.getLast? == some false

private theorem sloppyAppendGuess_polytime :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => (p.1, p.2.1, p.2.2 ++ [false]))
      encGuessInput encGuessInput := by
  realize_ppt

/-- **`sloppyEncrypt` preserves finite-control IND-CPA** for arbitrary `(Msg, encMsg, valid)` with
adversary-, scheme-, and error-independent overheads `(kGlue, sGlue, c, d)`: whenever `encrypt` is
concretely `WithinStageControl encMsg` IND-CPA secure at error `ε`, `sloppyEncrypt encrypt` is
concretely IND-CPA secure with lifted `prepareControlProfile kGlue sGlue c d`. Kept here rather
than modifying `CslibFrontier/Crypto/Computational/Encryption/CCA/Sloppy.lean`. -/
theorem indcpaControlWithin_sloppyEncrypt :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {Msg : Type} {encMsg : Msg ↪ List Bool}
        (valid : ℕ → List Bool → Msg → Msg → Bool)
        {keyGen : ℕ → ProbComp (List Bool × List Bool)}
        {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
        {ε : ℕ → StageControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval (gameOn valid keyGen encrypt A false n))
          (fun A n => ProbComp.eval (gameOn valid keyGen encrypt A true n))
          (WithinStageControl encMsg) ε →
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval (gameOn valid keyGen (sloppyEncrypt encrypt) A false n))
          (fun A n => ProbComp.eval (gameOn valid keyGen (sloppyEncrypt encrypt) A true n))
          (WithinStageControl encMsg)
          (fun n B => ε n ⟨B.choose, prepareControlProfile kGlue sGlue c d B.guess⟩) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprof⟩ :=
    exists_withinControlProfile_prepare (output := encBool) sloppyAppendGuess_polytime
  refine ⟨kGlue, sGlue, c, d, hc, hd,
    fun {Msg} {_} valid {_ _ _} hPKE n B A ⟨hC, hG⟩ => ?_⟩
  let A' : AdversaryOf Msg := ⟨A.choose, fun k st ct => A.guess k st (ct ++ [false])⟩
  simpa only [gameOn, eval_sloppyEncrypt, A', apply_ite ProbComp.eval, pmf_norm] using
    hPKE n ⟨B.choose, prepareControlProfile kGlue sGlue c d B.guess⟩ A'
      ⟨hC, (hprof n B.guess (fun ⟨k, st, ct⟩ => A.guess k st ct) hG).congr fun _ => rfl⟩

/-- `1`-query adaptive KEM-CCA2 distinguisher querying the flipped-trailing-bit ciphertext
`ct.dropLast ++ [true]` and comparing the bounded decapsulation reply to `true :: key`. -/
def sloppyFlipDistinguisher : OracleDistinguisher := fun _ input => do
  let key := undelimit (dropDelimited input)
  let ct := dropDelimited (dropDelimited input)
  let reply ← List.take (key.length + 1) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), ct.dropLast ++ [true])
  return reply == true :: key

/-- `sloppyFlipDistinguisher` is uniform strict oracle PPT (`IsOraclePPT encBool`), reusing
`ComputableInDegree.bitsDropLast`. -/
theorem isOraclePPT_sloppyFlipDistinguisher : IsOraclePPT encBool sloppyFlipDistinguisher := by
  have := ComputableInDegree.bitsDropLast.computableInPolyTime
  realize_ppt [sloppyFlipDistinguisher]

/-- `sloppyFlipDistinguisher` makes at most `1` external query on every input
(`Game.WithinAllQueries`). -/
theorem withinAllQueries_sloppyFlipDistinguisher (n q : ℕ) (hq : 1 ≤ q) :
    Game.WithinAllQueries n q sloppyFlipDistinguisher := fun _ =>
  (ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0).mono hq

private theorem eval_kemCCAContinuation_sloppyFlip_eq (ctSpace : ℕ → List Bool → Bool)
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) (n : ℕ)
    (sk pk shown c₀ : List Bool) :
    ProbComp.eval (kemCCAContinuation ctSpace (sloppyDecrypt decrypt) sloppyFlipDistinguisher
      n sk pk shown (c₀ ++ [false])) =
      PMF.pure (decide (List.take (shown.length + 1) (encSilentOption encBits
        (if ctSpace n (c₀ ++ [true]) then decrypt n sk c₀ else none)) = true :: shown)) := by
  simp only [kemCCAContinuation, sloppyFlipDistinguisher, cca2Phase2Oracle, encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, List.dropLast_concat,
    Bool.beq_eq_decide_eq, decide_eq_false (by simp : c₀ ++ [true] ≠ c₀ ++ [false]),
    Bool.false_eq_true, ↓reduceIte, sloppyDecrypt_append_singleton, runWith_norm, pmf_norm]

/-- **Exact `1 - 2^(-keyLen n)` malleability break for `sloppyEncrypt`:** whenever `(keyGen,
encrypt, decrypt)` is correct on `keyLen n`-bit keys and `ctSpace n` accepts `c ++ [true]` for
every supported honest encryption `c` of a `keyLen n`-bit key, `sloppyFlipDistinguisher` breaks
KEM-CCA2 of `(keyGen, sloppyEncrypt encrypt, sloppyDecrypt decrypt)` with exact advantage
`1 - (2 ^ keyLen n)⁻¹` using `1` query. -/
theorem advantage_kemCCARealGame_sloppyEncrypt_eq {ctSpace : ℕ → List Bool → Bool}
    (keyLen : ℕ → ℕ) {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)} {n : ℕ}
    (hctSpace : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ m c, m.length = keyLen n → c ∈ (ProbComp.eval (encrypt n keys.1 m)).support →
        ctSpace n (c ++ [true]) = true)
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ m c, m.length = keyLen n → c ∈ (ProbComp.eval (encrypt n keys.1 m)).support →
        decrypt n keys.2 c = some m) :
    Game.advantage
        (ProbComp.eval (kemCCARealGame ctSpace keyGen
          (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
          (sloppyDecrypt decrypt) sloppyFlipDistinguisher n))
        (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
          (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
          (sloppyDecrypt decrypt) sloppyFlipDistinguisher n)) =
      1 - (2 ^ keyLen n : ℝ≥0)⁻¹ := by
  have hcont {keys k c₀ shown} (hkeys : keys ∈ (ProbComp.eval (keyGen n)).support)
      (hk : k.length = keyLen n) (hc₀ : c₀ ∈ (ProbComp.eval (encrypt n keys.1 k)).support)
      (hs : shown.length = keyLen n) :
      ProbComp.eval (kemCCAContinuation ctSpace (sloppyDecrypt decrypt) sloppyFlipDistinguisher
        n keys.2 keys.1 shown (c₀ ++ [false])) = PMF.pure (decide (shown = k)) := by
    simp [eval_kemCCAContinuation_sloppyFlip_eq, hctSpace keys hkeys k c₀ hk hc₀,
      hcorrect keys hkeys k c₀ hk hc₀, encSilentOption, ← hk.trans hs.symm, eq_comm]
  simp only [kemCCARealGame, kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, encryptKeyEncaps,
    eval_sloppyEncrypt, pmf_norm, BitString.eval_sampleList]
  rw [PMF.bind_eq_pure_of_forall_mem_support (b := true) fun keys hkeys =>
    PMF.bind_eq_pure_of_forall_mem_support fun k hk =>
      PMF.bind_eq_pure_of_forall_mem_support fun c₀ hc₀ =>
        (hcont hkeys (BitString.length_of_mem_support_uniformList hk) hc₀
          (BitString.length_of_mem_support_uniformList hk)).trans (by simp),
    Game.advantage_pure_true_left, Game.failProbability_eq]
  refine congrArg (1 - ·) (Game.succProbability_bind_eq_of_support _ fun keys hkeys =>
    Game.succProbability_bind_eq_of_support _ fun k hk =>
      Game.succProbability_bind_eq_of_support _ fun c₀ hc₀ => ?_)
  have hklen := BitString.length_of_mem_support_uniformList hk
  rw [PMF.bind_congr_on_support _ _ _ fun shown hshown =>
    hcont hkeys hklen hc₀ (BitString.length_of_mem_support_uniformList hshown)]
  exact succProbability_uniformList_eq_pure hklen

/-- **Asymptotic KEM-CCA2 refutation for `sloppyEncrypt`:** whenever `1 ≤ keyLen n`, `ctSpace n`
acceptance of `c ++ [true]` on supported honest encryptions of `keyLen n`-bit keys, and
`(keyGen n, encrypt n, decrypt n)` correctness hold frequently,
`(keyGen, sloppyEncrypt encrypt, sloppyDecrypt decrypt)` fails asymptotic `IsOraclePPT encBool`
KEM-CCA2 security (attaining advantage `≥ 1 / 2` frequently via `sloppyFlipDistinguisher`). -/
theorem not_kemCCA_of_sloppyEncrypt {ctSpace : ℕ → List Bool → Bool}
    (keyLen : ℕ → ℕ) {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hfreq : ∃ᶠ n in Filter.atTop, 1 ≤ keyLen n ∧
      (∀ keys ∈ (ProbComp.eval (keyGen n)).support,
        ∀ m c, m.length = keyLen n → c ∈ (ProbComp.eval (encrypt n keys.1 m)).support →
          ctSpace n (c ++ [true]) = true) ∧
      (∀ keys ∈ (ProbComp.eval (keyGen n)).support,
        ∀ m c, m.length = keyLen n → c ∈ (ProbComp.eval (encrypt n keys.1 m)).support →
          decrypt n keys.2 c = some m)) :
    ¬ Game.Indistinguishable
      (fun D n => ProbComp.eval (kemCCARealGame ctSpace keyGen
        (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
        (sloppyDecrypt decrypt) D n))
      (fun D n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
        (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
        (sloppyDecrypt decrypt) D n))
      (IsOraclePPT encBool) := by
  intro hind
  refine not_negligible_of_frequently_ge (c := 1 / 2) (by norm_num)
    (hfreq.mono fun n ⟨hn, hctSpace, hcorrect⟩ => ?_)
    (hind sloppyFlipDistinguisher isOraclePPT_sloppyFlipDistinguisher)
  rw [advantage_kemCCARealGame_sloppyEncrypt_eq keyLen hctSpace hcorrect]
  exact le_tsub_of_add_le_right ((add_le_add_right
    ((inv_le_inv₀ (by positivity) (by positivity : (0 : ℝ≥0) < 2)).mpr
      (by simpa using pow_le_pow_right₀ one_le_two hn)) (1 / 2)).trans_eq (by norm_num))

/-- **Ciphertext-space guard contrast for `sloppyFlipDistinguisher` (`properSloppySpace`):**
enforcing `properSloppySpace` rejects the out-of-space flipped trailing bit `_ ++ [true]` before
invoking `sloppyDecrypt`, reducing `sloppyFlipDistinguisher`'s advantage to `0` (without proving
general KEM-CCA2 security). -/
theorem advantage_kemCCARealGame_properSloppySpace_sloppyFlip_zero (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemCCARealGame properSloppySpace keyGen
          (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
          (sloppyDecrypt decrypt) sloppyFlipDistinguisher n))
        (ProbComp.eval (kemCCAIdealGame properSloppySpace keyLen keyGen
          (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
          (sloppyDecrypt decrypt) sloppyFlipDistinguisher n)) = 0 := by
  have hcont (sk pk shown c₀ : List Bool) :
      ProbComp.eval (kemCCAContinuation properSloppySpace (sloppyDecrypt decrypt)
        sloppyFlipDistinguisher n sk pk shown (c₀ ++ [false])) = PMF.pure false := by
    simp [eval_kemCCAContinuation_sloppyFlip_eq, properSloppySpace, encSilentOption]
  simp [kemCCARealGame, kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, encryptKeyEncaps,
    eval_sloppyEncrypt, pmf_norm, hcont, PMF.bind_const]

end SharpnessAndBreaks

end Cslib.Crypto.Encryption
