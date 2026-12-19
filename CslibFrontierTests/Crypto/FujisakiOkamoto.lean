/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NoCheck
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.SpreadNecessity
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event

/-!
# Fujisaki–Okamoto KEM Transform Tests (T, FO^⊥, FO-notbot, NoCheck)

Consolidated concrete, spreadness-necessity, no-check attack, and restricted-axiom
(`[propext]`) regression tests for the HHK17 modular Fujisaki–Okamoto transforms.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.FujisakiOkamoto

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability
open scoped NNReal ENNReal

/- ### 1. Concrete `Fin 8` Masked-Shift `ExplicitCoinPKE` -/

/-- Explicit-coin PKE over `Fin 8`: `Enc(pk, m; r) = (r, m + pk + r)` and
`Dec(sk, (r, y)) = some (y - sk - r)`. -/
def maskedShiftPKE : ExplicitCoinPKE (Fin 8) (Fin 8) (Fin 8) (Fin 8) (Fin 8 × Fin 8) where
  keyGen := do
    let k ← ProbComp.unifFin 7
    return (k, k)
  sampleCoins := ProbComp.unifFin 7
  encDet pk m r := (r, m + pk + r)
  dec sk c := some (c.2 - sk - c.1)

/-- `maskedShiftPKE` has zero decryption error on every supported key pair, message, and coin. -/
theorem maskedShiftPKE_deltaCorrect_zero : maskedShiftPKE.DeltaCorrect 0 := by
  refine maskedShiftPKE.deltaCorrect_zero_of_perfect fun pk sk hkeys m r _ => ?_
  simp only [maskedShiftPKE, ProbComp.eval_bind, ProbComp.eval_pure,
    _root_.PMF.mem_support_bind_iff, _root_.PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys
  obtain ⟨k, -, rfl, rfl⟩ := hkeys
  have hcancel : ∀ a b c : Fin 8, b + a + c - a - c = b := by decide
  exact congrArg some (hcancel sk m r)

/-- HHK17 FO parameter bundle wrapping `maskedShiftPKE` with uniform `Fin 8` messages and `Fin 16`
shared keys. -/
def maskedShiftScheme : Scheme (Fin 8) (Fin 8) (Fin 8) (Fin 8) (Fin 8 × Fin 8) (Fin 16) where
  pke := maskedShiftPKE
  sampleMsg := ProbComp.unifFin 7
  sampleKey := ProbComp.unifFin 15

/-- Deterministic test functions `G` and `H` for `FO^⊥` and `FO-notbot` unit tests. -/
def testG : Fin 8 → Fin 8 := fun _ => 0

/-- Read the message component of the shared HHK key oracle. -/
def testH : Fin 8 × (Fin 8 × Fin 8) → Fin 16 := fun mc => mc.1.castLE (by decide)

/-- Honest `T`, `FO^⊥`, and `FO-notbot` recovery on `maskedShiftScheme` at `pk = sk = 3`,
`m = 2`. -/
example :
    decT maskedShiftPKE testG 3 3 (encT maskedShiftPKE testG 3 2) = some 2 ∧
    maskedShiftScheme.decapsBot testG testH 3 3 (encT maskedShiftPKE testG 3 2) =
      some (2 : Fin 16) ∧
    maskedShiftScheme.decapsNotBot testG testH ⟨3, 3, 7⟩ (encT maskedShiftPKE testG 3 2) =
      (2 : Fin 16) := by
  refine ⟨decT_encT_eq_some maskedShiftPKE testG 3 3 2 (by decide), ?_, ?_⟩
  · exact (maskedShiftScheme.decapsBot_encT_eq_some testG testH 3 3 2 (by decide)).trans rfl
  · exact (maskedShiftScheme.decapsNotBot_encT_eq testG testH ⟨3, 3, 7⟩ 2 (by decide)).trans rfl

/-- Ciphertext `(1, 6)` decrypts to `some 2` under `maskedShiftPKE` (`pk = sk = 3`, non-canonical
coin `r = 1 ≠ testG 2 = 0`), yet `FO^⊥` rejects with `none` and `FO-notbot` outputs the fallback
key `testH (7, (1, 6)) = 7`. -/
example :
    maskedShiftPKE.dec 3 (1, 6) = some 2 ∧
    maskedShiftScheme.decapsBot testG testH 3 3 (1, 6) = none ∧
    maskedShiftScheme.decapsNotBot testG testH ⟨3, 3, 7⟩ (1, 6) = 7 := by
  have hbad : ∀ m', maskedShiftPKE.dec 3 (1, 6) = some m' →
      encT maskedShiftPKE testG 3 m' ≠ (1, 6) := by decide
  exact ⟨by decide,
    maskedShiftScheme.decapsBot_eq_none_of_reencrypt_ne testG testH 3 3 (1, 6) hbad,
    maskedShiftScheme.decapsNotBot_of_reencrypt_ne testG testH ⟨3, 3, 7⟩ (1, 6) hbad⟩

/-- `testG` as an oracle that records each query. -/
def logG (m : Fin 8) : StateM (List (Fin 8)) (Fin 8) := do
  modify (m :: ·)
  return testG m

/-- Decapsulation with oracle access: on the honest ciphertext `(0, 5)` and the non-canonical
`(1, 6)`, `decapsBotM` and `decapsNotBotM` query `G(2)` exactly once, and the rejected `(1, 6)`
keeps that query before returning `none` or the fallback key. With pure oracles, `decapsNotBotM`
is `decapsNotBot`. -/
example :
    (maskedShiftScheme.decapsBotM logG (pure ∘ testH) 3 3 (1, 6)).run [] = (none, [2]) ∧
    (maskedShiftScheme.decapsNotBotM logG (pure ∘ testH) ⟨3, 3, 7⟩ (1, 6)).run [] = (7, [2]) ∧
    (maskedShiftScheme.decapsNotBotM logG (pure ∘ testH) ⟨3, 3, 7⟩
      (encT maskedShiftPKE testG 3 2)).run [] = (2, [2]) ∧
    maskedShiftScheme.decapsNotBotM (m := Id) (pure ∘ testG) (pure ∘ testH) ⟨3, 3, 7⟩ (1, 6) =
      maskedShiftScheme.decapsNotBot testG testH ⟨3, 3, 7⟩ (1, 6) :=
  ⟨rfl, rfl, rfl, maskedShiftScheme.decapsNotBotM_pure testG testH _ _⟩

/- ### 2. `DeltaCorrect` Witnesses (Zero-Error, Tight Non-Zero `δ > 0`, Non-Tight, and Negative) -/

/-- Insecure deterministic identity PKE on `Fin 4`: `Enc((), m; ()) = m`, `Dec((), c) = some c`. -/
def identityPKE : ExplicitCoinPKE Unit Unit (Fin 4) Unit (Fin 4) where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ m _ := m
  dec _ c := some c

theorem identityPKE_deltaCorrect_zero : identityPKE.DeltaCorrect 0 := by
  refine identityPKE.deltaCorrect_zero_of_perfect ?_
  intro _ _ _ _ _ _
  rfl

/-- Toy PKE on `Fin 2` whose decryption always outputs `some 0`, failing on message `1`. -/
def alwaysZeroDecPKE : ExplicitCoinPKE Unit Unit (Fin 2) Unit (Fin 2) where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ m _ := m
  dec _ _ := some 0

/-- Negative `DeltaCorrect` witness: `alwaysZeroDecPKE` fails on `m = 1` with probability `1`,
so it is not `0`-correct. -/
theorem not_alwaysZeroDecPKE_deltaCorrect_zero : ¬ alwaysZeroDecPKE.DeltaCorrect 0 := by
  intro h
  have hkg : alwaysZeroDecPKE.keyGen = pure ((), ()) := rfl
  have hnonneg := alwaysZeroDecPKE.keyPairMaxFailProb_nonneg () ()
  have h0 : alwaysZeroDecPKE.keyPairMaxFailProb () () ≤ 0 := by
    simpa [ExplicitCoinPKE.DeltaCorrect, hkg, ENNReal.toReal_ofReal hnonneg] using h
  have h1 : (1 : ℝ) ≤ alwaysZeroDecPKE.keyPairMaxFailProb () () := by
    refine le_trans ?_ (alwaysZeroDecPKE.msgFailProb_le_keyPairMaxFailProb () () 1)
    simp [ExplicitCoinPKE.msgFailProb, alwaysZeroDecPKE]
  linarith

/-- Explicit-coin PKE on `Fin 2` with coin space `Fin 2` whose decryptor succeeds on coin `r = 0`
and fails (`none`) on coin `r = 1`, incurring decryption failure probability `1 / 2` on every
message. -/
def noisyCoinPKE : ExplicitCoinPKE Unit Unit (Fin 2) (Fin 2) (Fin 2 × Fin 2) where
  keyGen := pure ((), ())
  sampleCoins := ProbComp.unifFin 1
  encDet _ m r := (r, m)
  dec _ c := if c.1 = 0 then some c.2 else none

theorem noisyCoinPKE_msgFailProb (m : Fin 2) :
    noisyCoinPKE.msgFailProb () () m = 1 / 2 := by
  rw [ExplicitCoinPKE.msgFailProb, PMF.toOuterMeasure_apply_toReal, Fin.sum_univ_two]
  simp [noisyCoinPKE, ProbComp.eval_unifFin, PMF.uniformOfFintype_apply]

theorem noisyCoinPKE_keyPairMaxFailProb :
    noisyCoinPKE.keyPairMaxFailProb () () = 1 / 2 := by
  apply le_antisymm
  · rw [ExplicitCoinPKE.keyPairMaxFailProb, Finset.sup'_le_iff]
    intro m _
    exact le_of_eq (noisyCoinPKE_msgFailProb m)
  · exact le_trans (le_of_eq (noisyCoinPKE_msgFailProb 0).symm)
      (noisyCoinPKE.msgFailProb_le_keyPairMaxFailProb () () 0)

/-- Positive `δ > 0` witness (tight): `noisyCoinPKE` is `(1 / 2)`-correct. -/
theorem noisyCoinPKE_deltaCorrect_half : noisyCoinPKE.DeltaCorrect (1 / 2) := by
  have hkg : noisyCoinPKE.keyGen = pure ((), ()) := rfl
  simp [ExplicitCoinPKE.DeltaCorrect, hkg, noisyCoinPKE_keyPairMaxFailProb]

/-- Positive `δ > 0` witness (non-tight): `noisyCoinPKE` is `(3 / 4)`-correct. -/
theorem noisyCoinPKE_deltaCorrect_three_quarters : noisyCoinPKE.DeltaCorrect (3 / 4) :=
  noisyCoinPKE_deltaCorrect_half.mono (by norm_num)

/-- Negative witness: `noisyCoinPKE` is not `(1 / 4)`-correct. -/
theorem not_noisyCoinPKE_deltaCorrect_quarter : ¬ noisyCoinPKE.DeltaCorrect (1 / 4) := by
  intro h
  have hkg : noisyCoinPKE.keyGen = pure ((), ()) := rfl
  simp only [ExplicitCoinPKE.DeltaCorrect, hkg, ProbComp.expect_pure,
    noisyCoinPKE_keyPairMaxFailProb] at h
  norm_num at h

/- ### 3. `GammaSpread` and IND-CPA Witnesses -/

/-- Positive `GammaSpread` witness: `identityPKE` is `0`-spread (`2 ^ (-0) = 1`). -/
theorem identityPKE_gammaSpread_zero : identityPKE.GammaSpread 0 := by
  intro pk sk _ m c
  rw [neg_zero, Real.rpow_zero, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)

/-- Negative `GammaSpread` witness: `identityPKE` is not `1`-spread (`1 > 2 ^ (-1)`). -/
theorem not_identityPKE_gammaSpread_one : ¬ identityPKE.GammaSpread 1 := by
  intro h
  have h0 := h () () (by simp [identityPKE]) 0 0
  simp only [identityPKE, ProbComp.eval_pure, _root_.PMF.toOuterMeasure_pure_apply,
    Set.mem_ofPred_eq, ↓reduceIte, ENNReal.toReal_one] at h0
  norm_num at h0

/-- Distinguisher against `identityPKE` that checks whether the challenge ciphertext equals `1`
achieves two-message IND-CPA advantage `1` on challenge messages `(0, 1)`. -/
theorem identityPKE_indCpaAdvantage_eq_one :
    (Experiment.advantage (identityPKE.indCpaGame 0 1 false fun _ c => pure (decide (c = 1)))
      (identityPKE.indCpaGame 0 1 true fun _ c => pure (decide (c = 1))) : ℝ) = 1 := by
  rw [Experiment.coe_advantage]
  simp [ExplicitCoinPKE.indCpaGame, ExplicitCoinPKE.encrypt, identityPKE]

/-- A two-stage adversary against `identityPKE` that chooses `(0, 1)` and checks whether the
challenge ciphertext equals `1` has two-stage IND-CPA advantage `1`. -/
theorem identityPKE_cpaAdvantage_eq_one :
    (Experiment.advantage
      (identityPKE.toPKE.cpaExperiment (fun _ _ _ => true)
        (⟨fun _ => pure (⟨0, 1⟩, ()), fun _ c => pure (decide (c = 1))⟩ :
          TwoStage Unit (MessagePair (Fin 4)) (Fin 4) Bool Unit) false)
      (identityPKE.toPKE.cpaExperiment (fun _ _ _ => true)
        (⟨fun _ => pure (⟨0, 1⟩, ()), fun _ c => pure (decide (c = 1))⟩ :
          TwoStage Unit (MessagePair (Fin 4)) (Fin 4) Bool Unit) true) : ℝ) = 1 := by
  rw [Experiment.coe_advantage]
  simp [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
    identityPKE]

/- ### 4. ROM IND-CCA Games, Simulator Runs, and the CPA Reduction -/

/-- HHK17 FO scheme wrapping `identityPKE` with uniform `Fin 4` messages and `Fin 2` keys. -/
def identityScheme : Scheme Unit Unit (Fin 4) Unit (Fin 4) (Fin 2) where
  pke := identityPKE
  sampleMsg := ProbComp.unifFin 3
  sampleKey := pure 0

/-- ROM adversary against `identityScheme` that queries `G` on the challenge ciphertext `ch.ct`
(which equals the plaintext message in `identityPKE`), queries punctured decapsulation on `ch.ct`,
and outputs `true`. -/
def queryCiphertextGAdv : ROAdversary Unit (Fin 4) Unit (Fin 4) (Fin 2) :=
  fun ch => do
    let _ ← OracleComp.query (ROQuery.G ch.ct)
    let _ ← OracleComp.query (ROQuery.decaps ch.ct)
    return true

/-- `queryCiphertextGAdv` makes at most `1` query to `G` and `0` queries to `H`. -/
theorem queryCiphertextGAdv_bounds : ROQueryBounds queryCiphertextGAdv 1 0 := by
  intro ⟨_, cStar, _⟩
  refine ⟨?_, ?_⟩
  · exact (OracleComp.IsCostBounded.query (ROQuery.G cStar)).bind
      (fun _ => (OracleComp.IsCostBounded.query (ROQuery.decaps cStar)).bind
        fun _ => OracleComp.IsCostBounded.pure true 0)
  · exact (OracleComp.IsCostBounded.query (ROQuery.G cStar)).bind
      (fun _ => (OracleComp.IsCostBounded.query (ROQuery.decaps cStar)).bind
        fun _ => OracleComp.IsCostBounded.pure true 0)

/-- In the simulator run of the IND-CPA reduction, `queryCiphertextGAdv` queries `G` only at the
challenge ciphertext `c`, which is the encrypted message of `identityPKE`: the run finds `m` exactly
when `m = c`. -/
theorem identityScheme_simFilterHit (pk : Unit) (m c : Fin 4) :
    ProbComp.eval (identityScheme.simFilterHit (fun _ _ _ => true) queryCiphertextGAdv pk m c) =
      PMF.pure (decide (m = c)) := by
  simp [-bind_pure_comp, -_root_.PMF.bind_apply, Scheme.simFilterHit, queryCiphertextGAdv,
    identityScheme, Scheme.simFilterHandler, Scheme.simFilterDispatch, simHashG, ROQuery.dispatch]
  by_cases hm : m = c
  · simp [-_root_.PMF.bind_apply, StateT.run, RandomOracle.zoomStateT, identityPKE,
      memoize_of_none _ c [] rfl, hm]
  · simp [-_root_.PMF.bind_apply, StateT.run, RandomOracle.zoomStateT, identityPKE,
      memoize_of_none _ c [] rfl, List.lookup_cons, beq_eq_false_iff_ne.mpr hm, hm]

/-- **The two-stage IND-CPA reduction is exact on `queryCiphertextGAdv`**: `romCpaReduction`
built from `queryCiphertextGAdv` has IND-CPA advantage `3 / 4` against `identityPKE`. It always
finds `m₁` when the challenge encrypts `m₁`, and finds the independent uniform `m₁` with
probability `1 / 4` when the challenge encrypts `m₀`. -/
theorem identityScheme_cpaAdvantage_romCpaReduction :
    (Experiment.advantage
      (identityPKE.toPKE.cpaExperiment (fun _ _ _ => true)
        (identityScheme.romCpaReduction (.ofDeterministic queryCiphertextGAdv)) false)
      (identityPKE.toPKE.cpaExperiment (fun _ _ _ => true)
        (identityScheme.romCpaReduction (.ofDeterministic queryCiphertextGAdv)) true) : ℝ) =
      3 / 4 := by
  change (Experiment.advantage
    (identityScheme.pke.toPKE.cpaExperiment (fun _ _ _ => true)
      (identityScheme.romCpaReduction (.ofDeterministic queryCiphertextGAdv)) false)
    (identityScheme.pke.toPKE.cpaExperiment (fun _ _ _ => true)
      (identityScheme.romCpaReduction (.ofDeterministic queryCiphertextGAdv)) true) : ℝ) = 3 / 4
  rw [Experiment.coe_advantage]
  simp only [PKE.cpaExperiment, ProbComp.eval_bind, eval_lrExperiment, Scheme.romCpaReduction,
    Scheme.romFilterCpaReduction, RandomizedROAdversary.ofDeterministic, ExplicitCoinPKE.toPKE,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, identityScheme_simFilterHit, ite_true,
    MessagePair.select_false, MessagePair.select_true]
  simp [identityScheme, identityPKE, ExplicitCoinPKE.encrypt]
  norm_num [abs_of_neg]

/-- Variant of `identityScheme` with `sampleMsg := pure 0` and uniform `Fin 2` keys
(`ProbComp.unifFin 1`), used to witness positive `indCcaRomAdvantage`. -/
def identityUnifKeyScheme : Scheme Unit Unit (Fin 4) Unit (Fin 4) (Fin 2) where
  pke := identityPKE
  sampleMsg := pure 0
  sampleKey := ProbComp.unifFin 1

/-- ROM adversary that queries `H(false, c*, c*)` on the challenge ciphertext `c* = ch.ct` and
checks whether the returned key equals the challenge key `ch.key`. -/
def checkKeyHAdv : ROAdversary Unit (Fin 4) Unit (Fin 4) (Fin 2) :=
  fun ch => do
    let k ← OracleComp.query (ROQuery.H (false, ch.ct, ch.ct))
    return decide (k = ch.key)

/-- Positive-advantage witness for `indCcaRomAdvantage`: `checkKeyHAdv` distinguishes real from
random keys in `identityUnifKeyScheme` with advantage `1 / 2`. -/
theorem identityUnifKeyScheme_indCcaRomAdvantage_eq_half :
    (identityUnifKeyScheme.indCcaRomAdvantage (.ofDeterministic checkKeyHAdv) : ℝ) = 1 / 2 := by
  have hgame (b : Bool) :
      identityUnifKeyScheme.roIndCcaGame checkKeyHAdv b =
        (do
          let kReal ← ProbComp.unifFin 1
          let kRand ← ProbComp.unifFin 1
          return decide (kReal = if b then kRand else kReal)) := by
    simp [-bind_pure_comp, Scheme.roIndCcaGame, Scheme.keyGenNotBot, identityUnifKeyScheme,
      identityPKE, checkKeyHAdv, Scheme.roHandler, roHashH, ROQuery.dispatch]
    simp [StateT.run, RandomOracle.zoomStateT,
      memoize_of_some _ (false, (0 : Fin 4), (0 : Fin 4)) [((false, 0, 0), _)] _ rfl]
  rw [Scheme.indCcaRomAdvantage, RandomizedROAdversary.play_ofDeterministic,
    RandomizedROAdversary.play_ofDeterministic, hgame false, hgame true,
    Experiment.coe_advantage]
  simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_apply_toReal_tsum, tsum_fintype, ProbComp.eval_unifFin,
    PMF.uniformOfFintype_apply, Fintype.card_fin, _root_.PMF.pure_apply]
  rw [Fin.sum_univ_two]
  simp [Fin.sum_univ_two]
  norm_num

/-- Instantiating eager/lazy ROM IND-CCA equivalence and the one-wayness bound of the challenge
hop on `maskedShiftScheme`, whose messages are uniform on `Fin 8`. -/
example (A : ROAdversary (Fin 8) (Fin 8) (Fin 8) (Fin 8 × Fin 8) (Fin 16))
    (qG qH : ℕ) (hA : ROQueryBounds A qG qH) :
    maskedShiftScheme.indCcaRomAdvantage (.ofDeterministic A) =
      Game.advantage (maskedShiftScheme.eagerIndCcaGame A false)
        (maskedShiftScheme.eagerIndCcaGame A true) ∧
    Pr[maskedShiftScheme.simFilterOwExperiment (fun _ _ _ => true) A] ≤
      (Experiment.advantage
        (maskedShiftPKE.toPKE.cpaExperiment (fun _ _ _ => true)
          (maskedShiftScheme.romCpaReduction (.ofDeterministic A)) false)
        (maskedShiftPKE.toPKE.cpaExperiment (fun _ _ _ => true)
          (maskedShiftScheme.romCpaReduction (.ofDeterministic A)) true) : ℝ) +
      ((qG : ℝ) + (qH : ℝ)) / (Fintype.card (Fin 8) : ℝ) :=
  ⟨maskedShiftScheme.indCcaRomAdvantage_eq_eager A,
    maskedShiftScheme.succProbability_simFilterOwExperiment_le (fun _ _ _ => true)
      (.ofDeterministic A) (fun _ => hA) (by simp [maskedShiftScheme])⟩

/- ### 5. Axiom Hygiene Guards for Choice-Free Results -/

section
set_option linter.hashCommand false

/--
info: 'Cslib.Crypto.Protocols.FujisakiOkamoto.decT_encT_eq_some' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cslib.Crypto.Protocols.FujisakiOkamoto.decT_encT_eq_some

/--
info: 'Cslib.Crypto.Protocols.FujisakiOkamoto.encT_of_decT_eq_some' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cslib.Crypto.Protocols.FujisakiOkamoto.encT_of_decT_eq_some

/--
info: 'Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.decapsBot_encT_eq_some' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.decapsBot_encT_eq_some

/--
info: 'Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.decapsNotBot_encT_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.decapsNotBot_encT_eq

end

end CslibFrontierTests.Crypto.FujisakiOkamoto

end

section


open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability
open CslibFrontierTests.Crypto.FujisakiOkamoto
open scoped ENNReal NNReal

namespace CslibFrontierTests.Crypto.FujisakiOkamotoNotBot

/-- The FO parameter bundle of `identityScheme`: `identityPKE` with uniform `Fin 4` messages and
constant keys. -/
def notBotScheme : Scheme Unit Unit (Fin 4) Unit (Fin 4) (Fin 2) where
  pke := identityPKE
  sampleMsg := ProbComp.unifFin 3
  sampleKey := pure 0

/-- `notBotScheme` samples messages uniformly from `Fin 4`. -/
theorem notBotScheme_sampleMsg_uniform :
    ProbComp.eval notBotScheme.sampleMsg = PMF.uniformOfFintype (Fin 4) := by
  simp [notBotScheme]

/-- Instantiating `Scheme.indCcaRomAdvantage_le` with `qG = 1`, `qH = 0` and `δ = 0` on the
`0`-spread `identityPKE`: the IND-CCA advantage of `queryCiphertextGAdv` is at most twice the
IND-CPA advantage of the one reduction `romCpaReduction` plus `1 / 2`. -/
example :
    (notBotScheme.indCcaRomAdvantage (.ofDeterministic queryCiphertextGAdv) : ℝ) ≤
      2 * (Experiment.advantage
        (notBotScheme.pke.toPKE.cpaExperiment (fun _ _ _ => true)
          (notBotScheme.romCpaReduction (.ofDeterministic queryCiphertextGAdv)) false)
        (notBotScheme.pke.toPKE.cpaExperiment (fun _ _ _ => true)
          (notBotScheme.romCpaReduction (.ofDeterministic queryCiphertextGAdv)) true) : ℝ) +
      1 / 2 := by
  refine (notBotScheme.indCcaRomAdvantage_le (.ofDeterministic queryCiphertextGAdv)
    (fun _ => queryCiphertextGAdv_bounds) notBotScheme_sampleMsg_uniform
    identityPKE_deltaCorrect_zero).trans (le_of_eq ?_)
  simp only [Fintype.card_fin]
  norm_num

/- ### Informative `1 / 4` security-bound client with uniform keys -/

/-- Explicit-coin PKE over `Fin 16` with uniform coins `r ← Fin 16`, `Enc(m; r) = (m, r)`, and
`Dec((m, r)) = some m`. -/
def pairCoinPKE : ExplicitCoinPKE Unit Unit (Fin 16) (Fin 16) (Fin 16 × Fin 16) where
  keyGen := pure ((), ())
  sampleCoins := ProbComp.unifFin 15
  encDet _ m r := (m, r)
  dec _ c := some c.1

/-- `pairCoinPKE` is perfectly correct (`DeltaCorrect 0`). -/
theorem pairCoinPKE_deltaCorrect_zero : pairCoinPKE.DeltaCorrect 0 :=
  pairCoinPKE.deltaCorrect_zero_of_perfect fun _ _ _ _ _ _ => rfl

/-- `pairCoinPKE` is `4`-spread (`2 ^ (-4) = 1 / 16`) because each ciphertext `(m', r')` is hit by
at most one coin `r = r'` in `Fin 16`. -/
theorem pairCoinPKE_gammaSpread_four : pairCoinPKE.GammaSpread 4 := by
  intro pk sk _ m c
  have hsub : {r : Fin 16 | pairCoinPKE.encDet pk m r = c} ⊆ {c.2} := by
    intro r hr
    exact congrArg Prod.snd hr
  have hle : (ProbComp.eval pairCoinPKE.sampleCoins).toOuterMeasure
      {r : Fin 16 | pairCoinPKE.encDet pk m r = c} ≤ (16 : ℝ≥0∞)⁻¹ := by
    refine ((ProbComp.eval pairCoinPKE.sampleCoins).toOuterMeasure.mono hsub).trans ?_
    simp [pairCoinPKE, ProbComp.eval_unifFin, PMF.uniformOfFintype_apply]
  refine (ENNReal.toReal_mono (by simp) hle).trans (le_of_eq ?_)
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- `FO-notbot` parameter bundle over `pairCoinPKE` with uniform `Fin 16` messages and uniform
`Fin 2` keys. -/
def pairCoinScheme : Scheme Unit Unit (Fin 16) (Fin 16) (Fin 16 × Fin 16) (Fin 2) where
  pke := pairCoinPKE
  sampleMsg := ProbComp.unifFin 15
  sampleKey := ProbComp.unifFin 1

/-- `pairCoinScheme` samples messages uniformly from `Fin 16`. -/
theorem pairCoinScheme_sampleMsg_uniform :
    ProbComp.eval pairCoinScheme.sampleMsg = PMF.uniformOfFintype (Fin 16) := by
  simp [pairCoinScheme]

/-- ROM adversary that queries `H(false, 0, c*)` once (`qG = 0`, `qH = 1`) and tests whether the
reply equals the challenge key `k*`. -/
def probeZeroKeyAdv : ROAdversary Unit (Fin 16) (Fin 16) (Fin 16 × Fin 16) (Fin 2) :=
  fun ch => do
    let k ← OracleComp.query (ROQuery.H (false, 0, ch.ct))
    return decide (k = ch.key)

/-- `probeZeroKeyAdv` makes `0` queries to `G` and `1` query to `H`. -/
theorem probeZeroKeyAdv_bounds : ROQueryBounds probeZeroKeyAdv 0 1 := by
  intro ⟨_, cStar, kStar⟩
  refine ⟨?_, ?_⟩
  · exact (OracleComp.IsCostBounded.query (ROQuery.H (false, 0, cStar))).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0
  · exact (OracleComp.IsCostBounded.query (ROQuery.H (false, 0, cStar))).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0

/-- In the simulator run of the IND-CPA reduction, `probeZeroKeyAdv` always queries `simHashG` at
`0` and never at any other message, so `(st.gCache.lookup m₁).isSome` is constantly `0 == m₁`.
This holds for every decapsulation filter, since the adversary makes no decapsulation query. -/
theorem eval_simFilterHit_probeZeroKeyAdv
    (d : Unit → List (Fin 16 × Fin 16) → Fin 16 × Fin 16 → Bool) (pk : Unit) (m₁ : Fin 16)
    (cStar : Fin 16 × Fin 16) :
    ProbComp.eval (pairCoinScheme.simFilterHit d probeZeroKeyAdv pk m₁ cStar) =
      PMF.pure (decide (m₁ = 0)) := by
  simp only [Scheme.simFilterHit, probeZeroKeyAdv, Scheme.simFilterHandler,
    Scheme.simFilterDispatch, Scheme.simHashH, interp_norm, ProbComp.eval_bind, ProbComp.eval_pure,
    ROQuery.dispatch]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (decide (m₁ = 0)))
    fun kStar _ => ?_).trans (PMF.bind_const _ _)
  simp only [PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (decide (m₁ = 0)))
    fun z hz => ?_).trans (PMF.bind_const _ _)
  have hzca : z.2.gCache = [(0, z.1)] := by
    simp only [StateT.run, simHashG, RandomOracle.eval_zoomStateT_memoize,
      PMF.mem_support_map_iff] at hz
    obtain ⟨⟨r, c'⟩, hc', rfl⟩ := hz
    rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hc' with ⟨h, _⟩ | ⟨_, _, h⟩
    · simp at h
    · exact h
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (decide (m₁ = 0)))
    fun y hy => ?_).trans (PMF.bind_const _ _)
  have hyg : y.2.gCache = z.2.gCache := by
    by_cases henc : pairCoinScheme.pke.encDet pk 0 z.fst = cStar
    · simp only [StateT.run, henc, ↓reduceIte] at hy
      exact Scheme.simHashHq_gCache_eq _ _ _ _ hy
    · simp only [StateT.run, henc, ↓reduceIte] at hy
      exact Scheme.simHashHRaw_gCache_eq _ _ _ _ hy
  by_cases hm : m₁ = 0 <;> simp [hyg, hzca, hm]

/-- Because the simulator run of `probeZeroKeyAdv` ignores the challenge ciphertext, every IND-CPA
reduction `romFilterCpaReduction d` built from it has two-stage IND-CPA advantage `0` on
`pairCoinPKE`. -/
theorem pairCoinScheme_cpaAdvantage_probeZeroKeyAdv
    (d : Unit → List (Fin 16 × Fin 16) → Fin 16 × Fin 16 → Bool) :
    Experiment.advantage
      (pairCoinScheme.pke.toPKE.cpaExperiment (fun _ _ _ => true)
        (pairCoinScheme.romFilterCpaReduction d (.ofDeterministic probeZeroKeyAdv)) false)
      (pairCoinScheme.pke.toPKE.cpaExperiment (fun _ _ _ => true)
        (pairCoinScheme.romFilterCpaReduction d (.ofDeterministic probeZeroKeyAdv)) true) = 0 := by
  have heq : ProbComp.eval (pairCoinScheme.pke.toPKE.cpaExperiment (fun _ _ _ => true)
      (pairCoinScheme.romFilterCpaReduction d (.ofDeterministic probeZeroKeyAdv)) false) =
      ProbComp.eval (pairCoinScheme.pke.toPKE.cpaExperiment (fun _ _ _ => true)
        (pairCoinScheme.romFilterCpaReduction d (.ofDeterministic probeZeroKeyAdv)) true) := by
    simp only [PKE.cpaExperiment, ProbComp.eval_bind, eval_lrExperiment,
      Scheme.romFilterCpaReduction, RandomizedROAdversary.ofDeterministic, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, eval_simFilterHit_probeZeroKeyAdv, PMF.bind_const]
  rw [Experiment.advantage, heq]
  exact nnDist_self _

/-- **Informative security bound (`≤ 1 / 4`)**: with `qG = 0`, `qH = 1`, `δ = 0` and `|M| = 16`,
`Scheme.indCcaRomAdvantage_le` and `pairCoinScheme_cpaAdvantage_probeZeroKeyAdv` bound the ROM
IND-CCA advantage of `probeZeroKeyAdv` by `1 / 4`. -/
theorem pairCoinScheme_indCcaRomAdvantage_probeZeroKeyAdv_le :
    (pairCoinScheme.indCcaRomAdvantage (.ofDeterministic probeZeroKeyAdv) : ℝ) ≤ 1 / 4 := by
  have h := pairCoinScheme.indCcaRomAdvantage_le (.ofDeterministic probeZeroKeyAdv)
    (fun _ => probeZeroKeyAdv_bounds) pairCoinScheme_sampleMsg_uniform
    pairCoinPKE_deltaCorrect_zero
  rw [Scheme.romCpaReduction, pairCoinScheme_cpaAdvantage_probeZeroKeyAdv] at h
  refine h.trans (le_of_eq ?_)
  simp only [Fintype.card_fin, NNReal.coe_zero]
  norm_num

end CslibFrontierTests.Crypto.FujisakiOkamotoNotBot

end

section

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability
open CslibFrontierTests.Crypto.FujisakiOkamoto
open CslibFrontierTests.Crypto.FujisakiOkamotoNotBot
open scoped ENNReal NNReal

namespace CslibFrontierTests.Crypto.FujisakiOkamotoBot

/-- `probeZeroKeyAdv` makes `0` queries to `G`, `1` query to `H`, and `0` queries to `decaps`. -/
theorem probeZeroKeyAdv_fullBounds : ROFullQueryBounds probeZeroKeyAdv 0 1 0 := by
  refine ⟨probeZeroKeyAdv_bounds, fun ⟨_, cStar, _⟩ => ?_⟩
  exact OracleComp.IsCostBounded.liftBind (ROQuery.H (false, 0, cStar)) _ 0
    fun _ => OracleComp.IsCostBounded.pure _ 0

/-- The two-stage IND-CPA advantage of `romBotCpaReduction` built from `probeZeroKeyAdv` on
`pairCoinPKE` is `0`: the adversary makes no decapsulation query, so its simulator run ignores the
challenge ciphertext. -/
theorem pairCoinScheme_cpaAdvantage_romBotCpaReduction_probeZeroKeyAdv :
    Experiment.advantage
      (pairCoinScheme.pke.toPKE.cpaExperiment (fun _ _ _ => true)
        (pairCoinScheme.romBotCpaReduction (.ofDeterministic probeZeroKeyAdv)) false)
      (pairCoinScheme.pke.toPKE.cpaExperiment (fun _ _ _ => true)
        (pairCoinScheme.romBotCpaReduction (.ofDeterministic probeZeroKeyAdv)) true) = 0 :=
  pairCoinScheme_cpaAdvantage_probeZeroKeyAdv _

/-- **Informative `FO^⊥` security bound (`≤ 1 / 4`)**: with `qG = 0`, `qH = 1`, `qD = 0`, `δ = 0`,
`γ = 4`, and `|M| = 16`, `Scheme.indCcaBotAdvantage_le` bounds the ROM IND-CCA advantage of
`probeZeroKeyAdv` against `FO^⊥` by `1 / 4`. -/
theorem pairCoinScheme_indCcaBotAdvantage_probeZeroKeyAdv_le :
    (pairCoinScheme.indCcaBotAdvantage (.ofDeterministic probeZeroKeyAdv) : ℝ) ≤ 1 / 4 := by
  have h := pairCoinScheme.indCcaBotAdvantage_le (.ofDeterministic probeZeroKeyAdv)
    (fun _ => probeZeroKeyAdv_fullBounds) pairCoinScheme_sampleMsg_uniform
    pairCoinPKE_deltaCorrect_zero pairCoinPKE_gammaSpread_four
  rw [pairCoinScheme_cpaAdvantage_romBotCpaReduction_probeZeroKeyAdv] at h
  refine h.trans (le_of_eq ?_)
  simp only [Fintype.card_fin, NNReal.coe_zero]
  norm_num

/- ### Concrete checks for `unspreadPointPKE` and `probeDecapsAdv` -/

/-- Over `unspreadScheme pairCoinPKE 0` with uniform `Fin 16` messages, the 1-query decapsulation
probe `probeDecapsAdv` (`qG = 0, qH = 0, qD = 1`) distinguishes `eagerIndCcaBotGame` from
`simBotGame` with exact advantage `15 / 16`. -/
example (b : Bool) :
    (Game.advantage
      ((unspreadScheme pairCoinPKE 0 (ProbComp.unifFin 15) (ProbComp.unifFin 1)).eagerIndCcaBotGame
        probeDecapsAdv b)
      (ProbComp.eval ((unspreadScheme pairCoinPKE 0 (ProbComp.unifFin 15)
        (ProbComp.unifFin 1)).simBotGame probeDecapsAdv b)) : ℝ) = 15 / 16 := by
  rw [advantage_eagerIndCcaBotGame_simBotGame_probeDecapsAdv pairCoinPKE 0
    (ProbComp.unifFin 15) (ProbComp.unifFin 1) (by simp) b]
  simp only [Fintype.card_fin]
  norm_num

end CslibFrontierTests.Crypto.FujisakiOkamotoBot

end

section

namespace CslibFrontierTests.Crypto.FujisakiOkamotoNoCheck

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability
open scoped ENNReal

/-- A perfectly correct toy PKE: the ciphertext is the message. -/
def toyPKE : ExplicitCoinPKE Unit Unit (Fin 2 → Bool) Unit (Fin 2 → Bool) where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ m _ := m
  dec _ c := some c

/-- `toyPKE` is perfectly correct (`DeltaCorrect 0`). -/
theorem toyPKE_deltaCorrect_zero : toyPKE.DeltaCorrect 0 :=
  toyPKE.deltaCorrect_zero_of_perfect fun _ _ _ _ _ _ => rfl

/-- `toyPKE` is `0`-spread (`2 ^ (-0) = 1`). -/
theorem toyPKE_gammaSpread_zero : toyPKE.GammaSpread 0 := by
  intro pk sk _ m c
  rw [neg_zero, Real.rpow_zero, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)

/-- The `FO-notbot` scheme over `leakyPKE toyPKE` with uniform messages and keys. -/
noncomputable def toyScheme :
    Scheme Unit Unit (Fin 2 → Bool) Unit ((Fin 2 → Bool) × Option (Fin 2)) (Fin 8) :=
  ⟨leakyPKE toyPKE, ProbComp.uniform _, ProbComp.uniform _⟩

/- ### The bit-leaking PKE and property preservation -/

example (c : Fin 2 → Bool) : (leakyPKE toyPKE).dec () (c, none) = some c := rfl

example : (leakyPKE toyPKE).dec () (![false, true], some 1) = some fun _ => true := rfl

example : (leakyPKE toyPKE).dec () (![false, true], some 0) = some fun _ => false := rfl

/- ### Rejection with the re-encryption check vs acceptance without it -/

example (G : (Fin 2 → Bool) → Unit)
    (H : Bool × (Fin 2 → Bool) × ((Fin 2 → Bool) × Option (Fin 2)) → Fin 8)
    (dk : ImplicitSK Unit Unit (Fin 2 → Bool)) (c : Fin 2 → Bool) (i : Fin 2) :
    toyScheme.decapsNotBot G (fun mc => H (false, mc)) dk (c, some i) =
      H (false, dk.fallback, (c, some i)) ∧
    toyScheme.decapsNoCheck H dk (c, some i) = H (false, fun _ => c i, (c, some i)) :=
  ⟨decapsNotBot_leakyPKE_some toyPKE _ _ G (fun mc => H (false, mc)) dk c i,
   Scheme.decapsNoCheck_of_dec_eq_some _ H dk rfl⟩

/- ### Query bounds -/

example : ROQueryBounds
    (leakAdv (PK := Unit) (R := Unit) (CT := Fin 2 → Bool) (K := Fin 8) (n := 2)) 0 3 :=
  roQueryBounds_leakAdv

/- ### The attack -/

example : (5 / 8 : ℝ) ≤
    (Game.advantage (toyScheme.eagerNoCheckGame leakAdv false)
      (toyScheme.eagerNoCheckGame leakAdv true) : ℝ) := by
  have h := advantage_eagerNoCheckGame_leakAdv toyPKE (ProbComp.uniform _)
    (ProbComp.uniform (Fin 8)) (ProbComp.eval_uniform _) fun _ _ _ _ _ _ => rfl
  norm_num at h
  exact h

/-- Ordinary external `module` clients can unfold all six newly exposed definitions in
`FujisakiOkamoto.NoCheck` (`Scheme.decapsNoCheck`, `Scheme.eagerNoCheckOracle`,
`Scheme.eagerNoCheckGame`, `leakBits`, `leakAdv`, and `leakGuess`) by `rfl`. -/
example {PK SK M R CT K : Type} [DecidableEq M] [DecidableEq CT] [DecidableEq K]
    [Fintype M] [Finite R] [Fintype CT] [Finite K] {n : ℕ}
    (S : Scheme PK SK M R CT K) (G : M → R) (H : Bool × M × CT → K)
    (dk : ImplicitSK PK SK M) (cStar c : CT) (q : ROQuery M CT)
    (A : ROAdversary PK M R CT K) (b : Bool)
    (i : Fin n) (is : List (Fin n))
    (ch : KEM.Challenge PK (CT × Option (Fin n)) K)
    (H' : Bool × (Fin n → Bool) × (CT × Option (Fin n)) → K) (m : Fin n → Bool) :
    S.decapsNoCheck H dk c =
      (match S.pke.dec dk.sk c with
        | some m' => H (false, m', c)
        | none => H (false, dk.fallback, c)) ∧
    S.eagerNoCheckOracle G H dk cStar q =
      ROQuery.dispatch (_root_.PMF.pure ∘ G) (_root_.PMF.pure ∘ H)
        (fun x => _root_.PMF.pure (some (S.decapsNoCheck H dk x))) cStar q ∧
    S.eagerNoCheckGame A b =
      (do
        let (pk, dk') ← ProbComp.eval S.keyGenNotBot
        let G' ← S.coinTable
        let H'' ← S.keyTable (Bool × M × CT)
        let (cS, kReal) ← ProbComp.eval (S.encapsNotBot G' (fun mc => H'' (false, mc)) pk)
        let kRand ← ProbComp.eval S.sampleKey
        OracleComp.interpret (S.eagerNoCheckOracle G' H'' dk' cS)
          (A ⟨pk, cS, if b then kRand else kReal⟩)) ∧
    leakBits (R := R) (K := K) c (i :: is) =
      (do
        let d ← OracleComp.query (ROQuery.decaps (c, some i))
        let h ← OracleComp.query (ROQuery.H (false, fun _ => true, (c, some i)))
        let rest ← leakBits c is
        return (i, decide (d = some h)) :: rest) ∧
    leakAdv (PK := PK) (R := R) (CT := CT) (K := K) ch =
      (do
        let bits ← leakBits (R := R) (K := K) ch.ct.1 (List.finRange n)
        let k ← OracleComp.query (ROQuery.H (false, fun j => (bits.lookup j).getD false, ch.ct))
        return decide (k = ch.key)) ∧
    leakGuess H' m c i =
      decide (H' (false, fun _ => m i, (c, some i)) =
        H' (false, fun _ => true, (c, some i))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.FujisakiOkamotoNoCheck

end
