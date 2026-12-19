/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Reductions
public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.Encryption.Init
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Notation
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Tactic.GameHop.UntilBad
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap

/-!
# Authenticated Encryption Implies Chosen-Ciphertext Security (Boneh–Shoup Theorem 9.1)

This module proves that authenticated encryption implies adaptive chosen-ciphertext security, in
both the multi-query (`AE ⇒ CCA`) and one-time (`1AE ⇒ 1CCA`) settings, together with the
quantitative bounds (9.3') and (9.4') (dyadic-index variants of equations (9.3) and (9.4)) in the
decryption-query budget `Qd` ([BonehShoup2023], Section 9.2.3, Theorem 9.1, printed pp. 363–365).

## Main results

* `Cslib.Crypto.SymmetricCipher.advantage_ccaGame_le_sum`,
  `Cslib.Crypto.SymmetricCipher.advantage_ccaOneTimeGame_le_sum`: sum-over-indices quantitative
  `AE ⇒ CCA` and `1AE ⇒ 1CCA` bounds without `dyadicSize` overhead.
* `Cslib.Crypto.SymmetricCipher.advantage_ccaGame_ccaRejectGame_le_sum`,
  `Cslib.Crypto.SymmetricCipher.sum_succProbability_ccaToCIAtIndexAdversary_le`: the
  decryption-rejection difference-lemma hop and its dyadic averaging bound.
* `Cslib.Crypto.SymmetricCipher.eval_ciGame_ccaToCIAdversary`,
  `Cslib.Crypto.SymmetricCipher.eval_ciGame_ccaToCIHiddenBitAdversary`,
  `Cslib.Crypto.SymmetricCipher.eval_ciOneTimeGame_ccaToCIAdversary`,
  `Cslib.Crypto.SymmetricCipher.eval_ciOneTimeGame_ccaToCIHiddenBitAdversary`: uniform-mixture
  characterizations of `ccaToCIAdversary` and `ccaToCIHiddenBitAdversary`.
* `Cslib.Crypto.SymmetricCipher.advantage_ccaGame_le`,
  `Cslib.Crypto.SymmetricCipher.advantage_ccaGame_le_two_mul`,
  `Cslib.Crypto.SymmetricCipher.guessingAdvantage_guessBit_ccaGame_le`,
  `Cslib.Crypto.SymmetricCipher.guessingAdvantage_guessBit_ccaGame_le_two_mul`,
  `Cslib.Crypto.SymmetricCipher.advantage_ccaOneTimeGame_le`,
  `Cslib.Crypto.SymmetricCipher.advantage_ccaOneTimeGame_le_two_mul`,
  `Cslib.Crypto.SymmetricCipher.guessingAdvantage_guessBit_ccaOneTimeGame_le`,
  `Cslib.Crypto.SymmetricCipher.guessingAdvantage_guessBit_ccaOneTimeGame_le_two_mul`: quantitative
  bounds (9.3') and (9.4') for multi-query and one-time CCA security.
* `Cslib.Crypto.SymmetricCipher.AuthenticatedEncryption.indcca`,
  `Cslib.Crypto.SymmetricCipher.OneTimeAuthenticatedEncryption.oneTimeINDCCA`: asymptotic
  `AE ⇒ CCA` and `1AE ⇒ 1CCA` security ([BonehShoup2023], Theorem 9.1).

## Implementation notes

* **Unified policy-generic proof**: every intermediate step—the sticky-bad-flag game hop
  (`identicalUntilBad_ccaBadStepOn`), the planted decryption-query union bound
  (`bad_ccaBadStepOn_le_sum_planted`), the planted-handler simulation
  (`eval_ciGameOn_ccaToCIAtIndexAdversary_key`), the quantitative bounds, and the asymptotic
  reduction (`indccaOn`)—is proved once for an arbitrary encryption-admission policy
  `allow : List (List Bool) → Bool` and instantiated at `fun _ => true` (multi-query) and
  `List.isEmpty` (one-time).
* **Dyadic index factor**: because `ccaToCIAdversary` draws its index uniformly via
  `sampleDyadicIndex (Qd n - 1)` from fair coins, the CI term carries `dyadicSize (Qd n - 1)`
  (`2` when `Qd n ≤ 1`, and at most `2 * Qd n` when `Qd n ≥ 1`).
  `guessingAdvantage_guessBit_ccaGame_le_two_mul` and
  `guessingAdvantage_guessBit_ccaOneTimeGame_le_two_mul` split on `Qd n = 0` to recover the
  `2 * Qd n` bound uniformly across all `Qd n : ℕ`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Chapter 9, Section 9.2.3, Theorem 9.1 (pp. 363–365).
-/

public section

namespace Cslib.Crypto.SymmetricCipher

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

attribute [local enc_simps]
  ciOneTimeGame_eq_on ccaOneTimeGame_eq_on ccaOneTimeRejectGame_eq_on

/-! ### Policy-Generic Difference-Lemma Hop and Planted-Query Bound -/

/-- Named state record pairing the challenge-ciphertext log `queried` with the sticky decryption
forgery flag `bad` ([BonehShoup2023], Section 9.2.3, event $Z$ in Theorem 9.1). -/
private structure CCABadState where
  queried : List (List Bool)
  bad : Bool

private def CCABadState.badLens : StateLens CCABadState Bool :=
  ⟨(·.bad), fun s b => { s with bad := b }, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

@[local simp]
private theorem CCABadState.badLens_get (s : CCABadState) :
    CCABadState.badLens.get s = s.bad := rfl

/-- Halving a two-sided advantage bound via
`Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit`. -/
private theorem guessingAdvantage_guessBit_le_of_advantage_le {e e' : Bool → Experiment} {c : ℝ}
    (h : (Experiment.advantage (e false) (e true) : ℝ) ≤
      Experiment.advantage (e' false) (e' true) + 2 * c) :
    (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit e)) : ℝ) ≤
      Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit e')) + c := by
  have he : (Experiment.advantage (e false) (e true) : ℝ) =
      2 * Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit e)) :=
    mod_cast Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit e
  have he' : (Experiment.advantage (e' false) (e' true) : ℝ) =
      2 * Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit e')) :=
    mod_cast Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit e'
  linarith

section PolicyGenericEngine

variable (E : SymmetricCipher) (allow : List (List Bool) → Bool)

/-- Per-step kernel for `ccaOracleOn allow` (`reveal = true`) or `ccaRejectOracleOn allow`
(`reveal = false`), returning a per-call bad indicator in `CCABadState` that fires whenever a fresh
ciphertext `!st.queried.contains ct` decrypts to `some _`. -/
private noncomputable def ccaBadStepOn (reveal : Bool) (n : ℕ) (k : List Bool) (bit : Bool)
    (request : Bool × List Bool) (st : CCABadState) :
    PMF (List Bool × CCABadState) :=
  if request.1 then
    if st.queried.contains request.2 then
      PMF.pure ([], ⟨st.queried, false⟩)
    else
      let dec := E.decrypt n k request.2
      PMF.pure (if reveal then encSilentOption encBits dec else [], ⟨st.queried, dec.isSome⟩)
  else
    let m0 := undelimit request.2
    let m1 := dropDelimited request.2
    if allow st.queried && (m0.length == n) && (m1.length == n) then
      (ProbComp.eval (E.encrypt n k (if bit then m1 else m0))).map
        fun ct => (ct, ⟨ct :: st.queried, false⟩)
    else
      PMF.pure ([], ⟨st.queried, false⟩)

private theorem run_ccaBadStepOn_map (reveal : Bool) (n : ℕ) (k : List Bool) (bit : Bool)
    (program : FunctionOracleComp Bool Bool) (st : CCABadState) :
    (ProbOracleComp.runWith (CCABadState.badLens.latch (E.ccaBadStepOn allow reveal n k bit))
        program st).map (Prod.map id CCABadState.queried) =
      ProbOracleComp.runWith
        (fun q s => ProbComp.eval
          ((if reveal then E.ccaOracleOn else E.ccaRejectOracleOn) allow n k bit q s))
        program st.queried := by
  refine CCABadState.badLens.runWith_latch_map _ _ CCABadState.queried (fun _ _ => rfl)
    (fun request s _ => ?_) program st
  unfold ccaBadStepOn ccaOracleOn ccaRejectOracleOn
  cases hreq : request.1 <;> cases reveal <;>
    simp only [hreq, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
    simp [pmf_norm]

/-- Games 0 and 1 of Theorem 9.1 agree until `CCABadState.badLens.Bad`. -/
private theorem identicalUntilBad_ccaBadStepOn (n : ℕ) (k : List Bool) (bit : Bool) :
    ProbOracleComp.IdenticalUntilBad
      (CCABadState.badLens.latch (E.ccaBadStepOn allow false n k bit))
      (CCABadState.badLens.latch (E.ccaBadStepOn allow true n k bit))
      CCABadState.badLens.Bad := by
  refine CCABadState.badLens.probIdenticalUntilBad_latch _ _ fun request st _ _ s' hs' => ?_
  unfold ccaBadStepOn
  cases request.1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · rfl
  · cases hdec : E.decrypt n k request.2
    · simp
    · have hne : s' ≠ ⟨st.queried, true⟩ := fun h => by
        subst h
        simp at hs'
      simp [PMF.pure_apply, hne]

/-- Decryption-query union bound for [BonehShoup2023], Theorem 9.1, instantiated directly from
`ProbOracleComp.toOuterMeasure_bad_le_sum_planted_candidate_of_cost`. -/
private theorem bad_ccaBadStepOn_le_sum_planted {α : Type}
    (n : ℕ) (k : List Bool) (bit : Bool)
    {program : FunctionOracleComp Bool α} {Qd : ℕ}
    (hq : IsDecryptionQueryBounded program Qd) (queried : List (List Bool)) :
    (ProbOracleComp.runWith (CCABadState.badLens.latch (E.ccaBadStepOn allow false n k bit))
        program ⟨queried, false⟩).toOuterMeasure {x | CCABadState.badLens.Bad x.2} ≤
      ∑ j ∈ Finset.range Qd,
        (ProbOracleComp.runWith
            (ProbOracleComp.plantedHandler
              (fun q s => ProbComp.eval (E.ccaRejectOracleOn allow n k bit q s))
              Prod.fst Prod.snd [] (fun _ => []))
            program (ProbOracleComp.PlantedOracleState.init j [] queried)).bind
          (fun x => PMF.pure
            (!x.2.oracleState.contains x.2.planted.candidate &&
              (E.decrypt n k x.2.planted.candidate).isSome))
          true := by
  refine ProbOracleComp.toOuterMeasure_bad_le_sum_planted_candidate_of_cost
    (embed := fun s => (⟨s, false⟩ : CCABadState))
    (hembed := fun _ => Bool.false_ne_true)
    (sim := fun q s => ProbComp.eval (E.ccaRejectOracleOn allow n k bit q s))
    (isTarget := Prod.fst)
    (isBad := fun req s => !s.contains req.2 && (E.decrypt n k req.2).isSome)
    (extract := Prod.snd) (defaultCand := []) (dummyReply := fun _ => [])
    (win := fun ct s => !s.contains ct && (E.decrypt n k ct).isSome)
    (fun request s hgd => ?_) (fun _ _ _ hb => hb) hq queried
  rw [CCABadState.badLens.latch_of_false _ _ rfl]
  unfold ccaBadStepOn ccaRejectOracleOn
  cases hreq : request.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [pmf_norm]
  · simp only [hreq, Bool.true_and] at hgd
    simp only [↓reduceIte]
    by_cases hmem : s.contains request.2 = true
    · simp only [hmem, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
    · have hmem' : s.contains request.2 = false := Bool.eq_false_iff.mpr hmem
      simp only [hmem', Bool.not_false, Bool.true_and] at hgd
      simp only [hmem', Bool.false_eq_true, ↓reduceIte, hgd, ProbComp.eval_pure, PMF.pure_map]

/-- Running `ccaToCIAtIndexAdversary ctBound j bit adversary` in `ciGameOn allow` under key `k`
has the same winning distribution as `ProbOracleComp.plantedHandler`. -/
private theorem eval_ciGameOn_ccaToCIAtIndexAdversary_key
    (ctBound : ℕ → ℕ) (j : ℕ) (bit : Bool)
    (adversary : CCAAdversary) (n : ℕ) (k : List Bool)
    (hk : k ∈ (ProbComp.eval (E.keyGen n)).support)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (ProbOracleComp.runWith (fun q s => ProbComp.eval (E.ciEncryptionOracleOn allow n k q s))
        (ccaToCIAtIndexAdversary ctBound j bit adversary n []) []).bind
      (fun out => PMF.pure (!out.2.contains out.1 && (E.decrypt n k out.1).isSome)) =
      (ProbOracleComp.runWith
          (ProbOracleComp.plantedHandler
            (fun q s => ProbComp.eval (E.ccaRejectOracleOn allow n k bit q s))
            Prod.fst Prod.snd [] (fun _ => []))
          (adversary n []) (ProbOracleComp.PlantedOracleState.init j [] [])).bind
        (fun x => PMF.pure
          (!x.2.oracleState.contains x.2.planted.candidate &&
            (E.decrypt n k x.2.planted.candidate).isSome)) := by
  simp only [ccaToCIAtIndexAdversary, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    pmf_norm]
  have hsim := ProbOracleComp.runWith_run_interpret_map
    (ccaToCIHandler n (ctBound n) bit)
    (fun q s => ProbComp.eval (E.ciEncryptionOracleOn allow n k q s))
    (ProbOracleComp.plantedHandler
      (fun q s => ProbComp.eval (E.ccaRejectOracleOn allow n k bit q s))
      Prod.fst Prod.snd [] (fun _ => []))
    ProbOracleComp.PlantedOracleState.planted
    ProbOracleComp.PlantedOracleState.oracleState
    (fun request state => by
      unfold ccaToCIHandler ProbOracleComp.plantedHandler ccaRejectOracleOn ciEncryptionOracleOn
      dsimp only [StateT.run]
      cases state.planted.hasCaptured
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases request.1
        · dsimp only [StateLens.zoom, ProbOracleComp.PlantedOracleState.oracleStateLens]
          simp only [Bool.false_eq_true, ↓reduceIte, PMF.monad_map_eq_map]
          by_cases hlenEq : ((undelimit request.2).length == n &&
              (dropDelimited request.2).length == n) = true
          · rw [Bool.and_assoc, hlenEq, Bool.and_true]
            simp only [↓reduceIte, Functor.map_map, runWith_norm]
            obtain ⟨hm0, hm1⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hlenEq
            have hmbLen :
                (if bit then dropDelimited request.2 else undelimit request.2).length = n :=
              Bool.casesOn bit hm0 hm1
            cases allow state.oracleState
            · simp [pmf_norm]
            · simp only [hmbLen, beq_self_eq_true, Bool.true_and, ↓reduceIte, Prod.map_apply,
                id_eq, pmf_norm]
              refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
              rw [List.take_of_length_le (hctBound k hk _ hmbLen ct hct)]
          · simp [Bool.and_assoc, Bool.eq_false_iff.mpr hlenEq, runWith_norm, pmf_norm]
        · simp only [↓reduceIte, pmf_norm]
          split_ifs <;> simp [runWith_norm]
      · simp [runWith_norm])
    (adversary n []) (ProbOracleComp.PlantedOracleState.init j [] [])
  dsimp only [ProbOracleComp.PlantedOracleState.init] at hsim ⊢
  rw [hsim]
  simp only [pmf_norm]

/-- The decryption-rejection hop for an admission policy `allow`. -/
private theorem advantage_ccaGameOn_ccaRejectGameOn_le_sum
    (ctBound Qd : ℕ → ℕ) (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Adv[E.ccaGameOn allow adversary bit n, E.ccaRejectGameOn allow adversary bit n] : ℝ) ≤
      ∑ j ∈ Finset.range (Qd n),
        (Game.succProbability
          (ProbComp.eval (E.ciGameOn allow (ccaToCIAtIndexAdversary ctBound j bit adversary) n)) :
          ℝ) := by
  have hrun (reveal : Bool) (k : List Bool) :
      (ProbOracleComp.runWith
          (fun q s => ProbComp.eval
            ((if reveal then E.ccaOracleOn else E.ccaRejectOracleOn) allow n k bit q s))
          (adversary n []) []).bind (fun out => PMF.pure out.1) =
        (ProbOracleComp.runWith (CCABadState.badLens.latch (E.ccaBadStepOn allow reveal n k bit))
          (adversary n []) ⟨[], false⟩).bind (fun out => PMF.pure out.1) := by
    rw [← E.run_ccaBadStepOn_map allow reveal n k bit (adversary n []) ⟨[], false⟩, PMF.bind_map]
    rfl
  suffices hclose : CloseTo (ProbComp.eval (E.ccaGameOn allow adversary bit n))
      (ProbComp.eval (E.ccaRejectGameOn allow adversary bit n))
      ↑(∑ j ∈ Finset.range (Qd n), Game.succProbability
        (ProbComp.eval
          (E.ciGameOn allow (ccaToCIAtIndexAdversary ctBound j bit adversary) n))) by
    exact_mod_cast Game.closeTo_iff_advantage_le.mp hclose
  simp only [ccaGameOn, ccaRejectGameOn, runWith_norm, pmf_norm]
  refine (CloseTo.bind_right_tsum (err := fun k => ∑ j ∈ Finset.range (Qd n),
    ((ProbOracleComp.runWith (fun q s => ProbComp.eval (E.ciEncryptionOracleOn allow n k q s))
        (ccaToCIAtIndexAdversary ctBound j bit adversary n []) []).bind
      fun out => PMF.pure (!out.2.contains out.1 && (E.decrypt n k out.1).isSome)) true)
    (ProbComp.eval (E.keyGen n)) fun k hk => ?_).mono (le_of_eq ?_)
  · have htrue := hrun true k
    have hfalse := hrun false k
    simp only [↓reduceIte, Bool.false_eq_true] at htrue hfalse
    rw [htrue, hfalse]
    until_bad using identicalUntilBad_ccaBadStepOn E allow n k bit
    refine (bad_ccaBadStepOn_le_sum_planted E allow n k bit hq []).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_ciGameOn_ccaToCIAtIndexAdversary_key E allow ctBound j bit adversary n k hk hctBound]
  · push_cast
    simp only [ciGameOn, Game.coe_succProbability_ennreal, runWith_norm, pmf_norm, PMF.bind_apply,
      Finset.mul_sum]
    exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

section OnBounds

variable (ctBound Qd : ℕ → ℕ) (adversary : CCAAdversary) (n : ℕ)

private theorem eval_ciGameOn_ccaToCIAdversary (bit : Bool) :
    ProbComp.eval (E.ciGameOn allow (ccaToCIAdversary ctBound Qd bit adversary) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Qd n - 1)))).bind
        (fun i => ProbComp.eval
          (E.ciGameOn allow (ccaToCIAtIndexAdversary ctBound i.val bit adversary) n)) := by
  simp only [ciGameOn, ccaToCIAdversary, runWith_norm, ProbComp.eval_sampleDyadicIndex, pmf_norm]
  pmf_swap

private theorem sum_succProbability_ciGameOn_ccaToCIAtIndexAdversary_le (bit : Bool) :
    (∑ j ∈ Finset.range (Qd n),
      (Game.succProbability
        (ProbComp.eval (E.ciGameOn allow (ccaToCIAtIndexAdversary ctBound j bit adversary) n)) :
        ℝ)) ≤
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGameOn allow (ccaToCIAdversary ctBound Qd bit adversary) n)) :
          ℝ) := by
  have hcap : (dyadicSize (Qd n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (dyadicSize_pos (Qd n - 1)).ne'
  rw [eval_ciGameOn_ccaToCIAdversary, Game.succProbability_uniform, NNReal.coe_div,
    NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin, mul_div_cancel₀ _ hcap,
    Fin.sum_univ_eq_sum_range (fun j => (Game.succProbability
      (ProbComp.eval (E.ciGameOn allow (ccaToCIAtIndexAdversary ctBound j bit adversary) n)) : ℝ))]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_)
    fun _ _ _ => NNReal.coe_nonneg _
  exact Nat.le_trans (Nat.sub_le_iff_le_add.mp (le_refl (Qd n - 1))) (lt_dyadicSize (Qd n - 1))

private theorem eval_ciGameOn_ccaToCIHiddenBitAdversary :
    ProbComp.eval (E.ciGameOn allow (ccaToCIHiddenBitAdversary ctBound Qd adversary) n) =
      (PMF.uniformOfFintype Bool).bind
        (fun bit =>
          ProbComp.eval (E.ciGameOn allow (ccaToCIAdversary ctBound Qd bit adversary) n)) := by
  simp only [ciGameOn, ccaToCIHiddenBitAdversary, runWith_norm, BitString.eval_sampleList,
    BitString.uniformList_succ 0, BitString.uniformList_zero, pmf_norm]
  pmf_swap with bit k
  cases bit <;> rfl

variable (cpa : Bool → ProbComp Bool)
  (hcpa : ∀ bit, ProbComp.eval (cpa bit) = ProbComp.eval (E.ccaRejectGameOn allow adversary bit n))
  (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
  (hctBound : E.CiphertextLengthLE n (ctBound n))
include hcpa hq hctBound

private theorem advantage_ccaGameOn_le_sum :
    (Adv[E.ccaGameOn allow adversary false n, E.ccaGameOn allow adversary true n] : ℝ) ≤
      (∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
        (E.ciGameOn allow (ccaToCIAtIndexAdversary ctBound j false adversary) n)) : ℝ)) +
      (Adv[cpa false, cpa true] : ℝ) +
      ∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
        (E.ciGameOn allow (ccaToCIAtIndexAdversary ctBound j true adversary) n)) : ℝ) := by
  have hfalse :=
    E.advantage_ccaGameOn_ccaRejectGameOn_le_sum allow ctBound Qd adversary false n hq hctBound
  have htrue :=
    E.advantage_ccaGameOn_ccaRejectGameOn_le_sum allow ctBound Qd adversary true n hq hctBound
  rw [hcpa false, hcpa true]
  game_trans
    [ProbComp.eval (E.ccaRejectGameOn allow adversary false n),
     ProbComp.eval (E.ccaRejectGameOn allow adversary true n)]
    using [hfalse, le_rfl, htrue]

private theorem advantage_ccaGameOn_le :
    (Adv[E.ccaGameOn allow adversary false n, E.ccaGameOn allow adversary true n] : ℝ) ≤
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGameOn allow (ccaToCIAdversary ctBound Qd false adversary) n)) :
          ℝ) +
      (Adv[cpa false, cpa true] : ℝ) +
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGameOn allow (ccaToCIAdversary ctBound Qd true adversary) n)) :
          ℝ) := by
  have h := E.advantage_ccaGameOn_le_sum allow ctBound Qd adversary n cpa hcpa hq hctBound
  have hfalse :=
    E.sum_succProbability_ciGameOn_ccaToCIAtIndexAdversary_le allow ctBound Qd adversary n false
  have htrue :=
    E.sum_succProbability_ciGameOn_ccaToCIAtIndexAdversary_le allow ctBound Qd adversary n true
  linarith

private theorem advantage_ccaGameOn_le_two_mul :
    (Adv[E.ccaGameOn allow adversary false n, E.ccaGameOn allow adversary true n] : ℝ) ≤
      (Adv[cpa false, cpa true] : ℝ) +
      2 * (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGameOn allow (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) :
          ℝ) := by
  have hmain := E.advantage_ccaGameOn_le allow ctBound Qd adversary n cpa hcpa hq hctBound
  have havg : 2 * (Game.succProbability
      (ProbComp.eval (E.ciGameOn allow (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) : ℝ) =
      (Game.succProbability
        (ProbComp.eval (E.ciGameOn allow (ccaToCIAdversary ctBound Qd false adversary) n)) : ℝ) +
      (Game.succProbability
        (ProbComp.eval (E.ciGameOn allow (ccaToCIAdversary ctBound Qd true adversary) n)) : ℝ) := by
    rw [eval_ciGameOn_ccaToCIHiddenBitAdversary, Game.succProbability_uniform,
      NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_bool, Fintype.sum_bool]
    ring
  linear_combination hmain - (dyadicSize (Qd n - 1) : ℝ) * havg

private theorem guessingAdvantage_guessBit_ccaGameOn_le_two_mul :
    (Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaGameOn allow adversary b n)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit cpa)) : ℝ) +
      2 * (Qd n : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGameOn allow (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) :
          ℝ) := by
  rcases Nat.eq_zero_or_pos (Qd n) with h0 | hpos
  · have h := E.advantage_ccaGameOn_le_sum allow ctBound Qd adversary n cpa hcpa hq hctBound
    simp only [h0, Finset.range_zero, Finset.sum_empty, zero_add, add_zero] at h
    simpa only [h0, Nat.cast_zero, mul_zero, zero_mul] using
      guessingAdvantage_guessBit_le_of_advantage_le (by simpa only [mul_zero, add_zero] using h)
  · have hci := NNReal.coe_nonneg (Game.succProbability
      (ProbComp.eval (E.ciGameOn allow (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)))
    have hd : (dyadicSize (Qd n - 1) : ℝ) ≤ 2 * (Qd n : ℝ) := by
      exact_mod_cast (dyadicSize_le (Qd n - 1)).trans_eq (by lia)
    have h94 := guessingAdvantage_guessBit_le_of_advantage_le
      (e := fun b => E.ccaGameOn allow adversary b n) (e' := cpa)
      (c := (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGameOn allow (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) :
          ℝ))
      ((E.advantage_ccaGameOn_le_two_mul allow ctBound Qd adversary n cpa hcpa hq
        hctBound).trans_eq (by ring))
    nlinarith

end OnBounds

private theorem indccaOn
    (cpa : OracleDistinguisher → Bool → ℕ → ProbComp Bool)
    (hcpa : Game.Indistinguishable
      (fun adversary n => ProbComp.eval (cpa adversary false n))
      (fun adversary n => ProbComp.eval (cpa adversary true n))
      (IsOraclePPT encBool))
    (hcpa_eq : ∀ ctBound adversary n, E.CiphertextLengthLE n (ctBound n) → ∀ bit,
      ProbComp.eval (cpa (ccaToCPAAdversary ctBound adversary) bit n) =
        ProbComp.eval (E.ccaRejectGameOn allow adversary bit n))
    (hci : ∀ adversary, IsOraclePPT encBits adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (E.ciGameOn allow adversary n)))) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (E.ccaGameOn allow adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGameOn allow adversary true n))
      (IsOraclePPT encBool) := by
  intro adversary hadversary
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨Q, hQPoly, -, hqbounds⟩ := hadversary.exists_computable_queryBound
  have hq (n : ℕ) : IsDecryptionQueryBounded (adversary n []) (Q n) :=
    isDecryptionQueryBounded_of_isQueryBounded <| by
      simpa only [List.length_nil, Nat.add_zero] using (hqbounds n []).1
  have hcpaNeg := hcpa (ccaToCPAAdversary ctBound adversary)
    (isOraclePPT_ccaToCPAAdversary hctBoundPoly hadversary)
  have hciNeg := hci (ccaToCIHiddenBitAdversary ctBound Q adversary)
    (isOraclePPT_ccaToCIHiddenBitAdversary hctBoundPoly hQPoly hadversary)
  negligible using fun n =>
    E.advantage_ccaGameOn_le_two_mul allow ctBound Q adversary n
      (fun b => cpa (ccaToCPAAdversary ctBound adversary) b n)
      (hcpa_eq ctBound adversary n (hctBound n)) (hq n) (hctBound n)

end PolicyGenericEngine

@[local enc_simps] private theorem ciGame_eq_on (E : SymmetricCipher) :
    E.ciGame = E.ciGameOn (fun _ => true) := rfl

@[local enc_simps] private theorem ccaGame_eq_on (E : SymmetricCipher) :
    E.ccaGame = E.ccaGameOn (fun _ => true) := rfl

@[local enc_simps] private theorem ccaRejectGame_eq_on (E : SymmetricCipher) :
    E.ccaRejectGame = E.ccaRejectGameOn (fun _ => true) := rfl

private theorem eval_cpaGame_ccaToCPAAdversary_on (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ) (hctBound : E.CiphertextLengthLE n (ctBound n))
    (bit : Bool) :
    ProbComp.eval (E.cpaGame (ccaToCPAAdversary ctBound adversary) bit n) =
      ProbComp.eval (E.ccaRejectGameOn (fun _ => true) adversary bit n) := by
  simpa only [enc_simps] using E.eval_cpaGame_ccaToCPAAdversary ctBound adversary bit n hctBound

private theorem eval_cpaOneTimeGame_ccaToCPAAdversary_on (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ) (hctBound : E.CiphertextLengthLE n (ctBound n))
    (bit : Bool) :
    ProbComp.eval (E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) bit n) =
      ProbComp.eval (E.ccaRejectGameOn List.isEmpty adversary bit n) := by
  simpa only [enc_simps] using
    E.eval_cpaOneTimeGame_ccaToCPAAdversary ctBound adversary bit n hctBound

/-! ### Quantitative Multi-Query and One-Time AE $\Rightarrow$ CCA Bounds -/

section Quantitative

variable (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)

/-- **Decryption-rejection hop** ([BonehShoup2023], §9.2.3, Theorem 9.1, p. 364). -/
theorem advantage_ccaGame_ccaRejectGame_le_sum
    (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Adv[E.ccaGame adversary bit n, E.ccaRejectGame adversary bit n] : ℝ) ≤
      ∑ j ∈ Finset.range (Qd n),
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIAtIndexAdversary ctBound j bit adversary) n)) : ℝ) := by
  simpa only [enc_simps] using
    E.advantage_ccaGameOn_ccaRejectGameOn_le_sum (fun _ => true) ctBound Qd adversary bit n hq
      hctBound

/-- `ccaToCIAdversary` in `ciGame` averages `ccaToCIAtIndexAdversary` over
`Fin (dyadicSize (Qd n - 1))`. -/
theorem eval_ciGame_ccaToCIAdversary (bit : Bool) (adversary : CCAAdversary) (n : ℕ) :
    ProbComp.eval (E.ciGame (ccaToCIAdversary ctBound Qd bit adversary) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Qd n - 1)))).bind fun i =>
        ProbComp.eval (E.ciGame (ccaToCIAtIndexAdversary ctBound i.val bit adversary) n) := by
  simpa only [enc_simps] using
    E.eval_ciGameOn_ccaToCIAdversary (fun _ => true) ctBound Qd adversary n bit

/-- Sum of CI winning probabilities over `j < Qd n` is bounded by `dyadicSize (Qd n - 1)` times
the CI winning probability of `ccaToCIAdversary`. -/
theorem sum_succProbability_ccaToCIAtIndexAdversary_le
    (bit : Bool) (adversary : CCAAdversary) (n : ℕ) :
    (∑ j ∈ Finset.range (Qd n),
      (Game.succProbability
        (ProbComp.eval (E.ciGame (ccaToCIAtIndexAdversary ctBound j bit adversary) n)) : ℝ)) ≤
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIAdversary ctBound Qd bit adversary) n)) : ℝ) := by
  simpa only [enc_simps] using
    E.sum_succProbability_ciGameOn_ccaToCIAtIndexAdversary_le (fun _ => true) ctBound Qd adversary
      n bit

/-- `ccaToCIHiddenBitAdversary` in `ciGame` averages `ccaToCIAdversary` over `bit : Bool`. -/
theorem eval_ciGame_ccaToCIHiddenBitAdversary (adversary : CCAAdversary) (n : ℕ) :
    ProbComp.eval (E.ciGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        ProbComp.eval (E.ciGame (ccaToCIAdversary ctBound Qd bit adversary) n) := by
  simpa only [enc_simps] using
    E.eval_ciGameOn_ccaToCIHiddenBitAdversary (fun _ => true) ctBound Qd adversary n

/-- `ccaToCIAdversary` in `ciOneTimeGame` averages `ccaToCIAtIndexAdversary` over
`Fin (dyadicSize (Qd n - 1))`. -/
theorem eval_ciOneTimeGame_ccaToCIAdversary (bit : Bool) (adversary : CCAAdversary) (n : ℕ) :
    ProbComp.eval (E.ciOneTimeGame (ccaToCIAdversary ctBound Qd bit adversary) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Qd n - 1)))).bind fun i =>
        ProbComp.eval
          (E.ciOneTimeGame (ccaToCIAtIndexAdversary ctBound i.val bit adversary) n) := by
  simpa only [enc_simps] using
    E.eval_ciGameOn_ccaToCIAdversary List.isEmpty ctBound Qd adversary n bit

/-- `ccaToCIHiddenBitAdversary` in `ciOneTimeGame` averages `ccaToCIAdversary` over `bit`. -/
theorem eval_ciOneTimeGame_ccaToCIHiddenBitAdversary (adversary : CCAAdversary) (n : ℕ) :
    ProbComp.eval (E.ciOneTimeGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        ProbComp.eval (E.ciOneTimeGame (ccaToCIAdversary ctBound Qd bit adversary) n) := by
  simpa only [enc_simps] using
    E.eval_ciGameOn_ccaToCIHiddenBitAdversary List.isEmpty ctBound Qd adversary n

section QuantitativeBounds

variable (adversary : CCAAdversary) (n : ℕ)
  (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
  (hctBound : E.CiphertextLengthLE n (ctBound n))
include hq hctBound

/-- Two-world `AE ⇒ CCA` bound in sum form without `dyadicSize` overhead ([BonehShoup2023],
Section 9.2.3, Theorem 9.1, printed pp. 363–365). -/
theorem advantage_ccaGame_le_sum :
    (Adv[E.ccaGame adversary false n, E.ccaGame adversary true n] : ℝ) ≤
      (∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
        (E.ciGame (ccaToCIAtIndexAdversary ctBound j false adversary) n)) : ℝ)) +
      (Adv[E.cpaGame (ccaToCPAAdversary ctBound adversary) false n,
           E.cpaGame (ccaToCPAAdversary ctBound adversary) true n] : ℝ) +
      ∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
        (E.ciGame (ccaToCIAtIndexAdversary ctBound j true adversary) n)) : ℝ) := by
  simpa only [enc_simps] using E.advantage_ccaGameOn_le_sum (fun _ => true) ctBound Qd adversary n
    (fun b => E.cpaGame (ccaToCPAAdversary ctBound adversary) b n)
    (E.eval_cpaGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

/-- **Quantitative AE $\Rightarrow$ CCA bound with one CI adversary per bit** ([BonehShoup2023],
Section 9.2.3, Theorem 9.1, printed pp. 363–365). -/
theorem advantage_ccaGame_le :
    (Adv[E.ccaGame adversary false n, E.ccaGame adversary true n] : ℝ) ≤
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIAdversary ctBound Qd false adversary) n)) : ℝ) +
      (Adv[E.cpaGame (ccaToCPAAdversary ctBound adversary) false n,
           E.cpaGame (ccaToCPAAdversary ctBound adversary) true n] : ℝ) +
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIAdversary ctBound Qd true adversary) n)) : ℝ) := by
  simpa only [enc_simps] using E.advantage_ccaGameOn_le (fun _ => true) ctBound Qd adversary n
    (fun b => E.cpaGame (ccaToCPAAdversary ctBound adversary) b n)
    (E.eval_cpaGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

/-- **Quantitative AE $\Rightarrow$ CCA bound** ([BonehShoup2023], Section 9.2.3, Theorem 9.1,
equation (9.3), printed p. 363, with dyadic index range `dyadicSize (Qd n - 1)`). -/
theorem advantage_ccaGame_le_two_mul :
    (Adv[E.ccaGame adversary false n, E.ccaGame adversary true n] : ℝ) ≤
      (Adv[E.cpaGame (ccaToCPAAdversary ctBound adversary) false n,
           E.cpaGame (ccaToCPAAdversary ctBound adversary) true n] : ℝ) +
      2 * (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) : ℝ) := by
  simpa only [enc_simps] using
    E.advantage_ccaGameOn_le_two_mul (fun _ => true) ctBound Qd adversary n
      (fun b => E.cpaGame (ccaToCPAAdversary ctBound adversary) b n)
      (E.eval_cpaGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

/-- **Bit-guessing AE $\Rightarrow$ CCA bound** ([BonehShoup2023], Section 9.2.3, Theorem 9.1,
equation (9.4), printed p. 364, with dyadic index range `dyadicSize (Qd n - 1)`). -/
theorem guessingAdvantage_guessBit_ccaGame_le :
    (Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaGame adversary b n)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval
        (Experiment.guessBit fun b => E.cpaGame (ccaToCPAAdversary ctBound adversary) b n)) : ℝ) +
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) : ℝ) :=
  guessingAdvantage_guessBit_le_of_advantage_le
    ((advantage_ccaGame_le_two_mul E ctBound Qd adversary n hq hctBound).trans_eq (by ring))

/-- **Bit-guessing AE $\Rightarrow$ CCA bound with factor `2 * Qd`** ([BonehShoup2023],
Theorem 9.1, equation (9.4), printed p. 364). -/
theorem guessingAdvantage_guessBit_ccaGame_le_two_mul :
    (Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaGame adversary b n)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval
        (Experiment.guessBit fun b => E.cpaGame (ccaToCPAAdversary ctBound adversary) b n)) : ℝ) +
      2 * (Qd n : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) : ℝ) := by
  simpa only [enc_simps] using
    E.guessingAdvantage_guessBit_ccaGameOn_le_two_mul (fun _ => true) ctBound Qd adversary n
      (fun b => E.cpaGame (ccaToCPAAdversary ctBound adversary) b n)
      (E.eval_cpaGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

/-- Two-world `1AE ⇒ 1CCA` bound in sum form without `dyadicSize` overhead ([BonehShoup2023],
Section 9.2.3, Theorem 9.1, printed pp. 363–365). -/
theorem advantage_ccaOneTimeGame_le_sum :
    (Adv[E.ccaOneTimeGame adversary false n, E.ccaOneTimeGame adversary true n] : ℝ) ≤
      (∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
        (E.ciOneTimeGame (ccaToCIAtIndexAdversary ctBound j false adversary) n)) : ℝ)) +
      (Adv[E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) false n,
           E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) true n] : ℝ) +
      ∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
        (E.ciOneTimeGame (ccaToCIAtIndexAdversary ctBound j true adversary) n)) : ℝ) := by
  simpa only [enc_simps] using E.advantage_ccaGameOn_le_sum List.isEmpty ctBound Qd adversary n
    (fun b => E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) b n)
    (E.eval_cpaOneTimeGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

/-- **Quantitative 1AE $\Rightarrow$ 1CCA bound** ([BonehShoup2023], Section 9.2.3, Theorem 9.1,
printed pp. 363–365). -/
theorem advantage_ccaOneTimeGame_le :
    (Adv[E.ccaOneTimeGame adversary false n, E.ccaOneTimeGame adversary true n] : ℝ) ≤
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciOneTimeGame (ccaToCIAdversary ctBound Qd false adversary) n)) : ℝ) +
      (Adv[E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) false n,
           E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) true n] : ℝ) +
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciOneTimeGame (ccaToCIAdversary ctBound Qd true adversary) n)) :
          ℝ) := by
  simpa only [enc_simps] using E.advantage_ccaGameOn_le List.isEmpty ctBound Qd adversary n
    (fun b => E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) b n)
    (E.eval_cpaOneTimeGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

/-- **Single-adversary quantitative 1AE $\Rightarrow$ 1CCA bound** ([BonehShoup2023],
Section 9.2.3, Theorem 9.1, equation (9.3) for one-time security, printed pp. 363–364). -/
theorem advantage_ccaOneTimeGame_le_two_mul :
    (Adv[E.ccaOneTimeGame adversary false n, E.ccaOneTimeGame adversary true n] : ℝ) ≤
      (Adv[E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) false n,
           E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) true n] : ℝ) +
      2 * (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciOneTimeGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) :
          ℝ) := by
  simpa only [enc_simps] using E.advantage_ccaGameOn_le_two_mul List.isEmpty ctBound Qd adversary n
    (fun b => E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) b n)
    (E.eval_cpaOneTimeGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

/-- **Bit-guessing 1AE $\Rightarrow$ 1CCA bound** ([BonehShoup2023], Section 9.2.3, Theorem 9.1,
equation (9.4) for one-time security, printed p. 364). -/
theorem guessingAdvantage_guessBit_ccaOneTimeGame_le :
    (Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaOneTimeGame adversary b n)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b =>
        E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) b n)) : ℝ) +
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciOneTimeGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) :
          ℝ) :=
  guessingAdvantage_guessBit_le_of_advantage_le
    ((advantage_ccaOneTimeGame_le_two_mul E ctBound Qd adversary n hq hctBound).trans_eq (by ring))

/-- One-time bit-guessing variant of [BonehShoup2023], Section 9.2.3, Theorem 9.1,
equation (9.4), printed p. 364, with factor `2 * Qd n`. -/
theorem guessingAdvantage_guessBit_ccaOneTimeGame_le_two_mul :
    (Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaOneTimeGame adversary b n)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b =>
        E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) b n)) : ℝ) +
      2 * (Qd n : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciOneTimeGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) :
          ℝ) := by
  simpa only [enc_simps] using
    E.guessingAdvantage_guessBit_ccaGameOn_le_two_mul List.isEmpty ctBound Qd adversary n
      (fun b => E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) b n)
      (E.eval_cpaOneTimeGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

end QuantitativeBounds

end Quantitative

/-! ### Asymptotic AE $\Rightarrow$ CCA and 1AE $\Rightarrow$ 1CCA Security -/

/-- **Authenticated encryption implies adaptive CCA security** ([BonehShoup2023], Section 9.2.3,
Theorem 9.1, printed pp. 363–365): every symmetric cipher satisfying `AuthenticatedEncryption`
(`INDCPA ∧ CiphertextIntegrity`) also satisfies `INDCCA`. -/
theorem AuthenticatedEncryption.indcca {E : SymmetricCipher} (hAE : E.AuthenticatedEncryption) :
    E.INDCCA :=
  E.indccaOn (fun _ => true) E.cpaGame hAE.1 E.eval_cpaGame_ccaToCPAAdversary_on hAE.2.negligible

/-- **One-time authenticated encryption implies one-time adaptive CCA security**
([BonehShoup2023], Section 9.2.3, Theorem 9.1, printed pp. 363–365): every symmetric cipher
satisfying `OneTimeAuthenticatedEncryption` (`OneTimeINDCPA ∧ OneTimeCiphertextIntegrity`,
Definition 9.4) also satisfies `OneTimeINDCCA` (`1CCA`, Definition 9.6). -/
theorem OneTimeAuthenticatedEncryption.oneTimeINDCCA {E : SymmetricCipher}
    (h1AE : E.OneTimeAuthenticatedEncryption) :
    E.OneTimeINDCCA := by
  unfold OneTimeINDCCA
  simp only [enc_simps]
  exact E.indccaOn List.isEmpty E.cpaOneTimeGame h1AE.1 E.eval_cpaOneTimeGame_ccaToCPAAdversary_on
    fun adversary hadv => by
      simpa only [enc_simps] using h1AE.2.negligible adversary hadv

end Cslib.Crypto.SymmetricCipher
