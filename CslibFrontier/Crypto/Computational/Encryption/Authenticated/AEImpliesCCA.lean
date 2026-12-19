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
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Notation
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Tactic.GameHop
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

/-! ### Policy-Generic Difference-Lemma Hop and Planted-Query Bound -/

/-- Named state record pairing the challenge-ciphertext log `queried` with the sticky decryption
forgery flag `bad` ([BonehShoup2023], Section 9.2.3, event $Z$ in Theorem 9.1). -/
private structure CCABadState where
  queried : List (List Bool)
  bad : Bool

private def CCABadState.badLens : StateLens CCABadState Bool where
  get s := s.bad
  set s b := { s with bad := b }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

section PolicyGenericEngine

variable (E : SymmetricCipher) (allow : List (List Bool) → Bool)

/-- Per-step kernel for `ccaOracleOn allow` (`reveal = true`) or `ccaRejectOracleOn allow`
(`reveal = false`), returning a per-call bad indicator in `CCABadState` that fires whenever a fresh
ciphertext `!st.queried.contains ct` decrypts to `some _` ([BonehShoup2023], Section 9.2.3,
event $Z$ in Theorem 9.1, in Games 0 and 1). Lifted via `CCABadState.badLens.latch`. -/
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
    simp [PMF.map_comp, Function.comp_def, PMF.pure_map, ProbComp.eval_pure]

/-- Games 0 and 1 of Theorem 9.1 agree until `CCABadState.badLens.Bad`. -/
private theorem identicalUntilBad_ccaBadStepOn (n : ℕ) (k : List Bool) (bit : Bool) :
    ProbOracleComp.IdenticalUntilBad
      (CCABadState.badLens.latch (E.ccaBadStepOn allow false n k bit))
      (CCABadState.badLens.latch (E.ccaBadStepOn allow true n k bit))
      CCABadState.badLens.Bad := by
  refine CCABadState.badLens.probIdenticalUntilBad_latch _ _ fun request st _ _ s' hs' => ?_
  unfold ccaBadStepOn
  cases request.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · rfl
    · cases hdec : E.decrypt n k request.2
      · simp [Option.isSome, encSilentOption]
      · simp only [Option.isSome, PMF.pure_apply, Prod.mk.injEq]
        have hne : s' ≠ ⟨st.queried, true⟩ := fun h => by
          rw [h] at hs'
          exact Bool.false_ne_true (by simpa [CCABadState.badLens] using hs'.symm)
        simp [hne]

/-- Decryption-query union bound for [BonehShoup2023], Theorem 9.1, instantiated directly from
`ProbOracleComp.toOuterMeasure_bad_le_sum_planted_candidate_of_cost`: for any program making at most
`Qd` decryption queries, the probability of latching `CCABadState.badLens.Bad` under
`ccaBadStepOn allow false` from `⟨queried, false⟩` is bounded by the sum over
`j ∈ Finset.range Qd` of the CI winning probability under `ProbOracleComp.plantedHandler`. -/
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
  -- Match one step of `ccaBadStepOn allow false` against `ccaRejectOracleOn allow` when `isBad` is
  -- false.
  rw [CCABadState.badLens.latch_of_false _ _ rfl]
  unfold ccaBadStepOn ccaRejectOracleOn
  cases hreq : request.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hallow : (allow s && (undelimit request.2).length == n &&
        (dropDelimited request.2).length == n) = true
    · simp [hallow, PMF.map_comp, Function.comp_def]
    · simp [hallow, ProbComp.eval_pure]
  · simp only [hreq, Bool.true_and] at hgd
    simp only [↓reduceIte]
    by_cases hmem : s.contains request.2 = true
    · simp only [hmem, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
    · have hmem' : s.contains request.2 = false := Bool.eq_false_iff.mpr hmem
      simp only [hmem', Bool.not_false, Bool.true_and] at hgd
      simp only [hmem', Bool.false_eq_true, ↓reduceIte, hgd, ProbComp.eval_pure, PMF.pure_map]

/-- When `ctBound n` bounds all ciphertext lengths produced by `E.encrypt n k` on `n`-bit messages,
running `ccaToCIAtIndexAdversary ctBound j bit adversary` in `ciGameOn allow` under key `k` has the
same winning distribution as `ProbOracleComp.plantedHandler` from
`PlantedOracleState.init j [] []`. -/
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
      -- Compare one query of `ccaToCIHandler` (calling `ciEncryptionOracleOn`) with
      -- `plantedHandler` wrapping `ccaRejectOracleOn`.
      unfold ccaToCIHandler ProbOracleComp.plantedHandler ccaRejectOracleOn ciEncryptionOracleOn
      dsimp only [StateT.run]
      cases state.planted.hasCaptured
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases request.1
        · -- Encryption query before capture: forward to CI oracle and remove truncation.
          dsimp only [StateLens.zoom, ProbOracleComp.PlantedOracleState.oracleStateLens]
          simp only [Bool.false_eq_true, ↓reduceIte, PMF.monad_map_eq_map]
          by_cases hlenEq : ((undelimit request.2).length == n &&
              (dropDelimited request.2).length == n) = true
          · rw [Bool.and_assoc, hlenEq, Bool.and_true]
            simp only [↓reduceIte, Functor.map_map, runWith_norm]
            simp only [Bool.and_eq_true, beq_iff_eq] at hlenEq
            obtain ⟨hm0, hm1⟩ := hlenEq
            have hmbLen :
                (if bit then dropDelimited request.2 else undelimit request.2).length = n :=
              Bool.casesOn bit hm0 hm1
            cases allow state.oracleState
            · simp [ProbComp.eval_pure, List.take_nil]
            · simp only [hmbLen, beq_self_eq_true, Bool.true_and, ↓reduceIte, Prod.map_apply,
                id_eq, pmf_norm]
              refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
              rw [List.take_of_length_le (hctBound k hk _ hmbLen ct hct)]
          · simp [Bool.and_assoc, Bool.eq_false_iff.mpr hlenEq, runWith_norm, pmf_norm]
        · -- Decryption query before capture: reject and either capture or decrement `rem`.
          simp only [↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
          by_cases hzero : (state.planted.rem == 0) = true <;>
            simp [hzero, ProbOracleComp.runWith_pure]
      · simp [ProbOracleComp.runWith_pure])
    (adversary n []) (ProbOracleComp.PlantedOracleState.init j [] [])
  dsimp only [ProbOracleComp.PlantedOracleState.init] at hsim ⊢
  rw [hsim]
  simp only [PMF.bind_map, Function.comp_def]

/-- The decryption-rejection hop for an admission policy `allow`: the advantage between
`ccaGameOn allow` and `ccaRejectGameOn allow` is at most the sum over `j < Qd n` of the CI winning
probabilities of `ccaToCIAtIndexAdversary ctBound j bit adversary` in `ciGameOn allow`. -/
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
  -- Couple both games on the key draw and apply `IdenticalUntilBad` + planted union bound per key.
  unfold ccaGameOn ccaRejectGameOn
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith]
  refine (CloseTo.bind_right_tsum (err := fun k => ∑ j ∈ Finset.range (Qd n),
    ((ProbOracleComp.runWith (fun q s => ProbComp.eval (E.ciEncryptionOracleOn allow n k q s))
        (ccaToCIAtIndexAdversary ctBound j bit adversary n []) []).bind
      fun out => PMF.pure (!out.2.contains out.1 && (E.decrypt n k out.1).isSome)) true)
    (ProbComp.eval (E.keyGen n)) fun k hk => ?_).mono (le_of_eq ?_)
  · have hiub := identicalUntilBad_ccaBadStepOn E allow n k bit
    have hstep := hiub.symm.closeTo_bind (adversary n []) ⟨[], false⟩ (fun out => PMF.pure out.1)
    have htrue := hrun true k
    have hfalse := hrun false k
    simp only [↓reduceIte, Bool.false_eq_true] at htrue hfalse
    rw [← hiub.bad_eq, ← htrue, ← hfalse] at hstep
    refine hstep.mono ((bad_ccaBadStepOn_le_sum_planted E allow n k bit hq []).trans_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_ciGameOn_ccaToCIAtIndexAdversary_key E allow ctBound j bit adversary n k hk hctBound]
  · -- Exchange expectation over the key with the finite sum over decryption-query indices.
    push_cast
    unfold ciGameOn
    simp only [Game.coe_succProbability_ennreal, ProbComp.eval_bind, ProbComp.eval_pure]
    simp only [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.bind_apply, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

/-- Running `ccaToCIAdversary` in `ciGameOn allow` averages `ccaToCIAtIndexAdversary` uniformly
over `Fin (dyadicSize (Qd n - 1))`. -/
private theorem eval_ciGameOn_ccaToCIAdversary
    (ctBound Qd : ℕ → ℕ) (bit : Bool) (adversary : CCAAdversary) (n : ℕ) :
    ProbComp.eval (E.ciGameOn allow (ccaToCIAdversary ctBound Qd bit adversary) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Qd n - 1)))).bind
        (fun i => ProbComp.eval
          (E.ciGameOn allow (ccaToCIAtIndexAdversary ctBound i.val bit adversary) n)) := by
  simp only [ciGameOn, ccaToCIAdversary, runWith_norm, ProbComp.eval_sampleDyadicIndex, pmf_norm]
  pmf_swap

/-- `sum_succProbability_ccaToCIAtIndexAdversary_le` for an admission policy `allow`. -/
private theorem sum_succProbability_ciGameOn_ccaToCIAtIndexAdversary_le
    (ctBound Qd : ℕ → ℕ) (bit : Bool) (adversary : CCAAdversary) (n : ℕ) :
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
    Fin.sum_univ_eq_sum_range
      (fun j => (Game.succProbability
        (ProbComp.eval (E.ciGameOn allow (ccaToCIAtIndexAdversary ctBound j bit adversary) n)) :
        ℝ))]
  have hsub : Finset.range (Qd n) ⊆ Finset.range (dyadicSize (Qd n - 1)) :=
    Finset.range_mono
      (Nat.le_trans (Nat.sub_le_iff_le_add.mp (le_refl (Qd n - 1))) (lt_dyadicSize (Qd n - 1)))
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => NNReal.coe_nonneg _

/-- The CCA advantage bound in sum form for an admission policy `allow`, with the all-reject hybrid
games replaced by CPA games `cpa` of the same law: the CPA advantage plus, for each bit, the sum
over `j < Qd n` of the CI winning probabilities of `ccaToCIAtIndexAdversary`. -/
private theorem advantage_ccaGameOn_le_sum
    (ctBound Qd : ℕ → ℕ) (adversary : CCAAdversary) (n : ℕ)
    (cpa : Bool → ProbComp Bool)
    (hcpa : ∀ bit,
      ProbComp.eval (cpa bit) = ProbComp.eval (E.ccaRejectGameOn allow adversary bit n))
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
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

/-- `advantage_ccaGame_le` for an admission policy `allow` and CPA games `cpa` with the laws of the
all-reject hybrid games. -/
private theorem advantage_ccaGameOn_le
    (ctBound Qd : ℕ → ℕ) (adversary : CCAAdversary) (n : ℕ)
    (cpa : Bool → ProbComp Bool)
    (hcpa : ∀ bit,
      ProbComp.eval (cpa bit) = ProbComp.eval (E.ccaRejectGameOn allow adversary bit n))
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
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
    E.sum_succProbability_ciGameOn_ccaToCIAtIndexAdversary_le allow ctBound Qd false adversary n
  have htrue :=
    E.sum_succProbability_ciGameOn_ccaToCIAtIndexAdversary_le allow ctBound Qd true adversary n
  linarith

/-- Running `ccaToCIHiddenBitAdversary` in `ciGameOn allow` averages `ccaToCIAdversary` uniformly
over `bit : Bool`. -/
private theorem eval_ciGameOn_ccaToCIHiddenBitAdversary
    (ctBound Qd : ℕ → ℕ) (adversary : CCAAdversary) (n : ℕ) :
    ProbComp.eval (E.ciGameOn allow (ccaToCIHiddenBitAdversary ctBound Qd adversary) n) =
      (PMF.uniformOfFintype Bool).bind
        (fun bit =>
          ProbComp.eval (E.ciGameOn allow (ccaToCIAdversary ctBound Qd bit adversary) n)) := by
  simp only [ciGameOn, ccaToCIHiddenBitAdversary, runWith_norm, BitString.eval_sampleList,
    BitString.uniformList_succ 0, BitString.uniformList_zero, pmf_norm]
  pmf_swap with bit k
  cases bit <;> rfl

/-- `advantage_ccaGame_le_two_mul` for an admission policy `allow` and CPA games `cpa` with the
laws of the all-reject hybrid games. -/
private theorem advantage_ccaGameOn_le_two_mul
    (ctBound Qd : ℕ → ℕ) (adversary : CCAAdversary) (n : ℕ)
    (cpa : Bool → ProbComp Bool)
    (hcpa : ∀ bit,
      ProbComp.eval (cpa bit) = ProbComp.eval (E.ccaRejectGameOn allow adversary bit n))
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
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
      NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_bool,
      Fintype.sum_bool]
    ring
  linear_combination hmain - (dyadicSize (Qd n - 1) : ℝ) * havg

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

/-- Halving a two-sided advantage bound: if the advantage between `e false` and `e true` is at most
the advantage between `e' false` and `e' true` plus `2 * c`, then the guessing advantage of
`Experiment.guessBit e` is at most that of `Experiment.guessBit e'` plus `c`, by
`Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit` on both sides. -/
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

private theorem ciGame_eq_on (E : SymmetricCipher) : E.ciGame = E.ciGameOn (fun _ => true) :=
  rfl

private theorem ccaGame_eq_on (E : SymmetricCipher) : E.ccaGame = E.ccaGameOn (fun _ => true) :=
  rfl

private theorem ccaRejectGame_eq_on (E : SymmetricCipher) :
    E.ccaRejectGame = E.ccaRejectGameOn (fun _ => true) :=
  rfl

private theorem eval_cpaGame_ccaToCPAAdversary_on (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ) (hctBound : E.CiphertextLengthLE n (ctBound n))
    (bit : Bool) :
    ProbComp.eval (E.cpaGame (ccaToCPAAdversary ctBound adversary) bit n) =
      ProbComp.eval (E.ccaRejectGameOn (fun _ => true) adversary bit n) := by
  rw [← ccaRejectGame_eq_on]
  exact E.eval_cpaGame_ccaToCPAAdversary ctBound adversary bit n hctBound

private theorem eval_cpaOneTimeGame_ccaToCPAAdversary_on (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ) (hctBound : E.CiphertextLengthLE n (ctBound n))
    (bit : Bool) :
    ProbComp.eval (E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) bit n) =
      ProbComp.eval (E.ccaRejectGameOn List.isEmpty adversary bit n) := by
  rw [← ccaOneTimeRejectGame_eq_on]
  exact E.eval_cpaOneTimeGame_ccaToCPAAdversary ctBound adversary bit n hctBound

/-! ### Quantitative Multi-Query and One-Time AE $\Rightarrow$ CCA Bounds -/

/-- **Decryption-rejection hop.** If a CCA adversary makes at most `Qd n` decryption queries and
`ctBound n` bounds the ciphertext lengths of `n`-bit messages, its advantage between `ccaGame` and
`ccaRejectGame` (which rejects every decryption query) at bit `bit` is at most the sum over
`j < Qd n` of the CI winning probabilities of `ccaToCIAtIndexAdversary ctBound j bit adversary`
([BonehShoup2023], Section 9.2.3, the bound $|\Pr[W_0] - \Pr[W_1]| \leq \Pr[Z]$ in the proof of
Theorem 9.1, printed p. 364, for a fixed bit).
Use it with `sum_succProbability_ccaToCIAtIndexAdversary_le` to remove the decryption oracle
from a reduction to `CiphertextIntegrity`. -/
theorem advantage_ccaGame_ccaRejectGame_le_sum (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Adv[E.ccaGame adversary bit n, E.ccaRejectGame adversary bit n] : ℝ) ≤
      ∑ j ∈ Finset.range (Qd n),
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIAtIndexAdversary ctBound j bit adversary) n)) : ℝ) := by
  rw [ccaGame_eq_on, ccaRejectGame_eq_on, ciGame_eq_on]
  exact E.advantage_ccaGameOn_ccaRejectGameOn_le_sum _ ctBound Qd adversary bit n hq hctBound

/-- Running `ccaToCIAdversary` in `ciGame` averages `ccaToCIAtIndexAdversary` uniformly over
`Fin (dyadicSize (Qd n - 1))`. -/
theorem eval_ciGame_ccaToCIAdversary (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (bit : Bool) (adversary : CCAAdversary) (n : ℕ) :
    ProbComp.eval (E.ciGame (ccaToCIAdversary ctBound Qd bit adversary) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Qd n - 1)))).bind
        (fun i =>
          ProbComp.eval (E.ciGame (ccaToCIAtIndexAdversary ctBound i.val bit adversary) n)) := by
  rw [ciGame_eq_on]
  exact E.eval_ciGameOn_ccaToCIAdversary _ ctBound Qd bit adversary n

/-- The sum of CI winning probabilities over the decryption-query indices `j < Qd n` is at most
`dyadicSize (Qd n - 1)` times the CI winning probability of the single adversary
`ccaToCIAdversary`, which samples the index uniformly below `dyadicSize (Qd n - 1) ≥ Qd n`. Use it
after `advantage_ccaGame_ccaRejectGame_le_sum` to bound the decryption-rejection hop by one CI
adversary. -/
theorem sum_succProbability_ccaToCIAtIndexAdversary_le (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (bit : Bool) (adversary : CCAAdversary) (n : ℕ) :
    (∑ j ∈ Finset.range (Qd n),
      (Game.succProbability
        (ProbComp.eval (E.ciGame (ccaToCIAtIndexAdversary ctBound j bit adversary) n)) : ℝ)) ≤
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIAdversary ctBound Qd bit adversary) n)) : ℝ) := by
  rw [ciGame_eq_on]
  exact E.sum_succProbability_ciGameOn_ccaToCIAtIndexAdversary_le _ ctBound Qd bit adversary n

/-- Two-world `AE ⇒ CCA` bound in sum form without `dyadicSize` overhead, summing directly over
decryption-query indices `j < Qd n` ([BonehShoup2023], Section 9.2.3, Theorem 9.1, printed
pp. 363–365). -/
theorem advantage_ccaGame_le_sum (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ)
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Adv[E.ccaGame adversary false n, E.ccaGame adversary true n] : ℝ) ≤
      (∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
        (E.ciGame (ccaToCIAtIndexAdversary ctBound j false adversary) n)) : ℝ)) +
      (Adv[E.cpaGame (ccaToCPAAdversary ctBound adversary) false n,
           E.cpaGame (ccaToCPAAdversary ctBound adversary) true n] : ℝ) +
      ∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
        (E.ciGame (ccaToCIAtIndexAdversary ctBound j true adversary) n)) : ℝ) := by
  rw [ccaGame_eq_on, ciGame_eq_on]
  exact E.advantage_ccaGameOn_le_sum (fun _ => true) ctBound Qd adversary n
    (fun b => E.cpaGame (ccaToCPAAdversary ctBound adversary) b n)
    (E.eval_cpaGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

/-- **Quantitative AE $\Rightarrow$ CCA bound with one CI adversary per bit** ([BonehShoup2023],
Section 9.2.3, Theorem 9.1, printed pp. 363–365): for any `CCAAdversary` making at most `Qd n`
decryption queries at security parameter `n`, the adaptive CCA distinguishing advantage is bounded
by the CPA advantage of `ccaToCPAAdversary` plus `dyadicSize (Qd n - 1)` times the
ciphertext-integrity winning probabilities of `ccaToCIAdversary` for `bit = false` and
`bit = true`. -/
theorem advantage_ccaGame_le (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ)
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Adv[E.ccaGame adversary false n, E.ccaGame adversary true n] : ℝ) ≤
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIAdversary ctBound Qd false adversary) n)) : ℝ) +
      (Adv[E.cpaGame (ccaToCPAAdversary ctBound adversary) false n,
           E.cpaGame (ccaToCPAAdversary ctBound adversary) true n] : ℝ) +
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIAdversary ctBound Qd true adversary) n)) : ℝ) := by
  rw [ccaGame_eq_on, ciGame_eq_on]
  exact E.advantage_ccaGameOn_le _ ctBound Qd adversary n
    (fun b => E.cpaGame (ccaToCPAAdversary ctBound adversary) b n)
    (E.eval_cpaGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

/-- Running `ccaToCIHiddenBitAdversary` in `ciGame` averages `ccaToCIAdversary` uniformly over
`bit : Bool`. -/
theorem eval_ciGame_ccaToCIHiddenBitAdversary (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ) :
    ProbComp.eval (E.ciGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n) =
      (PMF.uniformOfFintype Bool).bind
        (fun bit => ProbComp.eval (E.ciGame (ccaToCIAdversary ctBound Qd bit adversary) n)) := by
  rw [ciGame_eq_on]
  exact E.eval_ciGameOn_ccaToCIHiddenBitAdversary _ ctBound Qd adversary n

/-- **Quantitative AE $\Rightarrow$ CCA bound** ([BonehShoup2023], Section 9.2.3, Theorem 9.1,
equation (9.3), printed p. 363): for any `CCAAdversary` making at most `Qd n` decryption queries at
security parameter `n`,
`CCAadv ≤ CPAadv[ccaToCPAAdversary] + 2 * dyadicSize (Qd n - 1) * CIadv[ccaToCIHiddenBitAdversary]`.
The book's factor `2 Qd` becomes `2 * dyadicSize (Qd n - 1)`: `ccaToCIHiddenBitAdversary` draws
its decryption-query index uniformly from fair coins, so the range is `2` when `Qd n ≤ 1`, and
otherwise the least power of two that is at least `Qd n` (at most `2 * Qd n` once `Qd n ≥ 1`). -/
theorem advantage_ccaGame_le_two_mul (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ)
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Adv[E.ccaGame adversary false n, E.ccaGame adversary true n] : ℝ) ≤
      (Adv[E.cpaGame (ccaToCPAAdversary ctBound adversary) false n,
           E.cpaGame (ccaToCPAAdversary ctBound adversary) true n] : ℝ) +
      2 * (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) : ℝ) := by
  rw [ccaGame_eq_on, ciGame_eq_on]
  exact E.advantage_ccaGameOn_le_two_mul _ ctBound Qd adversary n
    (fun b => E.cpaGame (ccaToCPAAdversary ctBound adversary) b n)
    (E.eval_cpaGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

/-- **Bit-guessing AE $\Rightarrow$ CCA bound** ([BonehShoup2023], Section 9.2.3, Theorem 9.1,
equation (9.4), printed p. 364): for any `CCAAdversary` making at most `Qd n` decryption queries at
security parameter `n`, `CCAadv* ≤ CPAadv*[ccaToCPAAdversary] +
dyadicSize (Qd n - 1) * CIadv[ccaToCIHiddenBitAdversary]`, where the starred advantages are the
guessing advantages of the bit-guessing games `Experiment.guessBit`. The book's factor `Qd`
becomes `dyadicSize (Qd n - 1)`, which is `2` when `Qd n ≤ 1`, and otherwise the least power of two
that is at least `Qd n`, because the CI adversary draws its index uniformly from fair coins. -/
theorem guessingAdvantage_guessBit_ccaGame_le (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ)
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaGame adversary b n)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval
        (Experiment.guessBit fun b => E.cpaGame (ccaToCPAAdversary ctBound adversary) b n)) : ℝ) +
      (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) : ℝ) :=
  guessingAdvantage_guessBit_le_of_advantage_le
    ((advantage_ccaGame_le_two_mul E ctBound Qd adversary n hq hctBound).trans_eq (by ring))

/-- **Bit-guessing AE $\Rightarrow$ CCA bound with factor `2 * Qd`**: equation (9.4) of
[BonehShoup2023], Theorem 9.1 (printed p. 364), with the book's factor `Qd` replaced by `2 * Qd n`,
`CCAadv* ≤ CPAadv*[ccaToCPAAdversary] + 2 * Qd n * CIadv[ccaToCIHiddenBitAdversary]`. For
`Qd n ≥ 1` this follows from `guessingAdvantage_guessBit_ccaGame_le` and
`dyadicSize (Qd n - 1) ≤ 2 * Qd n`. For `Qd n = 0` that factor is `2`, so the proof uses instead
that an adversary without decryption queries has the same advantage in `ccaGame` as in
`ccaRejectGame`. -/
theorem guessingAdvantage_guessBit_ccaGame_le_two_mul (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ)
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaGame adversary b n)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval
        (Experiment.guessBit fun b => E.cpaGame (ccaToCPAAdversary ctBound adversary) b n)) : ℝ) +
      2 * (Qd n : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) : ℝ) := by
  rcases Nat.eq_zero_or_pos (Qd n) with h0 | hpos
  · have h := E.advantage_ccaGameOn_le_sum (fun _ => true) ctBound Qd adversary n
      (fun b => E.cpaGame (ccaToCPAAdversary ctBound adversary) b n)
      (E.eval_cpaGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound
    rw [← ccaGame_eq_on, h0, Finset.range_zero, Finset.sum_empty, Finset.sum_empty, zero_add,
      add_zero] at h
    rw [h0, Nat.cast_zero, mul_zero, zero_mul]
    exact guessingAdvantage_guessBit_le_of_advantage_le (by simpa only [mul_zero, add_zero] using h)
  · have hci := NNReal.coe_nonneg (Game.succProbability
      (ProbComp.eval (E.ciGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)))
    have hdNat : dyadicSize (Qd n - 1) ≤ 2 * Qd n :=
      (dyadicSize_le (Qd n - 1)).trans_eq (by lia)
    have hd : (dyadicSize (Qd n - 1) : ℝ) ≤ 2 * (Qd n : ℝ) := mod_cast hdNat
    have h94 := guessingAdvantage_guessBit_ccaGame_le E ctBound Qd adversary n hq hctBound
    nlinarith

/-- Running `ccaToCIAdversary` in `ciOneTimeGame` averages `ccaToCIAtIndexAdversary` uniformly over
`Fin (dyadicSize (Qd n - 1))`. -/
theorem eval_ciOneTimeGame_ccaToCIAdversary (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (bit : Bool) (adversary : CCAAdversary) (n : ℕ) :
    ProbComp.eval (E.ciOneTimeGame (ccaToCIAdversary ctBound Qd bit adversary) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Qd n - 1)))).bind
        (fun i =>
          ProbComp.eval
            (E.ciOneTimeGame (ccaToCIAtIndexAdversary ctBound i.val bit adversary) n)) := by
  rw [ciOneTimeGame_eq_on]
  exact E.eval_ciGameOn_ccaToCIAdversary List.isEmpty ctBound Qd bit adversary n

/-- Two-world `1AE ⇒ 1CCA` bound in sum form without `dyadicSize` overhead, summing directly over
decryption-query indices `j < Qd n` ([BonehShoup2023], Section 9.2.3, Theorem 9.1, printed
pp. 363–365). -/
theorem advantage_ccaOneTimeGame_le_sum (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ)
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Adv[E.ccaOneTimeGame adversary false n, E.ccaOneTimeGame adversary true n] : ℝ) ≤
      (∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
        (E.ciOneTimeGame (ccaToCIAtIndexAdversary ctBound j false adversary) n)) : ℝ)) +
      (Adv[E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) false n,
           E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) true n] : ℝ) +
      ∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
        (E.ciOneTimeGame (ccaToCIAtIndexAdversary ctBound j true adversary) n)) : ℝ) := by
  rw [ccaOneTimeGame_eq_on, ciOneTimeGame_eq_on]
  exact E.advantage_ccaGameOn_le_sum List.isEmpty ctBound Qd adversary n
    (fun b => E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) b n)
    (E.eval_cpaOneTimeGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

/-- **Quantitative 1AE $\Rightarrow$ 1CCA bound** ([BonehShoup2023], Section 9.2.3, Theorem 9.1,
printed pp. 363–365): for any `CCAAdversary` making at most `Qd n` decryption queries at security
parameter `n`, the one-time CCA distinguishing advantage in `ccaOneTimeGame` is bounded by the
one-time CPA advantage of `ccaToCPAAdversary` in `cpaOneTimeGame` plus `dyadicSize (Qd n - 1)`
times the one-time ciphertext-integrity winning probabilities of `ccaToCIAdversary` in
`ciOneTimeGame` for `bit = false` and `bit = true`. -/
theorem advantage_ccaOneTimeGame_le (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ)
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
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
  rw [ccaOneTimeGame_eq_on, ciOneTimeGame_eq_on]
  exact E.advantage_ccaGameOn_le List.isEmpty ctBound Qd adversary n
    (fun b => E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) b n)
    (E.eval_cpaOneTimeGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

/-- Running `ccaToCIHiddenBitAdversary` in `ciOneTimeGame` averages `ccaToCIAdversary` uniformly
over `bit : Bool`. -/
theorem eval_ciOneTimeGame_ccaToCIHiddenBitAdversary (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ) :
    ProbComp.eval (E.ciOneTimeGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n) =
      (PMF.uniformOfFintype Bool).bind
        (fun bit =>
          ProbComp.eval (E.ciOneTimeGame (ccaToCIAdversary ctBound Qd bit adversary) n)) := by
  rw [ciOneTimeGame_eq_on]
  exact E.eval_ciGameOn_ccaToCIHiddenBitAdversary List.isEmpty ctBound Qd adversary n

/-- **Single-adversary quantitative 1AE $\Rightarrow$ 1CCA bound** ([BonehShoup2023],
Section 9.2.3, Theorem 9.1, equation (9.3) for one-time security, printed pp. 363–364): for any
`CCAAdversary` making at most `Qd n` decryption queries, the one-time games satisfy
`1CCAadv ≤ 1CPAadv + 2 * dyadicSize (Qd n - 1) * 1CIadv`, where the CPA and CI adversaries are
`ccaToCPAAdversary` and `ccaToCIHiddenBitAdversary`.
As in `advantage_ccaGame_le_two_mul`, the book's factor `2 Qd` becomes `2 * dyadicSize (Qd n - 1)`
because the CI adversary samples its index from fair coins. -/
theorem advantage_ccaOneTimeGame_le_two_mul (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ)
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Adv[E.ccaOneTimeGame adversary false n, E.ccaOneTimeGame adversary true n] : ℝ) ≤
      (Adv[E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) false n,
           E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) true n] : ℝ) +
      2 * (dyadicSize (Qd n - 1) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciOneTimeGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) :
          ℝ) := by
  rw [ccaOneTimeGame_eq_on, ciOneTimeGame_eq_on]
  exact E.advantage_ccaGameOn_le_two_mul List.isEmpty ctBound Qd adversary n
    (fun b => E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) b n)
    (E.eval_cpaOneTimeGame_ccaToCPAAdversary_on ctBound adversary n hctBound) hq hctBound

/-- **Bit-guessing 1AE $\Rightarrow$ 1CCA bound** ([BonehShoup2023], Section 9.2.3, Theorem 9.1,
equation (9.4) for one-time security, printed p. 364): for any `CCAAdversary` making at most `Qd n`
decryption queries, `1CCAadv* ≤ 1CPAadv*[ccaToCPAAdversary] +
dyadicSize (Qd n - 1) * 1CIadv[ccaToCIHiddenBitAdversary]`, where the starred advantages are the
guessing advantages of the bit-guessing one-time games `Experiment.guessBit`. The book's factor
`Qd` becomes `dyadicSize (Qd n - 1)` as in `guessingAdvantage_guessBit_ccaGame_le`. -/
theorem guessingAdvantage_guessBit_ccaOneTimeGame_le (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ)
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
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
equation (9.4), printed p. 364. For positive query budgets, dyadic sampling gives the factor
`2 * Qd n` in place of the book's `Qd n`, as in `guessingAdvantage_guessBit_ccaGame_le_two_mul`.
For `Qd n = 0`, the empty sums in `advantage_ccaOneTimeGame_le_sum` give zero integrity loss. -/
theorem guessingAdvantage_guessBit_ccaOneTimeGame_le_two_mul (E : SymmetricCipher)
    (ctBound Qd : ℕ → ℕ) (adversary : CCAAdversary) (n : ℕ)
    (hq : IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaOneTimeGame adversary b n)) : ℝ) ≤
      (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b =>
        E.cpaOneTimeGame (ccaToCPAAdversary ctBound adversary) b n)) : ℝ) +
      2 * (Qd n : ℝ) *
        (Game.succProbability
          (ProbComp.eval (E.ciOneTimeGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) :
          ℝ) := by
  rcases Nat.eq_zero_or_pos (Qd n) with h0 | hpos
  · have h := E.advantage_ccaOneTimeGame_le_sum ctBound Qd adversary n hq hctBound
    rw [h0, Finset.range_zero, Finset.sum_empty, Finset.sum_empty, zero_add, add_zero] at h
    rw [h0, Nat.cast_zero, mul_zero, zero_mul]
    exact guessingAdvantage_guessBit_le_of_advantage_le (by simpa only [mul_zero, add_zero] using h)
  · have hci := NNReal.coe_nonneg (Game.succProbability
      (ProbComp.eval (E.ciOneTimeGame (ccaToCIHiddenBitAdversary ctBound Qd adversary) n)))
    have hd : (dyadicSize (Qd n - 1) : ℝ) ≤ 2 * (Qd n : ℝ) := by
      exact_mod_cast (dyadicSize_le (Qd n - 1)).trans_eq (by lia)
    have h94 := guessingAdvantage_guessBit_ccaOneTimeGame_le E ctBound Qd adversary n hq hctBound
    nlinarith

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
  simp only [ccaOneTimeGame_eq_on]
  exact E.indccaOn List.isEmpty E.cpaOneTimeGame h1AE.1 E.eval_cpaOneTimeGame_ccaToCPAAdversary_on
    fun adversary hadv => by
      have h := h1AE.2.negligible adversary hadv
      rwa [ciOneTimeGame_eq_on] at h

end Cslib.Crypto.SymmetricCipher
