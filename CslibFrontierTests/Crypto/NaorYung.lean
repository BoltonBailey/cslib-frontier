/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.PKE.NaorYung
public import CslibFrontier.Crypto.Protocols.PKE.NaorYung.Word
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete witnesses for the Naor–Yung transform

* A toy instance of `Cslib.Crypto.Protocols.NaorYung.scheme`: identity encryption of bits and a
  NIZK whose verifier checks that the two ciphertexts are equal.
* An input-reading `WordCRSNIZK.IsPPT` witness (`echoCRSNIZK`).
* Non-vacuity witnesses for `WordCRSNIZK.IsZK` (`not_isZK_leakWitness`, `not_isZK_superPolySim`) and
  `WordCRSNIZK.IsSound` (`not_isSound_alwaysAccept`).
* A fixed-length `WordPKE` witness (`toyWordPKE`) exercising `wordRel` (both true and false
  statements) and `word_correct`, showing `malleable_not_indcca2On` applies when `msgLen n ≥ 1`.
-/

public section

namespace CslibFrontierTests.Crypto.NaorYung

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.NaorYung
open Cslib.Encoding (delimit undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append)
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Toy scheme instance on structured types -/

/-- Identity encryption of bits, with trivial keys and coins. -/
@[expose] def idPKE : ExplicitCoinPKE Unit Unit Bool Unit Bool where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ m _ := m
  dec _ c := some c

/-- A NIZK with empty proofs whose verifier accepts exactly when the two ciphertexts match. -/
@[expose] def eqNIZK : CRSNIZK Unit Unit (Statement Unit Bool) (Witness Bool Unit) Unit where
  setup := pure ()
  prove _ _ _ := pure ()
  verify _ x _ := x.ct₀ == x.ct₁
  simSetup := pure ((), ())
  simProve _ _ _ := pure ()

/-- The toy Naor–Yung scheme is correct, decrypts matching ciphertexts, and rejects mismatched
ones. -/
theorem witness_toy_scheme :
    (scheme idPKE eqNIZK).Correct ∧
      (scheme idPKE eqNIZK).decrypt ⟨(), (), (), ()⟩ ⟨true, true, ()⟩ = some true ∧
      (scheme idPKE eqNIZK).decrypt ⟨(), (), (), ()⟩ ⟨true, false, ()⟩ = none := by
  refine ⟨fun keys hk m ct hct => scheme_correct idPKE eqNIZK (fun _ => True)
    (fun _ _ _ _ _ _ => rfl) ?_ keys hk m trivial ct hct, rfl, rfl⟩
  rintro _ _ _ _ ⟨_, _, _, hc₀, hc₁⟩ _ _
  simp [eqNIZK, idPKE, hc₀, hc₁]

/-! ### Fixed-length `WordPKE` and `wordRel` witness -/

/-- A fixed-length word-level PKE family (`msgLen n = 1`, `coinLen n = 1`, `ctLen n = 2`) where
decryption succeeds only on 2-bit ciphertexts (`c.take 1`), excluding arbitrary-length messages. -/
@[expose] def toyWordPKE : FujisakiOkamoto.WordPKE where
  msgLen _ := 1
  coinLen _ := 1
  ctLen _ := 2
  keyGen _ := pure ([false], [false])
  encDet _ _ m r := if m.length == 1 && r.length == 1 then m ++ r else []
  dec _ _ c := if c.length == 2 then some (c.take 1) else none

/-- `toyWordPKE` is efficient. -/
theorem isEfficient_toyWordPKE : toyWordPKE.IsEfficient := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> realize_ppt [toyWordPKE]

/-- `toyWordPKE` satisfies the fixed-length correctness hypothesis of `word_correct`. -/
theorem toyWordPKE_correct :
    ∀ n, ∀ keys ∈ (ProbComp.eval (toyWordPKE.keyGen n)).support, ∀ m,
      m.length = toyWordPKE.msgLen n → ∀ r, r.length = toyWordPKE.coinLen n →
        toyWordPKE.dec n keys.2 (toyWordPKE.encDet n keys.1 m r) = some m := by
  intro n _ _ m hm r hr
  rcases List.length_eq_one_iff.mp hm with ⟨b, rfl⟩
  rcases List.length_eq_one_iff.mp hr with ⟨r₀, rfl⟩
  simp [toyWordPKE]

/-- A valid witness–statement pair satisfies `wordRel toyWordPKE`. -/
theorem witness_wordRel_true (n : ℕ) :
    wordRel toyWordPKE n (delimit [true] ++ (delimit [false] ++ [true]))
      (delimit [false] ++ (delimit [false] ++ (delimit [true, false] ++ [true, true]))) := by
  simp [wordRel, toyWordPKE]

/-- A statement with malformed ciphertexts has no witness in `wordRel toyWordPKE`. -/
theorem witness_wordRel_false (n : ℕ) :
    ¬ ∃ w, wordRel toyWordPKE n w
      (delimit [false] ++ (delimit [false] ++ (delimit [] ++ []))) := by
  rintro ⟨w, hw⟩
  simp only [wordRel, toyWordPKE, undelimit_delimit_append, dropDelimited_delimit_append,
    beq_iff_eq] at hw
  rcases hw with ⟨hm, hr₀, -, hc₀, -⟩
  simp [hm, hr₀] at hc₀
  simp [hc₀.1] at hm

/-! ### Input-reading `WordCRSNIZK.IsPPT` witness -/

/-- A concrete NIZK family whose setup samples `n` random bits, whose prover tags a nonempty
witness bit onto `(x ++ crs)` and whose verifier parses the tag and checks `(x ++ crs)`. -/
@[expose] noncomputable def echoCRSNIZK : WordCRSNIZK := fun n =>
  { setup := BitString.sampleList n
    prove := fun crs x w => pure ((w == []) :: (x ++ crs))
    verify := fun crs x π => !(π == []) && (π.tail == x ++ crs)
    simSetup := do let r ← BitString.sampleList n; return (r, r)
    simProve := fun _ trap x => pure (true :: (x ++ trap)) }

/-- `echoCRSNIZK` satisfies `WordCRSNIZK.IsPPT`. -/
theorem isPPT_echoCRSNIZK : echoCRSNIZK.IsPPT :=
  ⟨by realize_ppt [echoCRSNIZK], by realize_ppt [echoCRSNIZK], by realize_ppt [echoCRSNIZK],
    by realize_ppt [echoCRSNIZK], by realize_ppt [echoCRSNIZK]⟩

/-! ### Non-vacuity of `WordCRSNIZK.IsZK` and `WordCRSNIZK.IsSound` -/

/-- A NIZK family that leaks its witness verbatim and simulates proofs as `[]`. -/
@[expose] def leakWitnessNIZK : WordCRSNIZK := fun _ =>
  { setup := pure []
    prove := fun _ _ w => pure w
    verify := fun _ _ _ => true
    simSetup := pure ([], [])
    simProve := fun _ _ _ => pure [] }

/-- **`WordCRSNIZK.IsZK` is non-vacuous**: `leakWitnessNIZK` is efficient and complete, yet fails
`IsZK` on 1-bit witnesses because an efficient distinguisher samples a random bit witness and
checks whether the proof equals it. A deliberately empty relation at zero does not suppress
this attack at positive parameters. -/
theorem not_isZK_leakWitness :
    leakWitnessNIZK.IsPPT ∧ leakWitnessNIZK.Complete (fun _ w _ => w.length = 1) ∧
      ¬ leakWitnessNIZK.IsZK (fun n w _ => 0 < n ∧ w.length = 1) := by
  refine ⟨⟨by realize_ppt [leakWitnessNIZK], by realize_ppt [leakWitnessNIZK],
      by realize_ppt [leakWitnessNIZK], by realize_ppt [leakWitnessNIZK],
      by realize_ppt [leakWitnessNIZK]⟩,
    fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  intro hZK
  let D : ℕ → TwoStage (List Bool) (List Bool × List Bool) (List Bool) Bool (List Bool) :=
    fun _ =>
      { choose := fun _ => do let b ← ProbComp.uniform Bool; return (([], [b]), [b])
        guess := fun st π => return (st == π) }
  have hD : TwoStage.IsPPT encBits (encProd encBits encBits) encBits encBool encBits D :=
    ⟨by realize_ppt [D], by realize_ppt [D]⟩
  have hvalid : ∀ n, CRSNIZK.ValidZKAdversary (fun w _ => w.length = 1) (D n) := by
    intro n _ x w st h
    simp only [D, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, PMF.support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨b, -, ⟨-, rfl⟩, -⟩
    rfl
  have hadv : ∀ n, (leakWitnessNIZK n).zkAdvantage (D n) = 1 := by
    intro n
    have hreal : ProbComp.eval ((leakWitnessNIZK n).zkRealExperiment (D n)) = PMF.pure true := by
      simp only [CRSNIZK.zkRealExperiment, leakWitnessNIZK, D, pmf_norm]
      simp only [beq_self_eq_true, ProbComp.eval_uniform]
      exact PMF.bind_const _ _
    have hsim : ProbComp.eval ((leakWitnessNIZK n).zkSimExperiment (D n)) = PMF.pure false := by
      simp only [CRSNIZK.zkSimExperiment, leakWitnessNIZK, D, pmf_norm]
      simp only [show ∀ a : Bool, ([a] == []) = false from fun _ => rfl, ProbComp.eval_uniform]
      exact PMF.bind_const _ _
    simp [CRSNIZK.zkAdvantage, Experiment.advantage, Game.advantage, Game.succProbability,
      hreal, hsim]
  have hv : Filter.Eventually (fun n =>
      CRSNIZK.ValidZKAdversary (fun w _ => 0 < n ∧ w.length = 1) (D n)) Filter.atTop :=
    (Filter.eventually_gt_atTop 0).mono fun n hn crs x w st h =>
      ⟨hn, hvalid n crs x w st h⟩
  exact not_negligible_const one_ne_zero ((hZK.negligible_of_eventually_valid D hD hv).congr hadv)

/-- A witness-leaking NIZK family with efficient `(setup, prove, verify, simSetup)` whose `simProve`
emits `List.replicate ((n + 1) ^ n) false`, exceeding every polynomial length bound. -/
@[expose] def superPolySimNIZK : WordCRSNIZK := fun n =>
  { setup := pure []
    prove := fun _ _ w => pure w
    verify := fun _ _ _ => true
    simSetup := pure ([], [])
    simProve := fun _ _ _ => pure (List.replicate ((n + 1) ^ n) false) }

/-- **`WordCRSNIZK.IsZK` requires a uniform strict PPT simulator**: `superPolySimNIZK` has efficient
`(setup, prove, verify, simSetup)` and vanishes identically in `zkAdvantage` for every valid
distinguisher on `fun n w _ => w = List.replicate ((n + 1) ^ n) false`, yet fails `IsZK` because
`simProve` outputs super-polynomially long proofs. -/
theorem not_isZK_superPolySim :
    IsPPTOn encUnary encBits (fun n => (superPolySimNIZK n).setup) ∧
      IsPPTOn WordCRSNIZK.encCallInput encBits
        (fun (n, crs, x, w) => (superPolySimNIZK n).prove crs x w) ∧
      ComputableInPolyTime (fun (n, crs, x, π) => (superPolySimNIZK n).verify crs x π)
        WordCRSNIZK.encCallInput encBool ∧
      IsPPTOn encUnary (encProd encBits encBits) (fun n => (superPolySimNIZK n).simSetup) ∧
      (∀ (D : ℕ → TwoStage (List Bool) (List Bool × List Bool) (List Bool) Bool (List Bool)),
        ∀ n, CRSNIZK.ValidZKAdversary
          (fun w _ => w = List.replicate ((n + 1) ^ n) false) (D n) →
        (superPolySimNIZK n).zkAdvantage (D n) = 0) ∧
      ¬ superPolySimNIZK.IsZK (fun n w _ => w = List.replicate ((n + 1) ^ n) false) := by
  refine ⟨by realize_ppt [superPolySimNIZK], by realize_ppt [superPolySimNIZK],
    by realize_ppt [superPolySimNIZK], by realize_ppt [superPolySimNIZK], ?_, ?_⟩
  · intro D n hvalid
    have heq : ProbComp.eval ((superPolySimNIZK n).zkRealExperiment (D n)) =
        ProbComp.eval ((superPolySimNIZK n).zkSimExperiment (D n)) := by
      ext b
      simp only [CRSNIZK.zkRealExperiment, CRSNIZK.zkSimExperiment, superPolySimNIZK, pmf_norm,
        PMF.bind_apply]
      refine tsum_congr fun out => ?_
      by_cases hout : ProbComp.eval ((D n).choose []) out = 0
      · simp [hout]
      · rw [hvalid [] out.1.1 out.1.2 out.2 hout]
    simp [CRSNIZK.zkAdvantage, Experiment.advantage, heq]
  · intro hZK
    obtain ⟨c, d, hlen⟩ := hZK.2.1.length_le
    let n := max c (max 7 (2 * d + 1))
    have hc : c ≤ n := le_max_left c _
    have h7 : 7 ≤ n := le_trans (le_max_left 7 _) (le_max_right c _)
    have hd : 2 * d + 1 ≤ n := le_trans (le_max_right 7 _) (le_max_right c _)
    have hbound := hlen (n, [], [], []) (List.replicate ((n + 1) ^ n) false)
      (by simp [superPolySimNIZK])
    simp only [WordCRSNIZK.encCallInput, encProd_apply, encUnary_apply, encBits_apply,
      List.length_append, length_delimit, List.length_replicate, List.length_nil,
      add_zero] at hbound
    have hbase : 2 * n + 1 + (2 * 0 + 1 + (2 * 0 + 1)) + 1 ≤ (n + 1) ^ 2 := by
      rw [sq, Nat.add_mul, Nat.mul_add, one_mul, mul_one]
      have : n * n ≥ 7 * n := Nat.mul_le_mul_right n h7
      omega
    have h1 : c * (2 * n + 1 + (2 * 0 + 1 + (2 * 0 + 1)) + 1) ^ d <
        (n + 1) * ((n + 1) ^ 2) ^ d :=
      lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase d))
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hc)
          (Nat.pow_pos (Nat.pow_pos (Nat.succ_pos n))))
    have h2 : (n + 1) * ((n + 1) ^ 2) ^ d ≤ (n + 1) ^ n := by
      rw [← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (Nat.succ_pos n) hd
    omega

/-- An efficient, perfectly zero-knowledge and complete NIZK whose verifier accepts every proof. -/
@[expose] def alwaysAcceptNIZK : WordCRSNIZK := fun _ =>
  { setup := pure []
    prove := fun _ _ _ => pure []
    verify := fun _ _ _ => true
    simSetup := pure ([], [])
    simProve := fun _ _ _ => pure [] }

/-- **`WordCRSNIZK.IsSound` is non-vacuous** and `word_correct` applies to fixed-length `WordPKE`:
`alwaysAcceptNIZK` is efficient, complete and zero knowledge for `wordRel toyWordPKE`, makes the
word-level scheme correct on 1-bit messages (`word_correct`), and fails `IsSound`. -/
theorem not_isSound_alwaysAccept :
    alwaysAcceptNIZK.IsPPT ∧ alwaysAcceptNIZK.IsZK (wordRel toyWordPKE) ∧
      (∀ n, ∀ keys ∈ (ProbComp.eval (wordKeyGen toyWordPKE alwaysAcceptNIZK n)).support,
        ∀ m, m.length = toyWordPKE.msgLen n →
          ∀ ct ∈ (ProbComp.eval (wordEncrypt toyWordPKE alwaysAcceptNIZK n keys.1 m)).support,
            wordDecrypt toyWordPKE alwaysAcceptNIZK n keys.2 ct = some m) ∧
      ¬ alwaysAcceptNIZK.IsSound (wordRel toyWordPKE) := by
  have hcomp : alwaysAcceptNIZK.Complete (wordRel toyWordPKE) := fun _ _ _ _ _ _ _ _ => rfl
  refine ⟨⟨by realize_ppt [alwaysAcceptNIZK], by realize_ppt [alwaysAcceptNIZK],
      by realize_ppt [alwaysAcceptNIZK], by realize_ppt [alwaysAcceptNIZK],
      by realize_ppt [alwaysAcceptNIZK]⟩,
    ⟨by realize_ppt [alwaysAcceptNIZK], by realize_ppt [alwaysAcceptNIZK],
      fun D _ => by simp [CRSNIZK.zkAdvantage, CRSNIZK.zkRealExperiment, CRSNIZK.zkSimExperiment,
        alwaysAcceptNIZK, negligible_zero]⟩,
    fun n => word_correct toyWordPKE alwaysAcceptNIZK toyWordPKE_correct hcomp n, ?_⟩
  intro hSnd
  let falseStmt := delimit [false] ++ (delimit [false] ++ (delimit [] ++ []))
  let B : ℕ → List Bool → ProbComp (Option (List Bool × List Bool)) :=
    fun _ _ => pure (some (falseStmt, []))
  have hB : IsPPTOn (encProd encUnary encBits) (encSilentOption (encProd encBits encBits))
      (fun (n, crs) => B n crs) := by realize_ppt [B, falseStmt]
  have hsucc : ∀ n, Experiment.succProbability
      ((alwaysAcceptNIZK n).soundnessExperiment (wordRel toyWordPKE n) (B n)) = 1 := by
    intro n
    have hnf : ¬∃ w, wordRel toyWordPKE n w falseStmt := witness_wordRel_false n
    simp only [CRSNIZK.soundnessExperiment, Experiment.succProbability, alwaysAcceptNIZK, B,
      Game.succProbability, pmf_norm, Bool.true_and, hnf, not_false_eq_true, decide_true]
    simp
  exact not_negligible_const one_ne_zero ((hSnd B hB).congr hsucc)

end CslibFrontierTests.Crypto.NaorYung
