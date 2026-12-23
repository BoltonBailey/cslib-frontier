/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Kilian.Knowledge
public import CslibFrontier.Crypto.Computational.Kilian.Soundness
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete rewinding, extraction amplification, and soundness witness for Kilian's protocol

Packages the finite rewinding (`Extraction`) and independent amplification (`Knowledge`) bounds
for Kilian's interactive PCP argument ([Kilian1992]; [ChiesaYogev2024]) into calibrated
`kilianRewindAttempts` inequalities (`succProbability_kilianAcceptGame_le_calibrated`,
`succProbability_kilianRawAcceptGame_le_calibrated`) and a `Game.SuccWithin` extraction-failure
amplification bound (`succWithin_kilianExtractionFailGame`), together with the exact `(1 / 2) ^ n`
tightness witness `constLeafKilianProver` against `equivVerifier` (`Soundness`).

## Main definitions

* `Cslib.Crypto.kilianRewindAttempts`, `Cslib.Crypto.kilianAmplifyRounds`: calibrated per-`(ρ₀, i)`
  coin-and-slot rewinding repetition count (giving `2 ^ V.coins cm.stmt * n * kilianRewindAttempts`
  total `P.answer` calls per key, at most `2 ^ mBits * n * kilianRewindAttempts p n κ mBits`) and
  independent extraction amplification rounds.
* `Cslib.Crypto.kilianExtractionFailGame`: failure event game for `kilianAmplifiedExtractionGame`.
* `Cslib.Crypto.equivVerifier`, `Cslib.Crypto.constLeafKilianProver`: 1-coin PCP verifier with
  soundness error `1 / 2` and honest constant-leaf prover witnessing exact `(1 / 2) ^ n` soundness.

## Main results

* `Cslib.Crypto.succProbability_kilianCoupledExtractFailGame_le_calibrated`,
  `Cslib.Crypto.succProbability_kilianRawCoupledExtractFailGame_le_calibrated`: finite calibrated
  coupled single-`(k, cm)` rewinding extraction bounds (with uncoupled marginal corollaries
  `succProbability_kilianAcceptGame_le_calibrated` and
  `succProbability_kilianRawAcceptGame_le_calibrated`) without `1 ≤ n` side conditions.
* `Cslib.Crypto.succWithin_kilianExtractionFailGame`: `Game.SuccWithin` bound pushing amplified
  extraction failure below `(1 / 2) ^ r n`.
* `Cslib.Crypto.equivVerifier_sound`, `Cslib.Crypto.succProbability_kilianSoundnessGame_constLeaf`:
  `1 / 2` PCP soundness of `equivVerifier` and exact `(1 / 2) ^ n` Kilian soundness probability for
  `constLeafKilianProver H b`.

## References

* [J. Kilian, *A note on efficient zero-knowledge proofs and arguments*][Kilian1992].
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024].
-/

public section

namespace Cslib.Crypto

open Cslib Complexity Probability
open scoped NNReal ENNReal

/-! ### Calibrated finite rewinding and amplified extraction failure -/

/-- Explicit rewinding repetition count per `(ρ₀, i)` coin-and-slot pair reducing finite rewinding
slack to `(p + 1)⁻¹` and tail-cut error to `2 ^ (-κ)` when `V.coins cm.stmt ≤ mBits`. Because
`kilianCollectRuns` iterates over all `2 ^ V.coins cm.stmt` PCP coins `ρ₀` and all `n` challenge
slots `i < n`, the total per-key `P.answer` call count is
`2 ^ V.coins cm.stmt * n * kilianRewindAttempts p n κ mBits` (at most
`2 ^ mBits * n * kilianRewindAttempts p n κ mBits`; see
`length_of_mem_support_kilianCollectRuns`). -/
@[expose] def kilianRewindAttempts (p n κ mBits : ℕ) : ℕ :=
  (n * (p + 1) + 1) * (κ + mBits)

/-- Amplification round count driving extraction failure below `(1 / 2) ^ r` once single-run
extraction succeeds with probability at least `(q + 1)⁻¹`. -/
@[expose] def kilianAmplifyRounds (q r : ℕ) : ℕ :=
  (q + 1) * r

/-- **Calibrated finite coupled rewinding bound (structured provers)**: setting per-`(ρ₀, i)`
repetition count `T = kilianRewindAttempts p n κ mBits` (totaling
`2 ^ V.coins cm.stmt * n * T ≤ 2 ^ mBits * n * T` `P.answer` calls per key) with
`V.coins cm.stmt ≤ mBits` bounds the coupled single-`(k, cm)` failure game
`kilianCoupledExtractFailGame` by `((num : ℝ) / den) ^ n + (p + 1)⁻¹ + 2 ^ (-κ)` plus
the extractor's Merkle binding error. -/
theorem succProbability_kilianCoupledExtractFailGame_le_calibrated {α : Type}
    {H : List Bool → List Bool → List Bool} {V : PCPVerifier α} {P : KilianProver α}
    (p num den n κ mBits : ℕ) (hden : 0 < den)
    (hM : ∀ k : List Bool, k.length = n → ∀ cm ∈ (ProbComp.eval (P.commit n k)).support,
      V.coins cm.stmt ≤ mBits) :
    (Game.succProbability (ProbComp.eval (kilianCoupledExtractFailGame H V P
        (fun _ => kilianRewindAttempts p n κ mBits) num den n)) : ℝ) ≤
      ((num : ℝ) / den) ^ n + (p + 1 : ℝ)⁻¹ + (1 / 2 : ℝ) ^ κ +
        (Game.succProbability (ProbComp.eval (merkleBindingGame H (fun _ leaf => leaf.length == 1)
          (kilianExtractorBindingAdversary H V P (fun _ => kilianRewindAttempts p n κ mBits))
          n)) : ℝ) := by
  let θ : ℝ := ((n * (p + 1) + 1 : ℕ) : ℝ)⁻¹
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n * (p + 1) + 1))
  have hbase := succProbability_kilianCoupledExtractFailGame_le
    (H := H) (V := V) (P := P) (fun _ => kilianRewindAttempts p n κ mBits) num den n (2 ^ mBits)
    (θ := θ) hden hθ0 hθ1 fun k hk cm hcm => Nat.pow_le_pow_right (by decide) (hM k hk cm hcm)
  have hnθ : (n : ℝ) * θ ≤ (p + 1 : ℝ)⁻¹ := by
    rw [show θ = ((n * (p + 1) + 1 : ℕ) : ℝ)⁻¹ from rfl, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (n : ℝ) * ((p : ℝ) + 1) ≤ (n * (p + 1) + 1 : ℕ) := by
      exact_mod_cast (by omega : n * (p + 1) ≤ n * (p + 1) + 1)
    linarith
  have hMtail : ((2 ^ mBits : ℕ) : ℝ) * (1 - θ) ^ kilianRewindAttempts p n κ mBits ≤
      (1 / 2 : ℝ) ^ κ := by
    have hpow := pow_le_pow_left₀ (a := (1 - θ) ^ (n * (p + 1) + 1)) (b := (1 / 2 : ℝ))
      (by positivity) (one_sub_pow_le_half hθ1 (by rw [mul_inv_cancel₀ (by positivity)]))
      (κ + mBits)
    rw [← pow_mul] at hpow
    calc ((2 ^ mBits : ℕ) : ℝ) * (1 - θ) ^ kilianRewindAttempts p n κ mBits
        ≤ (2 : ℝ) ^ mBits * ((1 / 2 : ℝ) ^ (κ + mBits)) := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat, kilianRewindAttempts] using
            mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (1 / 2 : ℝ) ^ κ := by
          simp only [one_div, inv_pow, pow_add]
          rw [mul_left_comm, mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ mBits) ≠ 0), mul_one]
  linarith

/-- **Calibrated finite coupled rewinding bound (raw provers)**: lifts
`succProbability_kilianCoupledExtractFailGame_le_calibrated` to `kilianRawCoupledExtractFailGame`
(with per-`(ρ₀, i)` attempt count `kilianRewindAttempts p n κ mBits`, totaling at most
`2 ^ mBits * n * kilianRewindAttempts p n κ mBits` `P.answer` calls per key). -/
theorem succProbability_kilianRawCoupledExtractFailGame_le_calibrated {α : Type}
    {H : List Bool → List Bool → List Bool} {V : PCPVerifier α} {P : KilianRawProver α}
    (p num den n κ mBits : ℕ) (hden : 0 < den)
    (hM : ∀ k : List Bool, k.length = n → ∀ cm ∈ (ProbComp.eval (P.commit n k)).support,
      V.coins cm.stmt ≤ mBits) :
    (Game.succProbability (ProbComp.eval (kilianRawCoupledExtractFailGame H V P
        (fun _ => kilianRewindAttempts p n κ mBits) num den n)) : ℝ) ≤
      ((num : ℝ) / den) ^ n + (p + 1 : ℝ)⁻¹ + (1 / 2 : ℝ) ^ κ +
        (Game.succProbability (ProbComp.eval (merkleBindingGame H (fun _ leaf => leaf.length == 1)
          (kilianExtractorBindingAdversary H V P.toKilianProver
            (fun _ => kilianRewindAttempts p n κ mBits)) n)) : ℝ) := by
  have hM' : ∀ k : List Bool, k.length = n →
      ∀ cm ∈ (ProbComp.eval (P.toKilianProver.commit n k)).support, V.coins cm.stmt ≤ mBits := by
    intro k hk cm hcm
    supp_cases hcm [KilianRawProver.toKilianProver] with ⟨cm₀, hcm₀, rfl⟩
    exact hM k hk cm₀ hcm₀
  have hraw := NNReal.coe_le_coe.mpr (succProbability_kilianRawCoupledExtractFailGame_le H V P
    (fun _ => kilianRewindAttempts p n κ mBits) num den n)
  exact hraw.trans (succProbability_kilianCoupledExtractFailGame_le_calibrated
    p num den n κ mBits hden hM')

/-- Uncoupled marginal corollary of `succProbability_kilianCoupledExtractFailGame_le_calibrated`
(structured provers): setting per-`(ρ₀, i)` repetition count `T = kilianRewindAttempts p n κ mBits`
(at most `2 ^ mBits * n * kilianRewindAttempts p n κ mBits` `P.answer` calls per key) with
`V.coins cm.stmt ≤ mBits` bounds `kilianAcceptGame` by `((num : ℝ) / den) ^ n + (p + 1)⁻¹ +
2 ^ (-κ)` plus the extractor's binding and fractional-extraction probabilities. -/
theorem succProbability_kilianAcceptGame_le_calibrated {α : Type}
    {H : List Bool → List Bool → List Bool} {V : PCPVerifier α} {P : KilianProver α}
    (p num den n κ mBits : ℕ) (hden : 0 < den)
    (hM : ∀ k : List Bool, k.length = n → ∀ cm ∈ (ProbComp.eval (P.commit n k)).support,
      V.coins cm.stmt ≤ mBits) :
    (ProbComp.eval (kilianAcceptGame H V P n) true).toReal ≤
      ((num : ℝ) / den) ^ n + (p + 1 : ℝ)⁻¹ + (1 / 2 : ℝ) ^ κ +
        (ProbComp.eval (merkleBindingGame H (fun _ leaf => leaf.length == 1)
          (kilianExtractorBindingAdversary H V P (fun _ => kilianRewindAttempts p n κ mBits))
          n) true).toReal +
        (ProbComp.eval (kilianExtractionFracGame H V P (fun _ => kilianRewindAttempts p n κ mBits)
          num den n) true).toReal := by
  have hsplit := NNReal.coe_le_coe.mpr (succProbability_kilianAcceptGame_le_coupled_add H V P
    (fun _ => kilianRewindAttempts p n κ mBits) num den n)
  have hc := succProbability_kilianCoupledExtractFailGame_le_calibrated
    (H := H) (V := V) (P := P) p num den n κ mBits hden hM
  simp only [Game.succProbability, NNReal.coe_add, ENNReal.coe_toNNReal_eq_toReal] at hsplit hc
  linarith

/-- Uncoupled marginal corollary of `succProbability_kilianAcceptGame_le_calibrated` (raw provers):
lifts the uncoupled calibrated bound to `kilianRawAcceptGame` (using per-`(ρ₀, i)` attempt count
`kilianRewindAttempts p n κ mBits`, at most `2 ^ mBits * n * kilianRewindAttempts p n κ mBits`
`P.answer` calls per key). -/
theorem succProbability_kilianRawAcceptGame_le_calibrated {α : Type}
    {H : List Bool → List Bool → List Bool} {V : PCPVerifier α} {P : KilianRawProver α}
    (p num den n κ mBits : ℕ) (hden : 0 < den)
    (hM : ∀ k : List Bool, k.length = n → ∀ cm ∈ (ProbComp.eval (P.commit n k)).support,
      V.coins cm.stmt ≤ mBits) :
    (ProbComp.eval (kilianRawAcceptGame H V P n) true).toReal ≤
      ((num : ℝ) / den) ^ n + (p + 1 : ℝ)⁻¹ + (1 / 2 : ℝ) ^ κ +
        (ProbComp.eval (merkleBindingGame H (fun _ leaf => leaf.length == 1)
          (kilianExtractorBindingAdversary H V P.toKilianProver
            (fun _ => kilianRewindAttempts p n κ mBits)) n) true).toReal +
        (ProbComp.eval (kilianExtractionFracGame H V P.toKilianProver
          (fun _ => kilianRewindAttempts p n κ mBits) num den n) true).toReal := by
  have hM' : ∀ k : List Bool, k.length = n →
      ∀ cm ∈ (ProbComp.eval (P.toKilianProver.commit n k)).support, V.coins cm.stmt ≤ mBits := by
    intro k hk cm hcm
    supp_cases hcm [KilianRawProver.toKilianProver] with ⟨cm₀, hcm₀, rfl⟩
    exact hM k hk cm₀ hcm₀
  have hraw : (ProbComp.eval (kilianRawAcceptGame H V P n) true).toReal ≤
      (ProbComp.eval (kilianAcceptGame H V P.toKilianProver n) true).toReal := by
    have hle := succProbability_kilianRawAcceptGame_le H V P n
    simpa only [Game.succProbability, ← ENNReal.coe_toNNReal_eq_toReal] using
      NNReal.coe_le_coe.mpr hle
  exact hraw.trans (succProbability_kilianAcceptGame_le_calibrated
    p num den n κ mBits hden hM')

/-- Failure event game for `kilianAmplifiedExtractionGame`. -/
@[expose] noncomputable def kilianExtractionFailGame {α : Type}
    (H : List Bool → List Bool → List Bool) (V : PCPVerifier α)
    (T R : ℕ → ℕ) (num den : ℕ) (P : ℕ → KilianProver α) (n : ℕ) : Game :=
  (ProbComp.eval (kilianAmplifiedExtractionGame H V (P n) T R num den n)).map Bool.not

/-- **Amplified table-extraction `Game.SuccWithin` bound**: whenever single-run extraction succeeds
with probability at least `(q n + 1)⁻¹`, running `kilianAmplifyRounds (q n) (r n)` rounds pushes
extraction failure below `(1 / 2) ^ r n`. -/
theorem succWithin_kilianExtractionFailGame {α : Type}
    (H : List Bool → List Bool → List Bool) (V : PCPVerifier α)
    (T q r : ℕ → ℕ) (num den : ℕ) :
    Game.SuccWithin
      (kilianExtractionFailGame H V T (fun n => kilianAmplifyRounds (q n) (r n)) num den)
      (fun n (_ : Unit) P => ((q n + 1 : ℕ) : ℝ≥0)⁻¹ ≤
        Game.succProbability (ProbComp.eval (kilianExtractionFracGame H V (P n) T num den n)))
      (fun n (_ : Unit) => (1 / 2 : ℝ≥0) ^ r n) := by
  intro n _ P hsucc
  have hnot : (Game.succProbability
      (kilianExtractionFailGame H V T (fun n => kilianAmplifyRounds (q n) (r n)) num den P n) :
        ℝ) =
      1 - (Game.succProbability (ProbComp.eval
        (kilianAmplifiedExtractionGame H V (P n) T (fun n => kilianAmplifyRounds (q n) (r n))
          num den n)) : ℝ) := by
    rw [kilianExtractionFailGame, Game.succProbability_not, Game.failProbability_eq,
      NNReal.coe_sub (Game.succProbability_le_one _), NNReal.coe_one]
  have hfail := failProbability_kilianAmplifiedExtractionGame H V (P n) T
    (fun n => kilianAmplifyRounds (q n) (r n)) num den n
  have h1sub : 1 - (Game.succProbability (ProbComp.eval
      (kilianExtractionFracGame H V (P n) T num den n)) : ℝ) ≤ 1 - ((q n + 1 : ℕ) : ℝ)⁻¹ :=
    sub_le_sub_left (by exact_mod_cast hsucc) 1
  have hnonneg : 0 ≤ 1 - (Game.succProbability (ProbComp.eval
      (kilianExtractionFracGame H V (P n) T num den n)) : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast Game.succProbability_le_one _)
  have hpow : (1 - (Game.succProbability (ProbComp.eval
      (kilianExtractionFracGame H V (P n) T num den n)) : ℝ)) ^ kilianAmplifyRounds (q n) (r n) ≤
      (1 / 2 : ℝ) ^ r n := by
    have h1 : ((q n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos _)
    calc _ ≤ (1 - ((q n + 1 : ℕ) : ℝ)⁻¹) ^ ((q n + 1) * r n) := pow_le_pow_left₀ hnonneg h1sub _
      _ = ((1 - ((q n + 1 : ℕ) : ℝ)⁻¹) ^ (q n + 1)) ^ r n := pow_mul _ _ _
      _ ≤ (1 / 2 : ℝ) ^ r n := pow_le_pow_left₀
          (pow_nonneg (sub_nonneg.mpr h1) _)
          (one_sub_pow_le_half h1
            (by rw [Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ (by positivity)])) _
  exact_mod_cast hnot ▸ hfail ▸ hpow

/-! ### Tight `(1 / 2) ^ n` soundness witness -/

/-- 1-coin 1-query PCP verifier over `Bool` accepting iff the opened leaf equals `ρ[0]!`:
every fixed proof agrees with at most one of `[false], [true]`, giving soundness error `1 / 2`. -/
@[expose] def equivVerifier : PCPVerifier Bool where
  coins _ := 1
  queries _ := [0]
  verdict := fun x => decide (x.answers = x.random)

/-- `equivVerifier` has PCP soundness error `1 / 2` outside `{false}`. -/
theorem equivVerifier_sound :
    ∀ x ∉ ({false} : Set Bool), ∀ π : List Bool,
      2 * equivVerifier.acceptCount x π ≤ 2 ^ equivVerifier.coins x := by
  intro x hx π
  have hx' : x = true := by cases x <;> simp_all
  subst hx'
  have hcard : equivVerifier.acceptCount true π ≤ 1 := by
    unfold PCPVerifier.acceptCount acceptCount equivVerifier PCPVerifier.accepts PCPVerifier.answers
    simp only [List.map_singleton, decide_eq_true_eq]
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha0 : a 0 = π.getD 0 false := by simpa using congrArg List.head? ha.symm
    have hb0 : b 0 = π.getD 0 false := by simpa using congrArg List.head? hb.symm
    exact funext fun i => by rw [Fin.eq_zero i, ha0, hb0]
  simpa [equivVerifier] using Nat.mul_le_mul_left 2 hcard

/-- Honest single-bit commitment prover for `equivVerifier`: commits to table `[b]` under
`kilianCommit H equivVerifier k true [b]` and opens honestly, testing `(1 / 2) ^ n` soundness. -/
@[expose] def constLeafKilianProver (H : List Bool → List Bool → List Bool) (b : Bool) :
    KilianProver Bool where
  commit _ k := pure { stmt := true, root := kilianCommit H equivVerifier k true [b], state := k }
  answer _ state ρs := pure (kilianRespond H equivVerifier state true [b] ρs)

private theorem eval_sampleList_one (b : Bool) :
    (ProbComp.eval (BitString.sampleList 1)) [b] = (1 / 2 : ℝ≥0∞) := by
  rw [BitString.eval_sampleList, BitString.uniformList_succ, BitString.uniformList_zero]
  simp only [PMF.pure_map, Cslib.Probability.PMF.uniformOfFintype_bool_bind_apply, PMF.pure_apply]
  cases b <;> norm_num

private theorem eval_kilianChallenges_equiv_all (b : Bool) (n : ℕ) :
    (ProbComp.eval (kilianChallenges equivVerifier n true)) (List.replicate n [b]) =
      (1 / 2 : ℝ≥0∞) ^ n := by
  have hrep := ProbComp.toOuterMeasure_replicate_forall (BitString.sampleList 1)
    (fun ρ => decide (ρ = [b])) n
  have hlhs : (ProbComp.eval (OracleComp.replicate n (BitString.sampleList 1))).toOuterMeasure
      {l | ∀ ρ ∈ l, decide (ρ = [b]) = true} =
      (ProbComp.eval (OracleComp.replicate n (BitString.sampleList 1))) (List.replicate n [b]) := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_single (List.replicate n [b])]
    · simp
    · intro l hl
      by_cases hmem : l ∈ (ProbComp.eval (OracleComp.replicate n (BitString.sampleList 1))).support
      · have hlen := ((ProbComp.mem_support_replicate_iff _ _ _).mp hmem).1
        have hnot : l ∉ {l | ∀ ρ ∈ l, decide (ρ = [b]) = true} := fun h =>
          hl (List.eq_replicate_iff.mpr ⟨hlen, fun ρ hρ => decide_eq_true_eq.mp (h ρ hρ)⟩)
        exact Set.indicator_of_notMem hnot _
      · rw [Set.indicator_apply]
        have h0 : (ProbComp.eval (OracleComp.replicate n (BitString.sampleList 1))) l = 0 := by
          simpa [PMF.mem_support_iff] using hmem
        simp [h0]
  have hrhs : (ProbComp.eval (BitString.sampleList 1)).toOuterMeasure
      {ρ | decide (ρ = [b]) = true} = (1 / 2 : ℝ≥0∞) := by
    rw [show {ρ : List Bool | decide (ρ = [b]) = true} = {[b]} from by
        ext ρ
        simp,
      PMF.toOuterMeasure_apply_singleton, eval_sampleList_one]
  rw [kilianChallenges, show equivVerifier.coins true = 1 from rfl, ← hlhs, hrep, hrhs]

private theorem kilianVerify_constLeaf_eq {H : List Bool → List Bool → List Bool}
    {ℓ : List Bool → ℕ} (hlen : ∀ k y, (H k y).length = ℓ k) {k : List Bool} {b : Bool} {n : ℕ}
    {ρs : List (List Bool)} (hρs_len : ρs.length = n)
    (hρs_mem : ∀ ρ ∈ ρs, ρ ∈ (ProbComp.eval (BitString.sampleList 1)).support) :
    kilianVerify H equivVerifier k true (kilianCommit H equivVerifier k true [b]) ρs
        (kilianRespond H equivVerifier k true [b] ρs) =
      decide (ρs = List.replicate n [b]) := by
  have hsingle : ∀ ρ ∈ (ProbComp.eval (BitString.sampleList 1)).support,
      kilianCheck H equivVerifier k true (kilianCommit H equivVerifier k true [b]) ρ
        (kilianOpen H equivVerifier k true [b] ρ) = decide (ρ = [b]) := by
    intro ρ hρ
    have hlen1 :=
      BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hρ)
    cases ρ with
    | nil => simp at hlen1
    | cons c tl =>
      cases tl with
      | nil =>
        have hpos0 : kilianPosition equivVerifier true 0 = 0 := by
          simp [kilianPosition, equivVerifier, Complexity.PCPVerifier.queryTable,
            BitString.enumList]
        have hpos := kilianPosition_lt (V := equivVerifier) (x := true) (ρ := [c]) (a := 0)
          (by simp [equivVerifier]) (by simp [equivVerifier])
        have hmv := merkleVerify_merklePath_of_clog_eq (hlen k)
          (leaves := kilianLeaves (kilianTable equivVerifier true [b]))
          (d := kilianDepth equivVerifier true)
          (by simp [kilianDepth, kilianLeaves, kilianTable]) hpos
        rw [show (kilianLeaves (kilianTable equivVerifier true [b])).getD
            (kilianPosition equivVerifier true 0) [] =
            [(kilianTable equivVerifier true [b]).getD
              (kilianPosition equivVerifier true 0) false] by simp [kilianLeaves, hpos]] at hmv
        unfold kilianCheck kilianOpen kilianCommit
        simp only [show equivVerifier.queries (true, [c]) = [0] from rfl, List.map_cons,
          List.map_nil, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
          List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
          MerkleOpening.verify]
        rw [hmv, Bool.true_and, hpos0]
        simp [kilianTable, equivVerifier, Complexity.PCPVerifier.queryTable, BitString.enumList,
          eq_comm]
      | cons _ _ => simp at hlen1
  have hall : (∀ ρ ∈ ρs, ρ = [b]) ↔ ρs = List.replicate n [b] := by
    simp [List.eq_replicate_iff, hρs_len]
  simp only [kilianVerify, kilianRespond, List.zip_eq_zipWith, List.zipWith_map_right,
    List.zipWith_self, List.length_map, beq_self_eq_true, Bool.true_and, List.all_map,
    Function.comp_def]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun h => hall.mp fun ρ hρ => decide_eq_true_eq.mp (hsingle ρ (hρs_mem ρ hρ) ▸ h ρ hρ),
    fun h ρ hρ => ?_⟩
  rw [hsingle ρ (hρs_mem ρ hρ), decide_eq_true_eq]
  exact (hall.mpr h) ρ hρ

/-- **Tight `(1 / 2) ^ n` Kilian soundness witness**: for any fixed-output-length hash `H` and bit
`b`, `constLeafKilianProver H b` passes `kilianSoundnessGame H equivVerifier {false}` with exact
probability `(1 / 2) ^ n`, matching the interactive soundness error in
`succProbability_kilianSoundnessGame_le_collision`. -/
theorem succProbability_kilianSoundnessGame_constLeaf
    {H : List Bool → List Bool → List Bool} {ℓ : List Bool → ℕ}
    (hlen : ∀ k y, (H k y).length = ℓ k) (b : Bool) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (kilianSoundnessGame H equivVerifier {false} (constLeafKilianProver H b) n)) =
      (1 / 2 : ℝ≥0) ^ n := by
  have heq : (ProbComp.eval
      (kilianSoundnessGame H equivVerifier {false} (constLeafKilianProver H b) n)) true =
      (1 / 2 : ℝ≥0∞) ^ n := by
    unfold kilianSoundnessGame constLeafKilianProver
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [PMF.bind_apply]
    have hinner : ∀ (inst : Decidable ((true : Bool) ∉ ({false} : Set Bool))) (k : List Bool),
        ((ProbComp.eval (kilianChallenges equivVerifier n true)).bind fun ρs =>
          PMF.pure (@decide _ inst && kilianVerify H equivVerifier k true
            (kilianCommit H equivVerifier k true [b]) ρs
            (kilianRespond H equivVerifier k true [b] ρs))) true = (1 / 2 : ℝ≥0∞) ^ n := by
      intro inst k
      have hcongr : (ProbComp.eval (kilianChallenges equivVerifier n true)).bind (fun ρs =>
            PMF.pure (@decide _ inst && kilianVerify H equivVerifier k true
              (kilianCommit H equivVerifier k true [b]) ρs
              (kilianRespond H equivVerifier k true [b] ρs))) =
          (ProbComp.eval (kilianChallenges equivVerifier n true)).bind (fun ρs =>
            PMF.pure (decide (ρs = List.replicate n [b]))) := by
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ρs hρs => ?_
        have hρs' := (ProbComp.mem_support_replicate_iff _ _ _).mp
          (by simpa [kilianChallenges] using hρs)
        rw [kilianVerify_constLeaf_eq hlen hρs'.1 hρs'.2, @decide_eq_true _ inst (by simp),
          Bool.true_and]
      rw [hcongr, Cslib.Probability.PMF.bind_apply_eq_of_unique _ (a₀ := List.replicate n [b])
        fun _ _ hne => by simp [hne]]
      simp [eval_kilianChallenges_equiv_all]
    rw [tsum_congr fun k => by rw [hinner _ k], ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability, heq, ENNReal.toNNReal_pow]
  simp [one_div, ENNReal.toNNReal_ofNat]

end Cslib.Crypto
