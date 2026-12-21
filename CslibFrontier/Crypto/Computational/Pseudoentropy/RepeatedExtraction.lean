/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Languages.Probabilistic.LinearHash
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.EntropyExtraction
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Repetition schedule and repeated extraction with public side information

This module defines the polynomial repetition schedule, the abstract repeated extraction
experiment with public side information, and the shared executable Boolean-matrix extractor used
by all three components of the pseudoentropy construction.

Repeating `32 * (n + 1) * informationBits^2 * (inverseSlack + 1)^2` times makes the concentration
error exponentially small while reserving two entropy slacks for leftover hashing. `extractLabels`
samples a list of observation-label pairs, hashes its labels under an arbitrary two-universal
family, and retains all observations and the complete hash seed. `extractMatrixLabels`
instantiates this with a fresh Boolean matrix at runtime dimensions.

## Main definitions

* `Cslib.Crypto.Pseudoentropy.ExtractionSchedule.count`,
  `Cslib.Crypto.Pseudoentropy.ExtractionSchedule.slack`,
  `Cslib.Crypto.Pseudoentropy.ExtractionSchedule.error`: polynomially computable repetition and
  entropy budgets and their common negligible bound.
* `Cslib.Crypto.Pseudoentropy.ExtractionOutput`,
  `Cslib.Crypto.Pseudoentropy.encExtractionOutput`: repeated-extraction output record
  `(observations, seed, digest)` and its framed-tuple encoding.
* `Cslib.Crypto.Pseudoentropy.extractLabels`, `Cslib.Crypto.Pseudoentropy.extractLabelsReal`,
  `Cslib.Crypto.Pseudoentropy.extractLabelsIdeal`: repeated extraction and its public-marginal
  ideal counterpart.
* `Cslib.Crypto.Pseudoentropy.extractMatrixLabels`,
  `Cslib.Crypto.Pseudoentropy.extractMatrixLabelsIdeal`: executable Boolean-matrix extraction and
  its ideal comparison program.

## Main results

* `Cslib.Crypto.Pseudoentropy.ExtractionSchedule.error_le`,
  `Cslib.Crypto.Pseudoentropy.ExtractionSchedule.error_negligible`: entropy budget and negligible
  decay of the common extraction error.
* `Cslib.Crypto.Pseudoentropy.eval_replicate_extractLabels`,
  `Cslib.Crypto.Pseudoentropy.eval_replicate_extractLabels_map_pair`: exact agreement with the
  finite product experiment.
* `Cslib.Crypto.Pseudoentropy.extractLabels_dist_bind_le`,
  `Cslib.Crypto.Pseudoentropy.extractLabels_indistinguishable`: conditional-entropy and
  statistical extraction bounds.
* `Cslib.Crypto.Pseudoentropy.isPPTOn_extractLabels`,
  `Cslib.Crypto.Pseudoentropy.isPPTOn_extractLabels_list`,
  `Cslib.Crypto.Pseudoentropy.isPPTOn_extractMatrixLabels`: strict PPT certificates.
* `Cslib.Crypto.Pseudoentropy.eval_extractMatrixLabels`,
  `Cslib.Crypto.Pseudoentropy.eval_extractMatrixLabelsIdeal_append`: exact finite matrix laws.

## References

* Thomas Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*, TCC 2006, Section 3.3 and Section 5, Games 0--2. [Holenstein2006].
  The statistical bound uses the seed-information concentration variant documented in
  `CslibFrontier.Probability.EntropyExtraction`, and the executable extractor uses the shared
  Boolean-matrix family in place of finite-field hashing.

Adapted from the cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`, using typed
certificates and the shared nonnegative game API.
-/

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.ExtractionSchedule

open Turing.MultiTapeTM
open scoped NNReal

/-- A polynomial number of copies, fixed independently of the sequence distinguisher. -/
def count (n sourceBits inverseSlack : ℕ) : ℕ :=
  32 * (n + 1) * (sourceBits + n + 2) ^ 2 * (inverseSlack + 1) ^ 2

/-- The schedule's repetition count is strictly positive for every `n`, `sourceBits`, and
`inverseSlack`. -/
theorem count_pos (n sourceBits inverseSlack : ℕ) :
    0 < count n sourceBits inverseSlack := by
  unfold count
  positivity

/-- Integer entropy slack for concentration; extraction reserves twice this amount. -/
def slack (n sourceBits inverseSlack : ℕ) : ℕ :=
  8 * (n + 1) * (sourceBits + n + 2) ^ 2 * (inverseSlack + 1)

/-- The repetition count is available in unary with polynomial cost. -/
theorem isPolyTime_count {α : Type} {input : α ↪ List Bool} {n sourceBits inverseSlack : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hsource : ComputableInPolyTime sourceBits input encUnary)
    (hslack : ComputableInPolyTime inverseSlack input encUnary) :
    ComputableInPolyTime (fun a => count (n a) (sourceBits a) (inverseSlack a))
      input encUnary :=
  (((ComputableInPolyTime.unary_mul' (.const 32) (hn.unary_add' (.const 1))).unary_mul'
    (((hsource.unary_add' hn).unary_add' (.const 2)).trans (.unary_pow 2))).unary_mul'
    ((hslack.unary_add' (.const 1)).trans (.unary_pow 2)))

/-- The integer slack is available in unary with polynomial cost. -/
theorem isPolyTime_slack {α : Type} {input : α ↪ List Bool} {n sourceBits inverseSlack : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hsource : ComputableInPolyTime sourceBits input encUnary)
    (hslack : ComputableInPolyTime inverseSlack input encUnary) :
    ComputableInPolyTime (fun a => slack (n a) (sourceBits a) (inverseSlack a))
      input encUnary :=
  ((ComputableInPolyTime.unary_mul' (.const 8) (hn.unary_add' (.const 1))).unary_mul'
    (((hsource.unary_add' hn).unary_add' (.const 2)).trans (.unary_pow 2))).unary_mul'
    (hslack.unary_add' (.const 1))

attribute [program_certificate] isPolyTime_count isPolyTime_slack

/-- Reserving two slacks costs exactly `1 / (2 * (inverseSlack + 1))` bits per sample. -/
theorem two_slack_eq (n sourceBits inverseSlack : ℕ) :
    2 * (slack n sourceBits inverseSlack : ℝ) =
      count n sourceBits inverseSlack / (2 * (inverseSlack + 1)) := by
  apply (eq_div_iff (by positivity : (2 * ((inverseSlack : ℝ) + 1)) ≠ 0)).mpr
  unfold count slack
  push_cast
  ring

/-- One common exponential bound covers concentration and leftover hashing. -/
noncomputable def error (n : ℕ) : ℝ≥0 :=
  ⟨2 * Real.exp (-4 * ((n : ℝ) + 1)) + (1 / 2 : ℝ) ^ n, by positivity⟩

/-- The explicit extraction error is negligible. -/
theorem error_negligible : Negligible error := by
  let r : ℝ≥0 := ⟨Real.exp (-4), (Real.exp_pos _).le⟩
  refine negligible_of_le
    (((negligible_geometric (NNReal.coe_lt_coe.mp (Real.exp_lt_one_iff.mpr (by norm_num)) :
      r < 1)).const_mul (2 * r)).add
      (negligible_geometric (ratio := (1 / 2 : ℝ≥0)) (by norm_num))) fun n =>
    NNReal.coe_le_coe.mp (le_of_eq <| by
      change 2 * Real.exp (-4 * ((n : ℝ) + 1)) + (1 / 2 : ℝ) ^ n =
        2 * (r : ℝ) * (r : ℝ) ^ n + (1 / 2 : ℝ) ^ n
      rw [show -4 * ((n : ℝ) + 1) = -4 + n * (-4) by ring, Real.exp_add, Real.exp_natCast_mul,
        ← mul_assoc]
      rfl)

private theorem slack_ge (n sourceBits inverseSlack : ℕ) :
    2 * n + 1 ≤ slack n sourceBits inverseSlack := by
  have h2 := Nat.mul_le_mul_left (8 * (n + 1)) (Nat.mul_pos
    (Nat.pow_pos (Nat.succ_pos (sourceBits + n + 1)) (n := 2)) (Nat.succ_pos inverseSlack))
  unfold slack
  rw [Nat.mul_assoc]
  lia

/-- This schedule extracts below the density by two slacks with negligible error. The output
length is an ordinary natural number; the density occurs only in the correctness premise. -/
theorem error_le (n sourceBits inverseSlack outputBits : ℕ) (density : ℝ)
    (hlength : outputBits + 2 * (slack n sourceBits inverseSlack : ℝ) ≤
      count n sourceBits inverseSlack * density) :
    2 * Real.exp (-2 * (slack n sourceBits inverseSlack : ℝ) ^ 2 /
        (count n sourceBits inverseSlack * (sourceBits + n + 2 : ℕ) ^ 2)) +
      Real.sqrt ((2 : ℝ) ^ outputBits * (2 * (2 : ℝ) ^
        (-(count n sourceBits inverseSlack * density - slack n sourceBits inverseSlack)))) / 2 ≤
      (error n : ℝ) := by
  rw [show -2 * (slack n sourceBits inverseSlack : ℝ) ^ 2 /
      (count n sourceBits inverseSlack * (sourceBits + n + 2 : ℕ) ^ 2) = -4 * ((n : ℝ) + 1) from
    (div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (count_pos n sourceBits inverseSlack).ne')
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))))).mpr <| by
      simp only [slack, count, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by rw [Nat.cast_add, Nat.cast_one]]
      ring]
  exact add_le_add le_rfl ((div_le_self (Real.sqrt_nonneg _) one_le_two).trans <|
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [show (2 : ℝ) ^ outputBits * (2 * (2 : ℝ) ^ (-(count n sourceBits inverseSlack * density -
            slack n sourceBits inverseSlack))) = (2 : ℝ) ^ ((outputBits : ℝ) + (1 +
            -(count n sourceBits inverseSlack * density - slack n sourceBits inverseSlack))) by
          rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_one],
        show ((1 / 2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (-(2 * (n : ℝ))) by
          rw [one_div, ← pow_mul, inv_pow, ← Real.rpow_natCast 2, Real.rpow_neg two_pos.le,
            Nat.cast_mul, Nat.cast_ofNat, mul_comm (n : ℝ)]]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hlength,
        (by exact_mod_cast slack_ge n sourceBits inverseSlack :
          2 * (n : ℝ) + 1 ≤ slack n sourceBits inverseSlack)])⟩)

end Cslib.Crypto.Pseudoentropy.ExtractionSchedule

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy

open Probability Probability.PMF Turing.MultiTapeTM

/-- The output of a repeated label extraction: retained public observations, public hash seed, and
extracted hash digest. -/
@[ext]
structure ExtractionOutput (Obs Seed Digest : Type*) where
  /-- The retained public observations. -/
  observations : Obs
  /-- The public hash seed. -/
  seed : Seed
  /-- The extracted hash digest. -/
  digest : Digest
  deriving DecidableEq

section Encoding

variable {Obs Seed Digest : Type}

/-- Encoding of an `ExtractionOutput` as `(observations, (seed, digest))`: `observations` and
`seed` are framed in order, and `digest` is unframed. -/
enc_structure encExtractionOutput (eObs : Obs ↪ List Bool) (eSeed : Seed ↪ List Bool)
    (eDigest : Digest ↪ List Bool) : ExtractionOutput Obs Seed Digest where
  observations : eObs,
  seed : eSeed,
  digest : eDigest

end Encoding

/-- Hash the sampled labels, retaining every public observation and the independent hash seed. -/
def extractLabels {Observation Label Seed Output : Type} (seed : ProbComp Seed)
    (hash : Seed → List Label → Output) (samples : List (Observation × Label)) :
    ProbComp (ExtractionOutput (List Observation) Seed Output) := do
  let key ← seed
  return ⟨samples.map Prod.fst, key, hash key (samples.map Prod.snd)⟩

/-- The real extraction experiment: draw `count` independent observation-label pairs from
`source`, then hash their labels under a fresh seed. `extractLabelsIdeal` is its ideal
counterpart. -/
abbrev extractLabelsReal {Observation Label Seed Output : Type}
    (source : ProbComp (Observation × Label)) (count : ℕ) (seed : ProbComp Seed)
    (hash : Seed → List Label → Output) :
    ProbComp (ExtractionOutput (List Observation) Seed Output) :=
  OracleComp.replicate count source >>= extractLabels seed hash

/-- Preserve the sampled observations and public seed, replacing the extracted labels by an
independent uniform output. The ambient observation and seed types need not be finite. -/
noncomputable def extractLabelsIdeal {Observation Seed Output : Type}
    [Fintype Output] [Nonempty Output] (source : ProbComp Observation) (count : ℕ)
    (seed : ProbComp Seed) : PMF (ExtractionOutput (List Observation) Seed Output) := do
  let observed ← ProbComp.eval (OracleComp.replicate count source)
  let key ← ProbComp.eval seed
  (PMF.uniformOfFintype Output).map (ExtractionOutput.mk observed key)

/-- A sampling law for re-encoded observations transports the ideal extraction experiment. -/
theorem extractLabelsIdeal_map_observation {α β Seed Output : Type}
    [Fintype Output] [Nonempty Output] (observe : α → β) (source : ProbComp α)
    (count : ℕ) (seed : ProbComp Seed) {encoded : ProbComp β}
    (hsource : ProbComp.eval encoded = (ProbComp.eval source).map observe) :
    (extractLabelsIdeal (Output := Output) source count seed).map
      (fun result => ⟨result.observations.map observe, result.seed, result.digest⟩) =
        extractLabelsIdeal encoded count seed := by
  simp only [pmf_norm, extractLabelsIdeal, monad_bind_eq_bind, ProbComp.eval_replicate_map hsource]

/-- Forgetting side information leaves an independent public seed and uniform output. -/
theorem extractLabelsIdeal_map_seed_digest {Observation Seed Output : Type}
    [Fintype Output] [Nonempty Output] (source : ProbComp Observation) (count : ℕ)
    (seed : ProbComp Seed) :
    (extractLabelsIdeal (Output := Output) source count seed).map
        (fun result => (result.seed, result.digest)) =
      (ProbComp.eval seed).bind (fun key => (PMF.uniformOfFintype Output).map (key, ·)) := by
  simp only [pmf_norm, extractLabelsIdeal, monad_bind_eq_bind, PMF.bind_const]

/-- Re-encoding both fields changes only the hash's input representation and public output. -/
theorem extractLabels_map_pair {α β Label Value Seed Output : Type}
    (observe : α → β) (encode : Label → Value) (seed : ProbComp Seed)
    (hash : Seed → List Value → Output) (samples : List (α × Label)) :
    extractLabels seed hash (samples.map (fun sample => (observe sample.1, encode sample.2))) =
      (fun result => ⟨result.observations.map observe, result.seed, result.digest⟩) <$>
        extractLabels seed (fun key values => hash key (values.map encode)) samples := by
  simp only [extractLabels, map_bind, map_pure, List.map_map, Function.comp_def]

/-- A sampling law for re-encoded observations and hash inputs transports the full repeated
experiment. Only the output distribution matters; the sampler need not be a syntactic map. -/
theorem eval_replicate_extractLabels_map_pair {α β Label Value Seed Output : Type}
    (observe : α → β) (encode : Label → Value) (source : ProbComp (α × Label))
    (count : ℕ) (seed : ProbComp Seed) (hash : Seed → List Value → Output)
    {encoded : ProbComp (β × Value)}
    (hsource : ProbComp.eval encoded =
      (ProbComp.eval source).map (fun sample => (observe sample.1, encode sample.2))) :
    ProbComp.eval (extractLabelsReal encoded count seed hash) =
      (ProbComp.eval (extractLabelsReal source count seed
        (fun key values => hash key (values.map encode)))).map
          (fun result => ⟨result.observations.map observe, result.seed, result.digest⟩) := by
  simp only [pmf_norm, ProbComp.eval_replicate_map hsource, extractLabels_map_pair]

/-- Arbitrary encoded labels use the same extractor, with list encoding charged to the hash. -/
theorem isPPTOn_extractLabels_list {Param Observation Label Seed Output : Type}
    {input : Param ↪ List Bool} {observation : Observation ↪ List Bool} {label : Label ↪ List Bool}
    {key : Seed ↪ List Bool} {output : Output ↪ List Bool}
    {seed : Param → ProbComp Seed} {hash : Param → Seed → List Label → Output}
    {samples : Param → List (Observation × Label)}
    (hseed : IsPPTOn input key seed)
    (hhash : ComputableInPolyTime (fun pair => hash pair.1.1 pair.1.2 pair.2)
      (encProd (encProd input key) (encList label)) output)
    (hsamples : ComputableInPolyTime samples input (encList (encProd observation label))) :
    IsPPTOn input (encExtractionOutput (encList observation) key output)
      (fun a => extractLabels (seed a) (hash a) (samples a)) :=
  let hs := hsamples.comp' (.fst input key)
  hseed.bind_with (encExtractionOutput_mk_polyTime (encList observation) key output
    (ComputableInPolyTime.mapWithInput hs
      ((ComputableInPolyTime.fst observation label).comp' (.snd _ _)))
    (.snd _ _)
    (hhash.comp' ((ComputableInPolyTime.id').prod
      (ComputableInPolyTime.mapWithInput hs
        ((ComputableInPolyTime.snd observation label).comp' (.snd _ _)))))).isPPTOn

/-- Label extraction composes ordinary sampling, list projections, and an efficient hash. -/
theorem isPPTOn_extractLabels {Param Observation Seed Output : Type} {input : Param ↪ List Bool}
    {observation : Observation ↪ List Bool} {key : Seed ↪ List Bool} {output : Output ↪ List Bool}
    {seed : Param → ProbComp Seed} {hash : Param → Seed → List Bool → Output}
    {samples : Param → List (Observation × Bool)}
    (hseed : IsPPTOn input key seed)
    (hhash : ComputableInPolyTime (fun pair => hash pair.1.1 pair.1.2 pair.2)
      (encProd (encProd input key) encBits) output)
    (hsamples : ComputableInPolyTime samples input (encList (encProd observation encBool))) :
    IsPPTOn input (encExtractionOutput (encList observation) key output)
      (fun a => extractLabels (seed a) (hash a) (samples a)) :=
  isPPTOn_extractLabels_list hseed
    (hhash.comp' ((ComputableInPolyTime.fst (encProd input key) (encList encBool)).prod
      ((bits_encList_polyTime encBool).2.comp' (.snd _ _)))) hsamples

attribute [program_certificate hseed hsamples] isPPTOn_extractLabels isPPTOn_extractLabels_list

/-- Repeated program sampling and list-based extraction have the finite product experiment's
exact law. Only the representation of the observation tuple changes. -/
theorem eval_replicate_extractLabels {Observation Label Seed Output : Type}
    [Finite Observation] [Finite Label]
    (source : ProbComp (Observation × Label)) (count : ℕ) (seed : ProbComp Seed)
    (hash : Seed → List Label → Output) :
    ProbComp.eval (extractLabelsReal source count seed hash) =
      ((PMF.pi (fun _ : Fin count => ProbComp.eval source)).bind (fun outcome =>
        (ProbComp.eval seed).map (fun s =>
          (fun i => (outcome i).1, s, hash s (List.ofFn (fun i => (outcome i).2)))))).map
        (fun (obs, key, digest) => ⟨List.ofFn obs, key, digest⟩) := by
  simp only [pmf_norm, ProbComp.eval_replicate, extractLabels, bind_pure_comp, List.map_ofFn]

/-- Triangle inequality for repeated label extraction: the advantage of `test` between `original`
and `ideal` is at most its advantage between `original` and `comparison` plus its extraction error
from `comparison` to `ideal`. -/
theorem advantage_extractLabelsReal_le {Observation Label Seed Output : Type}
    (original comparison : ProbComp (Observation × Label)) (count : ℕ)
    (seed : ProbComp Seed) (hash : Seed → List Label → Output)
    (test : ExtractionOutput (List Observation) Seed Output → ProbComp Bool)
    (ideal : PMF (ExtractionOutput (List Observation) Seed Output)) :
    let reduced := fun samples => extractLabels seed hash samples >>= test
    Game.advantage (ProbComp.eval (OracleComp.replicate count original >>= reduced))
        (ideal.bind (fun output => ProbComp.eval (test output))) ≤
      Game.advantage (ProbComp.eval (OracleComp.replicate count original >>= reduced))
        (ProbComp.eval (OracleComp.replicate count comparison >>= reduced)) +
      Game.advantage
        ((ProbComp.eval (extractLabelsReal comparison count seed hash)).bind
          (fun output => ProbComp.eval (test output)))
        (ideal.bind (fun output => ProbComp.eval (test output))) := by
  simp only [extractLabelsReal, ProbComp.eval_bind, PMF.bind_bind]
  exact Game.advantage_triangle _ _ _

/-- The list-based extractor inherits the conditional Shannon-entropy bound for `count > 0` repeated
samples (with `informationBits > 0`) against every randomized finite-output test. The test receives
all observations and the independent seed. It has no efficiency restriction. -/
theorem extractLabels_dist_bind_le {Observation Label Seed Output : Type}
    [Finite Observation] [Finite Label]
    [Finite Seed] [Fintype Output] [Nonempty Output]
    (source : ProbComp (Observation × Label)) (count informationBits : ℕ)
    (hcount : 0 < count) (hinfo : 0 < informationBits)
    (hsource : ∀ pair ∈ (ProbComp.eval source).support,
      (2 : ℝ) ^ (-(informationBits : ℝ)) ≤ (ProbComp.eval source pair).toReal)
    (seed : ProbComp Seed) (hash : Seed → List Label → Output)
    (hhash : IsTwoUniversal (ProbComp.eval seed)
      (fun s (bits : Fin count → Label) => hash s (List.ofFn bits))) {δ slack : ℝ}
    (hentropy : δ ≤ conditionalEntropy (ProbComp.eval source)) (hslack : 0 ≤ slack)
    {Result : Type*} [Fintype Result]
    (test : ExtractionOutput (List Observation) Seed Output → PMF Result) :
    dist ((ProbComp.eval (extractLabelsReal source count seed hash)).bind test)
      ((extractLabelsIdeal (Output := Output) (Prod.fst <$> source) count seed).bind test) ≤
      2 * Real.exp (-2 * slack ^ 2 / (count * (informationBits : ℝ) ^ 2)) +
        Real.sqrt (Fintype.card Output * (2 * (2 : ℝ) ^ (-(count * δ - slack)))) / 2 := by
  let := Fintype.ofFinite Observation
  let := Fintype.ofFinite Seed
  have : Nonempty (Fin count) := Fin.pos_iff_nonempty.mp hcount
  have h := (dist_bind_le _ _ (fun (obs, key, digest) => test ⟨List.ofFn obs, key, digest⟩)).trans
    (hhash.leftover_hash_pi_conditional (fun _ : Fin count => ProbComp.eval source)
      (bound := informationBits) (Nat.cast_pos.mpr hinfo) (fun _ => hsource) hslack)
  simp only [pmf_norm, extractLabelsIdeal, eval_replicate_extractLabels, ProbComp.eval_replicate,
    monad_bind_eq_bind, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h ⊢
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (sub_le_sub_right
        (mul_le_mul_of_nonneg_left hentropy (Nat.cast_nonneg _)) _))) two_pos.le)
      (Nat.cast_nonneg _))) two_pos.le))

/-- Extracting into a singleton is exactly ideal, including its public observations and seed.
This handles a zero-bit component without requiring a positive entropy budget. -/
theorem eval_extractLabels_of_subsingleton {Observation Label Seed Output : Type}
    [Fintype Output] [Nonempty Output] [Subsingleton Output]
    (source : ProbComp (Observation × Label)) (count : ℕ) (seed : ProbComp Seed)
    (hash : Seed → List Label → Output) :
    ProbComp.eval (extractLabelsReal source count seed hash) =
      extractLabelsIdeal (Output := Output) (Prod.fst <$> source) count seed := by
  classical
  simp only [pmf_norm, extractLabelsIdeal, OracleComp.replicate_map, extractLabels, bind_pure_comp,
    monad_bind_eq_bind]
  refine congrArg (PMF.bind _) (funext fun samples => congrArg (PMF.bind _) (funext fun key => ?_))
  have : Unique Output := ⟨⟨hash key (samples.map Prod.snd)⟩, fun _ => Subsingleton.elim _ _⟩
  exact (congrArg (PMF.map _) (by
    ext result
    simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_unique, Nat.cast_one,
      inv_one, Subsingleton.elim result (hash key (samples.map Prod.snd)), ite_true])).trans
    (PMF.pure_map ..) |>.symm

open Filter in
/-- A shared repetition schedule makes conditional extraction statistically uniform. A
zero-bit output is always permitted; positive lengths reserve two slacks below conditional
entropy. Every randomized Boolean test is admissible, with no computability assumption on
entropy or its numerical bound. -/
theorem extractLabels_indistinguishable {Observation Label Seed : ℕ → Type}
    [∀ n, Finite (Observation n)] [∀ n, Finite (Label n)] [∀ n, Finite (Seed n)]
    (source : ∀ n, ProbComp (Observation n × Label n))
    (sourceBits inverseSlack outputBits : ℕ → ℕ)
    (hmass : ∀ n value, value ∈ (ProbComp.eval (source n)).support →
      (2 : ℝ) ^ (-(sourceBits n : ℝ)) ≤ (ProbComp.eval (source n) value).toReal)
    (seed : ∀ n, ProbComp (Seed n)) (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n))
    (hhash : ∀ n, IsTwoUniversal (ProbComp.eval (seed n))
      (fun key (values : Fin (ExtractionSchedule.count n (sourceBits n) (inverseSlack n)) →
        Label n) => hash n key (List.ofFn values)))
    (hbudget : ∀ᶠ n in atTop, outputBits n = 0 ∨
      outputBits n + 2 * (ExtractionSchedule.slack n (sourceBits n) (inverseSlack n) : ℝ) ≤
        ExtractionSchedule.count n (sourceBits n) (inverseSlack n) *
          conditionalEntropy (ProbComp.eval (source n))) :
    Game.Indistinguishable
      (fun (test : ∀ n,
          ExtractionOutput (List (Observation n)) (Seed n) (BitString (outputBits n)) → Game) n =>
        (ProbComp.eval (extractLabelsReal (source n)
          (ExtractionSchedule.count n (sourceBits n) (inverseSlack n)) (seed n) (hash n))).bind
            (test n))
      (fun test n => (extractLabelsIdeal (Output := BitString (outputBits n))
        (Prod.fst <$> source n) (ExtractionSchedule.count n (sourceBits n) (inverseSlack n))
          (seed n)).bind (test n)) (fun _ => True) := fun test _ =>
  negligible_of_eventually_le ExtractionSchedule.error_negligible (hbudget.mono fun n hn =>
    NNReal.coe_le_coe.mp <| by
      dsimp only
      rw [Game.advantage_eq_nnDist, coe_nnDist]
      rcases hn with hzero | hbudget
      · have : Subsingleton (BitString (outputBits n)) := hzero ▸ inferInstance
        rw [eval_extractLabels_of_subsingleton, dist_self]
        exact (ExtractionSchedule.error n).coe_nonneg
      · exact (extractLabels_dist_bind_le (source n)
          (ExtractionSchedule.count n (sourceBits n) (inverseSlack n)) (sourceBits n + n + 2)
          (ExtractionSchedule.count_pos ..) (Nat.succ_pos _)
          (fun _ h => (Real.rpow_le_rpow_of_exponent_le one_le_two
            (neg_le_neg (by exact_mod_cast Nat.le_add_right (sourceBits n) (n + 2)))).trans
              (hmass n _ h))
          (seed n) (hash n) (hhash n) le_rfl (Nat.cast_nonneg _) (test n)).trans (by
          simpa only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Nat.cast_pow, Nat.cast_ofNat] using ExtractionSchedule.error_le n (sourceBits n)
              (inverseSlack n) (outputBits n) (conditionalEntropy (ProbComp.eval (source n)))
              hbudget))

open Filter in
/-- Unconditional extraction is the constant-observation specialization. It hashes ordinary
lists and reveals the entire seed; zero-bit outputs need no entropy. -/
theorem seededHash_replicate_indistinguishable {Label Seed : ℕ → Type}
    [∀ n, Finite (Label n)] [∀ n, Finite (Seed n)]
    (source : ∀ n, ProbComp (Label n)) (sourceBits inverseSlack outputBits : ℕ → ℕ)
    (hmass : ∀ n value, value ∈ (ProbComp.eval (source n)).support →
      (2 : ℝ) ^ (-(sourceBits n : ℝ)) ≤ (ProbComp.eval (source n) value).toReal)
    (seed : ∀ n, ProbComp (Seed n)) (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n))
    (hhash : ∀ n, IsTwoUniversal (ProbComp.eval (seed n))
      (fun key (values : Fin (ExtractionSchedule.count n (sourceBits n) (inverseSlack n)) →
        Label n) => hash n key (List.ofFn values)))
    (hbudget : ∀ᶠ n in atTop, outputBits n = 0 ∨
      outputBits n + 2 * (ExtractionSchedule.slack n (sourceBits n) (inverseSlack n) : ℝ) ≤
        ExtractionSchedule.count n (sourceBits n) (inverseSlack n) *
          entropy (ProbComp.eval (source n))) :
    Game.Indistinguishable
      (fun (test : ∀ n, Seed n × BitString (outputBits n) → Game) n =>
        (seededHash (ProbComp.eval (seed n))
          (ProbComp.eval (OracleComp.replicate
            (ExtractionSchedule.count n (sourceBits n) (inverseSlack n)) (source n)))
              (hash n)).bind (test n))
      (fun test n => do
        let result ← do
          let key ← ProbComp.eval (seed n)
          (PMF.uniformOfFintype (BitString (outputBits n))).map (key, ·)
        test n result) (fun _ => True) := by
  intro test _
  refine (extractLabels_indistinguishable (fun n => ((), ·) <$> source n) sourceBits inverseSlack
    outputBits (fun n => by
      simp only [ProbComp.eval_map, PMF.support_map, Set.forall_mem_image]
      exact fun x hx => (hmass n x hx).trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (le_map_apply (ProbComp.eval (source n)) ((), ·) x)))
    seed hash hhash (by simpa only [ProbComp.eval_map, conditionalEntropy_map_const] using hbudget)
    (fun n result => test n (result.seed, result.digest)) trivial).congr fun n => ?_
  refine congrArg₂ Game.advantage (by
    simp only [pmf_norm, OracleComp.replicate_map, extractLabels, bind_pure_comp, List.map_map,
      List.map_id_fun', id_eq, seededHash_eq_bind]) ?_
  simpa only [PMF.bind_map, Function.comp_def, monad_bind_eq_bind, PMF.bind_bind] using
    congrArg (fun law => law.bind (test n))
      (extractLabelsIdeal_map_seed_digest (Output := BitString (outputBits n))
        (Prod.fst <$> (((), ·) <$> source n))
        (ExtractionSchedule.count n (sourceBits n) (inverseSlack n)) (seed n))

end Cslib.Crypto.Pseudoentropy

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy

open Probability BitString Turing.MultiTapeTM

/-- Hash prepared labels with a fresh matrix, retaining the observations and full seed. -/
noncomputable def extractMatrixLabels {Observation Label : Type} (inputBits outputBits : ℕ)
    (prepare : List Label → List Bool) (samples : List (Observation × Label)) :
    ProbComp (ExtractionOutput (List Observation) (List Bool) (List Bool)) :=
  extractLabels (BitString.sampleList (outputBits * inputBits))
    (fun seed labels => LinearHash.wordHash outputBits seed
      (listRow inputBits 0 (prepare labels))) samples

/-- Every result preserves the observations and has the declared seed and digest lengths. -/
theorem extractMatrixLabels_result {Observation Label : Type} (inputBits outputBits : ℕ)
    (prepare : List Label → List Bool) (samples : List (Observation × Label))
    {result : ExtractionOutput (List Observation) (List Bool) (List Bool)}
    (hresult : result ∈ (ProbComp.eval
      (extractMatrixLabels inputBits outputBits prepare samples)).support) :
    result.observations = samples.map Prod.fst ∧ result.seed.length = outputBits * inputBits ∧
      result.digest.length = outputBits := by
  obtain ⟨seed, hseed, rfl⟩ := by
    simpa only [extractMatrixLabels, extractLabels, bind_pure_comp, ProbComp.eval_map,
      BitString.eval_sampleList, PMF.mem_support_map_iff] using hresult
  exact ⟨rfl, mem_support_uniformList_iff.mp hseed, LinearHash.length_wordHash _ _ _⟩

/-- The comparison experiment preserves the observations and samples independent seed and bits. -/
noncomputable def extractMatrixLabelsIdeal {Observation : Type} (source : ProbComp Observation)
    (count inputBits outputBits : ℕ) :
    ProbComp (ExtractionOutput (List Observation) (List Bool) (List Bool)) := do
  let observations ← OracleComp.replicate count source
  let seed ← BitString.sampleList (outputBits * inputBits)
  let bits ← BitString.sampleList outputBits
  return ⟨observations, seed, bits⟩

/-- Runtime dimensions and a certified preparation function give an ordinary PPT program. -/
theorem isPPTOn_extractMatrixLabels {α Observation Label : Type} {input : α ↪ List Bool}
    {observation : Observation ↪ List Bool} {label : Label ↪ List Bool}
    {inputBits outputBits : α → ℕ} {prepare : α → List Label → List Bool}
    {samples : α → List (Observation × Label)}
    (hinput : ComputableInPolyTime inputBits input encUnary)
    (houtput : ComputableInPolyTime outputBits input encUnary)
    (hprepare : ComputableInPolyTime (fun pair => prepare pair.1 pair.2)
      (encProd input (encList label)) encBits)
    (hsamples : ComputableInPolyTime samples input
      (encList (encProd observation label))) :
    IsPPTOn input (encExtractionOutput (encList observation) encBits encBits)
      (fun a => extractMatrixLabels (inputBits a) (outputBits a) (prepare a) (samples a)) :=
  let ha := (ComputableInPolyTime.fst input encBits).comp'
    (ComputableInPolyTime.fst (encProd input encBits) (encList label))
  isPPTOn_extractLabels_list (isPPTOn_sampleList.preprocess (houtput.unary_mul' hinput))
    (LinearHash.computableInPolyTime_wordHash (houtput.comp' ha)
      ((ComputableInPolyTime.snd input encBits).comp' (.fst _ _))
      (ComputableInPolyTime.bitsRowWithInput (hinput.comp' ha) (.const 0)
        (hprepare.comp' (ha.prod (.snd _ _))))) hsamples

attribute [program_certificate hsamples] isPPTOn_extractMatrixLabels

/-- Word matrix sampling and hashing exactly realize the finite extraction experiment. -/
theorem eval_extractMatrixLabels {Observation Label : Type} (inputBits outputBits : ℕ)
    (prepare : List Label → List Bool) (samples : List (Observation × Label)) :
    ProbComp.eval (extractMatrixLabels inputBits outputBits prepare samples) =
      (ProbComp.eval (extractLabels (ProbComp.uniform (BitString (outputBits * inputBits)))
        (fun seed labels => LinearHash.hash (blocksEquiv (m := outputBits) (k := inputBits) seed)
          (ofList inputBits (prepare labels))) samples)).map
            (fun result =>
              ⟨result.observations, List.ofFn result.seed, List.ofFn result.digest⟩) := by
  have hrow (word : List Bool) : listRow inputBits 0 word = List.ofFn (ofList inputBits word) :=
    listRow_eq_ofFn inputBits (0 : Fin 1) word
  simp only [pmf_norm, extractMatrixLabels, extractLabels, bind_pure_comp, ProbComp.eval_uniform,
    eval_sampleList, uniformList, hrow, LinearHash.wordHash_eq_ofFn, ofList_ofFn, blocksEquiv_apply]

/-- The ideal word program agrees with the finite ideal distribution, retaining the full seed. -/
theorem eval_extractMatrixLabelsIdeal {Observation : Type} (source : ProbComp Observation)
    (count inputBits outputBits : ℕ) :
    ProbComp.eval (extractMatrixLabelsIdeal source count inputBits outputBits) =
      (extractLabelsIdeal (Output := BitString outputBits) source count
        (ProbComp.uniform (BitString (outputBits * inputBits)))).map
          (fun result =>
            ⟨result.observations, List.ofFn result.seed, List.ofFn result.digest⟩) := by
  simp only [pmf_norm, extractMatrixLabelsIdeal, extractLabelsIdeal, ProbComp.eval_uniform,
    eval_sampleList, uniformList, Function.comp_def, PMF.map]

/-- In the ideal experiment, the public matrix seed and digest together form one uniform word.
The continuation may depend on all retained observations. -/
theorem eval_extractMatrixLabelsIdeal_bind {Observation Output : Type}
    (source : ProbComp Observation) (count inputBits outputBits : ℕ)
    (next : List Observation → List Bool → ProbComp Output) :
    ProbComp.eval (do
      let result ← extractMatrixLabelsIdeal source count inputBits outputBits
      next result.observations (result.seed ++ result.digest)) =
        ProbComp.eval (do
          let observations ← OracleComp.replicate count source
          let bits ← BitString.sampleList (outputBits * inputBits + outputBits)
          next observations bits) := by
  simp only [extractMatrixLabelsIdeal, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, uniformList_add, pmf_norm]

/-- An independently uniform ideal hash can be sampled after processing the observations. -/
theorem eval_extractMatrixLabelsIdeal_append {Observation : Type}
    (source : ProbComp Observation) (count inputBits outputBits : ℕ)
    (next : List Observation → ProbComp (List Bool)) :
    ProbComp.eval (do
      let result ← extractMatrixLabelsIdeal source count inputBits outputBits
      (fun front => front ++ (result.seed ++ result.digest)) <$>
        next result.observations) =
        ProbComp.eval (do
          let observations ← OracleComp.replicate count source
          let front ← next observations
          let suffix ← BitString.sampleList (outputBits * inputBits + outputBits)
          return front ++ suffix) := by
  rw [eval_extractMatrixLabelsIdeal_bind source count inputBits outputBits
    (fun observations suffix => (fun front => front ++ suffix) <$> next observations)]
  simp only [pmf_norm, BitString.eval_sampleList]
  congr 1 with observations : 1
  exact PMF.bind_comm _ _ _

end Cslib.Crypto.Pseudoentropy

end
