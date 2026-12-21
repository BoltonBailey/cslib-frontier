/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pseudoentropy.Masking
public import CslibFrontier.Crypto.Computational.Pseudoentropy.RepeatedExtraction
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Seed
public import CslibFrontier.Crypto.Computational.Pseudoentropy.SeedExtraction
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.Pseudoentropy.DenseMask
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Marginal

/-!
# Extracting fresh masked labels and computational label extraction

A dyadic mask gives a lower bound on every nonzero masked sample probability independently of the
cost of computing the mask's votes, so independent masked labels can be extracted at almost their
total soft density while revealing every observation and the complete hash seed. Combining this
statistical extraction bound with the dense-mask comparison theorem yields computational
extraction of a pseudoentropy pair's labels against uniformly efficient indexed test families.

## Main results

* `Cslib.Crypto.Pseudoentropy.maskedSample_map_fst`: preserve the full public marginal.
* `Cslib.Crypto.Pseudoentropy.maskedSample_mass_ge`,
  `Cslib.Crypto.Pseudoentropy.maskedSample_weight_mass_ge`,
  `Cslib.Crypto.Pseudoentropy.maskedSample_weight_mass_ge_eventually`: lower bounds on positive
  masked sample masses independently of stored votes.
* `Cslib.Crypto.Pseudoentropy.maskedSample_weight_extract_dist_bind_le`,
  `Cslib.Crypto.Pseudoentropy.maskedSample_extract_dist_bind_le`: extraction against every
  finite-output test of observations, seed, and output.
* `HasGapWithAdvice.extract_indexed_labels`: computational label extraction for any uniformly
  efficient indexed family of two-universal hash samplers and word tests.

## References

* Thomas Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*, TCC 2006, Section 3.3, Lemma 2, and Section 5, Games 2--5. [Holenstein2006].
  We use fresh soft masks and the checked strict PPT sequence learner.

Adapted from the cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

public section

namespace Cslib.Crypto.Pseudoentropy

open ProbComp Probability Probability.PMF BitString

open scoped NNReal

/-- Fresh masking preserves the complete public marginal. -/
theorem maskedSample_map_fst {α β : Type} (source : ProbComp α)
    (observe : α → β) (truth : α → Bool) (mask : α → ProbComp Bool) :
    (ProbComp.eval (maskedSample source observe truth mask)).map Prod.fst =
      (ProbComp.eval source).map observe := by
  simp only [pmf_norm, eval_maskedSample, bind_map_const]

/-- A mask with positive acceptance probability at least `mass` assigns each possible label
probability at least `mass / 2`. Keeping the original label always has probability at least half. -/
theorem maskBit_mass_ge (mask : ProbComp Bool) (truth bit : Bool) {mass : ℝ}
    (hmass : mass ≤ 1)
    (hmask : 0 < Pr[mask] → mass ≤ Pr[mask])
    (hbit : bit ∈ (ProbComp.eval (maskBit mask truth)).support) :
    mass / 2 ≤ (ProbComp.eval (maskBit mask truth) bit).toReal := by
  have hpositive : 0 < (ProbComp.eval (maskBit mask truth) bit).toReal :=
    ENNReal.toReal_pos ((ProbComp.eval _).apply_pos_iff _ |>.mpr hbit).ne' (PMF.apply_ne_top _ _)
  rw [eval_maskBit_apply] at hpositive ⊢
  split_ifs at hpositive ⊢
  · linarith only [hmass, toReal_apply_le_one (ProbComp.eval mask) true]
  · linarith only [hmask (by linarith only [hpositive])]

/-- Revealing only an observation cannot decrease the contribution of any one source outcome.
The mask need not be determined by the observation or be independent of the true label. -/
theorem maskedSample_mass_ge {α β : Type} (source : ProbComp α)
    (observe : α → β) (truth : α → Bool) (mask : α → ProbComp Bool)
    {sourceMass maskMass : ℝ} (hmaskMass : maskMass ∈ Set.Icc 0 1)
    (hsource : ∀ value ∈ (ProbComp.eval source).support,
      sourceMass ≤ (ProbComp.eval source value).toReal)
    (hmask : ∀ value ∈ (ProbComp.eval source).support,
      0 < Pr[mask value] → maskMass ≤ Pr[mask value])
    (pair : β × Bool) (hpair : pair ∈ (ProbComp.eval
      (maskedSample source observe truth mask)).support) :
    sourceMass * (maskMass / 2) ≤
      (ProbComp.eval (maskedSample source observe truth mask) pair).toReal := by
  rw [eval_maskedSample] at hpair ⊢
  obtain ⟨value, hvalue, bit, hbit, rfl⟩ := by
    simpa only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] using hpair
  exact (mul_le_mul (hsource value hvalue)
    ((maskBit_mass_ge _ _ _ hmaskMass.2 (hmask value hvalue) hbit).trans
      (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (le_map_apply (ProbComp.eval (maskBit (mask value) (truth value))) (observe value, ·) bit)))
    (div_nonneg hmaskMass.1 (by norm_num)) ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mul.symm ▸ ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      ((PMF.bind_apply _ _ _).symm ▸ le_tsum (f := fun x => ProbComp.eval source x *
        ((ProbComp.eval (maskBit (mask x) (truth x))).map (observe x, ·)) (observe value, bit))
        value))

/-- A dyadic lower bound on positive mask probabilities bounds the extra information carried
by a masked label, independently of how the mask was obtained. -/
theorem maskedSample_dyadic_mass_ge {α β : Type} (source : ProbComp α)
    (observe : α → β) (truth : α → Bool) (mask : α → ProbComp Bool) (sourceBits bound : ℕ)
    (hsource : ∀ value ∈ (ProbComp.eval source).support,
      (2 : ℝ) ^ (-(sourceBits : ℝ)) ≤ (ProbComp.eval source value).toReal)
    (hmask : ∀ value ∈ (ProbComp.eval source).support, 0 < Pr[mask value] →
      1 / (dyadicSize bound : ℝ) ≤ Pr[mask value])
    (pair : β × Bool) (hpair : pair ∈ (ProbComp.eval
      (maskedSample source observe truth mask)).support) :
    (2 : ℝ) ^ (-((sourceBits + Nat.log 2 bound + 2 : ℕ) : ℝ)) ≤
      (ProbComp.eval (maskedSample source observe truth mask) pair).toReal := by
  refine (le_of_eq ?_).trans (maskedSample_mass_ge source observe truth mask
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (dyadicSize_pos bound))).mpr
      (by exact_mod_cast dyadicSize_pos bound)⟩ hsource hmask pair hpair)
  simp only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, dyadicSize,
    pow_add, pow_succ, div_eq_mul_inv, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_inv, one_mul, mul_assoc]

/-- A source with `sourceBits` bits of pointwise information gains at most `log₂ bound + 2`
bits from its dyadic mask and fresh label coin. The votes and threshold do not enter this bound. -/
theorem maskedSample_weight_mass_ge {α β : Type} (source : ProbComp α)
    (observe : α → β) (truth : α → Bool) (votes : α → List Bool)
    (sourceBits bound numerator threshold : ℕ)
    (hsource : ∀ value ∈ (ProbComp.eval source).support,
      (2 : ℝ) ^ (-(sourceBits : ℝ)) ≤ (ProbComp.eval source value).toReal)
    (pair : β × Bool) (hpair : pair ∈ (ProbComp.eval (maskedSample source observe truth
      (fun value => Boosting.sampleWeight bound numerator threshold (votes value)
        (truth value)))).support) :
    (2 : ℝ) ^ (-((sourceBits + Nat.log 2 bound + 2 : ℕ) : ℝ)) ≤
      (ProbComp.eval (maskedSample source observe truth
        (fun value => Boosting.sampleWeight bound numerator threshold (votes value)
          (truth value))) pair).toReal :=
  maskedSample_dyadic_mass_ge source observe truth _ sourceBits bound hsource
    (fun _ _ => inv_dyadicSize_le_eval_sampleDyadicCoin bound _) pair hpair

/-- For every polynomial mask precision, eventually the extra information is at most `n + 2`
bits, simultaneously for every mask with the given pointwise bound. Only the starting index
depends on the polynomial's degree, so the extraction schedule can be fixed in advance. -/
theorem maskedSample_dyadic_mass_ge_eventually {α β : ℕ → Type}
    (source : ∀ n, ProbComp (α n)) (observe : ∀ n, α n → β n) (truth : ∀ n, α n → Bool)
    (sourceBits bound : ℕ → ℕ) (hbound : PolynomiallyBounded bound)
    (hsource : ∀ n value, value ∈ (ProbComp.eval (source n)).support →
      (2 : ℝ) ^ (-(sourceBits n : ℝ)) ≤ (ProbComp.eval (source n) value).toReal) :
    ∀ᶠ n in Filter.atTop, ∀ mask : α n → ProbComp Bool,
      (∀ value ∈ (ProbComp.eval (source n)).support, 0 < Pr[mask value] →
        1 / (dyadicSize (bound n) : ℝ) ≤ Pr[mask value]) →
      ∀ pair ∈ (ProbComp.eval (maskedSample (source n) (observe n) (truth n) mask)).support,
      (2 : ℝ) ^ (-((sourceBits n + n + 2 : ℕ) : ℝ)) ≤
        (ProbComp.eval (maskedSample (source n) (observe n) (truth n) mask) pair).toReal := by
  have hvanishes := negligible_iff_coe.mp (show Negligible (fun n => (bound n : ℝ≥0) / 2 ^ n) by
    simpa only [div_eq_mul_inv, ← inv_pow] using
      (negligible_geometric (ratio := (2⁻¹ : ℝ≥0)) (by norm_num)).polynomiallyBounded_mul hbound) 0
  simp only [pow_zero, one_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat] at hvanishes
  exact (hvanishes.eventually_le_const one_pos).mono fun n hn mask hmask pair hpair =>
    (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by
      exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.log_pow Nat.one_lt_two n ▸ Nat.log_mono_right (b := 2)
          (by exact_mod_cast (div_le_one (by positivity : (0 : ℝ) < 2 ^ n)).mp hn :
            bound n ≤ 2 ^ n)) (sourceBits n)) 2))).trans
      (maskedSample_dyadic_mass_ge _ _ _ _ _ _ (hsource n) hmask pair hpair)

/-- The same eventual information bound holds uniformly over all executable vote masks. -/
theorem maskedSample_weight_mass_ge_eventually {α β : ℕ → Type}
    (source : ∀ n, ProbComp (α n)) (observe : ∀ n, α n → β n) (truth : ∀ n, α n → Bool)
    (sourceBits bound : ℕ → ℕ) (hbound : PolynomiallyBounded bound)
    (hsource : ∀ n value, value ∈ (ProbComp.eval (source n)).support →
      (2 : ℝ) ^ (-(sourceBits n : ℝ)) ≤ (ProbComp.eval (source n) value).toReal) :
    ∀ᶠ n in Filter.atTop, ∀ (votes : α n → List Bool) (numerator threshold : ℕ) (pair : β n × Bool),
      pair ∈ (ProbComp.eval (maskedSample (source n) (observe n) (truth n) (fun value =>
        Boosting.sampleWeight (bound n) numerator threshold (votes value)
          (truth n value)))).support →
      (2 : ℝ) ^ (-((sourceBits n + n + 2 : ℕ) : ℝ)) ≤
        (ProbComp.eval (maskedSample (source n) (observe n) (truth n) (fun value =>
          Boosting.sampleWeight (bound n) numerator threshold (votes value) (truth n value)))
            pair).toReal :=
  (maskedSample_dyadic_mass_ge_eventually source observe truth sourceBits bound
    hbound hsource).mono fun n hn _ _ _ =>
      hn _ fun _ _ => inv_dyadicSize_le_eval_sampleDyadicCoin (bound n) _

/-- Any sufficiently dense mask supplies the repeated-label extractor for `count > 0` samples and
`informationBits > 0`. Every randomized finite-output test receives all observations, the seed and
the extracted value. The finite latent draw supplies the information bound; the public observation
type may be infinite. -/
theorem maskedSample_extract_dist_bind_le {α β Seed Output : Type} [Finite α]
    [Finite Seed] [Fintype Output] [Nonempty Output]
    (source : ProbComp α) (observe : α → β) (truth : α → Bool) (mask : α → ProbComp Bool)
    (count informationBits : ℕ) (hcount : 0 < count) (hinfo : 0 < informationBits)
    (hmass : ∀ pair ∈ (ProbComp.eval (maskedSample source id truth mask)).support,
      (2 : ℝ) ^ (-(informationBits : ℝ)) ≤
        (ProbComp.eval (maskedSample source id truth mask) pair).toReal)
    (seed : ProbComp Seed) (hash : Seed → List Bool → Output)
    (hhash : IsTwoUniversal (ProbComp.eval seed)
      (fun s (bits : Fin count → Bool) => hash s (List.ofFn bits))) {δ slack : ℝ}
    (hdensity : δ ≤ Pr[source >>= mask]) (hslack : 0 ≤ slack)
    {Result : Type*} [Fintype Result]
    (test : ExtractionOutput (List β) Seed Output → PMF Result) :
    dist ((ProbComp.eval (extractLabelsReal (maskedSample source observe truth mask) count seed
      hash)).bind test)
      ((extractLabelsIdeal (Output := Output) (observe <$> source) count seed).bind test) ≤
      2 * Real.exp (-2 * slack ^ 2 / (count * (informationBits : ℝ) ^ 2)) +
        Real.sqrt (Fintype.card Output * (2 * (2 : ℝ) ^ (-(count * δ - slack)))) / 2 := by
  let := Fintype.ofFinite α
  rw [ProbComp.eval_bind, bind_apply_toReal] at hdensity
  rw [eval_replicate_extractLabels_map_pair observe id (maskedSample source id truth mask)
      count seed hash (by simp only [pmf_norm, maskedSample, id_eq]),
    ← extractLabelsIdeal_map_observation observe source count seed (ProbComp.eval_map _ source)]
  simpa only [pmf_norm, extractLabelsIdeal, ProbComp.eval_replicate, maskedSample_map_fst,
    PMF.map_id, List.map_ofFn, List.map_id] using
    extractLabels_dist_bind_le (maskedSample source id truth mask)
      count informationBits hcount hinfo hmass seed hash hhash
      (hdensity.trans (maskedSample_entropy_ge source id truth mask)) hslack
      (fun r : ExtractionOutput (List α) Seed Output =>
        test ⟨r.observations.map observe, r.seed, r.digest⟩)

/-- Independent vote-masked labels (`count > 0`) provide at least their soft density per sample for
extraction. The bound is uniform over all vote lists and thresholds of that density; the test
retains every public observation and the complete independent hash seed. -/
theorem maskedSample_weight_extract_dist_bind_le {α β Seed Output : Type} [Fintype α]
    [Finite Seed] [Fintype Output] [Nonempty Output]
    (source : ProbComp α) (observe : α → β) (truth : α → Bool) (votes : α → List Bool)
    (count sourceBits bound numerator threshold : ℕ) (hcount : 0 < count)
    (hsource : ∀ value ∈ (ProbComp.eval source).support,
      (2 : ℝ) ^ (-(sourceBits : ℝ)) ≤ (ProbComp.eval source value).toReal)
    (seed : ProbComp Seed) (hash : Seed → List Bool → Output)
    (hhash : IsTwoUniversal (ProbComp.eval seed)
      (fun s (bits : Fin count → Bool) => hash s (List.ofFn bits))) {δ slack : ℝ}
    (hdensity : δ ≤ Boosting.density (ProbComp.eval source) (numerator / dyadicSize bound)
      (fun value => listVoteMargin (votes value) (truth value) - threshold))
    (hslack : 0 ≤ slack)
    {Result : Type*} [Fintype Result]
    (test : ExtractionOutput (List β) Seed Output → PMF Result) :
    dist ((ProbComp.eval (extractLabelsReal
        (maskedSample source observe truth (fun value => Boosting.sampleWeight bound numerator
          threshold (votes value) (truth value))) count seed hash)).bind test)
      ((extractLabelsIdeal (Output := Output) (observe <$> source) count seed).bind test) ≤
      2 * Real.exp (-2 * slack ^ 2 / (count * (sourceBits + Nat.log 2 bound + 2 : ℕ) ^ 2)) +
        Real.sqrt (Fintype.card Output * (2 * (2 : ℝ) ^ (-(count * δ - slack)))) / 2 :=
  maskedSample_extract_dist_bind_le source observe truth _ count
    (sourceBits + Nat.log 2 bound + 2) hcount (Nat.succ_pos _)
    (maskedSample_weight_mass_ge source id truth votes sourceBits bound numerator threshold hsource)
    seed hash hhash
    (by simpa only [ProbComp.eval_bind, Boosting.sampleWeight_density] using hdensity) hslack test

end Cslib.Crypto.Pseudoentropy

end

public section

namespace Cslib.Crypto.Pseudoentropy.SamplablePair

open Probability Probability.PMF BitString Filter Turing.MultiTapeTM

open scoped NNReal

/-- Internal helper for `HasGapWithAdvice.extract_indexed_labels`: given a certified composed
extractor-test `htest`, combines dense-mask sequence learning, statistical masked extraction, and
the triangle inequality to bound the distinguishing advantage along any valid index choice. -/
private theorem HasGapWithAdvice.indexed_extracted_advantage_negligible_of_isPPTOn
    {pair : SamplablePair}
    {gap : ℕ → ℝ} {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (realization : pair.SeedRealization) (choose : ℕ → ℕ)
    {Seed Output : ℕ → ℕ → Type} [∀ n i, Finite (Seed n i)] [∀ n i, Fintype (Output n i)]
    [∀ n i, Nonempty (Output n i)] (seed : ∀ n i, ProbComp (Seed n i))
    (hash : ∀ n i, Seed n i → List Bool → Output n i)
    (test : ∀ (a : ℕ × List Bool) i,
      ExtractionOutput (List (List Bool)) (Seed a.1 i) (Output a.1 i) → ProbComp Bool)
    (htest : IsPPTOn (encProd (encProd (encProd encUnary encBits) encUnary)
      encLabeledSamples) encBool
        (fun ((a, i), samples) => extractLabels (seed a.1 i) (hash a.1 i)
          samples >>= test a i))
    {candidates count densityBound : ℕ → ℕ} {numerator : ℕ → ℕ → ℕ} {slack : ℕ → ℝ}
    (hcandidates : ComputableInPolyTime candidates encUnary encUnary)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hcount_pos : ∀ n, 0 < count n)
    (hnumerator : ComputableInPolyTime (fun input => numerator input.1 input.2)
      (encProd encUnary encUnary) encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hchoose : ∀ᶠ n in atTop, choose n < candidates n)
    (hvalid : ∀ᶠ n in atTop, 0 < numerator n (choose n) ∧
      numerator n (choose n) ≤ dyadicSize (densityBound n) ∧
      (numerator n (choose n) : ℝ) / dyadicSize (densityBound n) ≤
        PMF.conditionalEntropy (pair.joint n) + gap n)
    (hhash : ∀ n, IsTwoUniversal (ProbComp.eval (seed n (choose n)))
      (fun s (bits : BitString (count n)) => hash n (choose n) s (List.ofFn bits)))
    (hslack : ∀ n, 0 ≤ slack n)
    (herror : Negligible (fun n => Real.toNNReal
      (2 * Real.exp (-2 * slack n ^ 2 / (count n * (realization.length n + n + 2 : ℕ) ^ 2)) +
        Real.sqrt (Fintype.card (Output n (choose n)) * (2 * (2 : ℝ) ^
          (-(count n * ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)) -
            slack n)))) / 2))) :
    Negligible (fun n => Game.advantage
      (ProbComp.eval (extractLabelsReal (pair.sample n) (count n) (seed n (choose n))
        (hash n (choose n)) >>= test (n, advice n) (choose n)))
      ((extractLabelsIdeal ((fun value => pair.encode n value.1) <$>
        pair.latentSample n) (count n) (seed n (choose n))).bind
          (fun output => ProbComp.eval (test (n, advice n) (choose n) output)))) := by
  classical
  simp only [extractLabelsReal, bind_assoc]
  rw [negligible_iff_coe, Asymptotics.superpolynomialDecay_iff_abs_isBoundedUnder _
    tendsto_natCast_atTop_atTop]
  intro degree
  let inverseGap := fun n => dyadicSize (count n) * (n + 1) ^ degree
  have hinverseGap : ComputableInPolyTime inverseGap encUnary encUnary :=
    (hcount.trans .unary_dyadicSize).unary_mul'
      (ComputableInPolyTime.unary_succ.trans (.unary_pow degree))
  have hgap (n : ℕ) : 0 < inverseGap n :=
    Nat.mul_pos (dyadicSize_pos _) (Nat.pow_pos (Nat.succ_pos n))
  refine ⟨2, Filter.eventually_map.mpr ?_⟩
  filter_upwards [hpair.eventually_exists_indexed_mask
      (fun a i samples => extractLabels (seed a.1 i) (hash a.1 i) samples >>= test a i)
      htest hcandidates hcount hnumerator hdensity hinverseGap hgap,
    maskedSample_dyadic_mass_ge_eventually (fun n => pair.latentSample n) (fun _ => id)
      (fun _ => Prod.snd) realization.length
      (fun n => 2 * inverseGap n * dyadicSize (densityBound n))
      (((PolynomiallyBounded.const 2).mul hinverseGap.polynomiallyBounded).mul
        (hdensity.trans .unary_dyadicSize).polynomiallyBounded)
      (by simpa only [pair.eval_latentSample] using realization.mass_ge),
    hchoose, hvalid, (((negligible_iff_coe.mp herror).congr fun _ =>
      Real.coe_toNNReal _ (by positivity)) degree).eventually_le_const one_pos] with
    n hmask hmass hindex ⟨hnumPos, hnumLe, hnumRatio⟩ hsmall
  obtain ⟨mask, hdense, hpositive, hdistinguish⟩ := hmask (choose n) hindex hnumPos hnumLe hnumRatio
  have hclose := maskedSample_extract_dist_bind_le (pair.latentSample n) (pair.encode n ·.1)
    Prod.snd mask (count n) (realization.length n + n + 2) (hcount_pos n) (Nat.succ_pos _)
    (hmass mask fun v _ => hpositive v) (seed n (choose n)) (hash n (choose n)) (hhash n) hdense
    (hslack n) (fun output => ProbComp.eval (test (n, advice n) (choose n) output))
  rw [← coe_nnDist, ← Game.advantage_eq_nnDist] at hclose
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (NNReal.coe_nonneg _))]
  exact ((mul_le_mul_of_nonneg_left
      ((NNReal.coe_le_coe.mpr (advantage_extractLabelsReal_le ..)).trans
        ((NNReal.coe_add ..).le.trans (add_le_add hdistinguish.le hclose)))
      (pow_nonneg (Nat.cast_nonneg n) _)).trans_eq (mul_add ..)).trans
    ((add_le_add ((mul_div_assoc ..).symm.trans_le ((div_le_one (Nat.cast_pos.mpr (hgap n))).mpr
      (by
        exact_mod_cast (Nat.mul_comm _ _).le.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) degree)))))
      hsmall).trans_eq one_add_one_eq_two)

/-- The explicit repetition schedule makes any valid indexed label extractor with PPT seed
sampling, polynomial-time word hashing, and PPT testing computationally uniform relative to fixed
advice. Only the proof uses the chosen indices; the sampler, hash, and test form one uniformly
efficient family, and the entropy budget discharges the complete statistical error. -/
theorem HasGapWithAdvice.extract_indexed_labels {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (realization : pair.SeedRealization) (choose : ℕ → ℕ)
    {Seed : ℕ → ℕ → Type} [∀ n i, Finite (Seed n i)]
    {outputBits : ℕ → ℕ → ℕ} {candidates inverseSlack : ℕ → ℕ}
    (seed : ∀ n i, ProbComp (Seed n i))
    (toSeedWord : ∀ n i, Seed n i → List Bool)
    (hseed : IsPPTOn (encProd encUnary encUnary) encBits
      (fun p => toSeedWord p.1 p.2 <$> seed p.1 p.2))
    (hash : ∀ n i, Seed n i → List Bool → BitString (outputBits n i))
    (hashWord : ℕ → ℕ → List Bool → List Bool → List Bool)
    (hhash_poly : ComputableInPolyTime
      (fun ((n, i), (s, bits)) => hashWord n i s bits)
      (encProd (encProd encUnary encUnary) (encProd encBits encBits)) encBits)
    (hhash_eq : ∀ n i s bits, hashWord n i (toSeedWord n i s) bits = List.ofFn (hash n i s bits))
    (test : ℕ × List Bool → ℕ →
      ExtractionOutput (List (List Bool)) (List Bool) (List Bool) → ProbComp Bool)
    (htest : IsPPTOn (encProd (encProd (encProd encUnary encBits) encUnary)
      (encExtractionOutput (encList encBits) encBits encBits)) encBool
        (fun ((a, i), result) => test a i result))
    (hcandidates : ComputableInPolyTime candidates encUnary encUnary)
    (hslack : ComputableInPolyTime inverseSlack encUnary encUnary)
    {numerator : ℕ → ℕ → ℕ} {densityBound : ℕ → ℕ}
    (hnumerator : ComputableInPolyTime (fun input => numerator input.1 input.2)
      (encProd encUnary encUnary) encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hchoose : ∀ᶠ n in atTop, choose n < candidates n)
    (hvalid : ∀ᶠ n in atTop, 0 < numerator n (choose n) ∧
      numerator n (choose n) ≤ dyadicSize (densityBound n) ∧
      (numerator n (choose n) : ℝ) / dyadicSize (densityBound n) ≤
        PMF.conditionalEntropy (pair.joint n) + gap n)
    (hhash : ∀ n, IsTwoUniversal (ProbComp.eval (seed n (choose n)))
      (fun s (bits : BitString
        (realization.sampleCount inverseSlack n)) =>
          hash n (choose n) s (List.ofFn bits)))
    (hbudget : ∀ᶠ n in atTop,
      outputBits n (choose n) +
        2 * (realization.sampleSlack inverseSlack n : ℝ) ≤
        realization.sampleCount inverseSlack n *
          ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n))) :
    Negligible (fun n => Game.advantage
      (ProbComp.eval (extractLabelsReal (pair.sample n) (realization.sampleCount inverseSlack n)
        (seed n (choose n)) (hash n (choose n)) >>= fun result =>
          test (n, advice n) (choose n)
            ⟨result.observations, toSeedWord n (choose n) result.seed, List.ofFn result.digest⟩))
      ((extractLabelsIdeal (Output := BitString (outputBits n (choose n)))
          ((fun value => pair.encode n value.1) <$> pair.latentSample n)
          (realization.sampleCount inverseSlack n)
          (seed n (choose n))).bind
            (fun result => ProbComp.eval (test (n, advice n) (choose n)
              ⟨result.observations, toSeedWord n (choose n) result.seed,
                List.ofFn result.digest⟩)))) := by
  have hword : IsPPTOn (encProd (encProd (encProd encUnary encBits) encUnary) encLabeledSamples)
      encBool (fun ((a, i), samples) =>
        extractLabels (toSeedWord a.1 i <$> seed a.1 i) (hashWord a.1 i) samples >>= test a i) :=
    let e := encProd (encProd (encProd encUnary encBits) encUnary) encLabeledSamples
    let p0 := ComputableInPolyTime.id' (encIn := e)
    let p2 := ComputableInPolyTime.id' (encIn := encProd (encProd e encBits) encBits)
    let p3 := ComputableInPolyTime.id'
      (encIn := encProd e (encExtractionOutput (encList encBits) encBits encBits))
    (isPPTOn_extractLabels (hseed.preprocess (p0.fst'.fst'.fst'.prod p0.fst'.snd'))
      (hhash_poly.comp' ((p2.fst'.fst'.fst'.fst'.fst'.prod p2.fst'.fst'.fst'.snd').prod
        (p2.fst'.snd'.prod p2.snd'))) p0.snd').bind_with
      (htest.preprocess (p3.fst'.fst'.prod p3.snd'))
  exact hpair.indexed_extracted_advantage_negligible_of_isPPTOn realization choose seed hash
    (fun a i r => test a i ⟨r.observations, toSeedWord a.1 i r.seed, List.ofFn r.digest⟩)
    (hword.congr fun ((a, i), samples) => by simp only [extractLabels, pmf_norm, hhash_eq])
    hcandidates (realization.isPolyTime_sampleCount hslack)
    (fun n => ExtractionSchedule.count_pos n (realization.length n) (inverseSlack n))
    hnumerator hdensity hchoose hvalid hhash
    (slack := fun n => realization.sampleSlack inverseSlack n) (fun _ => Nat.cast_nonneg _)
    (negligible_of_eventually_le ExtractionSchedule.error_negligible
      (hbudget.mono fun n hn => Real.toNNReal_le_iff_le_coe.mpr <| by
        simpa only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
          Nat.cast_ofNat] using ExtractionSchedule.error_le n (realization.length n)
            (inverseSlack n) (outputBits n (choose n))
            ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)) hn))

end Cslib.Crypto.Pseudoentropy.SamplablePair

end
