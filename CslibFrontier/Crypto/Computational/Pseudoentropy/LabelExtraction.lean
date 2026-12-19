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
import CslibFrontier.Crypto.Computational.Pseudoentropy.DenseMask
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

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
  simp only [pmf_norm, eval_maskedSample]
  exact bind_map_const _ _ _

/-- A mask with positive acceptance probability at least `mass` assigns each possible label
probability at least `mass / 2`. Keeping the original label always has probability at least half. -/
theorem maskBit_mass_ge (mask : ProbComp Bool) (truth bit : Bool) {mass : ℝ}
    (hmass : mass ≤ 1)
    (hmask : 0 < Pr[mask] → mass ≤ Pr[mask])
    (hbit : bit ∈ (ProbComp.eval (maskBit mask truth)).support) :
    mass / 2 ≤ (ProbComp.eval (maskBit mask truth) bit).toReal := by
  have hpositive : 0 < (ProbComp.eval (maskBit mask truth) bit).toReal :=
    ENNReal.toReal_pos ((ProbComp.eval _).apply_pos_iff _ |>.mpr hbit).ne'
      (PMF.apply_ne_top _ _)
  rw [eval_maskBit_apply] at hpositive ⊢
  split_ifs at hpositive ⊢
  · linarith [toReal_apply_le_one (ProbComp.eval mask) true]
  · linarith [hmask (by linarith)]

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
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hpair
  obtain ⟨value, hvalue, bit, hbit, rfl⟩ := hpair
  refine (mul_le_mul (hsource value hvalue)
    ((maskBit_mass_ge _ _ _ hmaskMass.2 (hmask value hvalue) hbit).trans
      (by ennreal_to_real using
        le_map_apply (ProbComp.eval (maskBit (mask value) (truth value))) (observe value, ·) bit))
    (div_nonneg hmaskMass.1 (by norm_num)) ENNReal.toReal_nonneg).trans ?_
  ennreal_to_real using (PMF.bind_apply _ _ _).symm ▸
    le_tsum (f := fun x => ProbComp.eval source x *
      ((ProbComp.eval (maskBit (mask x) (truth x))).map (observe x, ·)) (observe value, bit)) value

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
  have hden : (1 : ℝ) ≤ dyadicSize bound := mod_cast dyadicSize_pos bound
  refine (le_of_eq ?_).trans (maskedSample_mass_ge source observe truth mask
    ⟨by positivity, (div_le_one (by positivity)).mpr hden⟩ hsource hmask pair hpair)
  simp only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, dyadicSize, pow_add]
  field_simp
  push_cast; ring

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
  have hvanishes :=
    negligible_iff_coe.mp (show Negligible fun n => (bound n : ℝ≥0) / 2 ^ n by negligible) 0
  simp only [pow_zero, one_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat] at hvanishes
  filter_upwards [hvanishes.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hn mask hmask
    pair hpair
  have hpow : bound n ≤ 2 ^ n := by
    exact_mod_cast (div_le_one (by positivity : (0 : ℝ) < 2 ^ n)).mp hn
  have hlog : Nat.log 2 (bound n) ≤ n := by
    simpa only [Nat.log_pow Nat.one_lt_two] using Nat.log_mono_right (b := 2) hpow
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg (by exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left hlog _) 2))).trans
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
            pair).toReal := by
  filter_upwards [maskedSample_dyadic_mass_ge_eventually source observe truth sourceBits bound
    hbound hsource] with n hn
  intro votes numerator threshold
  exact hn _ (fun _ _ => inv_dyadicSize_le_eval_sampleDyadicCoin (bound n) _)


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
  have hentropy := maskedSample_entropy_ge source id truth mask
  rw [ProbComp.eval_bind, bind_apply_toReal] at hdensity
  have hfull := extractLabels_dist_bind_le (maskedSample source id truth mask)
    count informationBits hcount hinfo hmass seed hash hhash (hdensity.trans hentropy) hslack
    (fun result : ExtractionOutput (List α) Seed Output =>
      test ⟨result.observations.map observe, result.seed, result.digest⟩)
  have hmasked : maskedSample source observe truth mask =
      (fun sample => (observe sample.1, sample.2)) <$> maskedSample source id truth mask := by
    simp only [maskedSample, map_bind, Functor.map_map, id_eq]
  rw [eval_replicate_extractLabels_map_pair observe id
    (maskedSample source id truth mask) count seed hash
      (by simpa only [ProbComp.eval_map, id_eq] using congrArg ProbComp.eval hmasked),
    ← extractLabelsIdeal_map_observation observe source count seed
      (ProbComp.eval_map observe source)]
  simpa only [pmf_norm, extractLabelsIdeal, ProbComp.eval_replicate, maskedSample_map_fst,
    PMF.map_id, List.map_ofFn, List.map_id] using hfull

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
        Real.sqrt (Fintype.card Output * (2 * (2 : ℝ) ^ (-(count * δ - slack)))) / 2 := by
  apply maskedSample_extract_dist_bind_le source observe truth _ count
    (sourceBits + Nat.log 2 bound + 2) hcount (by omega)
    (maskedSample_weight_mass_ge source id truth votes sourceBits bound numerator threshold hsource)
    seed hash hhash _ hslack test
  simpa only [ProbComp.eval_bind, Boosting.sampleWeight_density] using hdensity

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
  let error := fun n =>
    2 * Real.exp (-2 * slack n ^ 2 / (count n * (realization.length n + n + 2 : ℕ) ^ 2)) +
      Real.sqrt (Fintype.card (Output n (choose n)) * (2 * (2 : ℝ) ^
        (-(count n * ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)) - slack n)))) / 2
  rw [negligible_iff_coe, Asymptotics.superpolynomialDecay_iff_abs_isBoundedUnder _
    tendsto_natCast_atTop_atTop]
  intro degree
  have herror' : Asymptotics.SuperpolynomialDecay atTop (fun n : ℕ => (n : ℝ)) error :=
    (negligible_iff_coe.mp herror).congr fun _ => Real.coe_toNNReal _ (by positivity)
  let inverseGap := fun n => dyadicSize (count n) * (n + 1) ^ degree
  have hinverseGap : ComputableInPolyTime inverseGap encUnary encUnary :=
    (hcount.trans .unary_dyadicSize).unary_mul'
      (ComputableInPolyTime.unary_succ.trans (.unary_pow degree))
  have hgap (n : ℕ) : 0 < inverseGap n := Nat.mul_pos (dyadicSize_pos _) (by positivity)
  have hmasks := hpair.eventually_exists_indexed_mask
    (fun a i samples => extractLabels (seed a.1 i) (hash a.1 i) samples >>= test a i)
    htest hcandidates hcount hnumerator hdensity hinverseGap hgap
  have hbound : PolynomiallyBounded
      (fun n => 2 * inverseGap n * dyadicSize (densityBound n)) :=
    ((PolynomiallyBounded.const 2).mul hinverseGap.polynomiallyBounded).mul
      (hdensity.trans .unary_dyadicSize).polynomiallyBounded
  have hmass := maskedSample_dyadic_mass_ge_eventually
    (fun n => pair.latentSample n) (fun _ => id) (fun _ => Prod.snd)
    realization.length (fun n => 2 * inverseGap n * dyadicSize (densityBound n)) hbound
    (by simpa only [pair.eval_latentSample] using realization.mass_ge)
  refine ⟨2, Filter.eventually_map.mpr ?_⟩
  filter_upwards [hmasks, hmass, hchoose, hvalid,
    (herror' degree).eventually_le_const (by norm_num : (0 : ℝ) < 1)] with
    n hmask hmass hindex ⟨hnumPos, hnumLe, hnumRatio⟩ hsmall
  obtain ⟨mask, hdense, hpositive, hdistinguish⟩ :=
    hmask (choose n) hindex hnumPos hnumLe hnumRatio
  have hclose := maskedSample_extract_dist_bind_le (pair.latentSample n)
    (fun value => pair.encode n value.1) Prod.snd mask (count n) (realization.length n + n + 2)
    (hcount_pos n) (by omega)
    (hmass mask (fun value _ => hpositive value)) (seed n (choose n)) (hash n (choose n))
    (hhash n) hdense (hslack n)
    (fun output => ProbComp.eval (test (n, advice n) (choose n) output))
  rw [← coe_nnDist, ← Game.advantage_eq_nnDist] at hclose
  have htotal : (Game.advantage _ _ : ℝ) ≤ (dyadicSize (count n) : ℝ) / inverseGap n + error n :=
    (NNReal.coe_le_coe.mpr (advantage_extractLabelsReal_le _ _ _ _ _ _ _)).trans
      ((NNReal.coe_add _ _).le.trans (add_le_add hdistinguish.le hclose))
  have hprecision : (n : ℝ) ^ degree * ((dyadicSize (count n) : ℝ) / inverseGap n) ≤ 1 := by
    rw [← mul_div_assoc, mul_comm ((n : ℝ) ^ degree), div_le_one (by exact_mod_cast hgap n)]
    push_cast [inverseGap]
    gcongr
    linarith
  rw [abs_of_nonneg (by positivity)]
  calc (n : ℝ) ^ degree * (Game.advantage _ _ : ℝ)
      ≤ (n : ℝ) ^ degree * ((dyadicSize (count n) : ℝ) / inverseGap n + error n) := by gcongr
    _ = (n : ℝ) ^ degree * ((dyadicSize (count n) : ℝ) / inverseGap n) +
          (n : ℝ) ^ degree * error n := mul_add _ _ _
    _ ≤ 1 + 1 := add_le_add hprecision hsmall
    _ = 2 := by norm_num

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
        extractLabels (toSeedWord a.1 i <$> seed a.1 i) (hashWord a.1 i) samples >>= test a i) := by
    realize_ppt
  apply hpair.indexed_extracted_advantage_negligible_of_isPPTOn realization choose seed hash
    (fun a i result =>
      test a i ⟨result.observations, toSeedWord a.1 i result.seed, List.ofFn result.digest⟩)
    (hword.congr fun ((a, i), samples) => by simp only [extractLabels, pmf_norm, hhash_eq])
    hcandidates (realization.isPolyTime_sampleCount hslack)
    (fun n => ExtractionSchedule.count_pos n (realization.length n) (inverseSlack n))
    hnumerator hdensity hchoose hvalid hhash
    (slack := fun n => realization.sampleSlack inverseSlack n) (fun _ => Nat.cast_nonneg _)
  exact negligible_of_eventually_le ExtractionSchedule.error_negligible
    (hbudget.mono fun n hn => Real.toNNReal_le_iff_le_coe.mpr <| by
      simpa only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat] using ExtractionSchedule.error_le n (realization.length n) (inverseSlack n)
          (outputBits n (choose n)) ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)) hn)

end Cslib.Crypto.Pseudoentropy.SamplablePair

end
