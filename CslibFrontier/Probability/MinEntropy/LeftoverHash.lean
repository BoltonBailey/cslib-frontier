/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-!
# Leftover hashing from weak random sources

The leftover hash lemma for `(k, ε)`-sources: hashing a `(k, ε)`-source with an independent
two-universal seed, which stays public, gives a distribution within
`ε + √(|Output| · 2⁻ᵏ) / 2` of the seed paired with an independent uniform value. With
`log₂ |Output| + 2 log₂ (1 / δ) ≤ k` the error is at most `ε + δ / 2`, so a two-universal family
is a strong extractor that loses `2 log₂ (1 / δ)` bits of min-entropy (stated with
`Cslib.Probability.IsStrongExtractor` as `IsTwoUniversal.isStrongExtractor_of_logb_le`)
[Vadhan, Chapter 6][Vadhan2012], [Håstad, Impagliazzo, Levin, Luby][HILL1999]. With public side
information it suffices that every possible conditional source is a `(k, ε)`-source.

These are corollaries of the pointwise-mass form `IsTwoUniversal.leftover_hash_of_mass_le` and of
`dist_seededHash_le`. Sources with rare heavy outcomes are `(k, ε)`-sources by
`Cslib.Probability.PMF.isSource_of_heavy_le`; `IsTwoUniversal.leftover_hash_of_heavy_le`
states the resulting extraction bound directly.

## Main results

* `Cslib.Probability.IsTwoUniversal.leftover_hash_of_isSource`: the leftover hash lemma for
  `(k, ε)`-sources.
* `Cslib.Probability.IsTwoUniversal.leftover_hash_two_pow`: the bits form,
  `Real.sqrt (2 ^ (m - k)) / 2` for a source of min-entropy at least `k` hashed to `m` bits.
* `Cslib.Probability.IsTwoUniversal.leftover_hash_of_isSource_of_logb_le`: the entropy-loss form.
* `Cslib.Probability.IsUniversalHash.leftover_hash_of_mass_le`: the `(1 + α) / |Output|`-universal
  leftover hash lemma under a pointwise mass bound.
* `Cslib.Probability.IsTwoUniversal.leftover_hash_of_heavy_le`: smooth-source leftover hashing by
  discarding rare heavy outcomes.
* `Cslib.Probability.bind_conditionalSnd_seededHash`,
  `Cslib.Probability.IsTwoUniversal.leftover_hash_joint`: joint-source conditional leftover hashing.
* `Cslib.Probability.IsTwoUniversal.leftover_hash_conditional_of_isSource`,
  `Cslib.Probability.IsTwoUniversal.leftover_hash_conditional_uniform_fiber`: conditional and
  uniform-on-fiber extraction with side information.

## References

* [S. Vadhan, *Pseudorandomness*][Vadhan2012], Chapter 6
* [J. Håstad, R. Impagliazzo, L. Levin, M. Luby, *A Pseudorandom Generator from any One-way
  Function*][HILL1999]
-/

public section

namespace Cslib.Probability

open Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal

section

variable {Seed Input Output : Type*} [Fintype Seed] [Fintype Input] [Fintype Output]
  [Nonempty Output]

/-- **The leftover hash lemma for `(k, ε)`-sources.** Hashing a `(k, ε)`-source with an
independent two-universal seed, revealed in the output, is within `ε + √(|Output| · 2⁻ᵏ) / 2` of
the seed paired with an independent uniform value. -/
theorem IsTwoUniversal.leftover_hash_of_isSource {seed : PMF Seed}
    {hash : Seed → Input → Output} (hhash : IsTwoUniversal seed hash) {source : PMF Input}
    {k : ℝ} {ε : ℝ≥0} (hsource : IsSource source k ε) :
    dist (seededHash seed source hash)
        (seed.bind (fun s => (PMF.uniformOfFintype Output).map (s, ·))) ≤
      ε + Real.sqrt (Fintype.card Output * 2 ^ (-k)) / 2 := by
  obtain ⟨close, hclose, hdist⟩ := hsource
  calc
    _ ≤ dist (seededHash seed source hash) (seededHash seed close hash) +
        dist (seededHash seed close hash)
          (seed.bind (fun s => (PMF.uniformOfFintype Output).map (s, ·))) :=
      dist_triangle _ _ _
    _ ≤ ε + Real.sqrt (Fintype.card Output * 2 ^ (-k)) / 2 :=
      add_le_add ((dist_seededHash_le seed source close hash).trans hdist)
        (hhash.leftover_hash_of_mass_le close ((le_minEntropy_iff close).mp hclose))

omit [Fintype Input] in
/-- **The leftover hash lemma in bits (min-entropy corollary).** Hashing a source of min-entropy
at least `k` with an independent two-universal seed into a set of `2 ^ m` values, with the seed
revealed, is within `Real.sqrt (2 ^ (m - k)) / 2` of the seed paired with an independent uniform
value.

For comparison of numerical bounds, when `m = k - 2 e` with positive integer `e`, this yields
`2 ^ (-(e + 1))`, matching [Håstad, Impagliazzo, Levin, Luby][HILL1999], Section 4.5, Lemma 4.8
(pp. 1378–1379), which uses the same half-`L¹` distance convention with swapped coordinates, a
public uniform bit seed, an efficient pairwise-independent family (Def. 4.6, p. 1377), and
collision (Rényi) entropy (Def. 2.4, p. 1369). Collision entropy does not imply this min-entropy
hypothesis; `IsTwoUniversal.leftover_hash` covers the collision-probability scope. -/
theorem IsTwoUniversal.leftover_hash_two_pow [Finite Input] {seed : PMF Seed}
    {hash : Seed → Input → Output} (hhash : IsTwoUniversal seed hash) {m : ℕ}
    (hm : Fintype.card Output = 2 ^ m) {source : PMF Input} {k : ℝ} (hk : k ≤ minEntropy source) :
    dist (seededHash seed source hash)
        (seed.bind (fun s => (PMF.uniformOfFintype Output).map (s, ·))) ≤
      Real.sqrt (2 ^ ((m : ℝ) - k)) / 2 := by
  refine (hhash.leftover_hash_of_mass_le source ((le_minEntropy_iff source).mp hk)).trans_eq ?_
  rw [hm, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_add two_pos,
    sub_eq_add_neg]

/-- **Entropy loss of leftover hashing.** If the source is a `(k, ε)`-source with
`log₂ |Output| + 2 log₂ (1 / δ) ≤ k`, hashing with an independent public two-universal seed is
within `ε + δ / 2` of the seed paired with an independent uniform value. -/
theorem IsTwoUniversal.leftover_hash_of_isSource_of_logb_le {seed : PMF Seed}
    {hash : Seed → Input → Output} (hhash : IsTwoUniversal seed hash) {source : PMF Input}
    {k : ℝ} {ε : ℝ≥0} (hsource : IsSource source k ε) {δ : ℝ} (hδ : 0 < δ)
    (hk : Real.logb 2 (Fintype.card Output) + 2 * Real.logb 2 δ⁻¹ ≤ k) :
    dist (seededHash seed source hash)
        (seed.bind (fun s => (PMF.uniformOfFintype Output).map (s, ·))) ≤ ε + δ / 2 := by
  have hcard : (0 : ℝ) < Fintype.card Output := by exact_mod_cast Fintype.card_pos
  have hmass : (Fintype.card Output : ℝ) * 2 ^ (-k) ≤ δ ^ 2 := by
    have hpow : (2 : ℝ) ^ (Real.logb 2 (Fintype.card Output) + 2 * Real.logb 2 δ⁻¹) =
        Fintype.card Output * δ⁻¹ * δ⁻¹ := by
      rw [two_mul, Real.rpow_add two_pos, Real.rpow_add two_pos,
        Real.rpow_logb two_pos (by norm_num) hcard,
        Real.rpow_logb two_pos (by norm_num) (inv_pos.mpr hδ), mul_assoc]
    calc
      (Fintype.card Output : ℝ) * 2 ^ (-k) ≤ Fintype.card Output *
          2 ^ (-(Real.logb 2 (Fintype.card Output) + 2 * Real.logb 2 δ⁻¹)) := by
        gcongr
        norm_num
      _ = δ ^ 2 := by
        rw [Real.rpow_neg zero_le_two, hpow]
        field_simp
  have hsqrt : Real.sqrt (Fintype.card Output * 2 ^ (-k)) ≤ δ :=
    (Real.sqrt_le_sqrt hmass).trans_eq (Real.sqrt_sq hδ.le)
  exact (hhash.leftover_hash_of_isSource hsource).trans (by linarith)

omit [Fintype Input] in
/-- **Leftover hash lemma for `(1 + α) / |Output|`-universal families** under a pointwise
guessing-probability bound `γ` (with `0 ≤ 1 + α`): hashing `source` with an independent public
almost-universal seed gives statistical distance at most `√(|Output| · γ + α) / 2` from uniform.
-/
theorem IsUniversalHash.leftover_hash_of_mass_le [Finite Input] {seed : PMF Seed}
    {hash : Seed → Input → Output} {α γ : ℝ} (hα : 0 ≤ 1 + α)
    (hhash : IsUniversalHash seed hash (ENNReal.ofReal ((1 + α) / Fintype.card Output)))
    (source : PMF Input) (hmass : ∀ x, (source x).toReal ≤ γ) :
    dist (seededHash seed source hash)
        (seed.bind (fun s => (PMF.uniformOfFintype Output).map (s, ·))) ≤
      Real.sqrt (Fintype.card Output * γ + α) / 2 := by
  have hcard : (Fintype.card Output : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine (hhash.leftover_hash ENNReal.ofReal_ne_top source).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg hα (Nat.cast_nonneg _)), mul_add, mul_div_cancel₀ _ hcard,
    add_comm 1 α, ← add_assoc, add_sub_cancel_right]
  gcongr
  exact collisionProbability_le_of_mass_le source hmass

omit [Fintype Input] in
/-- **Smooth-source leftover hash lemma.** If outcomes of probability strictly exceeding `mass`
have total probability at most `δ < 1`, hashing with an independent public two-universal seed is
within `δ + √(|Output| · (mass / (1 - δ))) / 2` of the seed paired with an independent uniform
value. (Positivity of `mass` follows automatically from `δ < 1`.) -/
theorem IsTwoUniversal.leftover_hash_of_heavy_le [Finite Input] {seed : PMF Seed}
    {hash : Seed → Input → Output} (hhash : IsTwoUniversal seed hash) (source : PMF Input)
    {mass : ℝ} {δ : ℝ≥0} (hδ : (δ : ℝ) < 1)
    (hheavy : (source.toOuterMeasure {x | mass < (source x).toReal}).toReal ≤ δ) :
    dist (seededHash seed source hash)
        (seed.bind (fun s => (PMF.uniformOfFintype Output).map (s, ·))) ≤
      δ + Real.sqrt (Fintype.card Output * (mass / (1 - δ))) / 2 := by
  let := Fintype.ofFinite Input
  have hmass : 0 < mass := by
    by_contra hle
    have h1 : source.toOuterMeasure {x | mass < (source x).toReal} = 1 := by
      rw [PMF.toOuterMeasure_apply, ← source.tsum_coe]
      refine tsum_congr fun x => ?_
      rcases eq_or_ne (source x) 0 with hx | hx
      · simp [hx]
      · exact Set.indicator_of_mem
          ((not_lt.mp hle).trans_lt (ENNReal.toReal_pos hx (source.apply_ne_top x))) _
    rw [h1, ENNReal.toReal_one] at hheavy
    linarith
  have h2k : (2 : ℝ) ^ (-(-Real.logb 2 mass)) = mass := by
    rw [neg_neg, Real.rpow_logb two_pos (by norm_num) hmass]
  have hsrc := isSource_of_heavy_le source (k := -Real.logb 2 mass) hδ (by rwa [h2k])
  refine (hhash.leftover_hash_of_isSource hsrc).trans_eq ?_
  rw [neg_add, Real.rpow_add two_pos, h2k, Real.rpow_neg zero_le_two,
    Real.rpow_logb two_pos (by norm_num) (sub_pos.mpr hδ), ← div_eq_mul_inv]

end

/-- Hashing the second coordinate of a joint source `joint : PMF (Side × Input)` with an
independent seed equals conditioning on the first coordinate and applying `seededHash` to each
conditional law `conditionalSnd joint info`. -/
theorem bind_conditionalSnd_seededHash {Side Seed Input Output : Type*}
    (joint : PMF (Side × Input)) (seed : PMF Seed) (hash : Seed → Input → Output) :
    (joint.map Prod.fst).bind
        (fun info => (seededHash seed (conditionalSnd joint info) hash).map (info, ·)) =
      joint.bind (fun pair => seed.map (fun s => (pair.1, s, hash s pair.2))) := by
  have hstep :
      (joint.map Prod.fst).bind
          (fun info => (seededHash seed (conditionalSnd joint info) hash).map (info, ·)) =
        ((joint.map Prod.fst).bind fun info => (conditionalSnd joint info).map (info, ·)).bind
          (fun pair => seed.map fun s => (pair.1, s, hash s pair.2)) := by
    rw [PMF.bind_bind]
    simp only [seededHash_eq_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hstep, PMF.bind_conditionalSnd joint]

/-- **Joint-source conditional leftover hash lemma.** For a joint distribution
`joint : PMF (Side × Input)` and an independent two-universal hash seed, revealing the first
coordinate and the seed leaves the hash digest within
`√(|Output| · ∑ info, Pr[Side = info] · CP(Input | Side = info)) / 2` of uniform. -/
theorem IsTwoUniversal.leftover_hash_joint {Side Seed Input Output : Type*}
    [Fintype Side] [Fintype Seed] [Finite Input] [Fintype Output] [Nonempty Output]
    {seed : PMF Seed} {hash : Seed → Input → Output} (hhash : IsTwoUniversal seed hash)
    (joint : PMF (Side × Input)) :
    dist (joint.bind fun pair => seed.map fun s => (pair.1, s, hash s pair.2))
        ((joint.map Prod.fst).bind fun info => (seed.bind
          fun s => (PMF.uniformOfFintype Output).map (s, ·)).map (info, ·)) ≤
      Real.sqrt (Fintype.card Output *
        ∑ info, ((joint.map Prod.fst) info).toReal *
          collisionProbability (conditionalSnd joint info)) / 2 := by
  rw [← bind_conditionalSnd_seededHash]
  exact hhash.leftover_hash_conditional (joint.map Prod.fst) (conditionalSnd joint)

/-- **Uniform-on-fiber conditional leftover hash lemma.** If every `x₀ ∈ side.support` has
`f`-fiber of size at least `D > 0`, drawing `x` uniformly from `{x // f x = f x₀}` and hashing
with an independent public two-universal seed is within `√(|Output| / D) / 2` of uniform, even with
`x₀` and the seed revealed. -/
theorem IsTwoUniversal.leftover_hash_conditional_uniform_fiber
    {Seed Input Output Image : Type*} [Fintype Seed] [Fintype Input] [Fintype Output]
    [Nonempty Output] [DecidableEq Image]
    {seed : PMF Seed} {hash : Seed → Input → Output} (hhash : IsTwoUniversal seed hash)
    (side : PMF Input) (f : Input → Image) {D : ℝ} (hD : 0 < D)
    (hcard : ∀ x₀ ∈ side.support, D ≤ Nat.card {x : Input // f x = f x₀}) :
    haveI (x₀ : Input) : Nonempty {x : Input // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
    dist (side.bind fun x₀ => (seededHash seed
        ((PMF.uniformOfFintype {x : Input // f x = f x₀}).map Subtype.val) hash).map (x₀, ·))
      (side.bind fun x₀ => (seed.bind
        fun s => (PMF.uniformOfFintype Output).map (s, ·)).map (x₀, ·)) ≤
      Real.sqrt ((Fintype.card Output : ℝ) / D) / 2 := by
  have (x₀ : Input) : Nonempty {x : Input // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  refine (hhash.leftover_hash_conditional side _).trans ?_
  rw [div_eq_mul_inv (Fintype.card Output : ℝ) D]
  gcongr
  refine sum_toReal_mul_le_of_support side fun x₀ hx₀ => ?_
  rw [collisionProbability_map_of_injective _ _ Subtype.val_injective,
    collisionProbability_uniform, ← Nat.card_eq_fintype_card, inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le hD (hcard x₀ hx₀)

/-- **Leftover hashing with side information.** If every possible conditional source is a
`(k, ε)`-source, hashing with an independent two-universal seed hides the hash value up to
`ε + √(|Output| · 2⁻ᵏ) / 2` in `CloseTo`, without assuming `Side` is finite, even when the side
information and the seed are revealed. -/
theorem IsTwoUniversal.leftover_hash_conditional_of_isSource {Side Seed Input Output : Type*}
    [Finite Seed] [Fintype Input] [Fintype Output] [Nonempty Output]
    {seed : PMF Seed} {hash : Seed → Input → Output} (hhash : IsTwoUniversal seed hash)
    (side : PMF Side) {source : Side → PMF Input} {k : ℝ} {ε : ℝ≥0}
    (hsource : ∀ info ∈ side.support, IsSource (source info) k ε) :
    CloseTo
      (side.bind (fun info => (seededHash seed (source info) hash).map (info, ·)))
      (side.bind (fun info => (seed.bind
        (fun s => (PMF.uniformOfFintype Output).map (s, ·))).map (info, ·)))
      (ε + Real.toNNReal (Real.sqrt (Fintype.card Output * 2 ^ (-k)) / 2) : ℝ≥0) := by
  have := Fintype.ofFinite Seed
  refine CloseTo.bind_right side fun info hinfo => ?_
  refine (closeTo_of_dist_le
    (ε := ε + Real.toNNReal (Real.sqrt (Fintype.card Output * 2 ^ (-k)) / 2)) ?_).map (info, ·)
  rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
  exact hhash.leftover_hash_of_isSource (hsource info hinfo)

end Cslib.Probability
