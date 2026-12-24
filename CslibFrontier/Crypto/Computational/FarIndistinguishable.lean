/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldreichLevin.HardCore
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Statistically far yet computationally indistinguishable ensembles

Computational indistinguishability is strictly weaker than statistical closeness. Pseudorandom
generators and hard-core predicates both give polynomial-time constructible ensembles that no
efficient test tells apart although they are statistically far apart
[Goldreich2007DraftR4], Section 8.2.3.2 and Exercises 8.7 and 8.8.

* A word function `g` on `n`-bit seeds takes at most `2 ^ n` values, so its output on a uniform seed
  is at statistical distance at least `1 - 2 ^ n / 2 ^ m` from a uniform `m`-bit word
  (`Cslib.Crypto.one_sub_div_le_of_closeTo_generatorEnsemble`). For a generator with stretch
  `ℓ(n) > n` this is at least `1 / 2`.
* If `f` is one-to-one on `n`-bit words, the word `f(x) b(x)` for a uniform `x` determines the
  bit `b(x)`. Replacing that bit by a fair coin therefore moves the distribution by exactly `1 / 2`
  in statistical distance, for every predicate `b`
  (`Cslib.Crypto.closeTo_generatorEnsemble_hardCoreIdeal_iff`).

Polynomial-time constructibility follows [Goldreich2007DraftR4], Section 8.2.3.3: one
probabilistic polynomial-time sampler `S` with `S(1ⁿ)` distributed as the `n`-th member. It is
stated as in `Cslib.Crypto.ComputationallyIndistinguishable.replicate_bind`, by samplers
`ℕ → ProbComp (List Bool)` that are `IsPPTOn encUnary encBits`. Statistical distance is
`Cslib.Probability.CloseTo`: `CloseTo μ ν ε` says the variation distance is at most `ε`. The
headlines prove distance at least `1 / 2` at every `n`. The draft's "statistically far apart"
(Exercise 8.9: distance greater than `1 / p(n)` for a positive polynomial `p` and all large `n`)
follows with `p = 3`.

## Main definitions

* `Cslib.Crypto.generatorImageDist`: unbounded distinguisher deciding membership in the `n`-bit
  image of a word function.

## Main results

* `Cslib.Crypto.one_sub_div_le_of_closeTo_generatorEnsemble`: the support-size lower bound.
* `Cslib.Crypto.advantage_prg_generatorImageDist_ge`,
  `Cslib.Crypto.PseudorandomGenerator.exists_far_indistinguishable`: [Goldreich2007DraftR4],
  Exercise 8.7, together with the explicit image-membership advantage lower bound.
* `Cslib.Crypto.closeTo_generatorEnsemble_hardCoreIdeal_iff`,
  `Cslib.Crypto.advantage_hardCore_generatorImageDist_eq`,
  `Cslib.Crypto.OneWay.exists_far_indistinguishable_of_injective`: [Goldreich2007DraftR4],
  Exercise 8.8, through the Goldreich–Levin hard core (`GoldreichLevin.padded_hardCore`) of the
  unframed padded function `GoldreichLevin.paddedFunction f` (one-to-one on each fixed seed
  length `n`), together with the explicit `1 / 2` image-membership separation.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft
  r4][Goldreich2007DraftR4], Section 8.2.3 and Exercises 8.7–8.8 (PDF pp. 60–61 and 107,
  printed pp. 324–325 and 371).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Cslib.Probability
open scoped ENNReal NNReal

/-! ### Support size bounds the distance from uniform -/

private def generatorImage (generator : List Bool → List Bool) (n : ℕ) : Finset (List Bool) :=
  Finset.univ.image fun r : Fin n → Bool => generator (List.ofFn r)

private theorem toOuterMeasure_uniformList_generatorImage_le (generator : List Bool → List Bool)
    (n m : ℕ) :
    (BitString.uniformList m).toOuterMeasure (generatorImage generator n : Set (List Bool)) ≤
      2 ^ n / 2 ^ m := by
  have hcard : ((generatorImage generator n).card : ℝ≥0∞) ≤ 2 ^ n := by
    simpa only [generatorImage, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ≥0∞)).2
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin n → Bool)))
          (f := fun r => generator (List.ofFn r)))
  refine (BitString.toOuterMeasure_uniformList_finset_le m (generatorImage generator n)).trans ?_
  rw [← mul_div_assoc, mul_one]
  exact ENNReal.div_le_div_right hcard _

private theorem toOuterMeasure_generatorEnsemble_generatorImage
    (generator : List Bool → List Bool) (n : ℕ) :
    (generatorEnsemble generator n).toOuterMeasure
        (generatorImage generator n : Set (List Bool)) = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro word hword
  rw [generatorEnsemble, BitString.uniformList, PMF.map_comp, PMF.mem_support_map_iff] at hword
  obtain ⟨r, -, rfl⟩ := hword
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ r))

/-- **A word function of `n`-bit seeds is far from uniform on `m` bits**: its output on a uniform
seed takes at most `2 ^ n` values, so its statistical distance from a uniform `m`-bit word is at
least `1 - 2 ^ n / 2 ^ m`. This is the guideline of [Goldreich2007DraftR4], Exercise 8.7. -/
theorem one_sub_div_le_of_closeTo_generatorEnsemble (generator : List Bool → List Bool)
    (n m : ℕ) {ε : ℝ≥0∞}
    (h : CloseTo (generatorEnsemble generator n) (BitString.uniformList m) ε) :
    1 - 2 ^ n / 2 ^ m ≤ ε := by
  classical
  have hreal := toOuterMeasure_generatorEnsemble_generatorImage generator n
  calc 1 - 2 ^ n / 2 ^ m ≤
        1 - (BitString.uniformList m).toOuterMeasure
          (generatorImage generator n : Set (List Bool)) :=
        tsub_le_tsub_left (toOuterMeasure_uniformList_generatorImage_le generator n m) 1
    _ ≤ ε := tsub_le_iff_left.2 (hreal ▸ h (generatorImage generator n))

/-- Explicit unbounded distinguisher deciding membership in the `n`-bit image of `generator`. -/
def generatorImageDist (generator : List Bool → List Bool) : Distinguisher :=
  fun n word => pure (decide (word ∈ generatorImage generator n))

private theorem eval_prgRealGame_generatorImageDist (generator : List Bool → List Bool) (n : ℕ) :
    ProbComp.eval (prgRealGame generator (generatorImageDist generator) n) = PMF.pure true := by
  simp only [prgRealGame, generatorImageDist, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _)
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff List.ofFn
    (PMF.uniformOfFintype (Fin n → Bool)) v).mp hv
  simp [generatorImage, Finset.mem_image_of_mem _ (Finset.mem_univ r)]

/-- **Generator-image advantage lower bound:** `generatorImageDist generator` achieves
distinguishing advantage at least `1 - 2 ^ n / 2 ^ length n` between `prgRealGame generator` and
`prgIdealGame length`. -/
theorem advantage_prg_generatorImageDist_ge (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (n : ℕ) :
    1 - ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ length n) ≤
      Game.advantage (ProbComp.eval (prgRealGame generator (generatorImageDist generator) n))
        (ProbComp.eval (prgIdealGame length (generatorImageDist generator) n)) := by
  have hideal : Game.succProbability
      (ProbComp.eval (prgIdealGame length (generatorImageDist generator) n)) ≤
        ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ length n) := by
    rw [eval_prgIdealGame, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
    simp only [generatorImageDist, ProbComp.eval_pure]
    refine Game.succProbability_map_le_iff_toOuterMeasure_le.mpr ?_
    simpa only [decide_eq_true_eq, ← Finset.mem_coe, Set.ofPred_mem_eq,
      ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat] using
      toOuterMeasure_uniformList_generatorImage_le generator n (length n)
  rw [eval_prgRealGame_generatorImageDist, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left hideal 1

/-- The constructible form of a generator ensemble: sample a seed, then evaluate. -/
private theorem eval_map_sampleList (generator : List Bool → List Bool) (n : ℕ) :
    ProbComp.eval (generator <$> BitString.sampleList n) = generatorEnsemble generator n := by
  simp [generatorEnsemble]

/-- **Pseudorandom generators give far yet indistinguishable ensembles**
([Goldreich2007DraftR4], Exercise 8.7): the generator's output on a uniform seed and a uniform word
of the output length have polynomial-time samplers and are computationally indistinguishable, yet
their statistical distance is at least `1 - 2 ^ (n - ℓ(n)) ≥ 1 / 2` at every seed length `n`. -/
theorem PseudorandomGenerator.exists_far_indistinguishable
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (h : PseudorandomGenerator generator length) :
    ∃ X Y : ℕ → ProbComp (List Bool), IsPPTOn encUnary encBits X ∧ IsPPTOn encUnary encBits Y ∧
      ComputationallyIndistinguishable (fun n => ProbComp.eval (X n))
        (fun n => ProbComp.eval (Y n)) ∧
      ∀ n ε, CloseTo (ProbComp.eval (X n)) (ProbComp.eval (Y n)) ε → 1 / 2 ≤ ε := by
  refine ⟨fun n => generator <$> BitString.sampleList n,
    fun n => BitString.sampleList (length n), by realize_ppt, by realize_ppt,
    by simpa only [eval_map_sampleList, BitString.eval_sampleList] using h.indistinguishable,
    fun n ε hε => ?_⟩
  · simp only [eval_map_sampleList, BitString.eval_sampleList] at hε
    refine le_trans ?_ (one_sub_div_le_of_closeTo_generatorEnsemble generator n (length n) hε)
    have hpow : (2 : ℝ≥0∞) ^ (n + 1) ≤ 2 ^ length n :=
      pow_le_pow_right₀ one_le_two (h.stretch n)
    have hhalf : (2 : ℝ≥0∞) ^ n / 2 ^ length n ≤ 1 / 2 := by
      rw [ENNReal.div_le_iff (by positivity) (by simp), one_div, pow_succ] at *
      calc (2 : ℝ≥0∞) ^ n = 2⁻¹ * (2 ^ n * 2) := by
            rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
              mul_one]
        _ ≤ 2⁻¹ * 2 ^ length n := by gcongr
    calc (1 : ℝ≥0∞) / 2 = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
      _ ≤ 1 - 2 ^ n / 2 ^ length n := tsub_le_tsub_left hhalf 1

/-! ### Hiding one bit of a one-to-one image -/

/-- The ideal hybrid of a hard-core predicate as a mixture over the seed. -/
private theorem hardCoreIdeal_eq_bind (f : List Bool → List Bool) (n : ℕ) :
    hardCoreIdeal f n = (BitString.uniformList n).bind
      (fun seed => (PMF.uniformOfFintype Bool).map (fun bit => f seed ++ [bit])) :=
  rfl

/-- Replacing the appended bit by a fair coin at least halves the probability of every word, so
the two laws are within statistical distance `1 / 2`, for every `f` and predicate. -/
private theorem closeTo_generatorEnsemble_hardCoreIdeal (f : List Bool → List Bool)
    (predicate : List Bool → Bool) (n : ℕ) :
    CloseTo (generatorEnsemble (fun seed => f seed ++ [predicate seed]) n) (hardCoreIdeal f n)
      (1 / 2) := by
  have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]
    simp
  refine (show ENNReal.ofReal (1 / 2) = 1 / 2 by rw [hhalf, one_div]) ▸
    (CloseTo.of_le_apply (by norm_num) fun word => ?_).symm
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hhalf, generatorEnsemble, ← PMF.bind_pure_comp,
    hardCoreIdeal_eq_bind, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun seed => ?_
  rw [mul_left_comm]
  gcongr
  simp only [Function.comp_apply, PMF.pure_apply]
  split_ifs with hword
  · rw [mul_one, PMF.map_apply]
    exact le_trans (by simp [hword]) (le_tsum _ (predicate seed))
  · simp

private theorem toOuterMeasure_hardCoreIdeal_generatorImage {f : List Bool → List Bool}
    (predicate : List Bool → Bool) {n : ℕ} (hf : Set.InjOn f {seed | seed.length = n}) :
    (hardCoreIdeal f n).toOuterMeasure
        (generatorImage (fun seed => f seed ++ [predicate seed]) n : Set (List Bool)) = 2⁻¹ := by
  let event : Set (List Bool) :=
    (generatorImage (fun seed => f seed ++ [predicate seed]) n : Set (List Bool))
  rw [hardCoreIdeal_eq_bind, PMF.toOuterMeasure_bind_apply]
  have hpre (seed : List Bool) (hseed : seed.length = n) :
      (fun bit => f seed ++ [bit]) ⁻¹' event = {predicate seed} := by
    ext bit
    simp only [event, Set.mem_preimage, Finset.mem_coe, generatorImage, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, heq⟩
      obtain ⟨himage, hbit⟩ := List.append_inj' heq (by simp)
      cases hf hseed List.length_ofFn himage.symm
      simpa using hbit.symm
    · rintro rfl
      exact ⟨BitString.ofList n seed, by simp [BitString.ofFn_ofList hseed]⟩
  calc ∑' seed, BitString.uniformList n seed *
        ((PMF.uniformOfFintype Bool).map fun bit => f seed ++ [bit]).toOuterMeasure event
      = ∑' seed, BitString.uniformList n seed * (2⁻¹ : ℝ≥0∞) := by
        refine tsum_congr fun seed => ?_
        by_cases hseed : seed ∈ (BitString.uniformList n).support
        · rw [PMF.toOuterMeasure_map_apply,
            hpre seed (BitString.length_of_mem_support_uniformList hseed)]
          simp
        · simp [(PMF.apply_eq_zero_iff _ seed).mpr hseed]
    _ = 2⁻¹ := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Hiding the bit of a one-to-one image moves the law by exactly `1 / 2`**: if `f` is
one-to-one on `n`-bit words, then `f(x) b(x)` and `f(x) σ`, for a uniform `n`-bit `x` and an
independent fair bit `σ`, are at statistical distance exactly `1 / 2`, for every predicate `b`
([Goldreich2007DraftR4], Exercise 8.8). The word `f(x) b(x)` determines `b(x)`, so the event that
the last bit is the predicate of the preimage has probability `1` and `1 / 2`. -/
theorem closeTo_generatorEnsemble_hardCoreIdeal_iff {f : List Bool → List Bool}
    (predicate : List Bool → Bool) {n : ℕ} (hf : Set.InjOn f {seed | seed.length = n})
    {ε : ℝ≥0∞} :
    CloseTo (generatorEnsemble (fun seed => f seed ++ [predicate seed]) n) (hardCoreIdeal f n) ε ↔
      1 / 2 ≤ ε := by
  refine ⟨fun h => ?_, (closeTo_generatorEnsemble_hardCoreIdeal f predicate n).mono⟩
  let event : Set (List Bool) :=
    (generatorImage (fun seed => f seed ++ [predicate seed]) n : Set (List Bool))
  have hreal := toOuterMeasure_generatorEnsemble_generatorImage
    (fun seed => f seed ++ [predicate seed]) n
  have hideal : (hardCoreIdeal f n).toOuterMeasure event ≤ 2⁻¹ :=
    (toOuterMeasure_hardCoreIdeal_generatorImage predicate hf).le
  calc (1 : ℝ≥0∞) / 2 = 1 - 2⁻¹ := by rw [one_div, ENNReal.one_sub_inv_two]
    _ ≤ ε := tsub_le_iff_left.2 ((hreal ▸ h event).trans (add_le_add_left hideal ε))

/-- The padded function `(x, r) ↦ (f(x), r)` of a one-to-one `f` is one-to-one on each length. -/
private theorem injOn_paddedFunction {f : List Bool → List Bool} (hf : Function.Injective f)
    (n : ℕ) : Set.InjOn (GoldreichLevin.paddedFunction f) {seed | seed.length = n} := by
  intro seed hseed other hother heq
  simp only [Set.mem_ofPred_eq] at hseed hother
  simp only [GoldreichLevin.paddedFunction, hseed, hother] at heq
  obtain ⟨himage, hrest⟩ := List.append_inj' heq (by simp [hseed, hother])
  rw [← List.take_append_drop (n / 2) seed, ← List.take_append_drop (n / 2) other, hf himage,
    hrest]

/-- **One-to-one one-way functions give far yet indistinguishable ensembles**
([Goldreich2007DraftR4], Exercise 8.8): for a one-to-one one-way `f`, the unframed padded
function `g(seed) = f(seed.take (n / 2)) ++ seed.drop (n / 2)` (`GoldreichLevin.paddedFunction f`)
is one-to-one on each fixed seed length `n` (`injOn_paddedFunction`) and has the Goldreich–Levin
hard core `b(x, r) = ⟨x, r⟩` ([Goldreich2007DraftR4], Theorem 7.7;
`GoldreichLevin.padded_hardCore`). The ensembles `g(Uₙ) b(Uₙ)` and `g(Uₙ) U₁` have polynomial-time
samplers and are computationally indistinguishable, yet at statistical distance exactly `1 / 2` at
every `n`. -/
theorem OneWay.exists_far_indistinguishable_of_injective {f : List Bool → List Bool}
    (hf : OneWay f) (hinj : Function.Injective f) :
    ∃ X Y : ℕ → ProbComp (List Bool), IsPPTOn encUnary encBits X ∧ IsPPTOn encUnary encBits Y ∧
      ComputationallyIndistinguishable (fun n => ProbComp.eval (X n))
        (fun n => ProbComp.eval (Y n)) ∧
      ∀ n ε, CloseTo (ProbComp.eval (X n)) (ProbComp.eval (Y n)) ε ↔ 1 / 2 ≤ ε := by
  have hideal (n : ℕ) : ProbComp.eval (do
      let seed ← BitString.sampleList n
      let bit ← ProbComp.uniform Bool
      return GoldreichLevin.paddedFunction f seed ++ [bit]) =
        hardCoreIdeal (GoldreichLevin.paddedFunction f) n := by
    simp [hardCoreIdeal_eq_bind, PMF.map, Function.comp_def]
  refine ⟨fun n => (fun seed => GoldreichLevin.paddedFunction f seed ++
      [GoldreichLevin.paddedPredicate seed]) <$> BitString.sampleList n,
    fun n => do
      let seed ← BitString.sampleList n
      let bit ← ProbComp.uniform Bool
      return GoldreichLevin.paddedFunction f seed ++ [bit],
    by realize_ppt, by realize_ppt,
    by simpa only [eval_map_sampleList, hideal] using
      (GoldreichLevin.padded_hardCore hf).indistinguishable,
    fun n ε => by
      simp only [eval_map_sampleList, hideal]
      exact closeTo_generatorEnsemble_hardCoreIdeal_iff _ (injOn_paddedFunction hinj n)⟩

/-- **Exact `1 / 2` hard-core statistical separation.** Whenever `f` is injective on `n`-bit
words, `generatorImageDist (fun seed => f seed ++ [predicate seed])` separates
`f(x) ‖ predicate(x)` from `hardCoreIdeal f n` with exact distinguishing advantage `1 / 2`. -/
theorem advantage_hardCore_generatorImageDist_eq {f : List Bool → List Bool}
    (predicate : List Bool → Bool) {n : ℕ} (hf : Set.InjOn f {seed | seed.length = n}) :
    Game.advantage
        (ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed])
          (generatorImageDist (fun seed => f seed ++ [predicate seed])) n))
        (distinguishingGame (hardCoreIdeal f n)
          (generatorImageDist (fun seed => f seed ++ [predicate seed]) n)) = 1 / 2 := by
  have hideal : Game.succProbability
      (distinguishingGame (hardCoreIdeal f n)
        (generatorImageDist (fun seed => f seed ++ [predicate seed]) n)) = 1 / 2 := by
    rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
    simp only [generatorImageDist, ProbComp.eval_pure]
    rw [show (hardCoreIdeal f n).bind (fun x => PMF.pure (decide _)) =
        (hardCoreIdeal f n).map _ from rfl, Game.succProbability_map_eq_toOuterMeasure]
    simpa only [decide_eq_true_eq, ← Finset.mem_coe, Set.ofPred_mem_eq, one_div,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat] using
      congrArg ENNReal.toNNReal (toOuterMeasure_hardCoreIdeal_generatorImage predicate hf)
  rw [eval_prgRealGame_generatorImageDist, Game.advantage_pure_true_left, Game.failProbability_eq,
    hideal]
  exact (eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))).symm

end Cslib.Crypto
