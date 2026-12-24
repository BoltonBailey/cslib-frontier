/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.DecisionTreeClass
public import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.GoldreichLevin
import CslibFrontier.Computability.DecisionTree.SpectralNorm
import CslibFrontier.Foundations.BooleanAnalysis.SpectralConcentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The Kushilevitz–Mansour algorithm

The **Kushilevitz–Mansour algorithm** [KushilevitzMansour1993]
[O'Donnell, Section 3.5][ODonnell2014] learns, with membership queries, every Boolean function of
small spectral norm `∑_S |f̂(S)|` (`UniformLearning.spectralNormClass`); for instance every function
computed by a small decision tree (`UniformLearning.decisionTreeClass`). It finds the large Fourier
coefficients by the bucket search of Goldreich and Levin [GoldreichLevin1989], implemented in
`CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.GoldreichLevin` (`bucketSearch`,
`kmCandidates`, `kmCandidatesTree`, `KMAccurate`, and the Hoeffding accuracy bounds). Here the
learner queries `f` at `kmQueries ω` (`m (2 n + 3)` non-adaptive queries for `n` coordinates,
`UniformLearning.kmLearner_queriesAtMost`) and outputs the sign of the expansion on the found sets
with coefficients estimated from the first points of the sample triples
(`UniformLearning.kmHypothesis`, `UniformLearning.kmLearner`).

If all estimates are within `θ² / 4` of their values, the hypothesis has error at most `θ² / 4`
plus the weight of the coefficients of absolute value below `θ`
(`UniformLearning.uniformError_kmHypothesis_le_add`), since the found sets carry all the others;
for a function of spectral norm at most `L` this weight is at most `θ L`
(`BitString.sum_fourierCoeff_sq_le_mul_sum_abs`), so the error is at most `θ² / 4 + θ L`
(`UniformLearning.uniformError_kmHypothesis_le`). With `θ = ε / (2 L)` and
`UniformLearning.uniform_not_accurate_le_of_log`, this gives the query and sample step toward the
**Kushilevitz–Mansour theorem** [O'Donnell, Theorem 3.38][ODonnell2014]: the functions of spectral
norm at most `L` are learned with error `ε` and confidence `1 - δ` from
`m ≥ (512 L⁴ / ε⁴) log (2 (n + 2) 2 ^ n / δ)` samples, hence `m (2 n + 3)` membership queries,
polynomial in `n`, `L`, `1 / ε` and `log (1 / δ)` (`UniformLearning.kmLearner_learns`). The
theorem's running time `poly(n, L, 1 / ε)` remains open on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131) (see **Cost**). By the
spectral norm bound for decision trees (`DecisionTree.sum_abs_fourierCoeff_signVal_le_leafCount`),
this applies to the functions computed by decision trees with at most `L` leaves, the
decision-tree case of Theorem 3.38 (`UniformLearning.kmLearner_learns_decisionTree`), with the
same gap.

More generally, if the spectrum of `f` is `ε / 4`-concentrated on some collection of at most `M`
sets (`UniformLearning.concentratedClass`), its coefficients below `θ` weigh at most
`ε / 4 + M θ²` (`BitString.sum_fourierCoeff_sq_le_sum_compl_add`). With `θ² = ε / (4 M)` the
algorithm learns such functions with error `ε` from `m ≥ (512 M² / ε²) log (2 (n + 2) 2 ^ n / δ)`
samples, hence `m (2 n + 3)` membership queries, polynomial in `n`, `M`, `1 / ε` and `log (1 / δ)`
(`UniformLearning.kmLearner_learns_concentrated`). This is the query and sample step toward
[O'Donnell, Theorem 3.37][ODonnell2014]; the theorem's running time `poly(M, n, 1 / ε)` remains
open on [#2131](https://github.com/cslib-community/cslib-frontier/issues/2131) (see **Cost**). The
book's route (Exercise 3.39) applies the Goldreich–Levin list guarantee and then Theorem 3.29 to
the listed sets; here the proof goes through the combined error bound on accurate samples
(`UniformLearning.uniformError_kmHypothesis_le_add`) instead. Functions of spectral norm at most
`L` are `ε / 4`-concentrated on about `4 L² / ε` sets, but the spectral-norm step above, with its
own threshold, needs fewer samples.

**Cost.** Only the numbers of samples and queries are certified; the running time is not certified
by a machine model. On accurate samples the search computes at most `8 / θ²` bucket estimates at
each level, each from the `m` samples, and estimates at most `4 / θ²` coefficients; this count of
arithmetic operations is informal. The search has no cap on the number of buckets: the book
bounds the active buckets by `4 / θ²` only on accurate estimates, and `UniformLearning.bucketSearch`
keeps every bucket whose estimate passes the threshold, so on inaccurate samples it can keep up to
`2 ^ k` buckets at level `k` and is not polynomial, even informally.

## Usage

Open `Cslib.MachineLearning.UniformLearning`. A class `C` of Boolean functions whose spectra, read
as signs, are `ε / 4`-concentrated on at most `M ≥ 1` sets is a subset of
`concentratedClass ι M (ε / 4)`; apply
`UniformLearning.kmLearner_learns_concentrated_and_queriesAtMost` with threshold `√(ε / (4 M))`
and any `m` at least `(512 M² / ε²) log (2 (n + 2) 2 ^ n / δ)` (for instance its ceiling), and
restrict to `C` with `QueryLearner.Learns.mono`. This certifies the samples and queries of
[O'Donnell, Theorem 3.37][ODonnell2014], not its running time, which remains open on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131). To bound the error of the
hypothesis for another class, prove the samples accurate with
`UniformLearning.uniform_not_accurate_le_of_log` and bound the weight of the small coefficients in
`UniformLearning.uniformError_kmHypothesis_le_add`, for instance by
`BitString.sum_fourierCoeff_sq_le_sum_compl_add` or
`BitString.sum_fourierCoeff_sq_le_mul_sum_abs`. Checked clients are in
[`CslibFrontierTests/KushilevitzMansourConcentrated.lean`](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/KushilevitzMansourConcentrated.lean)
and [`CslibFrontierTests/FourierLearning.lean`](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/FourierLearning.lean).

## Main definitions

* `Cslib.MachineLearning.UniformLearning.spectralNormClass`: the functions of bounded spectral
  norm.
* `Cslib.MachineLearning.UniformLearning.kmHypothesis`,
  `Cslib.MachineLearning.UniformLearning.kmLearner`: the Kushilevitz–Mansour algorithm.
* `Cslib.MachineLearning.UniformLearning.concentratedClass`: the functions whose spectrum is
  concentrated on few sets.

## Main results

* `Cslib.MachineLearning.UniformLearning.eval_kmLearner`,
  `Cslib.MachineLearning.UniformLearning.kmLearner_queriesAtMost`: hypothesis evaluation and
  `m (2 n + 3)` query bound for `kmLearner`.
* `Cslib.MachineLearning.UniformLearning.uniformError_kmHypothesis_le_add`,
  `Cslib.MachineLearning.UniformLearning.uniformError_kmHypothesis_le`: the error on accurate
  samples.
* `Cslib.MachineLearning.UniformLearning.kmLearner_learns`,
  `Cslib.MachineLearning.UniformLearning.kmLearner_learns_and_queriesAtMost`: the query and sample
  step toward the Kushilevitz–Mansour theorem, [O'Donnell, Theorem 3.38][ODonnell2014], whose
  running time remains open on
  [#2131](https://github.com/cslib-community/cslib-frontier/issues/2131).
* `Cslib.MachineLearning.UniformLearning.kmLearner_learns_decisionTree`,
  `Cslib.MachineLearning.UniformLearning.kmLearner_learns_decisionTree_and_queriesAtMost`: learning
  decision trees with membership queries, the query and sample step toward the decision-tree case
  of Theorem 3.38, with the same gap.
* `Cslib.MachineLearning.UniformLearning.kmLearner_learns_concentrated`,
  `Cslib.MachineLearning.UniformLearning.kmLearner_learns_concentrated_and_queriesAtMost`:
  learning concentrated classes, the query and sample step toward
  [O'Donnell, Theorem 3.37][ODonnell2014], whose running time remains open on
  [#2131](https://github.com/cslib-community/cslib-frontier/issues/2131).

## References

* [E. Kushilevitz and Y. Mansour, *Learning decision trees using the Fourier
  spectrum*][KushilevitzMansour1993]
* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Cslib.Probability
open scoped BigOperators ENNReal

variable {ι : Type*} {m : ℕ} [Fintype ι] [DecidableEq ι]

/-! ### The Kushilevitz–Mansour learner -/

variable (ι) in
/-- The Boolean functions whose spectral norm `∑_S |f̂(S)|`, read as signs, is at most `L`. -/
@[expose] def spectralNormClass (L : ℝ) : ConceptClass (ι → Bool) Bool :=
  {f | ∑ S, |fourierCoeff (fun x => signVal (f x)) S| ≤ L}

/-- The hypothesis of the Kushilevitz–Mansour algorithm: the sign of the expansion on the found
sets, with the empirical coefficients of the samples. -/
noncomputable def kmHypothesis (g : (ι → Bool) → Bool) (θ : ℝ) (ω : Fin m → KMTriple ι) :
    (ι → Bool) → Bool :=
  signRound fun x => ∑ S ∈ kmCandidates g θ ω, sampleCoeff g ω S * chi ℝ S x

/-- The hypothesis depends only on the answers at the queried points. -/
theorem kmHypothesis_congr (θ : ℝ) (ω : Fin m → KMTriple ι)
    {g g' : (ι → Bool) → Bool} (h : ∀ x ∈ kmQueries ω, g x = g' x) :
    kmHypothesis g θ ω = kmHypothesis g' θ ω := by
  have hx (j : Fin m) : g (ω j).1 = g' (ω j).1 := h _ (mem_kmQueries_fst ω j)
  have hcoeff : sampleCoeff g ω = sampleCoeff g' ω := by
    funext S
    simp only [sampleCoeff, empiricalCoeff, examples_apply, hx]
  simp only [kmHypothesis, hcoeff, kmCandidates_congr θ ω h]

variable (ι m) in
/-- **The Kushilevitz–Mansour algorithm** with threshold `θ` from `m` samples: draw `m`
independent samples of three uniform points, query the target at the points `kmQueries`, run the
bucket search with threshold `θ² / 2` on the estimated bucket weights, and output the sign of the
expansion on the found sets with estimated coefficients. Its queries are non-adaptive. -/
noncomputable def kmLearner (θ : ℝ) : QueryLearner ι (Fin m → KMTriple ι) :=
  QueryLearner.ofNonadaptive kmQueries fun g ω => kmHypothesis g θ ω

/-- Run on the target `f`, the algorithm outputs `kmHypothesis f θ ω`. -/
theorem eval_kmLearner (θ : ℝ) (f : (ι → Bool) → Bool) (ω : Fin m → KMTriple ι) :
    (kmLearner ι m θ ω).eval f = kmHypothesis f θ ω :=
  QueryLearner.eval_ofNonadaptive (fun ω _ _ h => kmHypothesis_congr θ ω h) f ω

/-- **The Kushilevitz–Mansour algorithm makes `m (2 n + 3)` membership queries** for `n`
coordinates. -/
theorem kmLearner_queriesAtMost (θ : ℝ) :
    (kmLearner ι m θ).QueriesAtMost (m * (2 * Fintype.card ι + 3)) := fun ω =>
  (QueryLearner.depth_ofNonadaptive_le _ _ ω).trans_eq (length_kmQueries ω)

/-! ### Error on accurate samples and learning theorems -/

/-- **The Kushilevitz–Mansour algorithm on accurate samples.** If the samples are accurate at
precision `θ² / 4`, then the hypothesis has error at most `θ² / 4` plus the Fourier weight of `f`,
read as signs, on the sets whose squared coefficient is below `θ²`. -/
theorem uniformError_kmHypothesis_le_add (f : (ι → Bool) → Bool) {θ : ℝ}
    (ω : Fin m → KMTriple ι) (hω : KMAccurate f (θ ^ 2 / 4) ω) :
    uniformError f (kmHypothesis f θ ω) ≤
      θ ^ 2 / 4 + ∑ S with fourierCoeff (fun x => signVal (f x)) S ^ 2 < θ ^ 2,
        fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set T := kmCandidates f θ ω
  have hcard : θ ^ 2 / 4 * #T ≤ 1 := mul_card_kmCandidates_le_one f hω
  have herr := uniformError_signRound_sum_mul_chi_le f T (sampleCoeff f ω)
    fun S _ => (hω.2 S).le
  have hin : (#T : ℝ) * (θ ^ 2 / 4) ^ 2 ≤ θ ^ 2 / 4 :=
    calc (#T : ℝ) * (θ ^ 2 / 4) ^ 2 = (θ ^ 2 / 4 * #T) * (θ ^ 2 / 4) := by ring
      _ ≤ 1 * (θ ^ 2 / 4) := by gcongr
      _ = θ ^ 2 / 4 := one_mul _
  have hout : ∑ S ∈ Tᶜ, fourierCoeff F S ^ 2 ≤
      ∑ S with fourierCoeff F S ^ 2 < θ ^ 2, fourierCoeff F S ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (fun S hS => mem_filter.2 ⟨mem_univ S,
      lt_of_not_ge fun h => mem_compl.1 hS (mem_kmCandidates_of_sq_le_sq f hω h)⟩)
      fun _ _ _ => sq_nonneg _
  exact herr.trans (add_le_add hin hout)

/-- **The Kushilevitz–Mansour algorithm on accurate samples, for small spectral norm.** Let the
spectral norm of `f`, read as signs, be at most `L`, and let `θ > 0`. If the samples are accurate
at precision `θ² / 4`, then the hypothesis has error at most `θ² / 4 + θ L`. -/
theorem uniformError_kmHypothesis_le (f : (ι → Bool) → Bool) {L θ : ℝ} (hθ : 0 < θ)
    (hL : ∑ S, |fourierCoeff (fun x => signVal (f x)) S| ≤ L)
    (ω : Fin m → KMTriple ι) (hω : KMAccurate f (θ ^ 2 / 4) ω) :
    uniformError f (kmHypothesis f θ ω) ≤ θ ^ 2 / 4 + θ * L := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hlight : ∑ S with fourierCoeff F S ^ 2 < θ ^ 2, fourierCoeff F S ^ 2 ≤ θ * L :=
    (sum_fourierCoeff_sq_le_mul_sum_abs hθ.le fun S hS =>
      (abs_lt_of_sq_lt_sq (mem_filter.1 hS).2 hθ.le).le).trans (by gcongr)
  linarith [uniformError_kmHypothesis_le_add f ω hω]

/-- The confidence step of the learning theorems: if, for every `f ∈ C`, the threshold `θ` is
positive, `m ≥ (32 / θ⁴) log (2 (n + 2) 2 ^ n / δ)` and the hypothesis has error at most `ε` on
samples accurate at precision `θ² / 4`, then the algorithm learns `C` with error `ε` and
confidence `1 - δ`. The conditions are asked of the members of `C`, so that a caller may use
membership to bound its threshold. -/
private theorem kmLearner_learns_of_forall_accurate {C : ConceptClass (ι → Bool) Bool}
    {θ ε δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (h : ∀ f ∈ C, 0 < θ ∧
      32 / θ ^ 4 * Real.log (2 * (Fintype.card ι + 2) * 2 ^ Fintype.card ι / δ) ≤ m ∧
      ∀ ω : Fin m → KMTriple ι,
        KMAccurate f (θ ^ 2 / 4) ω → uniformError f (kmHypothesis f θ ω) ≤ ε) :
    (kmLearner ι m θ).Learns (PMF.uniformOfFintype _) C ε δ := by
  rw [QueryLearner.learns_iff]
  intro f hf
  obtain ⟨hθ, hm, herr⟩ := h f hf
  simp only [eval_kmLearner]
  -- an error above `ε` makes the samples inaccurate
  refine ENNReal.toReal_le_of_le_ofReal hδ.le
    (((PMF.uniformOfFintype _).toOuterMeasure.mono ?_).trans
      (uniform_not_accurate_le_of_log f hθ hδ hm))
  intro ω hω hgood
  exact (not_le.2 hω) (herr ω hgood)

/-- **The query and sample step toward the Kushilevitz–Mansour theorem** [KushilevitzMansour1993],
[O'Donnell, Theorem 3.38][ODonnell2014]: for `n` coordinates, the Kushilevitz–Mansour algorithm
with threshold `ε / (2 L)` from `m ≥ (512 L⁴ / ε⁴) log (2 (n + 2) 2 ^ n / δ)` samples, hence
`m (2 n + 3)` membership queries (`kmLearner_queriesAtMost`), learns the Boolean functions whose
spectral norm, read as signs, is at most `L`, with error `ε` and confidence `1 - δ`. Only samples
and queries are certified: the book's running time `poly(n, L, 1 / ε)` is not, and the bucket
search has no cap on the number of buckets, so it remains open on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131). -/
theorem kmLearner_learns {L ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {m : ℕ}
    (hm : 512 * L ^ 4 / ε ^ 4 *
      Real.log (2 * (Fintype.card ι + 2) * 2 ^ Fintype.card ι / δ) ≤ m) :
    (kmLearner ι m (ε / (2 * L))).Learns (PMF.uniformOfFintype _) (spectralNormClass ι L) ε δ := by
  refine kmLearner_learns_of_forall_accurate hδ fun f hf => ?_
  have hL1 : 1 ≤ L := (one_le_sum_abs_fourierCoeff_signVal f).trans hf
  have hL : 0 < L := one_pos.trans_le hL1
  set θ := ε / (2 * L)
  have hθ : 0 < θ := by positivity
  refine ⟨hθ, hm.trans_eq' (by simp only [θ]; field_simp; ring), fun ω hgood => ?_⟩
  -- on accurate samples the error is at most `ε`
  rcases le_or_gt 1 ε with hε1 | hε1
  · exact (uniformError_le_one _ _).trans hε1
  have h := uniformError_kmHypothesis_le f hθ hf ω hgood
  have hθL : θ * L = ε / 2 := by simp only [θ]; field_simp
  have hθ2 : θ ^ 2 / 4 ≤ ε / 16 := by
    have : θ ^ 2 = ε ^ 2 / (4 * L ^ 2) := by simp only [θ]; ring
    rw [this, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg L, mul_le_mul_of_nonneg_left hL1 hL.le]
  linarith

/-- **The query and sample step toward learning decision trees with membership queries**
[KushilevitzMansour1993], the decision-tree case of [O'Donnell, Theorem 3.38][ODonnell2014]: for
`n` coordinates, the Kushilevitz–Mansour algorithm with threshold `ε / (2 L)` from
`m ≥ (512 L⁴ / ε⁴) log (2 (n + 2) 2 ^ n / δ)` samples, hence `m (2 n + 3)` membership queries,
learns the functions computed by decision trees with at most `L` leaves, with error `ε` and
confidence `1 - δ`. Only samples and queries are certified; the book's running time
`poly(n, L, 1 / ε)` remains open on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131). -/
theorem kmLearner_learns_decisionTree {L : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {m : ℕ}
    (hm : 512 * (L : ℝ) ^ 4 / ε ^ 4 *
      Real.log (2 * (Fintype.card ι + 2) * 2 ^ Fintype.card ι / δ) ≤ m) :
    (kmLearner ι m (ε / (2 * L))).Learns (PMF.uniformOfFintype _) (decisionTreeClass ι L) ε δ := by
  refine (kmLearner_learns hε hδ hm).mono (fun f ⟨t, ht, hL⟩ => ?_) le_rfl le_rfl
  have hf : f = t.eval := (DecisionTree.computes_iff.1 ht).symm
  subst hf
  exact (DecisionTree.sum_abs_fourierCoeff_signVal_le_leafCount id t).trans
    (by exact_mod_cast hL)

/-- **The query and sample step toward the Kushilevitz–Mansour theorem, with the query count**:
under the hypotheses of `kmLearner_learns`, the algorithm learns the functions of spectral norm at
most `L` with `m (2 n + 3)` membership queries for `n` coordinates, the samples and queries of
[O'Donnell, Theorem 3.38][ODonnell2014]. Its running time remains open on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131). -/
theorem kmLearner_learns_and_queriesAtMost {L ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {m : ℕ}
    (hm : 512 * L ^ 4 / ε ^ 4 *
      Real.log (2 * (Fintype.card ι + 2) * 2 ^ Fintype.card ι / δ) ≤ m) :
    (kmLearner ι m (ε / (2 * L))).Learns (PMF.uniformOfFintype _) (spectralNormClass ι L) ε δ ∧
      (kmLearner ι m (ε / (2 * L))).QueriesAtMost (m * (2 * Fintype.card ι + 3)) :=
  ⟨kmLearner_learns hε hδ hm, kmLearner_queriesAtMost _⟩

/-- **The query and sample step toward learning decision trees with membership queries, with the
query count**: under the hypotheses of `kmLearner_learns_decisionTree`, the algorithm learns the
functions computed by decision trees with at most `L` leaves with `m (2 n + 3)` membership queries
for `n` coordinates, the samples and queries of the decision-tree case of
[O'Donnell, Theorem 3.38][ODonnell2014]. Its running time remains open on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131). -/
theorem kmLearner_learns_decisionTree_and_queriesAtMost {L : ℕ} {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) {m : ℕ}
    (hm : 512 * (L : ℝ) ^ 4 / ε ^ 4 *
      Real.log (2 * (Fintype.card ι + 2) * 2 ^ Fintype.card ι / δ) ≤ m) :
    (kmLearner ι m (ε / (2 * L))).Learns (PMF.uniformOfFintype _) (decisionTreeClass ι L) ε δ ∧
      (kmLearner ι m (ε / (2 * L))).QueriesAtMost (m * (2 * Fintype.card ι + 3)) :=
  ⟨kmLearner_learns_decisionTree hε hδ hm, kmLearner_queriesAtMost _⟩

/-! ### Concentrated classes -/

variable (ι) in
/-- The Boolean functions whose Fourier spectrum, read as signs, is `η`-concentrated on some
collection of at most `M` sets: the weight off the collection is at most `η`
[O'Donnell, Definition 3.28][ODonnell2014]. -/
@[expose] def concentratedClass (M : ℕ) (η : ℝ) : ConceptClass (ι → Bool) Bool :=
  {f | ∃ T : Finset (Finset ι), #T ≤ M ∧
    ∑ S ∈ Tᶜ, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ η}

/-- **Learning concentrated classes with membership queries** [KushilevitzMansour1993], the query
and sample step toward [O'Donnell, Theorem 3.37][ODonnell2014]: for `n` coordinates and `M ≥ 1`,
the Kushilevitz–Mansour algorithm with threshold `√(ε / (4 M))` from
`m ≥ (512 M² / ε²) log (2 (n + 2) 2 ^ n / δ)` samples, hence `m (2 n + 3)` membership queries
(`kmLearner_queriesAtMost`), learns, with error `ε` and confidence `1 - δ`, the Boolean functions
whose Fourier spectrum, read as signs, is `ε / 4`-concentrated on at most `M` sets. Only samples
and queries are certified: the book's running time `poly(M, n, 1 / ε)` is not, and the bucket
search has no cap on the number of buckets, so it remains open on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131). -/
theorem kmLearner_learns_concentrated {M : ℕ} (hM : 0 < M) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {m : ℕ} (hm : 512 * (M : ℝ) ^ 2 / ε ^ 2 *
      Real.log (2 * (Fintype.card ι + 2) * 2 ^ Fintype.card ι / δ) ≤ m) :
    (kmLearner ι m (Real.sqrt (ε / (4 * M)))).Learns (PMF.uniformOfFintype _)
      (concentratedClass ι M (ε / 4)) ε δ := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  set θ := Real.sqrt (ε / (4 * M))
  have hθ : 0 < θ := Real.sqrt_pos.2 (by positivity)
  have hθ2 : θ ^ 2 = ε / (4 * M) := Real.sq_sqrt (by positivity)
  have hm' : 32 / θ ^ 4 * Real.log (2 * (Fintype.card ι + 2) * 2 ^ Fintype.card ι / δ) ≤ m := by
    refine hm.trans_eq' ?_
    rw [show θ ^ 4 = (θ ^ 2) ^ 2 by ring, hθ2]
    field_simp
    ring
  refine kmLearner_learns_of_forall_accurate hδ fun f hf => ⟨hθ, hm', fun ω hgood => ?_⟩
  -- on accurate samples the error is at most `ε`
  have h := uniformError_kmHypothesis_le_add f ω hgood
  obtain ⟨T, hT, hη⟩ := hf
  have hlight : ∑ S with fourierCoeff (fun x => signVal (f x)) S ^ 2 < θ ^ 2,
      fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤
        ∑ S ∈ Tᶜ, fourierCoeff (fun x => signVal (f x)) S ^ 2 + #T * θ ^ 2 :=
    sum_fourierCoeff_sq_le_sum_compl_add
      (fun S hS => (abs_lt_of_sq_lt_sq (mem_filter.1 hS).2 hθ.le).le) T
  have hTθ : (#T : ℝ) * θ ^ 2 ≤ M * θ ^ 2 := by gcongr
  have hMθ : (M : ℝ) * θ ^ 2 = ε / 4 := by rw [hθ2]; field_simp
  linarith [mul_le_mul_of_nonneg_right hM1 (sq_nonneg θ)]

/-- **Learning concentrated classes, with the query count**: under the hypotheses of
`kmLearner_learns_concentrated`, the algorithm learns the functions `ε / 4`-concentrated on at
most `M` sets with `m (2 n + 3)` membership queries for `n` coordinates: the query and sample step
toward [O'Donnell, Theorem 3.37][ODonnell2014]. Only samples and queries are certified; the book's
running time `poly(M, n, 1 / ε)` remains open on
[#2131](https://github.com/cslib-community/cslib-frontier/issues/2131). -/
theorem kmLearner_learns_concentrated_and_queriesAtMost {M : ℕ} (hM : 0 < M) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) {m : ℕ} (hm : 512 * (M : ℝ) ^ 2 / ε ^ 2 *
      Real.log (2 * (Fintype.card ι + 2) * 2 ^ Fintype.card ι / δ) ≤ m) :
    (kmLearner ι m (Real.sqrt (ε / (4 * M)))).Learns (PMF.uniformOfFintype _)
      (concentratedClass ι M (ε / 4)) ε δ ∧
      (kmLearner ι m (Real.sqrt (ε / (4 * M)))).QueriesAtMost (m * (2 * Fintype.card ι + 3)) :=
  ⟨kmLearner_learns_concentrated hM hε hδ hm, kmLearner_queriesAtMost _⟩

end Cslib.MachineLearning.UniformLearning
