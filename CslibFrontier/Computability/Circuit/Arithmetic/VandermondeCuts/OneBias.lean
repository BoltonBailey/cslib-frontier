/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeCuts.NoPorts
public import CslibFrontier.Probability.RandomInsertion
public import CslibFrontier.Probability.LogisticCentering
public import CslibFrontier.Foundations.MeasureTheory.Integral.DyadicThresholds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# One random bias per site

The manuscript of #8623 [Anonymous, Lemma 12][Anonymous2026MonotoneCNF] (Section 5.2) proves a
one-bias-per-site bound. This file proves, as a conditional step and not as Lemma 12 itself, the
variant `Cslib.Circuits.BiasBound`, with biases drawn from `d²` midpoints instead of `d` and a bound
in probability instead of the lemma's bound `O(m²)` on the expected deficit: for biases uniform on
the grid, with probability at least `3/4` some Vandermonde minor table, at distinct parameters, has
weighted price at least `S(θ) - B M log d`. The proof (`Cslib.Circuits.biasBound_of_flagSources`)
takes as hypotheses, collected in `Cslib.Circuits.FlagSources`, the facts of
[OpenAI2026HamiltonianPermanent, Sections 8–11] that the manuscript's proof uses and the
characteristic-two step `B_θ(T_C) ≥ λ(C)` of Lemma 12 itself. Their proofs remain open under #8623:

* **threshold flags**: an insertion space of flags (`Cslib.InsertionSpace`: insertion is twice the
  midpoint) with a law for each flag, whose second moment is the squared norm and whose mean is
  additive under insertion; the centered indicator flags `1_{F_i > s} - c` of the sites, of norm at
  most one; and the pair law of every flag with every site flag, whose second marginal is standard
  logistic, which computes the pairing with indicator flags and satisfies the barycenter inequality
  `∑ i, ⟨Q, F_i⟩ ≤ 0`;
* **threshold ranks and the exterior value**: ranks are nonnegative (Lemma 9.1); for Vandermonde
  matrices at distinct parameters, whose columns span, the recovery formula
  `S(θ) - λ(C) = ∫_{t > 0} K₊(t) dt + ∫_{t < 0} K₋(t) dt` with nonnegative losses
  `K₊ = ∑ i, p_i(t) - r_t` and `K₋ = d/2 - r_t` decreasing away from zero, where
  `p_i(t) = σ(θ_i - t)`; a basis of `d/2` columns supplying `∑_{i ∈ B} p_i(t)`; Lemma 9.4, giving
  for every insertion order and every finite set of thresholds one Vandermonde matrix, at distinct
  parameters, with `r_t ≥ E min(d/2, V_t) - 1`;
* **the characteristic-two step** of [Anonymous, Lemma 12][Anonymous2026MonotoneCNF]: the weighted
  price of a Vandermonde minor table is at least its exterior value, `B_θ(T_C) ≥ λ(C)`.

The proof is the manuscript's, through the insertion argument of
[OpenAI2026HamiltonianPermanent, Section 10.3]. Insert the centered indicators in a uniformly random
order with independent grid biases. They are centered up to `O(d^{-2})`
(`Cslib.integral_centering_le`), so the insertion sum has second moment `O(d)`
(`Cslib.InsertionSpace.expect_norm_insertionSum_sq_le`). At a test threshold the loss is at most
`1 + E(± Z - d |t| / (2M))₊ ≤ 1 + M ‖Z‖² / (2 d |t|)`
(`MeasureTheory.integral_max_sub_zero_le`). Dyadic integration
(`Fintype.expect_intervalIntegral_zero_two_mul_le`) bounds the expected losses on `[0, 2M]`, and the
exponential tails beyond `2M` add `2 d e^{-M}`, so the expected deficit is `O(M log d)`.
Markov's inequality and reindexing the biases by the insertion order finish the proof.

## Main definitions

* `Cslib.Circuits.thresholdCenter`, `Cslib.Circuits.FlagSources`.

## Main results

* `Cslib.Circuits.biasBound_of_flagSources`: the one-bias-per-site bound from the flag sources, a
  conditional step towards [Anonymous, Lemma 12][Anonymous2026MonotoneCNF].
* `Cslib.Circuits.noPortsCutBound_of_noPortsFlagSources`: the no-ports cut bound from the
  flag-level sources `Cslib.Circuits.NoPortsFlagSources`, a conditional step towards
  [Anonymous, Proposition 13][Anonymous2026MonotoneCNF].

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Lemma 12 and Proposition 13][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Sections 8–11 and
  Lemma 9.4][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Filter MeasureTheory Set
open scoped BigOperators

/-- The center `c_t = 1/2 - t / (2M)` of the indicators at threshold `t`. -/
@[expose] noncomputable def thresholdCenter (d : ℕ) (t : ℝ) : ℝ := 1 / 2 - t / (2 * biasRange d)

/-- **The flag sources** for the sites of one lamp certificate and its weighted price `price`:
the facts of [OpenAI2026HamiltonianPermanent, §§8–11] used by the one-bias-per-site lemma
[Anonymous, Lemma 12][Anonymous2026MonotoneCNF], and that lemma's own characteristic-two step
`exterior_le_price`. Their proofs are open under #8623. -/
structure FlagSources {K : Type*} [Field K] (d : ℕ)
    (price : (Fin d → ℝ) → Matrix (Fin (d / 2)) (Fin d) K → ℝ) where
  /-- The flags. -/
  Φ : Type
  [metric : MetricSpace Φ]
  /-- Insertion of flags: twice the midpoint, with the pairing of flags. -/
  S : InsertionSpace Φ
  /-- The law of a flag. -/
  law : Φ → Measure ℝ
  law_prob : ∀ F, IsProbabilityMeasure (law F)
  integrable_sq : ∀ F, Integrable (fun x => x ^ 2) (law F)
  /-- The squared norm of a flag is its second moment. -/
  dist_base_sq : ∀ F, dist F S.base ^ 2 = ∫ x, x ^ 2 ∂law F
  mean_base : ∫ x, x ∂law S.base = 0
  /-- Insertion adds means. -/
  mean_ins : ∀ F G, ∫ x, x ∂law (S.ins F G) = ∫ x, x ∂law F + ∫ x, x ∂law G
  /-- The centered indicator flag `1_{F_i > s} - c` of site `i`. -/
  ind : Fin d → ℝ → ℝ → Φ
  mean_ind : ∀ i s c, ∫ x, x ∂law (ind i s c) = Real.sigmoid (-s) - c
  dist_ind_le : ∀ i s c, 0 ≤ c → c ≤ 1 → dist (ind i s c) S.base ≤ 1
  /-- The pair law of a flag with the flag of site `i`. -/
  pairLaw : Φ → Fin d → Measure (ℝ × ℝ)
  pairLaw_prob : ∀ Q i, IsProbabilityMeasure (pairLaw Q i)
  /-- The site flags have the standard logistic law. -/
  pairLaw_logistic : ∀ Q i s,
    pairLaw Q i {z | s < z.2} = ENNReal.ofReal (Real.sigmoid (-s))
  integrable_pairLaw_sq : ∀ Q i, Integrable (fun z => z.1 ^ 2) (pairLaw Q i)
  integral_pairLaw_sq : ∀ Q i, ∫ z, z.1 ^ 2 ∂pairLaw Q i = dist Q S.base ^ 2
  /-- Pairings with indicator flags integrate in the pair law. -/
  pair_ind : ∀ Q i s c, S.pair Q (ind i s c) =
    ∫ z, z.1 * ((if s < z.2 then (1 : ℝ) else 0) - c) ∂pairLaw Q i
  /-- The sites have barycenter at the tip. -/
  barycenter : ∀ Q, ∑ i, ∫ z, z.1 * z.2 ∂pairLaw Q i ≤ 0
  /-- The threshold rank of the columns of `C` at threshold `t`. -/
  rank : (Fin d → ℝ) → Matrix (Fin (d / 2)) (Fin d) K → ℝ → ℝ
  /-- The exterior value `λ(C)`. -/
  exterior : (Fin d → ℝ) → Matrix (Fin (d / 2)) (Fin d) K → ℝ
  /-- Threshold ranks are nonnegative ([OpenAI2026HamiltonianPermanent, Lemma 9.1]). -/
  rank_nonneg : ∀ θ C t, 0 ≤ rank θ C t
  rank_le_sum : ∀ θ C t, rank θ C t ≤ ∑ i, Real.sigmoid (θ i - t)
  rank_le_half : ∀ θ C t, rank θ C t ≤ (d / 2 : ℕ)
  /-- A Vandermonde matrix at distinct parameters: any `d/2` of its columns are a basis, which
  supplies their dimensions. -/
  exists_basis : ∀ θ (v : Fin d → K), Function.Injective v → ∃ B : Finset (Fin d),
    B.card = d / 2 ∧ ∀ t, ∑ i ∈ B, Real.sigmoid (θ i - t) ≤
      rank θ (Matrix.rectVandermonde v 1 (d / 2)).transpose t
  integrableOn_plus : ∀ θ (v : Fin d → K), Function.Injective v →
    IntegrableOn
      (fun t => ∑ i, Real.sigmoid (θ i - t) -
        rank θ (Matrix.rectVandermonde v 1 (d / 2)).transpose t)
      (Ioi 0)
  integrableOn_minus : ∀ θ (v : Fin d → K), Function.Injective v →
    IntegrableOn
      (fun s => ((d / 2 : ℕ) : ℝ) -
        rank θ (Matrix.rectVandermonde v 1 (d / 2)).transpose (-s)) (Ioi 0)
  /-- The recovery formula ([OpenAI2026HamiltonianPermanent, Equation (10.1)], for the spanning
  columns of a Vandermonde matrix at distinct parameters), with the negative thresholds
  reflected. -/
  recovery : ∀ θ (v : Fin d → K), Function.Injective v →
    transportBudget θ - exterior θ (Matrix.rectVandermonde v 1 (d / 2)).transpose =
      (∫ t in Ioi 0,
        (∑ i, Real.sigmoid (θ i - t) - rank θ (Matrix.rectVandermonde v 1 (d / 2)).transpose t)) +
      ∫ s in Ioi 0, (((d / 2 : ℕ) : ℝ) - rank θ (Matrix.rectVandermonde v 1 (d / 2)).transpose (-s))
  antitoneOn_plus : ∀ θ C, AntitoneOn (fun t => ∑ i, Real.sigmoid (θ i - t) - rank θ C t) (Ici 0)
  antitoneOn_minus : ∀ θ C, AntitoneOn (fun s => ((d / 2 : ℕ) : ℝ) - rank θ C (-s)) (Ici 0)
  /-- [OpenAI2026HamiltonianPermanent, Lemma 9.4]: one Vandermonde matrix, at distinct parameters
  `v`, for finitely many thresholds. -/
  vandermonde : ∀ (π : Equiv.Perm (Fin d)) (ξ : Fin d → Fin (d ^ 2)) (T : Finset ℝ),
    ∃ v : Fin d → K, Function.Injective v ∧
      ∀ t ∈ T, (∫ z, min ((d / 2 : ℕ) : ℝ) (z + d * thresholdCenter d t) ∂law
        (S.insertionSum (fun i ℓ => ind i (t - midpointGrid (d ^ 2) (biasRange d) ℓ)
          (thresholdCenter d t)) π ξ d)) - 1 ≤
        rank (biasOf d (ξ ∘ π.symm)) (Matrix.rectVandermonde v 1 (d / 2)).transpose t
  /-- The weighted price is at least the exterior value, for a Vandermonde matrix at distinct
  parameters: the characteristic-two step of [Anonymous, Lemma 12][Anonymous2026MonotoneCNF]
  (`Ω_h(C) = T_C^{⊗h}` and the weighted price rule), not a result of
  [OpenAI2026HamiltonianPermanent]. -/
  exterior_le_price : ∀ θ (v : Fin d → K), Function.Injective v →
    exterior θ (Matrix.rectVandermonde v 1 (d / 2)).transpose ≤
      price θ (Matrix.rectVandermonde v 1 (d / 2)).transpose

attribute [instance] FlagSources.metric

namespace FlagSources

variable {K : Type*} [Field K] {d : ℕ}
  {price : (Fin d → ℝ) → Matrix (Fin (d / 2)) (Fin d) K → ℝ} (F : FlagSources d price)

/-- The mean of an insertion sum is the sum of the means of the inserted flags. -/
private theorem mean_insertionSum {G : Type*} (X : Fin d → G → F.Φ) (π : Equiv.Perm (Fin d))
    (ξ : Fin d → G) : ∀ m ≤ d, ∫ x, x ∂F.law (F.S.insertionSum X π ξ m) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d => (j : ℕ) < m), ∫ x, x ∂F.law (X (π j) (ξ j)) := by
  intro m
  induction m with
  | zero => intro _; simp [F.mean_base]
  | succ m ih =>
    intro hm
    have hmd : m < d := hm
    rw [show m + 1 = ((⟨m, hmd⟩ : Fin d) : ℕ) + 1 from rfl, InsertionSpace.insertionSum_succ,
      F.mean_ins, ih hmd.le]
    have : Finset.univ.filter (fun j : Fin d => (j : ℕ) < (⟨m, hmd⟩ : Fin d) + 1) =
        insert ⟨m, hmd⟩ (Finset.univ.filter fun j : Fin d => (j : ℕ) < m) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [this, Finset.sum_insert (by simp)]
    ring

/-! ### The loss at a test threshold -/

/-- `x ↦ x` is integrable for a law with a second moment. -/
private theorem integrable_id_of_sq {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h : Integrable (fun x => x ^ 2) ρ) : Integrable (fun x : ℝ => x) ρ :=
  Integrable.mono' (g := fun x : ℝ => x ^ 2 + 1) (h.add (integrable_const 1))
    measurable_id.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      change |x| ≤ x ^ 2 + 1
      nlinarith [abs_nonneg x, sq_abs x, sq_nonneg (|x| - 1)])

/-- A truncation `min k (z + a)` of an integrable variable is integrable. -/
private theorem integrable_min_add {ρ : Measure ℝ} [IsFiniteMeasure ρ] {k a : ℝ}
    (hid : Integrable (fun x : ℝ => x) ρ) :
    Integrable (fun z => min k (z + a)) ρ :=
  Integrable.mono' (g := fun z : ℝ => |z| + |a| + |k|)
    ((hid.abs.add (integrable_const _)).add (integrable_const _))
    (by fun_prop) (Filter.Eventually.of_forall fun z => by
      change |min k (z + a)| ≤ |z| + |a| + |k|
      rcases le_total k (z + a) with h | h
      · rw [min_eq_left h]; linarith [abs_nonneg z, abs_nonneg a]
      · rw [min_eq_right h]; linarith [abs_add_le z a, abs_nonneg k])

/-- **The loss above a positive threshold.** If the uncentered sum `Z + a` has mean `P`, the rank
is at least `E min(k, Z + a) - 1`, and `k - a = v > 0`, then `P - r ≤ 1 + E Z² / (4 v)`. -/
private theorem sub_le_of_min_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x => x ^ 2) ρ) {k a v r P : ℝ} (hv : 0 < v)
    (hmean : ∫ x, x ∂ρ = P - a) (hka : k - a = v) (hr : (∫ z, min k (z + a) ∂ρ) - 1 ≤ r) :
    P - r ≤ 1 + (∫ x, x ^ 2 ∂ρ) / (4 * v) := by
  have hid := integrable_id_of_sq hint
  have hmin := integrable_min_add (k := k) (a := a) hid
  have hP : P = ∫ z, (z + a) ∂ρ := by
    rw [integral_add hid (integrable_const a), hmean, integral_const, probReal_univ,
      one_smul]; ring
  have hpt : (fun z => (z + a) - min k (z + a)) = fun z => max (z - v) 0 := by
    funext z
    rcases le_total k (z + a) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; linarith
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have hdiff : P - ∫ z, min k (z + a) ∂ρ = ∫ z, max (z - v) 0 ∂ρ := by
    have hsub : ∫ z, ((z + a) - min k (z + a)) ∂ρ =
        ∫ z, (z + a) ∂ρ - ∫ z, min k (z + a) ∂ρ :=
      integral_sub (hid.add (integrable_const a)) hmin
    rw [hpt] at hsub
    rw [hP, hsub]
  have hbound := integral_max_sub_zero_le (Z := fun x : ℝ => x) hint hv
  linarith

/-- **The loss below a negative threshold.** If the uncentered sum `Z + a` has rank at least
`E min(k, Z + a) - 1` and `a - k = v > 0`, then `k - r ≤ 1 + E Z² / (4 v)`. -/
private theorem sub_le_of_min_le' {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x => x ^ 2) ρ) {k a v r : ℝ} (hv : 0 < v) (hka : a - k = v)
    (hr : (∫ z, min k (z + a) ∂ρ) - 1 ≤ r) :
    k - r ≤ 1 + (∫ x, x ^ 2 ∂ρ) / (4 * v) := by
  have hid := integrable_id_of_sq hint
  have hmin := integrable_min_add (k := k) (a := a) hid
  have hpt : (fun z => k - min k (z + a)) = fun z => max (-z - v) 0 := by
    funext z
    rcases le_total k (z + a) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; linarith
  have hdiff : k - ∫ z, min k (z + a) ∂ρ = ∫ z, max (-z - v) 0 ∂ρ := by
    rw [← hpt, integral_sub (integrable_const k) hmin, integral_const, probReal_univ,
      one_smul]
  have hint' : Integrable (fun x : ℝ => (-x) ^ 2) ρ := by simpa only [neg_sq] using hint
  have hbound := integral_max_sub_zero_le (Z := fun x : ℝ => -x) hint' hv
  simp only [neg_sq] at hbound
  linarith

/-- The range `M = 100 log (2 d)` of the biases is positive. -/
private theorem biasRange_pos {d : ℕ} (hd0 : 0 < d) : 0 < biasRange d := by
  unfold biasRange
  have : (1 : ℝ) < 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    linarith
  have := Real.log_pos this
  positivity

/-- The centering error `√(1/n² + 864 e^{-M/8} / M²)` for `n = d²` biases on `[-M, M]`. -/
private noncomputable def centeringError (d : ℕ) : ℝ :=
  √(1 / ((d ^ 2 : ℕ) : ℝ) ^ 2 + 864 * Real.exp (-biasRange d / 8) / biasRange d ^ 2)

/-- The centered indicators inserted at threshold `t`. -/
private noncomputable def thresholdFlags (t : ℝ) (i : Fin d) (ℓ : Fin (d ^ 2)) : F.Φ :=
  F.ind i (t - midpointGrid (d ^ 2) (biasRange d) ℓ) (thresholdCenter d t)

/-- **The second moment at a threshold.** For `|t| ≤ M/2` and centering error at most `1/d`, the
insertion sum of the centered indicators in a uniformly random order with independent
grid biases has expected squared norm at most `11 d`. -/
private theorem expect_dist_insertionSum_sq_le (hd : 2 ≤ d) {t : ℝ}
    (ht : |t| ≤ biasRange d / 2) (hε : centeringError d ≤ 1 / d) :
    𝔼 π, 𝔼 ξ, dist (F.S.insertionSum (F.thresholdFlags t) π ξ d) F.S.base ^ 2 ≤ 11 * d := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero (d ^ 2) := ⟨by positivity⟩
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hM := biasRange_pos (d := d) (by omega)
  set M := biasRange d
  have hc0 : 0 ≤ thresholdCenter d t := by
    unfold thresholdCenter
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith [le_abs_self t]
  have hc1 : thresholdCenter d t ≤ 1 := by
    unfold thresholdCenter
    have : -(t / (2 * M)) ≤ 1 / 2 := by
      rw [neg_le, le_div_iff₀ (by positivity)]; linarith [neg_abs_le t]
    linarith
  have hX (i : Fin d) (ℓ : Fin (d ^ 2)) : dist (F.thresholdFlags t i ℓ) F.S.base ≤ 1 :=
    F.dist_ind_le _ _ _ hc0 hc1
  have hcenter (Q : F.Φ) : 𝔼 i, 𝔼 ℓ, F.S.pair Q (F.thresholdFlags t i ℓ) ≤
      centeringError d * dist Q F.S.base := by
    have := F.pairLaw_prob Q
    have hcen := integral_centering_le (ι := Fin d) (n := d ^ 2) (by positivity) hM ht
      (F.pairLaw Q) (F.pairLaw_logistic Q) dist_nonneg (F.integrable_pairLaw_sq Q)
      (F.integral_pairLaw_sq Q) (F.barycenter Q)
    simp only [thresholdFlags, F.pair_ind, thresholdCenter]
    exact hcen
  have h := InsertionSpace.expect_norm_insertionSum_sq_le (S := F.S) hX
    (Real.sqrt_nonneg _) hcenter
  change _ ≤ (√(5 * (d : ℝ)) + centeringError d * d) ^ 2 at h
  refine h.trans ?_
  have hεd : centeringError d * d ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hε (by positivity : (0 : ℝ) ≤ d)
    rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
  have hs : √(5 * (d : ℝ)) ^ 2 = 5 * d := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √(5 * (d : ℝ)) := Real.sqrt_nonneg _
  have hε0 : 0 ≤ centeringError d * d := by unfold centeringError; positivity
  have h1 := mul_le_mul_of_nonneg_left hεd hs0
  have h2 : (centeringError d * d) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (√(5 * (d : ℝ)) - 1)]

/-- The mean of the insertion sum at threshold `t` is `∑ i, p_i(t) - d c_t`. -/
private theorem mean_insertionSum_thresholdFlags (π : Equiv.Perm (Fin d)) (ξ : Fin d → Fin (d ^ 2))
    (t : ℝ) : ∫ x, x ∂F.law (F.S.insertionSum (F.thresholdFlags t) π ξ d) =
      ∑ i, Real.sigmoid (biasOf d (ξ ∘ π.symm) i - t) - d * thresholdCenter d t := by
  rw [F.mean_insertionSum _ π ξ d le_rfl]
  have hfilter : Finset.univ.filter (fun j : Fin d => (j : ℕ) < d) = Finset.univ := by
    ext j; simp
  rw [hfilter]
  simp only [thresholdFlags, F.mean_ind, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [← Equiv.sum_comp π.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [biasOf, Function.comp_apply]
  ring_nf

/-- `d / 2` as a real number for even `d`. -/
private theorem cast_half {d : ℕ} (hd : Even d) : ((d / 2 : ℕ) : ℝ) = d / 2 := by
  obtain ⟨k, rfl⟩ := hd
  rw [show (k + k) / 2 = k by omega]; push_cast; ring

/-- **The loss above a positive test threshold**: `K₊(t) ≤ 1 + M ‖Z_t‖² / (2 d t)`. -/
private theorem plus_loss_le (hd : Even d) (hd0 : 0 < d) (π : Equiv.Perm (Fin d))
    (ξ : Fin d → Fin (d ^ 2)) {C : Matrix (Fin (d / 2)) (Fin d) K} {t : ℝ} (ht : 0 < t)
    (hC : (∫ z, min ((d / 2 : ℕ) : ℝ) (z + d * thresholdCenter d t) ∂F.law
      (F.S.insertionSum (F.thresholdFlags t) π ξ d)) - 1 ≤ F.rank (biasOf d (ξ ∘ π.symm)) C t) :
    ∑ i, Real.sigmoid (biasOf d (ξ ∘ π.symm) i - t) - F.rank (biasOf d (ξ ∘ π.symm)) C t ≤
      1 + biasRange d * dist (F.S.insertionSum (F.thresholdFlags t) π ξ d) F.S.base ^ 2 /
        (2 * d * t) := by
  have hM := biasRange_pos hd0
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  set Z := F.S.insertionSum (F.thresholdFlags t) π ξ d
  have := F.law_prob Z
  have hv : 0 < d * t / (2 * biasRange d) := by positivity
  have hka : ((d / 2 : ℕ) : ℝ) - d * thresholdCenter d t = d * t / (2 * biasRange d) := by
    rw [cast_half hd, thresholdCenter]; ring
  have h := sub_le_of_min_le (F.integrable_sq Z) hv (F.mean_insertionSum_thresholdFlags π ξ t)
    hka hC
  rw [← F.dist_base_sq Z] at h
  convert h using 2
  field_simp
  ring

/-- **The loss below a negative test threshold**: `K₋(-s) ≤ 1 + M ‖Z_{-s}‖² / (2 d s)`. -/
private theorem minus_loss_le (hd : Even d) (hd0 : 0 < d) (π : Equiv.Perm (Fin d))
    (ξ : Fin d → Fin (d ^ 2)) {C : Matrix (Fin (d / 2)) (Fin d) K} {s : ℝ} (hs : 0 < s)
    (hC : (∫ z, min ((d / 2 : ℕ) : ℝ) (z + d * thresholdCenter d (-s)) ∂F.law
      (F.S.insertionSum (F.thresholdFlags (-s)) π ξ d)) - 1 ≤
        F.rank (biasOf d (ξ ∘ π.symm)) C (-s)) :
    ((d / 2 : ℕ) : ℝ) - F.rank (biasOf d (ξ ∘ π.symm)) C (-s) ≤
      1 + biasRange d * dist (F.S.insertionSum (F.thresholdFlags (-s)) π ξ d) F.S.base ^ 2 /
        (2 * d * s) := by
  have hM := biasRange_pos hd0
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  set Z := F.S.insertionSum (F.thresholdFlags (-s)) π ξ d
  have := F.law_prob Z
  have hv : 0 < d * s / (2 * biasRange d) := by positivity
  have hka : d * thresholdCenter d (-s) - ((d / 2 : ℕ) : ℝ) = d * s / (2 * biasRange d) := by
    rw [cast_half hd, thresholdCenter]; ring
  have h := sub_le_of_min_le' (F.integrable_sq Z) hv hka hC
  rw [← F.dist_base_sq Z] at h
  convert h using 2
  field_simp
  ring

/-- A tail of the losses on one side: `∫_{2M}^∞ K ≤ d e^{-M}` when `K ≤ d e^{M - t}`. -/
private theorem setIntegral_Ioi_le {K' : ℝ → ℝ} {M : ℝ} (hK : IntegrableOn K' (Ioi 0))
    (hM : 0 ≤ M) (hbound : ∀ t, 2 * M < t → K' t ≤ d * Real.exp (M - t)) :
    ∫ t in Ioi 0, K' t ≤ (∫ t in (0)..(2 * M), K' t) + d * Real.exp (-M) := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 (2 * M) ∪ Ioi (2 * M) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hK.mono_set (by rw [hunion]; exact Set.subset_union_left))
    (hK.mono_set (by rw [hunion]; exact Set.subset_union_right)),
    ← intervalIntegral.integral_of_le (by linarith)]
  gcongr
  have hg : IntegrableOn (fun t => d * Real.exp (M - t)) (Ioi (2 * M)) := by
    have h0 : IntegrableOn (fun t => d * Real.exp M * Real.exp (-t)) (Ioi (2 * M)) :=
      Integrable.const_mul (integrableOn_exp_neg_Ioi (2 * M)) (d * Real.exp M)
    refine IntegrableOn.congr_fun h0 (fun t _ => ?_) measurableSet_Ioi
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  calc ∫ t in Ioi (2 * M), K' t ≤ ∫ t in Ioi (2 * M), d * Real.exp (M - t) :=
        setIntegral_mono_on (hK.mono_set (Set.Ioi_subset_Ioi (by linarith))) hg
          measurableSet_Ioi fun t ht => hbound t ht
    _ = d * Real.exp M * ∫ t in Ioi (2 * M), Real.exp (-t) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ = d * Real.exp (-M) := by
        rw [integral_exp_neg_Ioi, mul_assoc, ← Real.exp_add]; ring_nf

/-- The loss above `0` is at most `d e^{M - t}`. -/
private theorem plus_le_exp (θ : Fin d → ℝ) (C : Matrix (Fin (d / 2)) (Fin d) K) {M : ℝ}
    (hθ : ∀ i, |θ i| ≤ M) (t : ℝ) :
    ∑ i, Real.sigmoid (θ i - t) - F.rank θ C t ≤ d * Real.exp (M - t) := by
  have hr := F.rank_nonneg θ C t
  have : ∑ i, Real.sigmoid (θ i - t) ≤ ∑ _i : Fin d, Real.exp (M - t) :=
    Finset.sum_le_sum fun i _ => (Real.sigmoid_le_exp _).trans
      (Real.exp_le_exp.mpr (by linarith [le_abs_self (θ i), hθ i]))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

/-- The loss below `0` is at most `d e^{M - s}`. -/
private theorem minus_le_exp (θ : Fin d → ℝ) {v : Fin d → K} (hv : Function.Injective v) {M : ℝ}
    (hθ : ∀ i, |θ i| ≤ M) (s : ℝ) :
    ((d / 2 : ℕ) : ℝ) - F.rank θ (Matrix.rectVandermonde v 1 (d / 2)).transpose (-s) ≤
      d * Real.exp (M - s) := by
  obtain ⟨B, hBc, hB⟩ := F.exists_basis θ v hv
  have hr := hB (-s)
  have hk : (((d / 2 : ℕ) : ℝ)) = ∑ _i ∈ B, (1 : ℝ) := by simp [hBc]
  have : ((d / 2 : ℕ) : ℝ) - ∑ i ∈ B, Real.sigmoid (θ i - -s) ≤
      ∑ _i ∈ B, Real.exp (M - s) := by
    rw [hk, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.sigmoid_neg]
    refine (Real.sigmoid_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    linarith [neg_abs_le (θ i), hθ i]
  have hBd : (B.card : ℝ) ≤ d := by
    have := Finset.card_le_univ B; simp only [Fintype.card_fin] at this; exact_mod_cast this
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  have he : 0 ≤ Real.exp (M - s) := (Real.exp_pos _).le
  have hBe := mul_le_mul_of_nonneg_right hBd he
  generalize ((d / 2 : ℕ) : ℝ) = k at this ⊢
  linarith only [hr, this, hBe]

/-- **The deficit** is at most the losses on `[0, 2M]` on both sides plus `2 d e^{-M}`. -/
private theorem deficit_le (θ : Fin d → ℝ) {v : Fin d → K} (hv : Function.Injective v) {M : ℝ}
    (hM : 0 ≤ M) (hθ : ∀ i, |θ i| ≤ M) :
    transportBudget θ - F.exterior θ (Matrix.rectVandermonde v 1 (d / 2)).transpose ≤
      (∫ t in (0)..(2 * M),
          (∑ i, Real.sigmoid (θ i - t) -
            F.rank θ (Matrix.rectVandermonde v 1 (d / 2)).transpose t)) +
        (∫ s in (0)..(2 * M),
          (((d / 2 : ℕ) : ℝ) - F.rank θ (Matrix.rectVandermonde v 1 (d / 2)).transpose (-s))) +
          2 * d * Real.exp (-M) := by
  rw [F.recovery θ v hv]
  have h1 := setIntegral_Ioi_le (d := d) (F.integrableOn_plus θ v hv) hM fun t _ =>
    F.plus_le_exp θ (Matrix.rectVandermonde v 1 (d / 2)).transpose hθ t
  have h2 := setIntegral_Ioi_le (d := d) (F.integrableOn_minus θ v hv) hM fun s _ =>
    F.minus_le_exp θ hv hθ s
  beta_reduce at h1 h2
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring


end FlagSources

/-! ### Reindexing the biases by the insertion order -/

open scoped Classical in
/-- Assigning the biases of the positions to the sites through a uniform permutation gives
uniform biases: `#{(π, ξ) | P (ξ ∘ π⁻¹)} = d! #{θ | P θ}`. -/
private theorem card_filter_comp_symm {d n : ℕ} (P : (Fin d → Fin n) → Prop) :
    (#{ω : Equiv.Perm (Fin d) × (Fin d → Fin n) | P (ω.2 ∘ ω.1.symm)} : ℝ) =
      Fintype.card (Equiv.Perm (Fin d)) * #{θ : Fin d → Fin n | P θ} := by
  have h (π : Equiv.Perm (Fin d)) : ∑ ξ : Fin d → Fin n, (if P (ξ ∘ π.symm) then 1 else 0 : ℕ) =
      ∑ θ : Fin d → Fin n, if P θ then 1 else 0 :=
    Equiv.sum_comp (Equiv.arrowCongr π (Equiv.refl _)) (fun θ => if P θ then 1 else 0)
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  push_cast; ring

/-! ### Constants -/

/-- `log (2 d) ≥ 1` for `d ≥ 2`. -/
private theorem one_le_log_two_mul {d : ℕ} (hd : 2 ≤ d) : 1 ≤ Real.log (2 * d) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- The centering error is at most `1/d` for `d ≥ 432`. -/
private theorem centeringError_le {d : ℕ} (hd : 432 ≤ d) :
    FlagSources.centeringError d ≤ 1 / d := by
  have hd' : (432 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hm := one_le_log_two_mul (d := d) (by omega)
  set m := Real.log (2 * d)
  have hM : biasRange d = 100 * m := rfl
  -- `e^{-M/8} ≤ (2d)^{-3}`.
  have hexp : Real.exp (-biasRange d / 8) ≤ 1 / (8 * (d : ℝ) ^ 3) := by
    have h1 : Real.exp (-biasRange d / 8) ≤ Real.exp (-(3 * m)) :=
      Real.exp_le_exp.mpr (by rw [hM]; linarith)
    have h2 : Real.exp (-(3 * m)) = 1 / (8 * (d : ℝ) ^ 3) := by
      rw [Real.exp_neg, show 3 * m = m * 3 by ring, Real.exp_mul, Real.exp_log (by positivity)]
      rw [show ((2 * (d : ℝ)) ^ (3 : ℝ)) = (2 * d) ^ (3 : ℕ) by norm_cast]
      field_simp; ring
    linarith
  have hM1 : 1 ≤ biasRange d ^ 2 := by rw [hM]; nlinarith
  have h1 : 864 * Real.exp (-biasRange d / 8) / biasRange d ^ 2 ≤ 108 / (d : ℝ) ^ 3 := by
    have h1a : 864 * Real.exp (-biasRange d / 8) / biasRange d ^ 2 ≤
        864 * Real.exp (-biasRange d / 8) := div_le_self (by positivity) hM1
    have h1b : 864 * Real.exp (-biasRange d / 8) ≤ 864 * (1 / (8 * (d : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_left hexp (by norm_num)
    have h1c : 864 * (1 / (8 * (d : ℝ) ^ 3)) = 108 / (d : ℝ) ^ 3 := by field_simp; norm_num
    linarith
  have h2 : 108 / (d : ℝ) ^ 3 ≤ 1 / (2 * (d : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3 : 1 / (((d ^ 2 : ℕ) : ℝ)) ^ 2 ≤ 1 / (2 * (d : ℝ) ^ 2) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (2 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) (by linarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 2)]
  have hsum : 1 / (((d ^ 2 : ℕ) : ℝ)) ^ 2 + 864 * Real.exp (-biasRange d / 8) /
      biasRange d ^ 2 ≤ (1 / (d : ℝ)) ^ 2 := by
    have : (1 / (d : ℝ)) ^ 2 = 1 / (2 * (d : ℝ) ^ 2) + 1 / (2 * (d : ℝ) ^ 2) := by
      field_simp; ring
    linarith
  calc FlagSources.centeringError d ≤ √((1 / (d : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 1 / d := Real.sqrt_sq (by positivity)

/-- The expected deficit, times four, is at most `300 M log d` for `d ≥ 4`. -/
private theorem deficit_const_le {d : ℕ} (hd : 4 ≤ d) :
    4 * (2 * (biasRange d * (3 + 6 * (Nat.clog 2 d + 2))) + 2 * d * Real.exp (-biasRange d)) ≤
      300 * biasRange d * Real.log d := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hm := one_le_log_two_mul (d := d) (by omega)
  have hM : biasRange d = 100 * Real.log (2 * d) := rfl
  have hM0 : 100 ≤ biasRange d := by rw [hM]; linarith
  have hlog2 := Real.log_two_gt_d9
  have hlogd : 1.38 ≤ Real.log d := by
    have h4 : Real.log 4 ≤ Real.log d := Real.log_le_log (by norm_num) hd'
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  -- `J ≤ log d / log 2 + 1`.
  set J := Nat.clog 2 d
  have hJ : (J : ℝ) ≤ Real.log d / Real.log 2 + 1 := by
    have h1 := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < d)
    have h2 : ((2 : ℝ)) ^ (J - 1) < d := by exact_mod_cast h1
    have h3 : (J - 1 : ℕ) * Real.log 2 < Real.log d := by
      rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) h2
    have hJ1 : (J : ℝ) - 1 ≤ ((J - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos J with h | h
      · rw [h]; norm_num
      · rw [Nat.cast_sub h]; norm_num
    have : ((J - 1 : ℕ) : ℝ) < Real.log d / Real.log 2 := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  -- `d e^{-M} ≤ 1/2`.
  have hexp : (d : ℝ) * Real.exp (-biasRange d) ≤ 1 / 2 := by
    have h1 : Real.exp (-biasRange d) ≤ Real.exp (-Real.log (2 * d)) :=
      Real.exp_le_exp.mpr (by rw [hM]; linarith)
    rw [Real.exp_neg (Real.log (2 * (d : ℝ))), Real.exp_log (by positivity)] at h1
    calc (d : ℝ) * Real.exp (-biasRange d) ≤ (d : ℝ) * (2 * (d : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left h1 hdpos.le
      _ = 1 / 2 := by field_simp
  have hJ' : (J : ℝ) ≤ 1.45 * Real.log d + 1 := by
    have : Real.log d / Real.log 2 ≤ 1.45 * Real.log d := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hML : 0 ≤ biasRange d * Real.log d := by positivity
  nlinarith

/-! ### The one-bias-per-site bound -/

open scoped Classical in
/-- **One random bias per site from the flag sources.** This is not
[Anonymous, Lemma 12][Anonymous2026MonotoneCNF]: it takes as hypotheses
(`Cslib.Circuits.FlagSources`) the facts of [OpenAI2026HamiltonianPermanent, §§8–11] that the
lemma's proof uses and the lemma's own characteristic-two step `B_θ(T_C) ≥ λ(C)`, whose proofs
remain open under #8623. From them it proves, by the lemma's argument, the variant with `d²` grid
points and a bound in probability: for every large even `d`, the one-bias-per-site bound with
`B = 300`. -/
theorem biasBound_of_flagSources {K : Type*} [Field K] {d : ℕ} (hd : 432 ≤ d) (heven : Even d)
    {price : (Fin d → ℝ) → Matrix (Fin (d / 2)) (Fin d) K → ℝ} (F : FlagSources d price) :
    BiasBound d 300 price := by
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨hd0.ne'⟩
  have : NeZero (d ^ 2) := ⟨by positivity⟩
  have hd' : (432 : ℝ) ≤ d := by exact_mod_cast hd
  have hm := one_le_log_two_mul (d := d) (by omega)
  set M := biasRange d with hMdef
  have hM : M = 100 * Real.log (2 * d) := rfl
  have hMpos : 0 < M := FlagSources.biasRange_pos hd0
  have hM0 : 0 ≤ M := hMpos.le
  have hd0' : (0 : ℝ) < d := by positivity
  set J := Nat.clog 2 d with hJdef
  have hJ1 : 1 ≤ J := Nat.clog_pos one_lt_two (by omega)
  have hdJ : (d : ℝ) ≤ 2 ^ J := by exact_mod_cast Nat.le_pow_clog one_lt_two d
  -- The test thresholds `± M / 2^j`.
  let T : Finset ℝ := ((Finset.Icc 1 J).image fun j => M / 2 ^ j) ∪
    ((Finset.Icc 1 J).image fun j => -(M / 2 ^ j))
  have hTp (j : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J) : M / 2 ^ j ∈ T :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, hjJ⟩, rfl⟩)
  have hTm (j : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J) : -(M / 2 ^ j) ∈ T :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, hjJ⟩, rfl⟩)
  have htest_le (j : ℕ) (hj : 1 ≤ j) : M / 2 ^ j ≤ M / 2 :=
    div_le_div_of_nonneg_left hM0 (by norm_num)
      (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
  have htest_pos (j : ℕ) : 0 < M / 2 ^ j := by positivity
  -- The choices for each insertion order and biases.
  let Ω := Equiv.Perm (Fin d) × (Fin d → Fin (d ^ 2))
  choose v hv hC using fun ω : Ω => F.vandermonde ω.1 ω.2 T
  let C (ω : Ω) : Matrix (Fin (d / 2)) (Fin d) K :=
    (Matrix.rectVandermonde (v ω) 1 (d / 2)).transpose
  let θ (ω : Ω) : Fin d → ℝ := biasOf d (ω.2 ∘ ω.1.symm)
  have hθ (ω : Ω) (i : Fin d) : |θ ω i| ≤ M := abs_midpointGrid_le hM0 _
  let Kp (ω : Ω) (t : ℝ) : ℝ := ∑ i, Real.sigmoid (θ ω i - t) - F.rank (θ ω) (C ω) t
  let Km (ω : Ω) (s : ℝ) : ℝ := ((d / 2 : ℕ) : ℝ) - F.rank (θ ω) (C ω) (-s)
  let D (ω : Ω) : ℝ := transportBudget (θ ω) - F.exterior (θ ω) (C ω)
  -- The deficit.
  have hD (ω : Ω) : D ω ≤ (∫ t in (0)..(2 * M), Kp ω t) + (∫ s in (0)..(2 * M), Km ω s) +
      2 * d * Real.exp (-M) := F.deficit_le (θ ω) (hv ω) hM0 (hθ ω)
  have hDnn (ω : Ω) : 0 ≤ D ω := by
    change 0 ≤ transportBudget (θ ω) - F.exterior (θ ω) (C ω)
    rw [F.recovery (θ ω) (v ω) (hv ω)]
    refine add_nonneg (setIntegral_nonneg measurableSet_Ioi fun t _ => ?_)
      (setIntegral_nonneg measurableSet_Ioi fun t _ => ?_)
    · linarith [F.rank_le_sum (θ ω) (C ω) t]
    · linarith [F.rank_le_half (θ ω) (C ω) (-t)]
  -- The second moments at the test thresholds.
  have hZ (t : ℝ) (ht : |t| ≤ M / 2) : 𝔼 ω : Ω,
      dist (F.S.insertionSum (F.thresholdFlags t) ω.1 ω.2 d) F.S.base ^ 2 ≤ 11 * d := by
    rw [Fintype.expect_prod_type]
    exact F.expect_dist_insertionSum_sq_le (by omega) ht (centeringError_le hd)
  -- The expected losses at the tests.
  have hloss (j : ℕ) (hj : 1 ≤ j) (Lj : Ω → ℝ) (Zt : Ω → F.Φ)
      (hL : ∀ ω, Lj ω ≤ 1 + M * dist (Zt ω) F.S.base ^ 2 / (2 * d * (M / 2 ^ j)))
      (hZt : 𝔼 ω, dist (Zt ω) F.S.base ^ 2 ≤ 11 * d) :
      𝔼 ω, Lj ω ≤ 1 + 6 * 2 ^ j := by
    have hpos : 0 < 2 * (d : ℝ) * (M / 2 ^ j) := by positivity
    calc 𝔼 ω, Lj ω ≤ 𝔼 ω : Ω, (1 + M / (2 * d * (M / 2 ^ j)) * dist (Zt ω) F.S.base ^ 2) :=
          expect_le_expect fun ω _ => (hL ω).trans_eq (by ring)
      _ = 1 + M / (2 * d * (M / 2 ^ j)) * 𝔼 ω, dist (Zt ω) F.S.base ^ 2 := by
          rw [expect_add_distrib, Fintype.expect_const, mul_expect]
      _ ≤ 1 + M / (2 * d * (M / 2 ^ j)) * (11 * d) := by gcongr
      _ = 1 + 11 / 2 * 2 ^ j := by field_simp
      _ ≤ 1 + 6 * 2 ^ j := by have : (0 : ℝ) < 2 ^ j := by positivity
                              linarith
  have htestp (j : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J) : 𝔼 ω, Kp ω (M / 2 ^ j) ≤ 1 + 6 * 2 ^ j :=
    hloss j hj _ (fun ω => F.S.insertionSum (F.thresholdFlags (M / 2 ^ j)) ω.1 ω.2 d)
      (fun ω => F.plus_loss_le heven hd0 ω.1 ω.2 (htest_pos j) (hC ω _ (hTp j hj hjJ)))
      (hZ _ (by rw [abs_of_pos (htest_pos j)]; exact htest_le j hj))
  have htestm (j : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J) : 𝔼 ω, Km ω (M / 2 ^ j) ≤ 1 + 6 * 2 ^ j :=
    hloss j hj _ (fun ω => F.S.insertionSum (F.thresholdFlags (-(M / 2 ^ j))) ω.1 ω.2 d)
      (fun ω => F.minus_loss_le heven hd0 ω.1 ω.2 (htest_pos j) (hC ω _ (hTm j hj hjJ)))
      (hZ _ (by rw [abs_neg, abs_of_pos (htest_pos j)]; exact htest_le j hj))
  -- The losses at zero.
  have h0p : 𝔼 ω, Kp ω 0 ≤ 1 * 2 ^ J := by
    refine expect_le univ_nonempty fun ω _ => ?_
    have h1 := F.rank_nonneg (θ ω) (C ω) 0
    have h2 : ∑ i, Real.sigmoid (θ ω i - 0) ≤ ∑ _i : Fin d, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => Real.sigmoid_le_one _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    change ∑ i, Real.sigmoid (θ ω i - 0) - F.rank (θ ω) (C ω) 0 ≤ 1 * 2 ^ J
    linarith
  have h0m : 𝔼 ω, Km ω 0 ≤ 1 * 2 ^ J := by
    refine expect_le univ_nonempty fun ω _ => ?_
    have h1 := F.rank_nonneg (θ ω) (C ω) (-0)
    have h2 : ((d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.div_le_self d 2
    change ((d / 2 : ℕ) : ℝ) - F.rank (θ ω) (C ω) (-0) ≤ 1 * 2 ^ J
    generalize ((d / 2 : ℕ) : ℝ) = k at h2 ⊢
    linarith
  -- Dyadic integration on both sides.
  have hIp := Fintype.expect_intervalIntegral_zero_two_mul_le (K := Kp) (a := 1) (b := 6)
    (c := 1) hM0 zero_le_one hJ1 (fun ω => F.antitoneOn_plus (θ ω) (C ω)) h0p htestp
  have hIm := Fintype.expect_intervalIntegral_zero_two_mul_le (K := Km) (a := 1) (b := 6)
    (c := 1) hM0 zero_le_one hJ1 (fun ω => F.antitoneOn_minus (θ ω) (C ω)) h0m htestm
  set Bnd := 2 * (M * (3 + 6 * (J + 2))) + 2 * d * Real.exp (-M) with hBnd
  have hED : 𝔼 ω, D ω ≤ Bnd := by
    calc 𝔼 ω, D ω ≤ 𝔼 ω : Ω, ((∫ t in (0)..(2 * M), Kp ω t) + (∫ s in (0)..(2 * M), Km ω s) +
          2 * d * Real.exp (-M)) := expect_le_expect fun ω _ => hD ω
      _ = (𝔼 ω : Ω, ∫ t in (0)..(2 * M), Kp ω t) + (𝔼 ω : Ω, ∫ s in (0)..(2 * M), Km ω s) +
          2 * d * Real.exp (-M) := by
          rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const]
      _ ≤ Bnd := by rw [hBnd]; linarith
  have hBpos : 0 < Bnd := by rw [hBnd]; positivity
  -- Markov's inequality.
  set N := (Fintype.card Ω : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  let bad : Finset Ω := Finset.univ.filter fun ω => 4 * Bnd < D ω
  have hbad : (bad.card : ℝ) ≤ N / 4 := by
    have hMk := Finset.card_filter_mul_le_sum (Finset.univ : Finset Ω)
      (fun ω => 4 * Bnd < D ω) D (m := 4 * Bnd) (fun ω _ => hDnn ω) (fun ω _ h => h.le)
    have hsum : ∑ ω : Ω, D ω = N * 𝔼 ω, D ω := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ← hN]; field_simp
    have : (bad.card : ℝ) * (4 * Bnd) ≤ N * Bnd := by
      calc (bad.card : ℝ) * (4 * Bnd) ≤ ∑ ω : Ω, D ω := hMk
        _ = N * 𝔼 ω, D ω := hsum
        _ ≤ N * Bnd := mul_le_mul_of_nonneg_left hED hNpos.le
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  -- Outside the bad event some Vandermonde table has price at least `S(θ) - 300 M log d`.
  let P : (Fin d → Fin (d ^ 2)) → Prop := fun θ' => ∃ v' : Fin d → K, Function.Injective v' ∧
    transportBudget (biasOf d θ') - 300 * biasRange d * Real.log d ≤
      price (biasOf d θ') (Matrix.rectVandermonde v' 1 (d / 2)).transpose
  have hgood (ω : Ω) (hω : ω ∉ bad) : P (ω.2 ∘ ω.1.symm) := by
    refine ⟨v ω, hv ω, ?_⟩
    have h1 : D ω ≤ 4 * Bnd := by
      by_contra h
      exact hω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp h⟩)
    have h2 := deficit_const_le (d := d) (by omega)
    have h3 := F.exterior_le_price (θ ω) (v ω) (hv ω)
    change transportBudget (θ ω) - 300 * M * Real.log d ≤ price (θ ω) (C ω)
    have h4 : D ω = transportBudget (θ ω) - F.exterior (θ ω) (C ω) := rfl
    rw [hBnd] at h1
    linarith
  -- Counting through the reindexing.
  have hcount : 3 / 4 * N ≤ (#{ω : Equiv.Perm (Fin d) × (Fin d → Fin (d ^ 2)) |
      P (ω.2 ∘ ω.1.symm)} : ℝ) := by
    have hsub : Finset.univ \ bad ⊆ Finset.univ.filter fun ω : Ω => P (ω.2 ∘ ω.1.symm) :=
      fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood ω (Finset.mem_sdiff.mp hω).2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at h1
    have h2 : ((Fintype.card Ω - bad.card : ℕ) : ℝ) = N - bad.card := by
      rw [Nat.cast_sub (by exact_mod_cast (Finset.card_le_univ bad))]
    have h3 : ((Fintype.card Ω - bad.card : ℕ) : ℝ) ≤
        (#{ω : Equiv.Perm (Fin d) × (Fin d → Fin (d ^ 2)) | P (ω.2 ∘ ω.1.symm)} : ℝ) := by
      exact_mod_cast h1
    linarith
  rw [card_filter_comp_symm P] at hcount
  have hNprod : N = Fintype.card (Equiv.Perm (Fin d)) * Fintype.card (Fin d → Fin (d ^ 2)) := by
    rw [hN, Fintype.card_prod]; push_cast; ring
  rw [hNprod] at hcount
  have hperm : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin d)) := by exact_mod_cast Fintype.card_pos
  change (3 / 4 : ℝ) * Fintype.card (Fin d → Fin (d ^ 2)) ≤ #{θ' : Fin d → Fin (d ^ 2) | P θ'}
  nlinarith

/-! ### The lower bound from the flag sources -/

/-- **The no-ports sources at the level of flags.** As `Cslib.Circuits.NoPortsSources`, with the
one-bias-per-site bound replaced by the flag sources of `Cslib.Circuits.FlagSources` for the sites
of each certificate. -/
structure NoPortsFlagSources (K : Type*) [Field K] where
  /-- The field is infinite. -/
  infinite : Infinite K
  /-- The lamp constant. -/
  lamp : ℝ
  lamp_pos : 0 < lamp
  /-- The radius constant. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The constant of the cost of sharing the summand index. -/
  sharing : ℝ
  sharing_nonneg : 0 ≤ sharing
  /-- The certificate and the flags of its sites, for every large `d`. -/
  exists_certificate : ∀ᶠ d : ℕ in atTop, ∀ L : ℕ, Even d →
    VandermondeCutRepresentable K d (d ⌈/⌉ 3) (d - d ⌈/⌉ 3) L →
    ∃ P : CutPricing K d L, P.Certifies lamp radius sharing ∧ Nonempty (FlagSources d P.price)

/-- The flag sources give the no-ports sources, with the one-bias-per-site bound proved by
`Cslib.Circuits.biasBound_of_flagSources`. -/
noncomputable def NoPortsFlagSources.toNoPortsSources {K : Type*} [Field K]
    (S : NoPortsFlagSources K) : NoPortsSources K where
  infinite := S.infinite
  lamp := S.lamp
  lamp_pos := S.lamp_pos
  radius := S.radius
  radius_pos := S.radius_pos
  sharing := S.sharing
  sharing_nonneg := S.sharing_nonneg
  bias := 300
  bias_nonneg := by norm_num
  exists_cutPricing := by
    filter_upwards [S.exists_certificate, eventually_ge_atTop 432] with d h hd L heven hrep
    obtain ⟨P, hcert, ⟨F⟩⟩ := h L heven hrep
    exact ⟨P, hcert, biasBound_of_flagSources hd heven F⟩

/-- **The cut bound from the flag sources.** This is not
[Anonymous, Proposition 13][Anonymous2026MonotoneCNF], which works from the results of
[OpenAI2026HamiltonianPermanent] themselves: the lamp certificate, weighted prices and flag sources
of `Cslib.Circuits.NoPortsFlagSources`, adapted from those results and taken as hypotheses whose
proofs remain open under #8623, give its bound for every list of balanced cuts writing every
Vandermonde minor table as a sum of products, for every large even `d`. -/
theorem noPortsCutBound_of_noPortsFlagSources {K : Type*} [Field K] (S : NoPortsFlagSources K) :
    NoPortsCutBound K :=
  noPortsCutBound_of_noPortsSources S.toNoPortsSources

end Cslib.Circuits
