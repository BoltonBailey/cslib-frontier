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
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.RealLog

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
    (ξ : Fin d → G) : ∀ (m : ℕ) (hm : m ≤ d),
    ∫ x, x ∂F.law (F.S.insertionSum X π ξ m) =
      ∑ j : Fin m, ∫ x, x ∂F.law (X (π ⟨j, by omega⟩) (ξ ⟨j, by omega⟩))
  | 0, _ => by simp [F.mean_base]
  | m + 1, hm => by
    rw [InsertionSpace.insertionSum_succ (k := ⟨m, hm⟩), F.mean_ins,
      mean_insertionSum X π ξ m (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc]
    rfl

/-! ### The loss at a test threshold -/

/-- The range `M = 100 log (2 d)` of the biases is positive. -/
private theorem biasRange_pos {d : ℕ} (hd0 : 0 < d) : 0 < biasRange d :=
  mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * d)))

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
  have ⟨htl, htu⟩ := abs_le.mp <| show |t / (2 * biasRange d)| ≤ 1 / 2 by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * biasRange d), div_le_iff₀ (by positivity)]
    linarith
  refine (InsertionSpace.expect_norm_insertionSum_sq_le (S := F.S) (ε := centeringError d)
    (fun _ _ => F.dist_ind_le _ _ _ (by rw [thresholdCenter]; linarith)
      (by rw [thresholdCenter]; linarith)) (Real.sqrt_nonneg _)
    fun Q => by
      have := F.pairLaw_prob Q
      simpa only [thresholdFlags, F.pair_ind, thresholdCenter, centeringError] using
        integral_centering_le (ι := Fin d) (n := d ^ 2) (by positivity) hM ht (F.pairLaw Q)
          (F.pairLaw_logistic Q) dist_nonneg (F.integrable_pairLaw_sq Q)
          (F.integral_pairLaw_sq Q) (F.barycenter Q)).trans ?_
  have hεd : centeringError d * d ≤ 1 := (le_div_iff₀ (by positivity)).mp hε
  nlinarith [(mul_nonneg (Real.sqrt_nonneg _) (by positivity) : 0 ≤ centeringError d * d),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5 * d), Real.sqrt_nonneg (5 * d),
    sq_nonneg (√(5 * (d : ℝ)) - 1)]

/-- The mean of the insertion sum at threshold `t` is `∑ i, p_i(t) - d c_t`. -/
private theorem mean_insertionSum_thresholdFlags (π : Equiv.Perm (Fin d)) (ξ : Fin d → Fin (d ^ 2))
    (t : ℝ) : ∫ x, x ∂F.law (F.S.insertionSum (F.thresholdFlags t) π ξ d) =
      ∑ i, Real.sigmoid (biasOf d (ξ ∘ π.symm) i - t) - d * thresholdCenter d t := by
  rw [F.mean_insertionSum _ π ξ d le_rfl]
  simp only [thresholdFlags, F.mean_ind, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_left_inj]
  rw [← Equiv.sum_comp π.symm]
  exact Finset.sum_congr rfl fun j _ => by simp [biasOf, neg_sub]

/-- **Expected loss at a dyadic test threshold** `± M / 2^j`: both the positive-side loss
`K₊(M / 2^j)` (`plus = true`) and the negative-side loss `K₋(M / 2^j)` (`plus = false`) have
expectation at most `1 + 6 * 2^j`. -/
private theorem expect_dyadic_loss_le (hd : 2 ≤ d) (heven : Even d)
    (hε : centeringError d ≤ 1 / d)
    (C : Equiv.Perm (Fin d) × (Fin d → Fin (d ^ 2)) → Matrix (Fin (d / 2)) (Fin d) K)
    (plus : Bool) {j : ℕ} (hj : 1 ≤ j)
    (hC : ∀ ω : Equiv.Perm (Fin d) × (Fin d → Fin (d ^ 2)),
      (∫ z, min ((d / 2 : ℕ) : ℝ)
        (z + d * thresholdCenter d (if plus then biasRange d / 2 ^ j else -(biasRange d / 2 ^ j)))
        ∂F.law (F.S.insertionSum
          (F.thresholdFlags (if plus then biasRange d / 2 ^ j else -(biasRange d / 2 ^ j)))
          ω.1 ω.2 d)) - 1 ≤
        F.rank (biasOf d (ω.2 ∘ ω.1.symm)) (C ω)
          (if plus then biasRange d / 2 ^ j else -(biasRange d / 2 ^ j))) :
    𝔼 ω : Equiv.Perm (Fin d) × (Fin d → Fin (d ^ 2)),
      ((if plus then ∑ i, Real.sigmoid (biasOf d (ω.2 ∘ ω.1.symm) i - biasRange d / 2 ^ j)
        else ((d / 2 : ℕ) : ℝ)) -
        F.rank (biasOf d (ω.2 ∘ ω.1.symm)) (C ω)
          (if plus then biasRange d / 2 ^ j else -(biasRange d / 2 ^ j))) ≤
      1 + 6 * 2 ^ j := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero (d ^ 2) := ⟨by positivity⟩
  let Ω := Equiv.Perm (Fin d) × (Fin d → Fin (d ^ 2))
  set M := biasRange d
  have hM : 0 < M := biasRange_pos (by omega)
  set s := M / 2 ^ j
  set t := if plus then s else -s
  set v := (d : ℝ) / (2 * 2 ^ j)
  have hv : 0 < v := by positivity
  have hka : ((d / 2 : ℕ) : ℝ) - d * thresholdCenter d t = if plus then v else -v := by
    cases plus <;>
      simp only [Nat.cast_div heven.two_dvd (by norm_num : (2 : ℝ) ≠ 0), thresholdCenter,
        t, s, v, Bool.false_eq_true, ↓reduceIte] <;>
      field_simp [show biasRange d ≠ 0 from hM.ne'] <;> ring
  have ht' : |t| ≤ M / 2 := (show |t| = s by
      cases plus <;> simp [t, s, abs_of_pos (by positivity : 0 < s)]).trans_le <|
    div_le_div_of_nonneg_left hM.le two_pos
      (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
  have hZ : 𝔼 ω : Ω, dist (F.S.insertionSum (F.thresholdFlags t) ω.1 ω.2 d) F.S.base ^ 2 ≤ 11 * d :=
    (Fintype.expect_prod_type _).trans_le (F.expect_dist_insertionSum_sq_le hd ht' hε)
  calc _ ≤ 𝔼 ω : Ω, (1 +
          dist (F.S.insertionSum (F.thresholdFlags t) ω.1 ω.2 d) F.S.base ^ 2 / (4 * v)) :=
        expect_le_expect fun ω _ => by
          set Z := F.S.insertionSum (F.thresholdFlags t) ω.1 ω.2 d
          have := F.law_prob Z
          have hint := F.integrable_sq Z
          have hid : Integrable (fun x : ℝ => x) (F.law Z) :=
            (hint.add (integrable_const 1)).mono' (by fun_prop) <| Eventually.of_forall fun x =>
              (by nlinarith [sq_abs x, sq_nonneg (|x| - 1)] : |x| ≤ x ^ 2 + 1)
          let f (z : ℝ) : ℝ := if plus then z + d * thresholdCenter d t else ((d / 2 : ℕ) : ℝ)
          have hf : Integrable f (F.law Z) := by
            cases plus <;> [exact integrable_const _; exact hid.add (integrable_const _)]
          have hmean : ∫ z, f z ∂F.law Z = if plus then
              ∑ i, Real.sigmoid (biasOf d (ω.2 ∘ ω.1.symm) i - s) else ((d / 2 : ℕ) : ℝ) := by
            cases plus
            · simp [f, integral_const, probReal_univ]
            · simp only [f, ↓reduceIte, integral_add hid (integrable_const _), integral_const,
                probReal_univ, one_smul]
              simp [Z, t, F.mean_insertionSum_thresholdFlags]
          have hle : ∫ z, (f z - z ^ 2 / (4 * v)) ∂F.law Z ≤
              ∫ z, min ((d / 2 : ℕ) : ℝ) (z + d * thresholdCenter d t) ∂F.law Z :=
            integral_mono (hf.sub (hint.div_const _))
              ((integrable_const _).inf (hid.add (integrable_const _))) fun z => by
              have ⟨h1, h2⟩ := max_le_iff.mp (Cslib.ForMathlib.Real.max_sub_zero_le_sq_div
                (if plus then z else -z) hv)
              cases plus <;> simp only [f, Bool.false_eq_true, ↓reduceIte, neg_sq]
                at hka h1 h2 ⊢ <;> exact le_min (by linarith) (by linarith)
          rw [integral_sub hf (hint.div_const _), hmean, integral_div, ← F.dist_base_sq] at hle
          dsimp only [Z, t, s, M] at hle
          linarith [hC ω]
    _ = 1 + (𝔼 ω : Ω, dist (F.S.insertionSum (F.thresholdFlags t) ω.1 ω.2 d) F.S.base ^ 2) /
          (4 * v) := by rw [expect_add_distrib, Fintype.expect_const, expect_div]
    _ ≤ 1 + (11 * d) / (4 * v) := by gcongr
    _ ≤ 1 + 6 * 2 ^ j := by
        have hv2 : v * (2 * (2 : ℝ) ^ j) = d := div_mul_cancel₀ (d : ℝ) (by positivity)
        gcongr
        exact (div_le_iff₀ (by positivity)).2 (by nlinarith [show (0 : ℝ) ≤ d by positivity])

/-- A tail of the losses on one side: `∫_{2M}^∞ K ≤ d e^{-M}` when `K ≤ d e^{M - t}`. -/
private theorem setIntegral_Ioi_le {K' : ℝ → ℝ} {M : ℝ} (hK : IntegrableOn K' (Ioi 0))
    (hM : 0 ≤ M) (hbound : ∀ t, 2 * M < t → K' t ≤ d * Real.exp (M - t)) :
    ∫ t in Ioi 0, K' t ≤ (∫ t in (0)..(2 * M), K' t) + d * Real.exp (-M) := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 (2 * M) ∪ Ioi (2 * M) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hK.mono_set (hunion ▸ Set.subset_union_left))
    (hK.mono_set (hunion ▸ Set.subset_union_right)),
    ← intervalIntegral.integral_of_le (by linarith)]
  gcongr
  refine (setIntegral_mono_on (hK.mono_set (Set.Ioi_subset_Ioi (by linarith)))
    ((integrableOn_exp_neg_Ioi (2 * M)).const_mul (d * Real.exp M)) measurableSet_Ioi fun t ht =>
    (hbound t ht).trans_eq (by rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg])).trans_eq ?_
  rw [integral_const_mul, integral_exp_neg_Ioi, mul_assoc, ← Real.exp_add]
  ring_nf

/-- The loss above `0` is at most `d e^{M - t}`. -/
private theorem plus_le_exp (θ : Fin d → ℝ) (C : Matrix (Fin (d / 2)) (Fin d) K) {M : ℝ}
    (hθ : ∀ i, |θ i| ≤ M) (t : ℝ) :
    ∑ i, Real.sigmoid (θ i - t) - F.rank θ C t ≤ d * Real.exp (M - t) := by
  have h : ∑ i, Real.sigmoid (θ i - t) ≤ ∑ _i : Fin d, Real.exp (M - t) :=
    Finset.sum_le_sum fun i _ => (Real.sigmoid_le_exp _).trans
      (Real.exp_le_exp.mpr (by linarith [le_abs_self (θ i), hθ i]))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith [F.rank_nonneg θ C t]

/-- The loss below `0` is at most `d e^{M - s}`. -/
private theorem minus_le_exp (θ : Fin d → ℝ) {v : Fin d → K} (hv : Function.Injective v) {M : ℝ}
    (hθ : ∀ i, |θ i| ≤ M) (s : ℝ) :
    ((d / 2 : ℕ) : ℝ) - F.rank θ (Matrix.rectVandermonde v 1 (d / 2)).transpose (-s) ≤
      d * Real.exp (M - s) := by
  obtain ⟨B, hBc, hB⟩ := F.exists_basis θ v hv
  have h1 : ∑ i ∈ B, (1 - Real.sigmoid (θ i - -s)) ≤ ∑ _i ∈ B, Real.exp (M - s) :=
    Finset.sum_le_sum fun i _ => (Real.one_sub_sigmoid_le_exp_neg _).trans
      (Real.exp_le_exp.mpr (by linarith [neg_abs_le (θ i), hθ i]))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hBc] at h1
  nlinarith [hB (-s), show ((d / 2 : ℕ) : ℝ) ≤ d by exact_mod_cast Nat.div_le_self d 2,
    Real.exp_pos (M - s)]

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
  linarith [setIntegral_Ioi_le (d := d) (F.integrableOn_plus θ v hv) hM fun t _ =>
    F.plus_le_exp θ (Matrix.rectVandermonde v 1 (d / 2)).transpose hθ t,
    setIntegral_Ioi_le (d := d) (F.integrableOn_minus θ v hv) hM fun s _ =>
      F.minus_le_exp θ hv hθ s]

end FlagSources

/-! ### Constants -/

/-- The centering error is at most `1/d` for `d ≥ 432`. -/
private theorem centeringError_le {d : ℕ} (hd : 432 ≤ d) :
    FlagSources.centeringError d ≤ 1 / d := by
  have hd432 : (432 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) < d := by linarith
  have hM1 : (1 : ℝ) ≤ biasRange d := by
    linarith [show biasRange d = 100 * Real.log (2 * d) from rfl,
      (Real.le_log_iff_exp_le (by positivity)).mpr
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2 * (d : ℝ))]
  have hexp : Real.exp (-biasRange d / 8) ≤ 1 / (8 * (d : ℝ) ^ 3) := by real_log [biasRange]
  have h1 : 864 * Real.exp (-biasRange d / 8) / biasRange d ^ 2 ≤ 108 / (d : ℝ) ^ 3 := by
    real_log [hexp, hM1]
  refine (Real.sqrt_le_sqrt <| (add_le_add le_rfl h1).trans ?_).trans_eq
    (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / d))
  rw [Nat.cast_pow]
  field_simp
  nlinarith [sq_nonneg ((d : ℝ) ^ 2)]

/-- The expected deficit, times four, is at most `300 M log d` for `d ≥ 4`. -/
private theorem deficit_const_le {d : ℕ} (hd : 4 ≤ d) :
    4 * (2 * (biasRange d * (3 + 6 * (Nat.clog 2 d + 2))) + 2 * d * Real.exp (-biasRange d)) ≤
      300 * biasRange d * Real.log d := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog2 := Real.log_two_gt_d9
  have hm : 1 ≤ Real.log (2 * d) := (Real.le_log_iff_exp_le (by positivity)).2
    (by linarith [Real.exp_one_lt_d9])
  have hM0 : 100 ≤ biasRange d := by rw [biasRange]; linarith
  have hlogd : 1.38 ≤ Real.log d := by real_log [hd4]
  have hJ1 := Real.log_lt_log (by positivity)
    (by exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega : 1 < d) :
      (2 : ℝ) ^ (Nat.clog 2 d - 1) < d)
  rw [Real.log_pow, Nat.cast_sub (Nat.clog_pos one_lt_two (by omega : 1 < d)), Nat.cast_one] at hJ1
  have hJ : (Nat.clog 2 d : ℝ) ≤ 1.45 * Real.log d + 1 := by nlinarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hexp : (d : ℝ) * Real.exp (-biasRange d) ≤ 1 / 2 := by real_log [biasRange]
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
  have : NeZero d := ⟨by omega⟩
  have : NeZero (d ^ 2) := ⟨by positivity⟩
  set M := biasRange d
  have hMpos : 0 < M := FlagSources.biasRange_pos (by omega)
  set J := Nat.clog 2 d
  have hJ1 : 1 ≤ J := Nat.clog_pos one_lt_two (by omega)
  have hdJ : (d : ℝ) ≤ 2 ^ J := by exact_mod_cast Nat.le_pow_clog one_lt_two d
  let Ω := Equiv.Perm (Fin d) × (Fin d → Fin (d ^ 2))
  choose v hv hC using fun ω : Ω => F.vandermonde ω.1 ω.2
    (((Finset.Icc 1 J).image fun j => M / 2 ^ j) ∪ ((Finset.Icc 1 J).image fun j => -(M / 2 ^ j)))
  let C (ω : Ω) := (Matrix.rectVandermonde (v ω) 1 (d / 2)).transpose
  let θ (ω : Ω) := biasOf d (ω.2 ∘ ω.1.symm)
  let D (ω : Ω) := transportBudget (θ ω) - F.exterior (θ ω) (C ω)
  have hIp := Fintype.expect_intervalIntegral_zero_two_mul_le (a := 1) (b := 6) (c := 1)
    (K := fun ω t => ∑ i, Real.sigmoid (θ ω i - t) - F.rank (θ ω) (C ω) t)
    hMpos.le zero_le_one hJ1 (fun ω => F.antitoneOn_plus (θ ω) (C ω))
    (expect_le univ_nonempty fun ω _ => (sub_le_self _ (F.rank_nonneg ..)).trans <|
      ((Finset.sum_le_sum fun _ _ => Real.sigmoid_le_one _).trans_eq (by simp)).trans
        (hdJ.trans_eq (one_mul _).symm))
    (fun j hj hjJ => F.expect_dyadic_loss_le (by omega) heven (centeringError_le hd) C true hj
      fun ω => hC ω _ (mem_union_left _ (mem_image_of_mem _ (mem_Icc.mpr ⟨hj, hjJ⟩))))
  have hIm := Fintype.expect_intervalIntegral_zero_two_mul_le (a := 1) (b := 6) (c := 1)
    (K := fun ω s => ((d / 2 : ℕ) : ℝ) - F.rank (θ ω) (C ω) (-s))
    hMpos.le zero_le_one hJ1 (fun ω => F.antitoneOn_minus (θ ω) (C ω))
    (expect_le univ_nonempty fun ω _ => (sub_le_self _ (F.rank_nonneg ..)).trans <|
      ((Nat.cast_le.mpr (Nat.div_le_self d 2)).trans hdJ).trans_eq (one_mul _).symm)
    (fun j hj hjJ => F.expect_dyadic_loss_le (by omega) heven (centeringError_le hd) C false hj
      fun ω => hC ω _ (mem_union_right _ (mem_image_of_mem _ (mem_Icc.mpr ⟨hj, hjJ⟩))))
  set Bnd := 2 * (M * (3 + 6 * (J + 2))) + 2 * d * Real.exp (-M)
  have hED : 𝔼 ω, D ω ≤ Bnd := (expect_le_expect fun ω _ =>
    F.deficit_le (θ ω) (hv ω) hMpos.le (fun _ => abs_midpointGrid_le hMpos.le _)).trans <| by
    simp only [expect_add_distrib, Fintype.expect_const]; linarith
  have hBpos : 0 < Bnd := by positivity
  let P (θ' : Fin d → Fin (d ^ 2)) : Prop := ∃ v' : Fin d → K, Function.Injective v' ∧
    transportBudget (biasOf d θ') - 300 * M * Real.log d ≤
      price (biasOf d θ') (Matrix.rectVandermonde v' 1 (d / 2)).transpose
  have hexp : (3 / 4 : ℝ) ≤ 𝔼 θ' : Fin d → Fin (d ^ 2), if P θ' then (1 : ℝ) else 0 := calc
    (3 / 4 : ℝ) = 1 - Bnd / (4 * Bnd) := by simp [div_mul_eq_div_div_swap, hBpos.ne']; norm_num
    _ ≤ 1 - (𝔼 ω, D ω) / (4 * Bnd) := by gcongr
    _ = 𝔼 ω, (1 - D ω / (4 * Bnd)) := by
        rw [expect_sub_distrib (f := fun _ => (1 : ℝ)), Fintype.expect_const, expect_div]
    _ ≤ 𝔼 ω : Ω, (if P (ω.2 ∘ ω.1.symm) then (1 : ℝ) else 0) :=
        expect_le_expect fun ω _ => by
          split_ifs with hP
          · exact sub_le_self _ <| div_nonneg ((add_nonneg
              (setIntegral_nonneg measurableSet_Ioi fun _ _ => sub_nonneg.2 (F.rank_le_sum ..))
              (setIntegral_nonneg measurableSet_Ioi fun _ _ => sub_nonneg.2 (F.rank_le_half ..)))
              |>.trans_eq (F.recovery (θ ω) (v ω) (hv ω)).symm) (by positivity)
          · exact sub_nonpos.2 <| (one_le_div (by positivity)).2 <| le_of_not_gt fun hlt =>
              hP ⟨v ω, hv ω, by linarith [deficit_const_le (d := d) (by omega),
                F.exterior_le_price (θ ω) (v ω) (hv ω)]⟩
    _ = 𝔼 θ' : Fin d → Fin (d ^ 2), if P θ' then (1 : ℝ) else 0 :=
        (Fintype.expect_prod_type _).trans <| (expect_congr rfl fun π _ =>
          Fintype.expect_comp_arrowCongr π (fun θ' => if P θ' then (1 : ℝ) else 0)).trans
          (Fintype.expect_const _)
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, le_div_iff₀ (by positivity)] at hexp
  simpa only [BiasBound, M, P] using hexp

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
