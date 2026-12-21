/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Code.BerlekampWelch
public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Permanent
import CslibFrontier.Foundations.Data.Code.SelfCorrection
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.Data.Matrix.Permanent.Line
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Berlekamp–Welch High-Noise Self-Reduction and Additive-to-Multiplicative Approximation

This module formalizes high-noise worst-case-to-average-case random-line self-reductions via the
canonical Berlekamp–Welch decoder (`Cslib.Code.berlekampWelch`) [WelchBerlekamp1986],
[GuruswamiRudraSudan2019] (Algorithm 12.1.1, Theorem 12.1.3, and Theorem 24.4.5),
[GemmellSudan1992], together with its instantiations to the permanent and to quadratic/cubic Ising
partition functions over prime fields `ZMod p`, and a hiding-free anti-concentration
additive-to-multiplicative approximation reduction [BremnerMontanaroShepherd2016],
[BremnerMontanaroShepherd2017].

1. **Generic finite-field Berlekamp–Welch random-line self-reduction:**
   Over any finite field `F` and finite `F`-vector space `V`, a function `P : V → F` whose
   restriction to every affine line `t ↦ A + t • R` has polynomial degree at most `d`
   (`HasLineDegree P d`) can be decoded at `t = 0` from the `|F| - 1` nonzero line points using
   `bwLineRecover d oracle A R`, correcting up to `bwRadius (|F| - 1) d = (|F| - 1 - (d + 1)) / 2`
   adversarial errors on a single line (`bwLineRecover_eq_some_of_hammingDist_le`). Because each
   shifted point `A + t • R` (`t ≠ 0`) is uniformly distributed over `V` as `R` varies
   (`dens_oracle_ne_shifted_line`, using `Cslib.Code.affineLineEquiv`), Markov's inequality yields
   single-trial recovery probability at least `1 - 2 δ / (1 - d / (|F| - 1))` from any oracle with
   error rate `δ` (`bwLineRecover_prob_ge`), upgrading Lipton's union-bound threshold `1 / (3 n)`
   [Lipton1991] to the constant-noise regime `δ < (1 - d / (|F| - 1)) / 2` (with strict majority
   when `δ < (1 - d / (|F| - 1)) / 4`, `≥ 2 / 3` when `δ ≤ (1 - d / (|F| - 1)) / 6`, and
   exponential amplification `(2 δ / (1 - d / (|F| - 1))) ^ k` under `k` independent lines).
2. **Permanent self-reduction over `ZMod p`:**
   Reusing `Cslib.ForMathlib.Matrix.permanentLinePoly`,
   `Cslib.ForMathlib.Matrix.natDegree_permanentLinePoly_le`, and
   `Cslib.ForMathlib.Matrix.eval_permanentLinePoly` from
   `CslibFrontier.Foundations.Data.Matrix.Permanent.Line`
   establishes `permanent_hasLineDegree`, yielding high-noise random-line self-reduction
   (`berlekampWelch_permanent_selfReduction`, `berlekampWelch_permanent_selfReduction_two_thirds`)
   [GemmellSudan1992]. Callers can also apply any generic `bwLineRecover_*` theorem directly to
   `permanent_hasLineDegree`.
3. **Quadratic and cubic Ising partition function self-reduction over `ZMod p`:**
   For a hypergraph `G : IsingHypergraph n m₂ m₃` with `m₂` quadratic edges and `m₃` cubic
   triples and coupling space `IsingCouplings F n m₂ m₃`, the high-temperature Ising partition
   function `isingPartition G c` has affine-line degree `< n + m₂ + m₃ + 1`
   (`isingPartitionLinePoly_degree_lt`, `isingPartition_hasLineDegree`), yielding exact worst-case
   recovery from any `ZMod p` oracle with error rate `δ < (1 - (n + m₂ + m₃) / (p - 1)) / 2`
   whenever `n + m₂ + m₃ + 2 ≤ p` (`berlekampWelch_isingPartition_selfReduction`).
4. **Hiding-free additive-to-multiplicative reduction:**
   On any finite ensemble `Ω`, combining anti-concentration `Pr[p ω ≥ α · scale] ≥ β` with
   average additive error `𝔼[|q ω - p ω|] ≤ η · scale` yields multiplicative error
   `|q ω - p ω| < μ · p ω` on a set of density at least `β - η / (μ α)`
   (`anticoncentration_additive_to_mult_approx`), with a direct statistical-distance bridge for
   `PMF ι` ensembles over any nonempty finite outcome space `ι`
   (`pmf_anticoncentration_dist_to_mult_approx`). These lemmas require neither outcome-hiding
   symmetry nor an outer Stockmeyer multiplicative approximator.

## Model notes

* **Algebraic / information-theoretic self-reduction:** `bwLineRecover` calls canonical
  `Cslib.Code.berlekampWelch`, which chooses a solution of the key equations noncomputably. This
  module formalizes recovery probabilities and error-rate resilience only, making no claim about
  bit-level Turing-machine running time.
* **Exact finite-field scope for Ising partition functions:**
  `berlekampWelch_isingPartition_selfReduction` establishes exact finite-field
  worst-case-to-average-case self-reduction over `ZMod p`, not the open approximate real/complex
  average-case `#P`-hardness conjectures (Conjectures 1 and 2 of
  [BremnerMontanaroShepherd2016]).

## Main definitions

* `Cslib.Quantum.IQP.bwRadius`, `Cslib.Quantum.IQP.HasLineDegree`,
  `Cslib.Quantum.IQP.bwLineRecover`: generic Berlekamp–Welch random-line decoder.
* `Cslib.Quantum.IQP.IsingEdge`, `Cslib.Quantum.IQP.IsingTriple`,
  `Cslib.Quantum.IQP.IsingHypergraph`, `Cslib.Quantum.IQP.IsingCouplings`,
  `Cslib.Quantum.IQP.isingPartition`, `Cslib.Quantum.IQP.isingPartitionLinePoly`: quadratic and
  cubic Ising hypergraph, coupling module, high-temperature partition function, and line
  polynomial.

## Main results

* `Cslib.Quantum.IQP.bwLineRecover_eq_some_of_hammingDist_le`,
  `Cslib.Quantum.IQP.bwLineRecover_eq_some_of_hasLineDegree`: deterministic single-line exact
  recovery up to `e` errors with `2 e + d + 2 ≤ |F|`.
* `Cslib.Quantum.IQP.dens_oracle_ne_shifted_line`,
  `Cslib.Quantum.IQP.expect_hammingDist_shifted_line`: uniformity of shifted affine lines in `V`
  and expected line error count.
* `Cslib.Quantum.IQP.bwLineRecover_prob_ge`, `Cslib.Quantum.IQP.bwLineRecover_prob_pos`,
  `Cslib.Quantum.IQP.bwLineRecover_prob_gt_half`,
  `Cslib.Quantum.IQP.bwLineRecover_prob_ge_two_thirds`,
  `Cslib.Quantum.IQP.bwLineRecover_majority_unique`,
  `Cslib.Quantum.IQP.bwLineRecover_repeat_fail_prob_le`: high-noise random-line recovery bounds
  and independent repetition amplification.
* `Cslib.Quantum.IQP.permanent_hasLineDegree`,
  `Cslib.Quantum.IQP.berlekampWelch_permanent_selfReduction`,
  `Cslib.Quantum.IQP.berlekampWelch_permanent_selfReduction_two_thirds`: permanent self-reduction
  over `ZMod p`.
* `Cslib.Quantum.IQP.isingPartition_hasLineDegree`,
  `Cslib.Quantum.IQP.berlekampWelch_isingPartition_selfReduction`: quadratic and cubic Ising
  partition function self-reduction over `ZMod p`.
* `Cslib.Quantum.IQP.anticoncentration_additive_to_mult_approx`,
  `Cslib.Quantum.IQP.pmf_anticoncentration_dist_to_mult_approx`: hiding-free anti-concentration
  additive-to-multiplicative approximation reductions.

## References

* [M. J. Bremner, A. Montanaro, D. J. Shepherd, *Average-case complexity versus approximate
  simulation of commuting quantum computations*][BremnerMontanaroShepherd2016]
* [M. J. Bremner, A. Montanaro, D. J. Shepherd, *Achieving quantum supremacy with sparse and
  noisy commuting quantum computations*][BremnerMontanaroShepherd2017]
* [P. Gemmell, M. Sudan, *Highly resilient correctors for polynomials*][GemmellSudan1992]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019]
* [R. J. Lipton, *New directions in testing*][Lipton1991]
* [L. R. Welch, E. R. Berlekamp, *Error correction for algebraic block codes*][WelchBerlekamp1986]
-/

public section

namespace Cslib.Quantum.IQP

open Finset Polynomial
open Cslib.ForMathlib.Matrix (permanentLinePoly eval_permanentLinePoly
  natDegree_permanentLinePoly_le)
open scoped BigOperators Cslib.Probability.PMF

/-! ### 1. Generic Finite-Field Berlekamp–Welch Random-Line Self-Reduction -/

/-- The Berlekamp–Welch unique-decoding radius `⌊(N - (d + 1)) / 2⌋` for code length `N` and
polynomials of degree at most `d` (dimension `k = d + 1`). -/
@[expose] def bwRadius (N d : ℕ) : ℕ :=
  (N - (d + 1)) / 2

/-- `HasLineDegree P d` states that along every affine line `t ↦ A + t • R` in `V`, the function
`P : V → F` agrees with a univariate polynomial of degree at most `d` (i.e. `< d + 1`). -/
@[expose] def HasLineDegree {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : V → F) (d : ℕ) : Prop :=
  ∀ A R : V, ∃ p : F[X], p.degree < (d + 1 : ℕ) ∧ ∀ t : F, p.eval t = P (A + t • R)

private theorem two_mul_bwRadius_add_le {N d : ℕ} (h : d + 1 ≤ N) :
    2 * bwRadius N d + (d + 1) ≤ N := by
  unfold bwRadius
  omega

private theorem le_bwRadius_of_two_mul_add_le {N d e : ℕ} (h : 2 * e + (d + 1) ≤ N) :
    e ≤ bwRadius N d := by
  unfold bwRadius
  omega

private theorem le_two_mul_bwRadius_add_one {N d : ℕ} (h : d + 1 ≤ N) :
    N - d ≤ 2 * (bwRadius N d + 1) := by
  unfold bwRadius
  omega

private theorem card_ne_zero_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card {t : F // t ≠ 0} = Fintype.card F - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- The finite-field Berlekamp–Welch line-recovery decoder: given an oracle `oracle : V → F`,
target point `A : V`, random direction `R : V`, and degree bound `d`, decode the received word
`t ↦ oracle (A + t • R)` over nonzero `t : F` using `Cslib.Code.berlekampWelch` at radius
`bwRadius (|F| - 1) d` and dimension `d + 1`, then evaluate the recovered polynomial at `0`. -/
@[expose] noncomputable def bwLineRecover {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] (d : ℕ) (oracle : V → F) (A R : V) : Option F :=
  (Cslib.Code.berlekampWelch (Subtype.val : {t : F // t ≠ 0} → F)
    (bwRadius (Fintype.card F - 1) d) (d + 1)
    (fun t => oracle (A + t.val • R))).map (fun f => f.eval 0)

/-- **Deterministic exact line recovery via Berlekamp–Welch.**
If `p : F[X]` has degree `< d + 1`, agrees with `t ↦ P (A + t • R)` for all `t : F`,
`2 * e + d + 2 ≤ Fintype.card F`, and the oracle differs from `P` on at most `e` nonzero points
of the line `A + t • R`, then `bwLineRecover d oracle A R = some (P A)`. -/
theorem bwLineRecover_eq_some_of_hammingDist_le {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] {P oracle : V → F} {d e : ℕ} {A R : V} {p : F[X]}
    (hp_deg : p.degree < (d + 1 : ℕ))
    (hp_eval : ∀ t : F, p.eval t = P (A + t • R))
    (he : 2 * e + d + 2 ≤ Fintype.card F)
    (hdist : hammingDist (fun t : {t : F // t ≠ 0} => P (A + t.val • R))
      (fun t => oracle (A + t.val • R)) ≤ e) :
    bwLineRecover d oracle A R = some (P A) := by
  have hd : d + 1 ≤ Fintype.card F - 1 := by omega
  have he' : 2 * e + (d + 1) ≤ Fintype.card F - 1 := by omega
  have hrad : 2 * bwRadius (Fintype.card F - 1) d + (d + 1) ≤ Fintype.card {t : F // t ≠ 0} := by
    rw [card_ne_zero_eq]
    exact two_mul_bwRadius_add_le hd
  have hdist' : hammingDist (fun t : {t : F // t ≠ 0} => p.eval t.val)
      (fun t => oracle (A + t.val • R)) ≤ bwRadius (Fintype.card F - 1) d := by
    have hfun : (fun t : {t : F // t ≠ 0} => p.eval t.val) =
        (fun t : {t : F // t ≠ 0} => P (A + t.val • R)) := funext fun t => hp_eval t.val
    rw [hfun]
    exact hdist.trans (le_bwRadius_of_two_mul_add_le he')
  have hbw := Cslib.Code.berlekampWelch_eq_some Subtype.val_injective hrad hp_deg hdist'
  rw [bwLineRecover, hbw, Option.map_some, hp_eval 0, zero_smul, add_zero]

/-- Deterministic exact line recovery phrased via `HasLineDegree P d`. -/
theorem bwLineRecover_eq_some_of_hasLineDegree {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] {P oracle : V → F} {d e : ℕ} {A R : V}
    (hP : HasLineDegree P d)
    (he : 2 * e + d + 2 ≤ Fintype.card F)
    (hdist : hammingDist (fun t : {t : F // t ≠ 0} => P (A + t.val • R))
      (fun t => oracle (A + t.val • R)) ≤ e) :
    bwLineRecover d oracle A R = some (P A) := by
  obtain ⟨p, hp_deg, hp_eval⟩ := hP A R
  exact bwLineRecover_eq_some_of_hammingDist_le hp_deg hp_eval he hdist

/-- **Uniformity of shifted affine lines.** For every `A : V` and nonzero `t : F`, the shifted
point `A + t • R` hits the oracle error set with the exact same density as a uniformly random
`M : V` (via canonical `Cslib.Code.affineLineEquiv`). -/
theorem dens_oracle_ne_shifted_line {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq F] (P oracle : V → F) (A : V) {t : F} (ht : t ≠ 0) :
    Finset.dens {R : V | oracle (A + t • R) ≠ P (A + t • R)} =
      Finset.dens {M : V | oracle M ≠ P M} := by
  have h_eq : (Finset.dens {R : V | oracle (A + t • R) ≠ P (A + t • R)} : ℝ) =
      (Finset.dens {M : V | oracle M ≠ P M} : ℝ) := by
    rw [← Fintype.expect_boole, ← Fintype.expect_boole]
    exact Fintype.expect_equiv (Cslib.Code.affineLineEquiv A ht) _ _ fun _ => rfl
  exact NNRat.cast_injective h_eq

/-- The expected number of oracle errors along a uniformly random line `A + t • R` (`t ≠ 0`)
equals `(|F| - 1) * δ`, where `δ` is the uniform oracle error rate on `V`. -/
theorem expect_hammingDist_shifted_line {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] (P oracle : V → F) (A : V) :
    𝔼 R : V, (hammingDist (fun t : {t : F // t ≠ 0} => P (A + t.val • R))
        (fun t => oracle (A + t.val • R)) : ℝ) =
      ((Fintype.card F : ℝ) - 1) * (Finset.dens {M : V | oracle M ≠ P M} : ℝ) := by
  have h1 : ∀ R : V, (hammingDist (fun t : {t : F // t ≠ 0} => P (A + t.val • R))
      (fun t => oracle (A + t.val • R)) : ℝ) =
      ∑ t : {t : F // t ≠ 0},
        if oracle (A + t.val • R) ≠ P (A + t.val • R) then (1 : ℝ) else 0 := by
    intro R
    rw [hammingDist, Finset.sum_boole]
    congr 2
    ext t
    simp only [mem_filter, mem_univ, true_and, ne_comm]
  calc 𝔼 R : V, (hammingDist (fun t : {t : F // t ≠ 0} => P (A + t.val • R))
          (fun t => oracle (A + t.val • R)) : ℝ)
      = 𝔼 R : V, ∑ t : {t : F // t ≠ 0},
          (if oracle (A + t.val • R) ≠ P (A + t.val • R) then (1 : ℝ) else 0) :=
        Finset.expect_congr rfl fun R _ => h1 R
    _ = ∑ t : {t : F // t ≠ 0},
          𝔼 R : V, (if oracle (A + t.val • R) ≠ P (A + t.val • R) then (1 : ℝ) else 0) :=
        Finset.expect_sum_comm _ _ _
    _ = ∑ t : {t : F // t ≠ 0},
          (Finset.dens {R : V | oracle (A + t.val • R) ≠ P (A + t.val • R)} : ℝ) :=
        Finset.sum_congr rfl fun t _ => Fintype.expect_boole _
    _ = ∑ _t : {t : F // t ≠ 0}, (Finset.dens {M : V | oracle M ≠ P M} : ℝ) :=
        Finset.sum_congr rfl fun t _ => by rw [dens_oracle_ne_shifted_line P oracle A t.property]
    _ = ((Fintype.card {t : F // t ≠ 0} : ℕ) : ℝ) *
          (Finset.dens {M : V | oracle M ≠ P M} : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ((Fintype.card F : ℝ) - 1) * (Finset.dens {M : V | oracle M ≠ P M} : ℝ) := by
        have hpos : 1 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.card_pos
        rw [card_ne_zero_eq, Nat.cast_sub hpos, Nat.cast_one]

/-- Helper: on a nonempty finite type, complementary filter densities sum to `1` in `ℝ`. -/
private theorem dens_filter_add_dens_not {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → Prop) [DecidablePred p] :
    (Finset.dens {i : ι | p i} : ℝ) + (Finset.dens {i : ι | ¬ p i} : ℝ) = 1 := by
  rw [← Fintype.expect_boole, ← Fintype.expect_boole, ← Finset.expect_add_distrib]
  have h1 : ∀ i : ι, (if p i then (1 : ℝ) else 0) + (if ¬ p i then (1 : ℝ) else 0) = 1 := by
    intro i
    by_cases h : p i <;> simp only [h, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      add_zero, zero_add]
  calc 𝔼 i : ι, ((if p i then (1 : ℝ) else 0) + (if ¬ p i then (1 : ℝ) else 0))
      = 𝔼 _i : ι, (1 : ℝ) := Finset.expect_congr rfl fun i _ => h1 i
    _ = 1 := Fintype.expect_const (1 : ℝ)

/-- Helper: algebraic comparison between the radius Markov bound and the clean `2 δ / (1 - d/N)`
bound. -/
private theorem radius_bound_le_clean_bound {N d : ℕ} (hd : d + 1 ≤ N) {δ : ℝ} (hδ : 0 ≤ δ) :
    (N : ℝ) * δ / ((bwRadius N d : ℝ) + 1) ≤ 2 * δ / (1 - (d : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := by cast_linarith [hd]
  have hNd_pos : (0 : ℝ) < (N : ℝ) - (d : ℝ) := by cast_linarith [hd]
  have h1dN_pos : (0 : ℝ) < 1 - (d : ℝ) / (N : ℝ) := by
    rw [show 1 - (d : ℝ) / (N : ℝ) = ((N : ℝ) - (d : ℝ)) / (N : ℝ) by field_simp]
    exact div_pos hNd_pos hN_pos
  have he_pos : (0 : ℝ) < (bwRadius N d : ℝ) + 1 := by positivity
  have h2e : (N : ℝ) - (d : ℝ) ≤ 2 * ((bwRadius N d : ℝ) + 1) := by
    have hnat : N ≤ d + 2 * (bwRadius N d + 1) := by
      have := le_two_mul_bwRadius_add_one hd
      omega
    cast_linarith [hnat]
  rw [div_le_div_iff₀ he_pos h1dN_pos]
  have hstep : (N : ℝ) * (1 - (d : ℝ) / (N : ℝ)) = (N : ℝ) - (d : ℝ) := by field_simp
  calc (N : ℝ) * δ * (1 - (d : ℝ) / (N : ℝ))
      = δ * ((N : ℝ) * (1 - (d : ℝ) / (N : ℝ))) := by ring
    _ = δ * ((N : ℝ) - (d : ℝ)) := by rw [hstep]
    _ ≤ δ * (2 * ((bwRadius N d : ℝ) + 1)) := mul_le_mul_of_nonneg_left h2e hδ
    _ = 2 * δ * ((bwRadius N d : ℝ) + 1) := by ring

private theorem bwLineRecover_prob_ge_radius {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {P : V → F} {d : ℕ}
    (hP : HasLineDegree P d) (hd : d + 2 ≤ Fintype.card F) (oracle : V → F) (A : V) :
    1 - ((Fintype.card F : ℝ) - 1) * (Finset.dens {M : V | oracle M ≠ P M} : ℝ) /
        ((bwRadius (Fintype.card F - 1) d : ℝ) + 1) ≤
      (Finset.dens {R : V | bwLineRecover d oracle A R = some (P A)} : ℝ) := by
  classical
  set e := bwRadius (Fintype.card F - 1) d
  set δ := (Finset.dens {M : V | oracle M ≠ P M} : ℝ)
  have h_err : (Finset.dens {R : V | bwLineRecover d oracle A R ≠ some (P A)} : ℝ) ≤
      ((Fintype.card F : ℝ) - 1) * δ / ((e : ℝ) + 1) := by
    have hsub : ({R : V | bwLineRecover d oracle A R ≠ some (P A)} : Finset V) ⊆
        ({R : V | ((e : ℝ) + 1) ≤
          (hammingDist (fun t : {t : F // t ≠ 0} => P (A + t.val • R))
            (fun t => oracle (A + t.val • R)) : ℝ)} : Finset V) := by
      intro R hR
      simp only [mem_filter, mem_univ, true_and] at hR ⊢
      by_contra hlt
      push Not at hlt
      have hle_nat : hammingDist (fun t : {t : F // t ≠ 0} => P (A + t.val • R))
          (fun t => oracle (A + t.val • R)) ≤ e := by
        have hlt_nat : hammingDist (fun t : {t : F // t ≠ 0} => P (A + t.val • R))
            (fun t => oracle (A + t.val • R)) < e + 1 := by exact_mod_cast hlt
        omega
      have he_card : 2 * e + d + 2 ≤ Fintype.card F := by
        have := two_mul_bwRadius_add_le (N := Fintype.card F - 1) (d := d) (by omega)
        omega
      exact hR (bwLineRecover_eq_some_of_hasLineDegree hP he_card hle_nat)
    have hmk := Fintype.mul_dens_filter_le_expect
      (f := fun R : V => (hammingDist (fun t : {t : F // t ≠ 0} => P (A + t.val • R))
        (fun t => oracle (A + t.val • R)) : ℝ))
      (fun _ => Nat.cast_nonneg _) ((e : ℝ) + 1)
    rw [expect_hammingDist_shifted_line] at hmk
    have he_pos : (0 : ℝ) < (e : ℝ) + 1 := by positivity
    have hdens_le : (Finset.dens {R : V | bwLineRecover d oracle A R ≠ some (P A)} : ℝ) ≤
        (Finset.dens {R : V | ((e : ℝ) + 1) ≤
          (hammingDist (fun t : {t : F // t ≠ 0} => P (A + t.val • R))
            (fun t => oracle (A + t.val • R)) : ℝ)} : ℝ) :=
      NNRat.cast_le.2 (Finset.dens_le_dens hsub)
    rw [le_div_iff₀ he_pos]
    calc (Finset.dens {R : V | bwLineRecover d oracle A R ≠ some (P A)} : ℝ) * ((e : ℝ) + 1)
        = ((e : ℝ) + 1) *
            (Finset.dens {R : V | bwLineRecover d oracle A R ≠ some (P A)} : ℝ) := mul_comm _ _
      _ ≤ ((e : ℝ) + 1) * (Finset.dens {R : V | ((e : ℝ) + 1) ≤
            (hammingDist (fun t : {t : F // t ≠ 0} => P (A + t.val • R))
              (fun t => oracle (A + t.val • R)) : ℝ)} : ℝ) :=
          mul_le_mul_of_nonneg_left hdens_le he_pos.le
      _ ≤ ((Fintype.card F : ℝ) - 1) * δ := hmk
  have : Nonempty V := ⟨0⟩
  have hcomp := dens_filter_add_dens_not (fun R : V => bwLineRecover d oracle A R = some (P A))
  linarith

/-- **High-noise random-line recovery via Berlekamp–Welch.**
If `P : V → F` has affine-line degree at most `d` with `d + 2 ≤ Fintype.card F` and
`δ = Finset.dens {M | oracle M ≠ P M}`, then a single uniformly random line recovers `some (P A)`
with probability at least `1 - 2 * δ / (1 - d / (|F| - 1))`. -/
theorem bwLineRecover_prob_ge {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {P : V → F} {d : ℕ}
    (hP : HasLineDegree P d) (hd : d + 2 ≤ Fintype.card F) (oracle : V → F) (A : V) :
    1 - 2 * (Finset.dens {M : V | oracle M ≠ P M} : ℝ) /
        (1 - (d : ℝ) / ((Fintype.card F : ℝ) - 1)) ≤
      (Finset.dens {R : V | bwLineRecover d oracle A R = some (P A)} : ℝ) := by
  have h1 := bwLineRecover_prob_ge_radius hP hd oracle A
  have hpos : 1 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.card_pos
  have hN : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  have hcmp := radius_bound_le_clean_bound (N := Fintype.card F - 1) (d := d) (by omega)
    (NNRat.cast_nonneg (Finset.dens {M : V | oracle M ≠ P M}))
  rw [hN] at hcmp
  linarith

private theorem bwLineRecover_fail_prob_le {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {P : V → F} {d : ℕ}
    (hP : HasLineDegree P d) (hd : d + 2 ≤ Fintype.card F) (oracle : V → F) (A : V) :
    (Finset.dens {R : V | bwLineRecover d oracle A R ≠ some (P A)} : ℝ) ≤
      2 * (Finset.dens {M : V | oracle M ≠ P M} : ℝ) /
        (1 - (d : ℝ) / ((Fintype.card F : ℝ) - 1)) := by
  have : Nonempty V := ⟨0⟩
  have hcomp := dens_filter_add_dens_not (fun R : V => bwLineRecover d oracle A R = some (P A))
  linarith [bwLineRecover_prob_ge hP hd oracle A]

/-- Helper: `1 - d / (|F| - 1) > 0` whenever `d + 2 ≤ Fintype.card F`. -/
private theorem one_sub_deg_div_pos {F : Type*} [Fintype F] {d : ℕ}
    (hd : d + 2 ≤ Fintype.card F) :
    (0 : ℝ) < 1 - (d : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  have hN_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by cast_linarith [hd]
  have hd_lt : (d : ℝ) < (Fintype.card F : ℝ) - 1 := by cast_linarith [hd]
  rw [sub_pos, div_lt_one hN_pos]
  exact hd_lt

private theorem bwLineRecover_prob_gt_of_lt {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {P oracle : V → F} {d : ℕ} {c : ℝ}
    (hP : HasLineDegree P d) (hd : d + 2 ≤ Fintype.card F)
    (hδ : 2 * (Finset.dens {M : V | oracle M ≠ P M} : ℝ) <
      (1 - c) * (1 - (d : ℝ) / ((Fintype.card F : ℝ) - 1))) (A : V) :
    c < (Finset.dens {R : V | bwLineRecover d oracle A R = some (P A)} : ℝ) := by
  have hlt : 2 * (Finset.dens {M : V | oracle M ≠ P M} : ℝ) /
      (1 - (d : ℝ) / ((Fintype.card F : ℝ) - 1)) < 1 - c :=
    (div_lt_iff₀ (one_sub_deg_div_pos hd)).2 hδ
  linarith [bwLineRecover_prob_ge hP hd oracle A]

/-- Strictly positive recovery probability whenever `δ < (1 - d / (|F| - 1)) / 2`. -/
theorem bwLineRecover_prob_pos {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {P oracle : V → F} {d : ℕ}
    (hP : HasLineDegree P d) (hd : d + 2 ≤ Fintype.card F)
    (hδ : (Finset.dens {M : V | oracle M ≠ P M} : ℝ) <
      (1 - (d : ℝ) / ((Fintype.card F : ℝ) - 1)) / 2) (A : V) :
    (0 : ℝ) < (Finset.dens {R : V | bwLineRecover d oracle A R = some (P A)} : ℝ) :=
  bwLineRecover_prob_gt_of_lt hP hd (by linarith) A

/-- Strict majority recovery (`> 1 / 2`) whenever `δ < (1 - d / (|F| - 1)) / 4`. -/
theorem bwLineRecover_prob_gt_half {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {P oracle : V → F} {d : ℕ}
    (hP : HasLineDegree P d) (hd : d + 2 ≤ Fintype.card F)
    (hδ : (Finset.dens {M : V | oracle M ≠ P M} : ℝ) <
      (1 - (d : ℝ) / ((Fintype.card F : ℝ) - 1)) / 4) (A : V) :
    (1 / 2 : ℝ) < (Finset.dens {R : V | bwLineRecover d oracle A R = some (P A)} : ℝ) :=
  bwLineRecover_prob_gt_of_lt hP hd (by linarith) A

/-- Bounded-error `BPP`-grade recovery (`≥ 2 / 3`) whenever `δ ≤ (1 - d / (|F| - 1)) / 6`. -/
theorem bwLineRecover_prob_ge_two_thirds {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {P oracle : V → F} {d : ℕ}
    (hP : HasLineDegree P d) (hd : d + 2 ≤ Fintype.card F)
    (hδ : (Finset.dens {M : V | oracle M ≠ P M} : ℝ) ≤
      (1 - (d : ℝ) / ((Fintype.card F : ℝ) - 1)) / 6) (A : V) :
    (2 / 3 : ℝ) ≤ (Finset.dens {R : V | bwLineRecover d oracle A R = some (P A)} : ℝ) := by
  have hle : 2 * (Finset.dens {M : V | oracle M ≠ P M} : ℝ) /
      (1 - (d : ℝ) / ((Fintype.card F : ℝ) - 1)) ≤ 1 / 3 :=
    (div_le_iff₀ (one_sub_deg_div_pos hd)).2 (by linarith)
  linarith [bwLineRecover_prob_ge hP hd oracle A]

/-- **Uniqueness of strict-majority decoding.** Whenever `δ < (1 - d / (|F| - 1)) / 4`, `P A` is
the unique field element returned with probability strictly greater than `1 / 2`. -/
theorem bwLineRecover_majority_unique {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {P oracle : V → F} {d : ℕ}
    (hP : HasLineDegree P d) (hd : d + 2 ≤ Fintype.card F)
    (hδ : (Finset.dens {M : V | oracle M ≠ P M} : ℝ) <
      (1 - (d : ℝ) / ((Fintype.card F : ℝ) - 1)) / 4) {A : V} {v : F}
    (hv : (1 / 2 : ℝ) < (Finset.dens {R : V | bwLineRecover d oracle A R = some v} : ℝ)) :
    v = P A := by
  classical
  by_contra hne
  have hPA := bwLineRecover_prob_gt_half hP hd hδ A
  have hdisj : Disjoint ({R : V | bwLineRecover d oracle A R = some v} : Finset V)
      ({R : V | bwLineRecover d oracle A R = some (P A)} : Finset V) := by
    rw [Finset.disjoint_left]
    intro R h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact hne (Option.some.inj h2)
  have hsum : (Finset.dens {R : V | bwLineRecover d oracle A R = some v} : ℝ) +
      (Finset.dens {R : V | bwLineRecover d oracle A R = some (P A)} : ℝ) ≤ 1 := by
    have hcard : ({R : V | bwLineRecover d oracle A R = some v} : Finset V).card +
        ({R : V | bwLineRecover d oracle A R = some (P A)} : Finset V).card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have : Nonempty V := ⟨0⟩
    have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
    rw [Finset.nnratCast_dens, Finset.nnratCast_dens, ← add_div, div_le_one hV]
    exact_mod_cast hcard
  linarith

/-- Helper: the density of `k`-tuples where every coordinate satisfies `Q` equals the `k`-th power
of the single-coordinate density of `Q`. -/
private theorem dens_pi_forall {V : Type*} [Fintype V] (k : ℕ)
    (Q : V → Prop) [DecidablePred Q] :
    (Finset.dens {Rs : Fin k → V | ∀ i : Fin k, Q (Rs i)} : ℝ) =
      (Finset.dens {R : V | Q R} : ℝ) ^ k := by
  classical
  have hcard : ({Rs : Fin k → V | ∀ i : Fin k, Q (Rs i)} : Finset (Fin k → V)).card =
      ({R : V | Q R} : Finset V).card ^ k := by
    have heq : ({Rs : Fin k → V | ∀ i : Fin k, Q (Rs i)} : Finset (Fin k → V)) =
        Fintype.piFinset (fun _ : Fin k => ({R : V | Q R} : Finset V)) := by
      ext Rs
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset_const]
  rw [Finset.nnratCast_dens, Finset.nnratCast_dens, hcard, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_pow, div_pow]

/-- **`k`-trial independent repetition failure probability.**
Drawing `k` independent uniformly random lines `Rs : Fin k → V`, the probability that all `k`
trials fail to return `some (P A)` is at most `(2 * δ / (1 - d / (|F| - 1))) ^ k`. -/
theorem bwLineRecover_repeat_fail_prob_le {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {P : V → F} {d : ℕ}
    (hP : HasLineDegree P d) (hd : d + 2 ≤ Fintype.card F) (oracle : V → F) (A : V) (k : ℕ) :
    (Finset.dens {Rs : Fin k → V | ∀ i : Fin k,
        bwLineRecover d oracle A (Rs i) ≠ some (P A)} : ℝ) ≤
      (2 * (Finset.dens {M : V | oracle M ≠ P M} : ℝ) /
        (1 - (d : ℝ) / ((Fintype.card F : ℝ) - 1))) ^ k := by
  have : Nonempty V := ⟨0⟩
  rw [dens_pi_forall k (fun R : V => bwLineRecover d oracle A R ≠ some (P A))]
  exact pow_le_pow_left₀ (NNRat.cast_nonneg _) (bwLineRecover_fail_prob_le hP hd oracle A) k

/-! ### 2. Permanent Self-Reduction over `ZMod p` -/

/-- The `n × n` matrix permanent over any field `F` has affine-line degree at most `n`
(via `Cslib.ForMathlib.Matrix.permanentLinePoly` from
`CslibFrontier.Foundations.Data.Matrix.Permanent.Line`). -/
theorem permanent_hasLineDegree (F : Type*) [Field F] (n : ℕ) :
    HasLineDegree (Matrix.permanent : Matrix (Fin n) (Fin n) F → F) n := fun A R => by
  have := natDegree_permanentLinePoly_le A R
  exact ⟨permanentLinePoly A R, by nat_degree, eval_permanentLinePoly A R⟩

/-- **Berlekamp–Welch high-noise permanent self-reduction over `ZMod p`.**
For prime `p` with `n + 2 ≤ p` and any oracle with uniform error rate
`δ = Finset.dens {M | oracle M ≠ M.permanent}`, a single uniformly random affine line recovers
`some A.permanent` with probability at least `1 - 2 * δ / (1 - n / (p - 1))`, upgrading Lipton's
`1 / (3 n)` error threshold to the constant-noise regime `δ < (1 - n / (p - 1)) / 2`
[GemmellSudan1992], [GuruswamiRudraSudan2019] (Theorem 24.4.5).
(Callers can apply `bwLineRecover_eq_some_of_hasLineDegree`, `bwLineRecover_prob_pos`,
`bwLineRecover_majority_unique`, and `bwLineRecover_repeat_fail_prob_le` directly via
`permanent_hasLineDegree`.) -/
theorem berlekampWelch_permanent_selfReduction {p n : ℕ} [Fact p.Prime]
    (hp : n + 2 ≤ p)
    (oracle : Matrix (Fin n) (Fin n) (ZMod p) → ZMod p)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    1 - 2 * (Finset.dens {M : Matrix (Fin n) (Fin n) (ZMod p) | oracle M ≠ M.permanent} : ℝ) /
        (1 - (n : ℝ) / ((p : ℝ) - 1)) ≤
      (Finset.dens {R : Matrix (Fin n) (Fin n) (ZMod p) |
        bwLineRecover n oracle A R = some A.permanent} : ℝ) := by
  have hd : n + 2 ≤ Fintype.card (ZMod p) := by rwa [ZMod.card]
  have h := bwLineRecover_prob_ge (permanent_hasLineDegree (ZMod p) n) hd oracle A
  rwa [ZMod.card] at h

/-- Bounded-error (`≥ 2 / 3`) worst-case permanent recovery over `ZMod p` when
`δ ≤ (1 - n / (p - 1)) / 6` [GemmellSudan1992]. -/
theorem berlekampWelch_permanent_selfReduction_two_thirds {p n : ℕ} [Fact p.Prime]
    (hp : n + 2 ≤ p)
    (oracle : Matrix (Fin n) (Fin n) (ZMod p) → ZMod p)
    (hδ : (Finset.dens {M : Matrix (Fin n) (Fin n) (ZMod p) | oracle M ≠ M.permanent} : ℝ) ≤
      (1 - (n : ℝ) / ((p : ℝ) - 1)) / 6)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    (2 / 3 : ℝ) ≤ (Finset.dens {R : Matrix (Fin n) (Fin n) (ZMod p) |
      bwLineRecover n oracle A R = some A.permanent} : ℝ) := by
  have hd : n + 2 ≤ Fintype.card (ZMod p) := by rwa [ZMod.card]
  have hδ' : (Finset.dens {M : Matrix (Fin n) (Fin n) (ZMod p) | oracle M ≠ M.permanent} : ℝ) ≤
      (1 - (n : ℝ) / ((Fintype.card (ZMod p) : ℝ) - 1)) / 6 := by
    rwa [ZMod.card]
  exact bwLineRecover_prob_ge_two_thirds (permanent_hasLineDegree (ZMod p) n) hd hδ' A

/-! ### 3. Quadratic and Cubic Ising Partition Function Self-Reduction over `ZMod p` -/

/-- An ordered pair of spin indices for a quadratic Ising interaction. -/
@[ext]
structure IsingEdge (n : ℕ) where
  /-- First spin vertex. -/
  v₁ : Fin n
  /-- Second spin vertex. -/
  v₂ : Fin n
  deriving DecidableEq

/-- An ordered triple of spin indices for a cubic Ising interaction. -/
@[ext]
structure IsingTriple (n : ℕ) where
  /-- First spin vertex. -/
  v₁ : Fin n
  /-- Second spin vertex. -/
  v₂ : Fin n
  /-- Third spin vertex. -/
  v₃ : Fin n
  deriving DecidableEq

/-- An interaction hypergraph on `n` Ising spins with `m₂` quadratic edges and `m₃` cubic
triples. -/
@[ext]
structure IsingHypergraph (n m₂ m₃ : ℕ) where
  /-- The `m₂` quadratic interaction pairs. -/
  edges : Fin m₂ → IsingEdge n
  /-- The `m₃` cubic interaction triples. -/
  triples : Fin m₃ → IsingTriple n

/-- Coupling weights for a quadratic and cubic Ising model on `n` spins with `m₂` quadratic edges
and `m₃` cubic triples over a scalar type `F`. -/
@[ext]
structure IsingCouplings (F : Type*) (n m₂ m₃ : ℕ) where
  /-- Local field weights on each of the `n` spins. -/
  field : Fin n → F
  /-- Quadratic coupling weights on each of the `m₂` edges. -/
  edge : Fin m₂ → F
  /-- Cubic coupling weights on each of the `m₃` triples. -/
  triple : Fin m₃ → F
  deriving DecidableEq

instance instFintypeIsingCouplings {F : Type*} [Fintype F] {n m₂ m₃ : ℕ} :
    Fintype (IsingCouplings F n m₂ m₃) :=
  Fintype.ofEquiv ((Fin n → F) × (Fin m₂ → F) × (Fin m₃ → F))
    { toFun := fun | (f, e, t) => ⟨f, e, t⟩
      invFun := fun c => (c.field, c.edge, c.triple)
      left_inv := fun | (_, _, _) => rfl
      right_inv := fun _ => rfl }

/-- Apply a function componentwise to all weights of an `IsingCouplings` record. -/
@[expose] def IsingCouplings.map {R S : Type*} {n m₂ m₃ : ℕ} (f : R → S)
    (c : IsingCouplings R n m₂ m₃) : IsingCouplings S n m₂ m₃ where
  field i := f (c.field i)
  edge e := f (c.edge e)
  triple t := f (c.triple t)

@[simp] theorem IsingCouplings.map_field {R S : Type*} {n m₂ m₃ : ℕ} (f : R → S)
    (c : IsingCouplings R n m₂ m₃) (i : Fin n) :
    (c.map f).field i = f (c.field i) :=
  rfl

@[simp] theorem IsingCouplings.map_edge {R S : Type*} {n m₂ m₃ : ℕ} (f : R → S)
    (c : IsingCouplings R n m₂ m₃) (e : Fin m₂) :
    (c.map f).edge e = f (c.edge e) :=
  rfl

@[simp] theorem IsingCouplings.map_triple {R S : Type*} {n m₂ m₃ : ℕ} (f : R → S)
    (c : IsingCouplings R n m₂ m₃) (t : Fin m₃) :
    (c.map f).triple t = f (c.triple t) :=
  rfl

section IsingCouplingsAlgebra

variable {F : Type*} {n m₂ m₃ : ℕ}

instance instZeroIsingCouplings [Zero F] : Zero (IsingCouplings F n m₂ m₃) where
  zero := ⟨0, 0, 0⟩

instance instAddIsingCouplings [Add F] : Add (IsingCouplings F n m₂ m₃) where
  add c d := ⟨c.field + d.field, c.edge + d.edge, c.triple + d.triple⟩

instance instNegIsingCouplings [Neg F] : Neg (IsingCouplings F n m₂ m₃) where
  neg c := ⟨-c.field, -c.edge, -c.triple⟩

instance instSubIsingCouplings [Sub F] : Sub (IsingCouplings F n m₂ m₃) where
  sub c d := ⟨c.field - d.field, c.edge - d.edge, c.triple - d.triple⟩

instance instSMulIsingCouplings {R : Type*} [SMul R F] : SMul R (IsingCouplings F n m₂ m₃) where
  smul a c := ⟨a • c.field, a • c.edge, a • c.triple⟩

@[simp] theorem IsingCouplings.zero_field [Zero F] :
    (0 : IsingCouplings F n m₂ m₃).field = 0 :=
  rfl

@[simp] theorem IsingCouplings.zero_edge [Zero F] :
    (0 : IsingCouplings F n m₂ m₃).edge = 0 :=
  rfl

@[simp] theorem IsingCouplings.zero_triple [Zero F] :
    (0 : IsingCouplings F n m₂ m₃).triple = 0 :=
  rfl

@[simp] theorem IsingCouplings.add_field [Add F] (c d : IsingCouplings F n m₂ m₃) :
    (c + d).field = c.field + d.field :=
  rfl

@[simp] theorem IsingCouplings.add_edge [Add F] (c d : IsingCouplings F n m₂ m₃) :
    (c + d).edge = c.edge + d.edge :=
  rfl

@[simp] theorem IsingCouplings.add_triple [Add F] (c d : IsingCouplings F n m₂ m₃) :
    (c + d).triple = c.triple + d.triple :=
  rfl

@[simp] theorem IsingCouplings.neg_field [Neg F] (c : IsingCouplings F n m₂ m₃) :
    (-c).field = -c.field :=
  rfl

@[simp] theorem IsingCouplings.neg_edge [Neg F] (c : IsingCouplings F n m₂ m₃) :
    (-c).edge = -c.edge :=
  rfl

@[simp] theorem IsingCouplings.neg_triple [Neg F] (c : IsingCouplings F n m₂ m₃) :
    (-c).triple = -c.triple :=
  rfl

@[simp] theorem IsingCouplings.sub_field [Sub F] (c d : IsingCouplings F n m₂ m₃) :
    (c - d).field = c.field - d.field :=
  rfl

@[simp] theorem IsingCouplings.sub_edge [Sub F] (c d : IsingCouplings F n m₂ m₃) :
    (c - d).edge = c.edge - d.edge :=
  rfl

@[simp] theorem IsingCouplings.sub_triple [Sub F] (c d : IsingCouplings F n m₂ m₃) :
    (c - d).triple = c.triple - d.triple :=
  rfl

@[simp] theorem IsingCouplings.smul_field {R : Type*} [SMul R F]
    (a : R) (c : IsingCouplings F n m₂ m₃) :
    (a • c).field = a • c.field :=
  rfl

@[simp] theorem IsingCouplings.smul_edge {R : Type*} [SMul R F]
    (a : R) (c : IsingCouplings F n m₂ m₃) :
    (a • c).edge = a • c.edge :=
  rfl

@[simp] theorem IsingCouplings.smul_triple {R : Type*} [SMul R F]
    (a : R) (c : IsingCouplings F n m₂ m₃) :
    (a • c).triple = a • c.triple :=
  rfl

instance instAddCommGroupIsingCouplings [AddCommGroup F] :
    AddCommGroup (IsingCouplings F n m₂ m₃) where
  add_assoc a b c := by ext i <;> simp only [IsingCouplings.add_field, IsingCouplings.add_edge,
    IsingCouplings.add_triple, Pi.add_apply, add_assoc]
  zero_add a := by ext i <;> simp only [IsingCouplings.add_field, IsingCouplings.add_edge,
    IsingCouplings.add_triple, IsingCouplings.zero_field, IsingCouplings.zero_edge,
    IsingCouplings.zero_triple, Pi.add_apply, Pi.zero_apply, zero_add]
  add_zero a := by ext i <;> simp only [IsingCouplings.add_field, IsingCouplings.add_edge,
    IsingCouplings.add_triple, IsingCouplings.zero_field, IsingCouplings.zero_edge,
    IsingCouplings.zero_triple, Pi.add_apply, Pi.zero_apply, add_zero]
  add_comm a b := by ext i <;> simp only [IsingCouplings.add_field, IsingCouplings.add_edge,
    IsingCouplings.add_triple, Pi.add_apply, add_comm]
  neg_add_cancel a := by ext i <;> simp only [IsingCouplings.add_field, IsingCouplings.add_edge,
    IsingCouplings.add_triple, IsingCouplings.neg_field, IsingCouplings.neg_edge,
    IsingCouplings.neg_triple, IsingCouplings.zero_field, IsingCouplings.zero_edge,
    IsingCouplings.zero_triple, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, neg_add_cancel]
  sub_eq_add_neg a b := by ext i <;> simp only [IsingCouplings.sub_field, IsingCouplings.sub_edge,
    IsingCouplings.sub_triple, IsingCouplings.add_field, IsingCouplings.add_edge,
    IsingCouplings.add_triple, IsingCouplings.neg_field, IsingCouplings.neg_edge,
    IsingCouplings.neg_triple, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleIsingCouplings {R : Type*} [Semiring R] [AddCommGroup F] [Module R F] :
    Module R (IsingCouplings F n m₂ m₃) where
  one_smul c := by ext i <;> simp only [IsingCouplings.smul_field, IsingCouplings.smul_edge,
    IsingCouplings.smul_triple, Pi.smul_apply, one_smul]
  mul_smul a b c := by ext i <;> simp only [IsingCouplings.smul_field, IsingCouplings.smul_edge,
    IsingCouplings.smul_triple, Pi.smul_apply, mul_smul]
  smul_zero a := by ext i <;> simp only [IsingCouplings.smul_field, IsingCouplings.smul_edge,
    IsingCouplings.smul_triple, IsingCouplings.zero_field, IsingCouplings.zero_edge,
    IsingCouplings.zero_triple, Pi.smul_apply, Pi.zero_apply, smul_zero]
  smul_add a c d := by ext i <;> simp only [IsingCouplings.smul_field, IsingCouplings.smul_edge,
    IsingCouplings.smul_triple, IsingCouplings.add_field, IsingCouplings.add_edge,
    IsingCouplings.add_triple, Pi.smul_apply, Pi.add_apply, smul_add]
  add_smul a b c := by ext i <;> simp only [IsingCouplings.smul_field, IsingCouplings.smul_edge,
    IsingCouplings.smul_triple, IsingCouplings.add_field, IsingCouplings.add_edge,
    IsingCouplings.add_triple, Pi.smul_apply, Pi.add_apply, add_smul]
  zero_smul c := by ext i <;> simp only [IsingCouplings.smul_field, IsingCouplings.smul_edge,
    IsingCouplings.smul_triple, IsingCouplings.zero_field, IsingCouplings.zero_edge,
    IsingCouplings.zero_triple, Pi.smul_apply, Pi.zero_apply, zero_smul]

end IsingCouplingsAlgebra

/-- The high-temperature quadratic and cubic Ising partition function on `G : IsingHypergraph`
with couplings `c : IsingCouplings F n m₂ m₃` over any commutative ring `F`:
`Z(G, c) = ∑ z : BitString n, (∏ i, (1 + c.field i * (-1)^(z i))) *`
`(∏ e, (1 + c.edge e * (-1)^(z e.v₁ ^^ z e.v₂))) *`
`(∏ t, (1 + c.triple t * (-1)^(z t.v₁ ^^ z t.v₂ ^^ z t.v₃)))`. -/
@[expose] def isingPartition {F : Type*} [CommRing F] {n m₂ m₃ : ℕ}
    (G : IsingHypergraph n m₂ m₃) (c : IsingCouplings F n m₂ m₃) : F :=
  ∑ z : BitString n,
    (∏ i : Fin n, (1 + c.field i * (-1 : F) ^ (z i).toNat)) *
    (∏ e : Fin m₂,
      (1 + c.edge e * (-1 : F) ^ ((z (G.edges e).v₁) ^^ (z (G.edges e).v₂)).toNat)) *
    (∏ t : Fin m₃,
      (1 + c.triple t *
        (-1 : F) ^ ((z (G.triples t).v₁) ^^ (z (G.triples t).v₂) ^^
          (z (G.triples t).v₃)).toNat))

/-- At zero couplings, the high-temperature Ising partition function equals `2 ^ n`. -/
theorem isingPartition_zero {F : Type*} [CommRing F] {n m₂ m₃ : ℕ}
    (G : IsingHypergraph n m₂ m₃) :
    isingPartition G (0 : IsingCouplings F n m₂ m₃) = (2 : F) ^ n := by
  unfold isingPartition
  simp only [IsingCouplings.zero_field, IsingCouplings.zero_edge, IsingCouplings.zero_triple,
    Pi.zero_apply, zero_mul, add_zero, Finset.prod_const_one, mul_one, Finset.sum_const,
    Finset.card_univ, Cslib.BitString.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Ring homomorphisms commute with `isingPartition`. -/
theorem map_isingPartition {R S : Type*} [CommRing R] [CommRing S] {n m₂ m₃ : ℕ}
    (f : R →+* S) (G : IsingHypergraph n m₂ m₃) (c : IsingCouplings R n m₂ m₃) :
    f (isingPartition G c) = isingPartition G (c.map f) := by
  unfold isingPartition
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [map_mul, map_prod, map_add, map_one, map_pow, map_neg,
    IsingCouplings.map_field, IsingCouplings.map_edge, IsingCouplings.map_triple]

/-- The univariate polynomial obtained by restricting `isingPartition G` to the affine line
`t ↦ c + t • r` in `IsingCouplings R n m₂ m₃`. -/
@[expose] noncomputable def isingPartitionLinePoly {R : Type*} [CommRing R] {n m₂ m₃ : ℕ}
    (G : IsingHypergraph n m₂ m₃) (c r : IsingCouplings R n m₂ m₃) : R[X] :=
  isingPartition G (c.map Polynomial.C + (Polynomial.X : R[X]) • r.map Polynomial.C)

/-- Evaluating `isingPartitionLinePoly G c r` at `t : R` recovers `isingPartition G (c + t • r)`. -/
theorem isingPartitionLinePoly_eval {R : Type*} [CommRing R] {n m₂ m₃ : ℕ}
    (G : IsingHypergraph n m₂ m₃) (c r : IsingCouplings R n m₂ m₃) (t : R) :
    (isingPartitionLinePoly G c r).eval t = isingPartition G (c + t • r) := by
  unfold isingPartitionLinePoly
  change (Polynomial.evalRingHom t)
    (isingPartition G (c.map Polynomial.C + (Polynomial.X : R[X]) • r.map Polynomial.C)) = _
  rw [map_isingPartition]
  congr 1
  ext i <;>
    simp only [IsingCouplings.map_field, IsingCouplings.map_edge, IsingCouplings.map_triple,
      IsingCouplings.add_field, IsingCouplings.add_edge, IsingCouplings.add_triple,
      IsingCouplings.smul_field, IsingCouplings.smul_edge, IsingCouplings.smul_triple,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- `isingPartitionLinePoly G c r` has degree strictly less than `n + m₂ + m₃ + 1`. -/
theorem isingPartitionLinePoly_degree_lt {R : Type*} [CommRing R] {n m₂ m₃ : ℕ}
    (G : IsingHypergraph n m₂ m₃) (c r : IsingCouplings R n m₂ m₃) :
    (isingPartitionLinePoly G c r).degree < ((n + m₂ + m₃) + 1 : ℕ) := by
  unfold isingPartitionLinePoly isingPartition
  simp only [IsingCouplings.add_field, IsingCouplings.add_edge, IsingCouplings.add_triple,
    IsingCouplings.smul_field, IsingCouplings.smul_edge, IsingCouplings.smul_triple,
    IsingCouplings.map_field, IsingCouplings.map_edge, IsingCouplings.map_triple,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nat_degree

/-- The quadratic and cubic Ising partition function over any field `F` has affine-line degree at
most `n + m₂ + m₃`. -/
theorem isingPartition_hasLineDegree (F : Type*) [Field F] {n m₂ m₃ : ℕ}
    (G : IsingHypergraph n m₂ m₃) :
    HasLineDegree (isingPartition G : IsingCouplings F n m₂ m₃ → F) (n + m₂ + m₃) := fun c r =>
  ⟨isingPartitionLinePoly G c r, isingPartitionLinePoly_degree_lt G c r,
    isingPartitionLinePoly_eval G c r⟩

/-- **Berlekamp–Welch high-noise Ising partition function self-reduction over `ZMod p`.**
For prime `p` with `n + m₂ + m₃ + 2 ≤ p` and any oracle with uniform error rate
`δ = Finset.dens {x | oracle x ≠ isingPartition G x}`, a single uniformly random line recovers
`some (isingPartition G c)` with probability at least
`1 - 2 * δ / (1 - (n + m₂ + m₃) / (p - 1))`.
(Callers can apply `bwLineRecover_eq_some_of_hasLineDegree`, `bwLineRecover_prob_pos`,
`bwLineRecover_prob_ge_two_thirds`, `bwLineRecover_majority_unique`, and
`bwLineRecover_repeat_fail_prob_le` directly via `isingPartition_hasLineDegree`.) -/
theorem berlekampWelch_isingPartition_selfReduction {p n m₂ m₃ : ℕ} [Fact p.Prime]
    (G : IsingHypergraph n m₂ m₃)
    (hp : n + m₂ + m₃ + 2 ≤ p)
    (oracle : IsingCouplings (ZMod p) n m₂ m₃ → ZMod p)
    (c : IsingCouplings (ZMod p) n m₂ m₃) :
    1 - 2 * (Finset.dens {x : IsingCouplings (ZMod p) n m₂ m₃ |
          oracle x ≠ isingPartition G x} : ℝ) /
        (1 - ((n + m₂ + m₃ : ℕ) : ℝ) / ((p : ℝ) - 1)) ≤
      (Finset.dens {r : IsingCouplings (ZMod p) n m₂ m₃ |
        bwLineRecover (n + m₂ + m₃) oracle c r = some (isingPartition G c)} : ℝ) := by
  have hd : (n + m₂ + m₃) + 2 ≤ Fintype.card (ZMod p) := by rwa [ZMod.card]
  have h := bwLineRecover_prob_ge (isingPartition_hasLineDegree (ZMod p) G) hd oracle c
  rwa [ZMod.card] at h

/-! ### 4. Hiding-Free Additive-to-Multiplicative Approximation Reduction -/

/-- **Anti-concentration additive-to-multiplicative reduction.**
On any finite ensemble `Ω`, if `p : Ω → ℝ` satisfies anti-concentration
`β ≤ Finset.dens {ω | α * scale ≤ p ω}` (with `0 < α`, `0 < scale`) and an estimator `q : Ω → ℝ`
satisfies average additive error `𝔼 ω, |q ω - p ω| ≤ η * scale`, then for any relative error
tolerance `μ > 0`, `q` achieves strict multiplicative error `|q ω - p ω| < μ * p ω` on a set of
density at least `β - η / (μ * α)` [BremnerMontanaroShepherd2016],
[BremnerMontanaroShepherd2017]. -/
theorem anticoncentration_additive_to_mult_approx {Ω : Type*} [Fintype Ω]
    {p q : Ω → ℝ} {α β scale η μ : ℝ}
    (hα : 0 < α) (hscale : 0 < scale) (hμ : 0 < μ)
    (hanti : β ≤ (Finset.dens {ω : Ω | α * scale ≤ p ω} : ℝ))
    (hadd : 𝔼 ω : Ω, |q ω - p ω| ≤ η * scale) :
    β - η / (μ * α) ≤ (Finset.dens {ω : Ω | |q ω - p ω| < μ * p ω} : ℝ) := by
  classical
  cases isEmpty_or_nonempty Ω with
  | inl hE =>
    have hη_nonneg : 0 ≤ η := by
      have h0 : (0 : ℝ) ≤ η * scale := by
        calc (0 : ℝ) = 𝔼 ω : Ω, |q ω - p ω| := by simp only [Finset.univ_eq_empty, expect_empty]
          _ ≤ η * scale := hadd
      exact nonneg_of_mul_nonneg_left h0 hscale
    have hβ_le : β ≤ 0 := by
      simpa only [Finset.dens_empty, Finset.univ_eq_empty, Finset.filter_empty,
        NNRat.cast_zero] using hanti
    have hdiv : 0 ≤ η / (μ * α) := div_nonneg hη_nonneg (mul_pos hμ hα).le
    have htarget : (Finset.dens {ω : Ω | |q ω - p ω| < μ * p ω} : ℝ) = 0 := by
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.dens_empty, NNRat.cast_zero]
    rw [htarget]
    linarith
  | inr hNE =>
    let A : Finset Ω := {ω | α * scale ≤ p ω}
    let B : Finset Ω := {ω | μ * α * scale ≤ |q ω - p ω|}
    let G : Finset Ω := {ω | |q ω - p ω| < μ * p ω}
    have hdens_union : (Finset.dens A : ℝ) ≤ (Finset.dens G : ℝ) + (Finset.dens B : ℝ) := by
      have hcard : A.card ≤ G.card + B.card := Finset.card_filter_le_add Finset.univ fun ω _ hω =>
        (lt_or_ge |q ω - p ω| (μ * α * scale)).imp
          (fun hB => lt_of_lt_of_le hB (mul_assoc μ α scale ▸ mul_le_mul_of_nonneg_left hω hμ.le))
          id
      have hΩ : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
      rw [Finset.nnratCast_dens, Finset.nnratCast_dens, Finset.nnratCast_dens, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hΩ.le
    have hB_le : (Finset.dens B : ℝ) ≤ η / (μ * α) := by
      have hmk := Fintype.mul_dens_filter_le_expect
        (f := fun ω : Ω => |q ω - p ω|) (fun _ => abs_nonneg _) (μ * α * scale)
      have hpos : 0 < μ * α * scale := mul_pos (mul_pos hμ hα) hscale
      have hstep : (Finset.dens B : ℝ) ≤ (η * scale) / (μ * α * scale) := by
        rw [le_div_iff₀ hpos, mul_comm]
        exact hmk.trans hadd
      have hsimp : (η * scale) / (μ * α * scale) = η / (μ * α) := by field_simp
      rwa [hsimp] at hstep
    linarith

private theorem expect_abs_pmf_sub_eq_two_mul_expect_dist {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P Q : Ω → PMF ι) :
    𝔼 pair : Ω × ι, |(Q pair.1 pair.2).toReal - (P pair.1 pair.2).toReal| =
      (2 * 𝔼 ω : Ω, dist (Q ω) (P ω)) * (1 / (Fintype.card ι : ℝ)) := by
  rw [Fintype.expect_prod_type]
  have hinner : ∀ ω : Ω,
      𝔼 x : ι, |(Q ω x).toReal - (P ω x).toReal| =
        (2 * dist (Q ω) (P ω)) * (1 / (Fintype.card ι : ℝ)) := by
    intro ω
    rw [Fintype.expect_eq_sum_div_card]
    have hdist : dist (Q ω) (P ω) =
        (∑ x : ι, |(Q ω x).toReal - (P ω x).toReal|) / 2 :=
      Cslib.Probability.PMF.dist_eq (Q ω) (P ω)
    rw [hdist]
    ring
  calc 𝔼 ω : Ω, 𝔼 x : ι, |(Q ω x).toReal - (P ω x).toReal|
      = 𝔼 ω : Ω, ((2 * dist (Q ω) (P ω)) * (1 / (Fintype.card ι : ℝ))) :=
        Finset.expect_congr rfl fun ω _ => hinner ω
    _ = (𝔼 ω : Ω, (2 * dist (Q ω) (P ω))) * (1 / (Fintype.card ι : ℝ)) := by
        rw [← Finset.expect_mul]
    _ = (2 * 𝔼 ω : Ω, dist (Q ω) (P ω)) * (1 / (Fintype.card ι : ℝ)) := by
        rw [← Finset.mul_expect]

/-- **Statistical-distance-to-multiplicative reduction for anti-concentrated finite `PMF`
ensembles.**
For any nonempty finite outcome space `ι` (in particular `BitString n`, where
`Fintype.card (BitString n) = 2 ^ n`), if `P, Q : Ω → PMF ι` satisfy expected statistical distance
`𝔼 ω, dist (Q ω) (P ω) ≤ ε` and `P` satisfies joint anti-concentration
`β ≤ Finset.dens {(ω, x) | α / |ι| ≤ (P ω x).toReal}`, then for any `μ > 0`, `Q` achieves
multiplicative error `|(Q ω x).toReal - (P ω x).toReal| < μ * (P ω x).toReal` on a set of
pairs `(ω, x)` of density at least `β - (2 * ε) / (μ * α)`. -/
theorem pmf_anticoncentration_dist_to_mult_approx {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    [Nonempty ι] {P Q : Ω → PMF ι} {α β ε μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ)
    (hanti : β ≤ (Finset.dens {pair : Ω × ι |
      α / (Fintype.card ι : ℝ) ≤ (P pair.1 pair.2).toReal} : ℝ))
    (hdist : 𝔼 ω : Ω, dist (Q ω) (P ω) ≤ ε) :
    β - (2 * ε) / (μ * α) ≤
      (Finset.dens {pair : Ω × ι |
        |(Q pair.1 pair.2).toReal - (P pair.1 pair.2).toReal| <
          μ * (P pair.1 pair.2).toReal} : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hscale : (0 : ℝ) < 1 / (Fintype.card ι : ℝ) := by positivity
  have hanti' : β ≤ (Finset.dens {pair : Ω × ι |
      α * (1 / (Fintype.card ι : ℝ)) ≤ (P pair.1 pair.2).toReal} : ℝ) := by
    simpa only [mul_one_div] using hanti
  have hadd : 𝔼 pair : Ω × ι,
      |(Q pair.1 pair.2).toReal - (P pair.1 pair.2).toReal| ≤
      (2 * ε) * (1 / (Fintype.card ι : ℝ)) := by
    rw [expect_abs_pmf_sub_eq_two_mul_expect_dist]
    exact mul_le_mul_of_nonneg_right (by linarith) hscale.le
  exact anticoncentration_additive_to_mult_approx hα hscale hμ hanti' hadd

end Cslib.Quantum.IQP
