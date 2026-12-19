/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Quantum.QROM.GamePlaying
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Quantum.QROM.O2H
import CslibFrontier.Crypto.Quantum.QROM.SeqAugment
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product-Distribution Measure-and-Reprogram and Quantum Product-Oracle Switching

This module extends `CslibFrontier.Crypto.Quantum.QROM.{MeasureReprogram, GamePlaying}` with
scheme-independent QROM reductions for i.i.d. product random oracles `PMF.pi (fun _ : ι => ν)`:

1. **Product-distribution Measure-and-Reprogram** (`productROGame`, `weightedMRSimGame`,
   `trapdoorMRSimGame`, `dfms19_measure_and_reprogram_pi`, `weightedMRSimGame_snd_advantage_le`):
   generalizes `Cslib.Crypto.QROM.dfms19_measure_and_reprogram` from uniform oracles to arbitrary
   i.i.d. product random oracles `PMF.pi (fun _ => ν)`, and bounds the single-target switch of the
   reprogrammed challenge `Θ` from `ν` to uniform by `dist ν (PMF.uniformOfFintype α)`.
2. **Unconditional domain-size-independent quantum product-oracle switching**
   (`exists_min_mixture`, `mixtureOracle_qrom_advantage_le`, `productOracle_qrom_advantage_le`,
   `productOracle_mrReal_advantage_le`): via a maximal-coupling `min`-mixture decomposition and
   independent Bernoulli reprogramming inside `Cslib.Crypto.QROM.o2h_multi_target_hiding`, proves
   that replacing `PMF.pi (fun _ => p)` by `PMF.pi (fun _ => q)` shifts any `q`-query
   `QuantumOracleAlg`'s acceptance probability by at most `4 * q * √(dist p q)` (independent of
   domain size `|ι|`), and lifts this via `seqQueryAugment` (`m = 1`) to `H`-dependent forgery
   predicates with error `4 * (q + 1) * √(dist p q)`.
3. **Combined single-stage QROM reduction to trapdoor-simulated oracles**
   (`mrRealGame_le_trapdoorMRSimGame`): combines product-oracle switching, product-distribution
   Measure-and-Reprogram, and single-target uniformity into an axiom-free bound on single-stage
   unitary `QuantumOracleAlg`s (without signing-oracle queries; `trapdoorMRSimGame` uses the
   algebraic branch average `mrSimProb`, matching `MeasureReprogram.lean` / `GamePlaying.lean`).

## Main definitions

* `Cslib.Crypto.QROM.productROGame`: QROM forgery game under an i.i.d. oracle `PMF.pi`.
* `Cslib.Crypto.QROM.weightedMRSimGame`, `Cslib.Crypto.QROM.trapdoorMRSimGame`: weighted
  Measure-and-Reprogram simulator game with independent oracle law `μ_H` and challenge law `μ_Θ`
  (respectively uniform `Θ` for `trapdoorMRSimGame`).

## Main results

* `Cslib.Crypto.QROM.dfms19_measure_and_reprogram_pi`: `(2q + 1)²` Measure-and-Reprogram bound
  for arbitrary i.i.d. product oracles `PMF.pi (fun _ => ν)`.
* `Cslib.Crypto.QROM.weightedMRSimGame_snd_advantage_le`: single-challenge oracle-law switching
  inside `weightedMRSimGame`.
* `Cslib.Crypto.QROM.exists_min_mixture`: total-variation `min`-mixture decomposition for finite
  `PMF`s with `0 < dist p q < 1`.
* `Cslib.Crypto.QROM.mixtureOracle_qrom_advantage_le`,
  `Cslib.Crypto.QROM.productOracle_qrom_advantage_le`,
  `Cslib.Crypto.QROM.productOracle_mrReal_advantage_le`: domain-size-independent
  `4 * q * √(dist p q)` quantum product-oracle switching bounds on `QuantumOracleAlg`.
* `Cslib.Crypto.QROM.mrRealGame_le_trapdoorMRSimGame`: unconditional QROM reduction from
  `mrRealGame` to `trapdoorMRSimGame`.

## References

* [A. Ambainis, M. Hamburg, and D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019 (locator not verified).
* [J. Don, S. Fehr, C. Majenz, and C. Schaffner, *Security of the Fiat–Shamir Transformation in
  the Quantum Random-Oracle Model*][DFMS2019], CRYPTO 2019 (locator not verified).
* [K. A. Jackson and C. A. Miller, *Bounding the security of the FALCON signature scheme in the
  quantum random oracle model*][JacksonMiller2026], IACR ePrint 2026/3034 (`arXiv:2611.33666v2`,
  revised 2026-12-14), Section 4.1 (Lemma 7, p. 15).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Crypto Cslib.Quantum Cslib.Probability
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Product-Distribution Measure-and-Reprogram -/

section ProductMR

variable {ι V W α Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α]

/-- Real QROM forgery game against an i.i.d. product random oracle `PMF.pi (fun _ : ι => ν)`. -/
noncomputable abbrev productROGame
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (ν : PMF α) : Game :=
  jointQromGame step (PMF.pi fun _ : ι => ν) id id (fun _ => A)
    (fun H => univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)
    (fun _ _ => hinit)

/-- Weighted Measure-and-Reprogram branch-average game with oracle distribution `μ_H` and
independent reprogrammed-challenge distribution `μ_Θ`. -/
noncomputable def weightedMRSimGame
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (μ_H : PMF (ι → α)) (μ_Θ : PMF α) : Game :=
  coinGame
    (∑ H : ι → α, (μ_H H).toReal *
      ∑ Θ : α, (μ_Θ Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀)
    (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (sum_nonneg fun _ _ => mrSimProb_nonneg ..)))
    (Cslib.Probability.PMF.sum_toReal_mul_le_of_support μ_H fun H _ =>
      Cslib.Probability.PMF.sum_toReal_mul_le_of_support μ_Θ fun Θ _ =>
        (sum_mrSimProb_le_norm_sq step A outX outZ pred H Θ).trans
          (pow_le_one₀ (norm_nonneg A.init) hinit))

/-- Success probability of `weightedMRSimGame`. -/
@[simp, scoped grind =]
theorem succProbability_weightedMRSimGame
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (μ_H : PMF (ι → α)) (μ_Θ : PMF α) :
    Game.succProbability (weightedMRSimGame step A hinit outX outZ pred μ_H μ_Θ) =
      Real.toNNReal (∑ H : ι → α, (μ_H H).toReal *
        ∑ Θ : α, (μ_Θ Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀) :=
  succProbability_coinGame ..

/-- Trapdoor Measure-and-Reprogram simulator game: oracle `H` drawn from `PMF.pi (fun _ => ν)`
(e.g., `syndromeDist`) and reprogrammed target `Θ` drawn uniformly from `α`. -/
noncomputable abbrev trapdoorMRSimGame [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (ν : PMF α) : Game :=
  weightedMRSimGame step A hinit outX outZ pred (PMF.pi fun _ : ι => ν)
    (PMF.uniformOfFintype α)

private def swapOracleCoord (x₀ : ι) : ((ι → α) × α) ≃ ((ι → α) × α) :=
  Function.Involutive.toPerm (fun p : (ι → α) × α => (Function.update p.1 x₀ p.2, p.1 x₀))
    (fun ⟨H, Θ⟩ => by
      simp only [Function.update_self, Function.update_idem, Function.update_eq_self])

omit [Fintype V] [Fintype W] [Fintype α] in
private theorem pi_mul_swapOracleCoord [Finite α] (ν : PMF α) (x₀ : ι) (H : ι → α) (Θ : α) :
    PMF.pi (fun _ : ι => ν) (Function.update H x₀ Θ) * ν (H x₀) =
      PMF.pi (fun _ : ι => ν) H * ν Θ := by
  simp only [PMF.pi_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x₀), Function.update_self,
    ← Finset.mul_prod_erase _ (fun i => ν (H i)) (Finset.mem_univ x₀)]
  have hprod : ∏ i ∈ univ.erase x₀, ν (Function.update H x₀ Θ i) =
      ∏ i ∈ univ.erase x₀, ν (H i) :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hprod]
  ring

omit [Fintype V] [Fintype W] in
private theorem sum_pi_resample_coord (ν : PMF α) (x₀ : ι) (F : α → (ι → α) → ℝ) :
    (∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal * F (H x₀) H) =
      ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
        ∑ Θ : α, (ν Θ).toReal * F Θ (Function.update H x₀ Θ) := by
  have h1 : (∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal * F (H x₀) H) =
      ∑ p : (ι → α) × α, (PMF.pi (fun _ : ι => ν) p.1 * ν p.2).toReal * F (p.1 x₀) p.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun H _ => ?_
    simp_rw [ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
  rw [h1, ← Equiv.sum_comp (swapOracleCoord x₀), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Θ _ => ?_
  change (PMF.pi (fun _ : ι => ν) (Function.update H x₀ Θ) * ν (H x₀)).toReal *
      F (Function.update H x₀ Θ x₀) (Function.update H x₀ Θ) = _
  rw [pi_mul_swapOracleCoord, Function.update_self, ENNReal.toReal_mul, mul_assoc]

/-- **Product-distribution Measure-and-Reprogram bound** (generalizing
`dfms19_measure_and_reprogram` to arbitrary i.i.d. oracles `PMF.pi (fun _ : ι => ν)`):
`Pr[productROGame ν] ≤ (2 * A.queries + 1)² * Pr[weightedMRSimGame (PMF.pi ν) ν]`. -/
theorem dfms19_measure_and_reprogram_pi
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (ν : PMF α) :
    Game.succProbability (productROGame step A hinit outX outZ pred ν) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ≥0) ^ 2 *
        Game.succProbability
          (weightedMRSimGame step A hinit outX outZ pred (PMF.pi fun _ : ι => ν) ν) := by
  rw [← NNReal.coe_le_coe]
  simp only [succProbability_jointQromGame, succProbability_weightedMRSimGame, NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_natCast, id_eq]
  have hnn1 : 0 ≤ ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
      measureProb (A.run step H)
        (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true) :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _)
  have hnn2 : 0 ≤ ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
      ∑ Θ : α, (ν Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀ :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (sum_nonneg fun _ _ => mrSimProb_nonneg ..))
  rw [Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2]
  calc
    ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
        measureProb (A.run step H)
          (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)
        = ∑ x₀ : ι, ∑ H : ι → α,
            (PMF.pi (fun _ : ι => ν) H).toReal *
              measureProb (A.run step H) (mrAcc outX outZ pred x₀ (H x₀)) := by
          simp_rw [measureProb_filter_pred_eq_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
    _ = ∑ x₀ : ι, ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
            ∑ Θ : α, (ν Θ).toReal *
              measureProb (A.run step (Function.update H x₀ Θ)) (mrAcc outX outZ pred x₀ Θ) :=
          sum_congr rfl fun x₀ _ =>
            sum_pi_resample_coord ν x₀ fun Θ H =>
              measureProb (A.run step H) (mrAcc outX outZ pred x₀ Θ)
    _ ≤ ∑ x₀ : ι, ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
          ∑ Θ : α, (ν Θ).toReal *
            (((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * mrSimProb step A outX outZ pred H Θ x₀) :=
          sum_le_sum fun x₀ _ => sum_le_sum fun H _ =>
            mul_le_mul_of_nonneg_left (sum_le_sum fun Θ _ =>
              mul_le_mul_of_nonneg_left (dfms19_pointwise_le step A outX outZ pred H x₀ Θ)
                ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    _ = ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 *
          ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
            ∑ Θ : α, (ν Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀ := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
          refine sum_congr rfl fun H _ => ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun Θ _ => sum_congr rfl fun x₀ _ => by ring

/-- Switching the reprogrammed challenge law `μ_Θ` in `weightedMRSimGame` from `ν₁` to `ν₂`
incurs at most `dist ν₁ ν₂` (single-sample statistical distance, independent of `A.queries` and
domain size `|ι|`). -/
theorem weightedMRSimGame_snd_advantage_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (μ_H : PMF (ι → α)) (ν₁ ν₂ : PMF α) :
    Game.advantage
        (weightedMRSimGame step A hinit outX outZ pred μ_H ν₁)
        (weightedMRSimGame step A hinit outX outZ pred μ_H ν₂) ≤
      Real.toNNReal (dist ν₁ ν₂) := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Real.coe_toNNReal _ dist_nonneg]
  simp only [succProbability_weightedMRSimGame]
  have hnn (ν : PMF α) : 0 ≤ ∑ H : ι → α, (μ_H H).toReal *
      ∑ Θ : α, (ν Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀ :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (sum_nonneg fun _ _ => mrSimProb_nonneg ..))
  rw [Real.coe_toNNReal _ (hnn ν₁), Real.coe_toNNReal _ (hnn ν₂), ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine Cslib.Probability.PMF.abs_sum_toReal_mul_le_of_support μ_H fun H _ => ?_
  let g (Θ : α) : ℝ := ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀
  have hshift (ν : PMF α) :
      (∑ Θ : α, (ν Θ).toReal * (g Θ - 1 / 2)) = (∑ Θ : α, (ν Θ).toReal * g Θ) - 1 / 2 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
  have hbound (Θ : α) : |g Θ - 1 / 2| ≤ 1 / 2 := by
    have h0 : 0 ≤ g Θ := sum_nonneg fun _ _ => mrSimProb_nonneg ..
    have h1 : g Θ ≤ 1 := (sum_mrSimProb_le_norm_sq step A outX outZ pred H Θ).trans
      (pow_le_one₀ (norm_nonneg A.init) hinit)
    rw [abs_le]
    constructor <;> linarith
  have hdist := Cslib.Probability.PMF.abs_sum_mul_sub_le ν₁ ν₂ (fun Θ => g Θ - 1 / 2) hbound
  rw [hshift ν₁, hshift ν₂] at hdist
  simpa only [sub_sub_sub_cancel_right, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), one_mul]
    using hdist

end ProductMR

/-! ### Section 2: Unconditional Domain-Size-Independent Quantum Product-Oracle Switching -/

section ProductOracleSwitching

variable {ι V W α : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α]

omit [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] in
private theorem pi_bind_bernoulli_select [Finite α] (w r p : PMF α) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hp : ∀ a, p a = ENNReal.ofReal (1 - δ) * w a + ENNReal.ofReal δ * r a) :
    let coinδ : PMF Bool := Cslib.Probability.PMF.coin ⟨δ, hδ0, hδ1⟩
    let ν : PMF ((ι → Bool) × (ι → α)) :=
      (PMF.pi fun _ : ι => coinδ).bind fun b => (PMF.pi fun _ : ι => r).map (b, ·)
    ((PMF.pi fun _ : ι => w).bind fun H =>
      ν.map fun ω i => if ω.1 i then ω.2 i else H i) = PMF.pi fun _ : ι => p := by
  intro coinδ ν
  have h1 : (w.bind fun a => coinδ.bind fun b => r.map fun c => if b then c else a) = p := by
    ext x
    have hstep (a : α) :
        (coinδ.bind fun b => r.map fun c => if b then c else a) x =
          ENNReal.ofReal (1 - δ) * PMF.pure a x + ENNReal.ofReal δ * r x := by
      rw [PMF.bind_apply, tsum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      dsimp only [coinδ]
      rw [show (fun c : α => c) = id from rfl, PMF.map_id,
        show (fun _ : α => a) = Function.const α a from rfl, PMF.map_const,
        Cslib.Probability.PMF.coin_apply, Cslib.Probability.PMF.coin_apply,
        ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
    rw [PMF.bind_apply]
    simp_rw [hstep, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, w.tsum_coe, one_mul,
      show (∑' a, w a * (ENNReal.ofReal (1 - δ) * PMF.pure a x)) = ENNReal.ofReal (1 - δ) * w x by
        rw [tsum_eq_single x (fun a ha => by simp [PMF.pure_apply, ha.symm])]
        simp [PMF.pure_apply, mul_comm],
      hp x]
  symm
  calc PMF.pi (fun _ : ι => p)
      = PMF.pi (fun _ : ι => w.bind fun a => coinδ.bind fun b =>
          r.map fun c => if b then c else a) := by simp only [h1]
    _ = (PMF.pi fun _ : ι => w).bind fun H =>
          (PMF.pi fun _ : ι => coinδ).bind fun b =>
            (PMF.pi fun _ : ι => r).map fun R i => if b i then R i else H i := by
          simp_rw [Cslib.Probability.PMF.pi_bind, Cslib.Probability.PMF.pi_map]
    _ = (PMF.pi fun _ : ι => w).bind fun H =>
          ν.map fun ω i => if ω.1 i then ω.2 i else H i := by
          simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- **Mixture product-oracle QROM switching** (domain-size-independent):
if `p = (1 - δ) • w + δ • r` pointwise (`0 ≤ δ ≤ 1`), then any `q`-query `QuantumOracleAlg`
distinguishes `PMF.pi (fun _ => p)` from `PMF.pi (fun _ => w)` with advantage at most
`2 * q * √δ`. -/
theorem mixtureOracle_qrom_advantage_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (w r p : PMF α) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hp : ∀ a, p a = ENNReal.ofReal (1 - δ) * w a + ENNReal.ofReal δ * r a)
    (acc : Finset (ι × V × W)) :
    Game.advantage
        (randOracleGame step A hinit (PMF.pi fun _ : ι => p) id acc)
        (randOracleGame step A hinit (PMF.pi fun _ : ι => w) id acc) ≤
      2 * (A.queries : ℝ≥0) * NNReal.sqrt (Real.toNNReal δ) := by
  let coinδ : PMF Bool := Cslib.Probability.PMF.coin ⟨δ, hδ0, hδ1⟩
  let ν : PMF ((ι → Bool) × (ι → α)) :=
    (PMF.pi fun _ : ι => coinδ).bind fun b => (PMF.pi fun _ : ι => r).map (b, ·)
  let G (H : ι → α) (ω : (ι → Bool) × (ι → α)) : ι → α := fun i => if ω.1 i then ω.2 i else H i
  let S (ω : (ι → Bool) × (ι → α)) : Finset ι := univ.filter fun i => ω.1 i = true
  have hlaw := pi_bind_bernoulli_select (ι := ι) w r p δ hδ0 hδ1 hp
  have hmarg (i : ι) : (∑ ω : (ι → Bool) × (ι → α), if i ∈ S ω then (ν ω).toReal else 0) ≤ δ := by
    have hmap : ν.map (fun ω => ω.1 i) = coinδ := by
      simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def]
      simp_rw [show ∀ b : ι → Bool, (fun _ : ι → α => b i) = Function.const (ι → α) (b i) from
        fun _ => rfl, PMF.map_const]
      exact Cslib.Probability.PMF.pi_map_eval (fun _ : ι => coinδ) i
    have htrue := congrArg (fun q : PMF Bool => (q true).toReal) hmap
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun ω _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
      Cslib.Probability.PMF.coin_apply_toReal, ite_eq_left rfl] at htrue
    refine le_of_eq ((sum_congr rfl fun ω _ => ?_).trans htrue)
    simp only [S, mem_filter, mem_univ, true_and]
    by_cases hb : ω.1 i = true
    · rw [ite_eq_left hb, ite_eq_left hb.symm]
    · rw [ite_eq_right hb, ite_eq_right (fun h => hb h.symm), ENNReal.toReal_zero]
  have hfixed (H : ι → α) :
      |(∑ ω : (ι → Bool) × (ι → α), (ν ω).toReal * measureProb (A.run step (G H ω)) acc) -
        measureProb (A.run step H) acc| ≤ 2 * (A.queries : ℝ) * Real.sqrt δ :=
    o2h_multi_target_hiding step A hinit H ν (G H) S
      (fun ω _ i hi => by
        have hnot : ω.1 i ≠ true := fun ht => hi (mem_filter.mpr ⟨mem_univ i, ht⟩)
        simp only [G, hnot, Bool.false_eq_true, ↓reduceIte])
      hmarg acc
  have hp_eq :
      (∑ F : ι → α, (PMF.pi (fun _ : ι => p) F).toReal * measureProb (A.run step F) acc) =
        ∑ H : ι → α, (PMF.pi (fun _ : ι => w) H).toReal *
          ∑ ω : (ι → Bool) × (ι → α), (ν ω).toReal * measureProb (A.run step (G H ω)) acc := by
    have h1 := Cslib.Probability.PMF.tsum_bind_toReal_mul (PMF.pi fun _ : ι => w) (Set.toFinite _)
      (fun H => ν.map (G H)) (fun _ _ => Set.toFinite _)
      (fun F => measureProb (A.run step F) acc)
    have h2 (H : ι → α) := Cslib.Probability.PMF.tsum_map_toReal_mul ν (Set.toFinite _) (G H)
      (fun F => measureProb (A.run step F) acc)
    simp only [tsum_fintype] at h1 h2
    rw [← hlaw]
    exact h1.trans (sum_congr rfl fun H _ => congrArg _ (h2 H))
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  simp only [succProbability_jointQromGame, id_eq, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_natCast, Real.coe_sqrt, Real.coe_toNNReal _ hδ0]
  have hnn (q : PMF α) : 0 ≤ ∑ F : ι → α, (PMF.pi (fun _ : ι => q) F).toReal *
      measureProb (A.run step F) acc :=
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _)
  rw [Real.coe_toNNReal _ (hnn p), Real.coe_toNNReal _ (hnn w), hp_eq, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact Cslib.Probability.PMF.abs_sum_toReal_mul_le_of_support (PMF.pi fun _ : ι => w)
    fun H _ => hfixed H

/-- **Total-variation maximal-coupling `min`-mixture decomposition**: any two finite distributions
`p, q : PMF α` with `0 < dist p q < 1` decompose as `(1 - Δ) • w + Δ • r_p` and
`(1 - Δ) • w + Δ • r_q` sharing common overlap distribution `w` with `Δ = dist p q`. -/
theorem exists_min_mixture (p q : PMF α) (hpos : 0 < dist p q) (hlt : dist p q < 1) :
    ∃ w rp rq : PMF α,
      (∀ a, p a = ENNReal.ofReal (1 - dist p q) * w a + ENNReal.ofReal (dist p q) * rp a) ∧
      (∀ a, q a = ENNReal.ofReal (1 - dist p q) * w a + ENNReal.ofReal (dist p q) * rq a) := by
  set Δ : ℝ := dist p q
  have hdecomp (a b : ℝ≥0∞) : min a b + (a - b) = a := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  have htsum_sub_p : ∑' a : α, (p a - q a) = ENNReal.ofReal Δ := (PMF.ofReal_dist p q).symm
  have htsum_sub_q : ∑' a : α, (q a - p a) = ENNReal.ofReal Δ := by
    rw [PMF.tsum_tsub_comm, htsum_sub_p]
  have htsum_min : ∑' a : α, min (p a) (q a) = ENNReal.ofReal (1 - Δ) := by
    have hadd : (∑' a : α, min (p a) (q a)) + ENNReal.ofReal Δ = 1 := by
      rw [← htsum_sub_p, ← tsum_add, ← p.tsum_coe]
      exact tsum_congr fun a => hdecomp (p a) (q a)
    rw [ENNReal.ofReal_sub 1 hpos.le, ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hadd
  have hΔ_ne0 : ENNReal.ofReal Δ ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have h1m_ne0 : ENNReal.ofReal (1 - Δ) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne'
  let mkNorm (f : α → ℝ≥0∞) {c : ℝ≥0∞} (hs : ∑' a, f a = c) (h0 : c ≠ 0) (hT : c ≠ ⊤) : PMF α :=
    ⟨fun a => f a / c, by
      rw [CompleteLattice.summable.hasSum_iff]
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv, hs, ENNReal.div_self h0 hT]⟩
  refine ⟨mkNorm (fun a => min (p a) (q a)) htsum_min h1m_ne0 ENNReal.ofReal_ne_top,
    mkNorm (fun a => p a - q a) htsum_sub_p hΔ_ne0 ENNReal.ofReal_ne_top,
    mkNorm (fun a => q a - p a) htsum_sub_q hΔ_ne0 ENNReal.ofReal_ne_top,
    fun a => ?_, fun a => ?_⟩
  · change p a = ENNReal.ofReal (1 - Δ) * (min (p a) (q a) / ENNReal.ofReal (1 - Δ)) +
      ENNReal.ofReal Δ * ((p a - q a) / ENNReal.ofReal Δ)
    rw [ENNReal.mul_div_cancel h1m_ne0 ENNReal.ofReal_ne_top,
      ENNReal.mul_div_cancel hΔ_ne0 ENNReal.ofReal_ne_top, hdecomp]
  · change q a = ENNReal.ofReal (1 - Δ) * (min (p a) (q a) / ENNReal.ofReal (1 - Δ)) +
      ENNReal.ofReal Δ * ((q a - p a) / ENNReal.ofReal Δ)
    rw [ENNReal.mul_div_cancel h1m_ne0 ENNReal.ofReal_ne_top,
      ENNReal.mul_div_cancel hΔ_ne0 ENNReal.ofReal_ne_top, min_comm, hdecomp]

/-- **Unconditional domain-size-independent quantum product-oracle switching**:
for ANY `p, q : PMF α` and ANY `QuantumOracleAlg` `A` with `‖A.init‖ ≤ 1`,
`Game.advantage (randOracleGame p^ι) (randOracleGame q^ι) ≤ 4 * A.queries * √(dist p q)`. -/
theorem productOracle_qrom_advantage_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (p q : PMF α) (acc : Finset (ι × V × W)) :
    Game.advantage
        (randOracleGame step A hinit (PMF.pi fun _ : ι => p) id acc)
        (randOracleGame step A hinit (PMF.pi fun _ : ι => q) id acc) ≤
      4 * (A.queries : ℝ≥0) * NNReal.sqrt (Real.toNNReal (dist p q)) := by
  by_cases hq0 : A.queries = 0
  · have hrun (H : ι → α) : A.run step H = A.unitary 0 A.init := by
      simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, hq0, runValue]
    have hgame (μ : PMF α) :
        Game.succProbability (randOracleGame step A hinit (PMF.pi fun _ : ι => μ) id acc) =
          Real.toNNReal (measureProb (A.unitary 0 A.init) acc) := by
      simp only [succProbability_jointQromGame, id_eq, hrun, ← Finset.sum_mul,
        Cslib.Probability.PMF.sum_toReal, one_mul]
    rw [← NNReal.coe_le_coe, Game.coe_advantage, hgame p, hgame q, sub_self, abs_zero]
    positivity
  · rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with h0 | hpos
    · have hpq : p = q := dist_eq_zero.mp h0.symm
      subst hpq
      simp only [Game.advantage_self, zero_le]
    · rcases lt_or_ge (dist p q) 1 with hlt | hge
      · obtain ⟨w, rp, rq, hp_eq, hq_eq⟩ := exists_min_mixture p q hpos hlt
        have h1 := mixtureOracle_qrom_advantage_le step A hinit w rp p hpos.le hlt.le hp_eq acc
        have h2 := mixtureOracle_qrom_advantage_le step A hinit w rq q hpos.le hlt.le hq_eq acc
        have htri :
            Game.advantage
                (randOracleGame step A hinit (PMF.pi fun _ : ι => p) id acc)
                (randOracleGame step A hinit (PMF.pi fun _ : ι => q) id acc) ≤
              2 * (A.queries : ℝ≥0) * NNReal.sqrt (Real.toNNReal (dist p q)) +
                2 * (A.queries : ℝ≥0) * NNReal.sqrt (Real.toNNReal (dist p q)) := by
          game_trans (randOracleGame step A hinit (PMF.pi fun _ : ι => w) id acc) using [h1, h2]
        exact htri.trans_eq (by ring)
      · have hq1 : (1 : ℝ≥0) ≤ (A.queries : ℝ≥0) := by
          exact_mod_cast Nat.pos_of_ne_zero hq0
        have hsqrt1 : (1 : ℝ≥0) ≤ NNReal.sqrt (Real.toNNReal (dist p q)) := by
          rw [← NNReal.coe_le_coe, Real.coe_sqrt, Real.coe_toNNReal _ hpos.le, NNReal.coe_one]
          exact Real.one_le_sqrt.mpr hge
        calc Game.advantage _ _ ≤ 1 := Game.advantage_le_one _ _
          _ ≤ 4 * 1 * 1 := by norm_num
          _ ≤ 4 * (A.queries : ℝ≥0) * NNReal.sqrt (Real.toNNReal (dist p q)) := by gcongr

/-- **Product-oracle switching for `H`-dependent forgery predicates (`productROGame`)**:
via 1-query coherent verifier augmentation (`seqQueryAugment` with `m = 1`), switching an i.i.d.
product oracle from `p` to `q` shifts any `q`-query forgery game by at most
`4 * (A.queries + 1) * √(dist p q)`. -/
theorem productOracle_mrReal_advantage_le {Z : Type*} [AddGroup α]
    (A : QuantumOracleAlg ι α W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × α × W → ι) (outZ : ι × α × W → Z) (pred : ι → α → Z → Bool)
    (p q : PMF α) :
    Game.advantage
        (productROGame addStep A hinit outX outZ pred p)
        (productROGame addStep A hinit outX outZ pred q) ≤
      4 * ((A.queries + 1 : ℕ) : ℝ≥0) * NNReal.sqrt (Real.toNNReal (dist p q)) := by
  by_cases hne : Nonempty ι ∧ Nonempty W
  · obtain ⟨⟨x₀⟩, ⟨w₀⟩⟩ := hne
    let qf : (ι × α × W) → (Fin 1 → α) → Fin 1 → ι := fun a _ _ => outX a
    let A' := seqQueryAugment x₀ w₀ qf A A.queries
    have hinit' : ‖A'.init‖ ≤ 1 := (norm_seqQueryAugment_init x₀ w₀ qf A A.queries).le.trans hinit
    let acc' : Finset (SeqAugReg 1 ι α W) :=
      univ.filter fun e => pred (outX (seqAugOrig e)) (seqAugAcc e 0) (outZ (seqAugOrig e)) = true
    have heq (ν : PMF α) :
        Game.succProbability (productROGame addStep A hinit outX outZ pred ν) =
          Game.succProbability
            (randOracleGame addStep A' hinit' (PMF.pi fun _ : ι => ν) id acc') := by
      simp only [succProbability_jointQromGame, id_eq]
      congr 1
      refine sum_congr rfl fun H _ => congrArg ((PMF.pi (fun _ : ι => ν) H).toReal * ·) ?_
      have haug := measureProb_seqQueryAugment_runAt_eq x₀ w₀ qf A A.queries H
        (fun a y => pred (outX a) (y 0) (outZ a) = true)
      have htrue (a : ι × α × W) : seqTrueAccAux qf H a 1 0 = H (outX a) := by
        simp [seqTrueAccAux, qf]
      simpa only [A', QuantumOracleAlg.run, seqQueryAugment_queries, acc', htrue] using haug.symm
    have hadv_eq :
        Game.advantage (productROGame addStep A hinit outX outZ pred p)
          (productROGame addStep A hinit outX outZ pred q) =
        Game.advantage (randOracleGame addStep A' hinit' (PMF.pi fun _ : ι => p) id acc')
          (randOracleGame addStep A' hinit' (PMF.pi fun _ : ι => q) id acc') := by
      apply NNReal.coe_injective
      rw [Game.coe_advantage, Game.coe_advantage, heq p, heq q]
    rw [hadv_eq]
    simpa only [A', seqQueryAugment_queries] using
      productOracle_qrom_advantage_le addStep A' hinit' p q acc'
  · have hinit0 : A.init = 0 := by
      ext ⟨i, _, w⟩
      exact absurd ⟨⟨i⟩, ⟨w⟩⟩ hne
    have hrun0 (H : ι → α) : A.run addStep H = 0 :=
      norm_eq_zero.mp ((A.norm_run addStep H).trans (by rw [hinit0, norm_zero]))
    have h0 (ν : PMF α) :
        Game.succProbability (productROGame addStep A hinit outX outZ pred ν) = 0 := by
      simp [succProbability_jointQromGame, hrun0, measureProb]
    rw [← NNReal.coe_le_coe, Game.coe_advantage, h0 p, h0 q, sub_self, abs_zero]
    positivity

end ProductOracleSwitching

/-! ### Section 3: Unconditional Single-Stage QROM Trapdoor-Simulation Reduction -/

section TrapdoorReduction

variable {ι α W Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [AddGroup α]
variable [Fintype W]

/-- **Unconditional single-stage QROM reduction to trapdoor-simulated oracles**:
for any single-stage unitary `QuantumOracleAlg` `A` (no signing-oracle queries) with `‖A.init‖ ≤ 1`
and `A.queries ≤ q`, and any trapdoor syndrome distribution `ν : PMF α` within statistical distance
`δ : ℝ≥0` of uniform,
`Pr[mrRealGame A] ≤ (2q + 1)² * (Pr[trapdoorMRSimGame A ν] + δ) + 4(q + 1)√δ`,
where `trapdoorMRSimGame` uses the algebraic branch average `mrSimProb` (matching
`MeasureReprogram.lean` / `GamePlaying.lean`). Proved axiom-free from `o2h_multi_target_hiding`,
`seqQueryAugment`, and `dfms19_pointwise_le`. -/
theorem mrRealGame_le_trapdoorMRSimGame
    (A : QuantumOracleAlg ι α W) (hinit : ‖A.init‖ ≤ 1) {q : ℕ} (hq : A.queries ≤ q)
    (outX : ι × α × W → ι) (outZ : ι × α × W → Z) (pred : ι → α → Z → Bool)
    (ν : PMF α) {δ : ℝ≥0} (hδ : CloseTo ν (PMF.uniformOfFintype α) δ) :
    Game.succProbability (mrRealGame addStep A hinit outX outZ pred) ≤
      ((2 * q + 1 : ℕ) : ℝ≥0) ^ 2 *
          (Game.succProbability (trapdoorMRSimGame addStep A hinit outX outZ pred ν) + δ) +
        4 * ((q + 1 : ℕ) : ℝ≥0) * NNReal.sqrt δ := by
  have hdist : dist ν (PMF.uniformOfFintype α) ≤ (δ : ℝ) := closeTo_coe_iff_dist_le.mp hδ
  have hdist_nn : Real.toNNReal (dist ν (PMF.uniformOfFintype α)) ≤ δ :=
    Real.toNNReal_le_iff_le_coe.mpr hdist
  have hreal_eq :
      Game.succProbability (mrRealGame addStep A hinit outX outZ pred) =
        Game.succProbability (productROGame addStep A hinit outX outZ pred
          (PMF.uniformOfFintype α)) := by
    simp only [mrRealGame, uniformROGame, succProbability_uniformROGameAt,
      succProbability_jointQromGame, QuantumOracleAlg.run, id_eq,
      Cslib.Probability.PMF.pi_uniformOfFintype]
    congr 1
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  have hsw := productOracle_mrReal_advantage_le A hinit outX outZ pred
    (PMF.uniformOfFintype α) ν
  have hsw_le :
      Game.succProbability (productROGame addStep A hinit outX outZ pred (PMF.uniformOfFintype α)) ≤
        Game.succProbability (productROGame addStep A hinit outX outZ pred ν) +
          4 * ((q + 1 : ℕ) : ℝ≥0) * NNReal.sqrt δ := by
    have hsub :
        (Game.succProbability (productROGame addStep A hinit outX outZ pred
            (PMF.uniformOfFintype α)) : ℝ) -
          (Game.succProbability (productROGame addStep A hinit outX outZ pred ν) : ℝ) ≤
          (4 * ((A.queries + 1 : ℕ) : ℝ≥0) *
            NNReal.sqrt (Real.toNNReal (dist (PMF.uniformOfFintype α) ν)) : ℝ≥0) :=
      (abs_sub_le_iff.mp (Game.coe_advantage _ _ ▸ NNReal.coe_le_coe.mpr hsw)).1
    have hmono :
        4 * ((A.queries + 1 : ℕ) : ℝ≥0) *
            NNReal.sqrt (Real.toNNReal (dist (PMF.uniformOfFintype α) ν)) ≤
          4 * ((q + 1 : ℕ) : ℝ≥0) * NNReal.sqrt δ := by
      rw [dist_comm]
      gcongr
    rw [← NNReal.coe_le_coe]
    cast_linarith [hsub, hmono]
  have hmr := dfms19_measure_and_reprogram_pi addStep A hinit outX outZ pred ν
  have hth := weightedMRSimGame_snd_advantage_le addStep A hinit outX outZ pred
    (PMF.pi fun _ : ι => ν) ν (PMF.uniformOfFintype α)
  have hth_le :
      Game.succProbability (weightedMRSimGame addStep A hinit outX outZ pred
          (PMF.pi fun _ : ι => ν) ν) ≤
        Game.succProbability (trapdoorMRSimGame addStep A hinit outX outZ pred ν) + δ := by
    have h1 := (abs_sub_le_iff.mp (Game.coe_advantage _ _ ▸ NNReal.coe_le_coe.mpr hth)).1
    have h2 : (Real.toNNReal (dist ν (PMF.uniformOfFintype α)) : ℝ) ≤ (δ : ℝ) :=
      NNReal.coe_le_coe.mpr hdist_nn
    rw [← NNReal.coe_le_coe, NNReal.coe_add]
    linarith
  have hq_sq : ((2 * A.queries + 1 : ℕ) : ℝ≥0) ^ 2 ≤ ((2 * q + 1 : ℕ) : ℝ≥0) ^ 2 := by
    gcongr
  rw [hreal_eq]
  refine hsw_le.trans (add_le_add ?_ le_rfl)
  exact hmr.trans ((mul_le_mul_right hth_le _).trans (mul_le_mul_left hq_sq _))

end TrapdoorReduction

/-! ### Quantitative 1-Query Non-Uniform Witness -/

section Witness

-- Concrete 1-query `addStep` witness on `ι = Fin 2`, `α = Fin 64` with non-uniform trapdoor law
-- `ν = (1/1024) • pure 1 + (1023/1024) • Unif(Fin 64)` at distance `δ = 1/1024 > 0`:
-- `0 < 1/64 = Pr[mrRealGame] ≤ 9 * (Pr[trapdoorMRSimGame ν] + 1/1024) + 8 / 32 ≤ 409/1024 < 1`.
private example :
    ∃ (A : QuantumOracleAlg (Fin 2) (Fin 64) Unit) (hinit : ‖A.init‖ ≤ 1)
      (outX : Fin 2 × Fin 64 × Unit → Fin 2) (outZ : Fin 2 × Fin 64 × Unit → Fin 64)
      (pred : Fin 2 → Fin 64 → Fin 64 → Bool) (ν : PMF (Fin 64)) (δ : ℝ≥0),
      A.queries = 1 ∧ 0 < (δ : ℝ) ∧ ν ≠ PMF.uniformOfFintype (Fin 64) ∧
        CloseTo ν (PMF.uniformOfFintype (Fin 64)) δ ∧
        (0 : ℝ) < (Game.succProbability (mrRealGame addStep A hinit outX outZ pred) : ℝ) ∧
        Game.succProbability (mrRealGame addStep A hinit outX outZ pred) ≤
          ((2 * A.queries + 1 : ℕ) : ℝ≥0) ^ 2 *
              (Game.succProbability (trapdoorMRSimGame addStep A hinit outX outZ pred ν) + δ) +
            4 * ((A.queries + 1 : ℕ) : ℝ≥0) * NNReal.sqrt δ ∧
        ((((2 * A.queries + 1 : ℕ) : ℝ≥0) ^ 2 *
              (Game.succProbability (trapdoorMRSimGame addStep A hinit outX outZ pred ν) + δ) +
            4 * ((A.queries + 1 : ℕ) : ℝ≥0) * NNReal.sqrt δ : ℝ≥0) : ℝ) < 1 := by
  let A : QuantumOracleAlg (Fin 2) (Fin 64) Unit :=
    ⟨1, ket ((0 : Fin 2), (0 : Fin 64), ()), fun _ => LinearIsometry.id⟩
  have hinit : ‖A.init‖ ≤ 1 := (norm_ket _).le
  let pred : Fin 2 → Fin 64 → Fin 64 → Bool := fun _ θ z => decide (z = 0 ∧ θ = 0)
  let δ : ℝ≥0 := (1 : ℝ≥0) / 1024
  have hδ_real : (δ : ℝ) = 1 / 1024 := by
    simp only [δ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  let ν : PMF (Fin 64) :=
    (Cslib.Probability.PMF.coin ⟨1 / 1024, by norm_num, by norm_num⟩).bind fun b =>
      if b then PMF.pure 1 else PMF.uniformOfFintype (Fin 64)
  have hν_apply (y : Fin 64) :
      ν y = ENNReal.ofReal (1 / 1024 : ℝ) * PMF.pure 1 y +
        ENNReal.ofReal (1 - 1 / 1024 : ℝ) * PMF.uniformOfFintype (Fin 64) y := by
    rw [PMF.bind_apply, tsum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, Cslib.Probability.PMF.coin_apply, add_comm]
  have hδ : CloseTo ν (PMF.uniformOfFintype (Fin 64)) δ := by
    rw [← ENNReal.ofReal_coe_nnreal, hδ_real]
    exact CloseTo.of_le_apply (by norm_num) fun y => by rw [hν_apply y]; exact le_add_self
  have hne_unif : ν ≠ PMF.uniformOfFintype (Fin 64) := fun heq => by
    have h0 := congrArg (fun p : PMF (Fin 64) => (p 0).toReal) heq
    rw [hν_apply 0] at h0
    simp only [PMF.pure_apply, show (0 : Fin 64) ≠ 1 by decide, ↓reduceIte, mul_zero, zero_add,
      PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 1 / 1024), ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at h0
    norm_num at h0
  have hlhs :
      (Game.succProbability (mrRealGame addStep A hinit Prod.fst (fun p => p.2.1) pred) : ℝ) =
        1 / 64 := by
    have hpt (H : Fin 2 → Fin 64) :
        measureProb (A.run addStep H)
            (univ.filter fun p => pred p.1 (H p.1) p.2.1 = true) =
          if H 0 = 0 then (1 : ℝ) else 0 := by
      have hrun : A.run addStep H = ket ((0 : Fin 2), H 0, ()) := by
        change A.runAt addStep H 1 = _
        simp only [QuantumOracleAlg.runAt, runValue, A, LinearIsometry.id_apply,
          valueOracle_addStep_ket, zero_add]
      rw [hrun, measureProb_ket]
      simp only [pred, mem_filter, mem_univ, true_and, decide_eq_true_eq, and_self]
    simp only [mrRealGame, uniformROGame, succProbability_uniformROGameAt]
    rw [Real.coe_toNNReal _ (Finset.expect_nonneg fun _ _ => measureProb_nonneg _ _)]
    change (𝔼 H : Fin 2 → Fin 64,
      measureProb (A.run addStep H) (univ.filter fun p => pred p.1 (H p.1) p.2.1 = true)) = 1 / 64
    simp_rw [hpt, Fin.expect_univ_cons, Fin.cons_zero, Fintype.expect_const,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, Nat.cast_ofNat]
  have hsim_le :
      (Game.succProbability
        (trapdoorMRSimGame addStep A hinit Prod.fst (fun p => p.2.1) pred ν) : ℝ) ≤ 1 / 64 := by
    simp only [trapdoorMRSimGame, succProbability_weightedMRSimGame]
    rw [Real.coe_toNNReal _ (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (sum_nonneg fun _ _ => mrSimProb_nonneg ..)))]
    refine Cslib.Probability.PMF.sum_toReal_mul_le_of_support (PMF.pi fun _ : Fin 2 => ν)
      fun H _ => ?_
    have hzero (Θ : Fin 64) (hΘ : Θ ≠ 0) :
        ∑ x₀ : Fin 2, mrSimProb addStep A Prod.fst (fun p => p.2.1) pred H Θ x₀ = 0 :=
      sum_eq_zero fun x₀ _ => by
        have hemp : mrAcc Prod.fst (fun p : Fin 2 × Fin 64 × Unit => p.2.1) pred x₀ Θ = ∅ := by
          ext p
          simp only [mrAcc, pred, mem_filter, mem_univ, true_and, decide_eq_true_eq, notMem_empty,
            iff_false]
          rintro ⟨_, _, rfl⟩
          exact hΘ rfl
        simp only [mrSimProb, hemp, measureProb, sum_empty, sum_const_zero, add_zero, mul_zero]
    rw [Finset.sum_eq_single (0 : Fin 64) (fun Θ _ hΘ => by rw [hzero Θ hΘ, mul_zero])
        (fun h => absurd (mem_univ (0 : Fin 64)) h),
      PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    have hle1 := (sum_mrSimProb_le_norm_sq addStep A Prod.fst (fun p => p.2.1) pred H 0).trans
      (pow_le_one₀ (norm_nonneg A.init) hinit)
    linarith
  refine ⟨A, hinit, Prod.fst, fun p => p.2.1, pred, ν, δ, rfl, ?_, hne_unif, hδ, ?_,
    mrRealGame_le_trapdoorMRSimGame A hinit le_rfl Prod.fst (fun p => p.2.1) pred ν hδ, ?_⟩
  · rw [hδ_real]
    norm_num
  · rw [hlhs]
    norm_num
  · simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
      NNReal.coe_ofNat, Real.coe_sqrt, hδ_real]
    have hsqrt : Real.sqrt (1 / 1024 : ℝ) = 1 / 32 := by
      rw [show (1 / 1024 : ℝ) = (1 / 32) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h9 : (((2 * A.queries + 1 : ℕ) : ℝ) ^ 2) = 9 := by
      change (((2 * 1 + 1 : ℕ) : ℝ) ^ 2) = 9
      norm_num
    have h8 : (4 : ℝ) * ((A.queries + 1 : ℕ) : ℝ) * Real.sqrt (1 / 1024) = 1 / 4 := by
      rw [hsqrt]
      change (4 : ℝ) * ((1 + 1 : ℕ) : ℝ) * (1 / 32) = 1 / 4
      norm_num
    rw [h9, h8]
    linarith

end Witness

end Cslib.Crypto.QROM
