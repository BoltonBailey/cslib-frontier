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
  the Quantum Random-Oracle Model*][DFMS2019], CRYPTO 2019, LNCS 11693, pp. 356–383 (verified in
  `arXiv:1902.07556v4`, Section 2.2, Lemma 1, printed/PDF pp. 6–7, and Section 2.3, Theorem 2 and
  Footnote 13, printed/PDF p. 7).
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

private theorem coe_succProbability_weightedMRSimGame
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (μ_H : PMF (ι → α)) (μ_Θ : PMF α) :
    (Game.succProbability (weightedMRSimGame step A hinit outX outZ pred μ_H μ_Θ) : ℝ) =
      ∑ H : ι → α, (μ_H H).toReal *
        ∑ Θ : α, (μ_Θ Θ).toReal * ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀ :=
  (congrArg NNReal.toReal (succProbability_weightedMRSimGame ..)).trans <|
    Real.coe_toNNReal _ (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (sum_nonneg fun _ _ => mrSimProb_nonneg ..)))

omit [DecidableEq ι] [Fintype α] in
private theorem coe_succProbability_jointQromGame {Ω Z' : Type*} [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (z : Ω → Z')
    (A : Z' → QuantumOracleAlg ι V W) (acc : Z' → Finset (ι × V × W))
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1) :
    (Game.succProbability (jointQromGame step μ H z A acc hinit) : ℝ) =
      ∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)) :=
  (congrArg NNReal.toReal (succProbability_jointQromGame ..)).trans <|
    Real.coe_toNNReal _ (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (measureProb_nonneg _ _))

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
    ← Finset.mul_prod_erase _ (fun i => ν (H i)) (Finset.mem_univ x₀),
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]]
  ring

omit [Fintype V] [Fintype W] in
private theorem sum_pi_resample_coord (ν : PMF α) (x₀ : ι) (F : α → (ι → α) → ℝ) :
    (∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal * F (H x₀) H) =
      ∑ H : ι → α, (PMF.pi (fun _ : ι => ν) H).toReal *
        ∑ Θ : α, (ν Θ).toReal * F Θ (Function.update H x₀ Θ) := by
  refine ((sum_congr rfl fun H _ => by
      rw [← mul_one ((PMF.pi (fun _ : ι => ν) H).toReal * F (H x₀) H),
        ← Cslib.Probability.PMF.sum_toReal ν, Finset.mul_sum]).trans
    (Fintype.sum_prod_type fun p : (ι → α) × α =>
      (PMF.pi (fun _ : ι => ν) p.1).toReal * F (p.1 x₀) p.1 * (ν p.2).toReal).symm).trans ?_
  rw [← Equiv.sum_comp (swapOracleCoord x₀), Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  exact sum_congr rfl fun H _ => sum_congr rfl fun Θ _ => by
    change (PMF.pi (fun _ : ι => ν) (Function.update H x₀ Θ)).toReal *
      F (Function.update H x₀ Θ x₀) (Function.update H x₀ Θ) * (ν (H x₀)).toReal = _
    rw [mul_right_comm, ← ENNReal.toReal_mul, pi_mul_swapOracleCoord, Function.update_self,
      ENNReal.toReal_mul, mul_assoc]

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
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
    coe_succProbability_jointQromGame, coe_succProbability_weightedMRSimGame]
  simp only [id_eq, measureProb_filter_pred_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (sum_le_sum fun x₀ _ => (sum_pi_resample_coord ν x₀ fun Θ H =>
      measureProb (A.run step H) (mrAcc outX outZ pred x₀ Θ)).trans_le <|
    sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (sum_le_sum fun Θ _ =>
      mul_le_mul_of_nonneg_left (dfms19_pointwise_le ..) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg).trans_eq ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  exact sum_congr rfl fun H _ => Finset.sum_comm.trans <|
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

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
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Real.coe_toNNReal _ dist_nonneg,
    coe_succProbability_weightedMRSimGame, coe_succProbability_weightedMRSimGame,
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine Cslib.Probability.PMF.abs_sum_toReal_mul_le_of_support μ_H fun H _ => ?_
  simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal,
    one_mul, sub_sub_sub_cancel_right, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
    Cslib.Probability.PMF.abs_sum_mul_sub_le ν₁ ν₂
      (fun Θ => (∑ x₀, mrSimProb step A outX outZ pred H Θ x₀) - 1 / 2) (bound := 1 / 2) fun Θ =>
      abs_le.mpr ⟨le_sub_iff_add_le.mpr ((neg_add_cancel _).trans_le <|
          sum_nonneg fun _ _ => mrSimProb_nonneg ..),
        sub_le_iff_le_add.mpr ((sum_mrSimProb_le_norm_sq ..).trans <|
          (pow_le_one₀ (norm_nonneg A.init) hinit).trans_eq (by norm_num))⟩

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
    simp_rw [PMF.bind_apply, tsum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, coinδ, Cslib.Probability.PMF.coin_apply,
      show (fun c : α => c) = id from rfl, PMF.map_id,
      show ∀ a : α, (r.map fun _ => a) = PMF.pure a from fun a => PMF.map_const r a, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, w.tsum_coe, one_mul,
      tsum_eq_single x (fun a ha => by simp [PMF.pure_apply, ha.symm]),
      PMF.pure_apply_self, mul_one, mul_comm (w x), hp x]
  rw [← h1]
  simp_rw [Cslib.Probability.PMF.pi_bind, Cslib.Probability.PMF.pi_map]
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
  have hmarg (i : ι) : (∑ ω : (ι → Bool) × (ι → α), if i ∈ S ω then (ν ω).toReal else 0) ≤ δ := by
    have ht := Cslib.Probability.PMF.tsum_map_toReal_mul ν (Set.toFinite _) (·.1 i)
      (fun b => if b then (1 : ℝ) else 0)
    rw [show ν.map (·.1 i) = coinδ by
        simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def,
          show ∀ b : ι → Bool, (PMF.pi fun _ : ι => r).map (fun _ => b i) = PMF.pure (b i) from
            fun _ => PMF.map_const ..]
        exact Cslib.Probability.PMF.pi_map_eval (fun _ : ι => coinδ) i,
      tsum_bool, tsum_fintype] at ht
    simpa only [coinδ, Cslib.Probability.PMF.coin_apply_toReal, S, mem_filter, mem_univ, true_and,
      ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, zero_add, mul_ite] using ht.symm.le
  have hp_eq := (Cslib.Probability.PMF.tsum_bind_toReal_mul (PMF.pi fun _ : ι => w)
    (Set.toFinite _) (fun H => ν.map (G H)) (fun _ _ => Set.toFinite _)
    (fun F => measureProb (A.run step F) acc)).trans
    (tsum_congr fun H => congrArg _ (Cslib.Probability.PMF.tsum_map_toReal_mul ν (Set.toFinite _)
      (G H) (fun F => measureProb (A.run step F) acc)))
  rw [pi_bind_bernoulli_select (ι := ι) w r p δ hδ0 hδ1 hp] at hp_eq
  simp only [tsum_fintype] at hp_eq
  rw [← NNReal.coe_le_coe, Game.coe_advantage, coe_succProbability_jointQromGame,
    coe_succProbability_jointQromGame]
  simp only [id_eq, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt,
    Real.coe_toNNReal _ hδ0, hp_eq, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact Cslib.Probability.PMF.abs_sum_toReal_mul_le_of_support (PMF.pi fun _ : ι => w) fun H _ =>
    o2h_multi_target_hiding step A hinit H ν (G H) S
      (fun _ _ _ hi => ite_eq_right fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)) hmarg acc

/-- **Total-variation maximal-coupling `min`-mixture decomposition**: any two finite distributions
`p, q : PMF α` with `0 < dist p q < 1` decompose as `(1 - Δ) • w + Δ • r_p` and
`(1 - Δ) • w + Δ • r_q` sharing common overlap distribution `w` with `Δ = dist p q`. -/
theorem exists_min_mixture (p q : PMF α) (hpos : 0 < dist p q) (hlt : dist p q < 1) :
    ∃ w rp rq : PMF α,
      (∀ a, p a = ENNReal.ofReal (1 - dist p q) * w a + ENNReal.ofReal (dist p q) * rp a) ∧
      (∀ a, q a = ENNReal.ofReal (1 - dist p q) * w a + ENNReal.ofReal (dist p q) * rq a) := by
  set Δ : ℝ := dist p q
  have hdecomp (a b : ℝ≥0∞) : min a b + (a - b) = a :=
    (le_total a b).elim (fun h => by rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero])
      (fun h => by rw [min_eq_right h, add_tsub_cancel_of_le h])
  have hp_sub : ∑' a : α, (p a - q a) = ENNReal.ofReal Δ := (PMF.ofReal_dist p q).symm
  have hmin : ∑' a : α, min (p a) (q a) = ENNReal.ofReal (1 - Δ) := by
    rw [ENNReal.ofReal_sub 1 hpos.le, ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top <| by
      rw [← hp_sub, ← tsum_add]
      exact (tsum_congr fun a => hdecomp (p a) (q a)).trans p.tsum_coe
  have mk (f : α → ℝ≥0∞) {c : ℝ} (hs : ∑' a, f a = ENNReal.ofReal c) (hc : 0 < c) :
      ∃ w : PMF α, ∀ a, ENNReal.ofReal c * w a = f a :=
    ⟨⟨fun a => f a / ENNReal.ofReal c, CompleteLattice.summable.hasSum_iff.mpr <| by
      simpa only [div_eq_mul_inv, ENNReal.tsum_mul_right, hs] using
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top⟩,
      fun _ => ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top⟩
  obtain ⟨w, hw⟩ := mk _ hmin (sub_pos.mpr hlt)
  obtain ⟨rp, hrp⟩ := mk _ hp_sub hpos
  obtain ⟨rq, hrq⟩ := mk _ ((PMF.tsum_tsub_comm q p).trans hp_sub) hpos
  exact ⟨w, rp, rq, fun a => by rw [hw, hrp, hdecomp], fun a => by rw [hw, hrq, min_comm, hdecomp]⟩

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
  rcases Nat.eq_zero_or_pos A.queries with hq0 | hqpos
  · exact NNReal.coe_le_coe.mp <| by
      simp only [Game.coe_advantage, succProbability_jointQromGame, id_eq, QuantumOracleAlg.run,
        QuantumOracleAlg.runAt, hq0, runValue, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal,
        one_mul, sub_self, abs_zero]
      positivity
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with h0 | hpos
  · rcases dist_eq_zero.mp h0.symm with rfl
    exact (Game.advantage_self _).trans_le zero_le
  rcases lt_or_ge (dist p q) 1 with hlt | hge
  · obtain ⟨w, rp, rq, hp_eq, hq_eq⟩ := exists_min_mixture p q hpos hlt
    game_trans using
      [mixtureOracle_qrom_advantage_le step A hinit w rp p hpos.le hlt.le hp_eq acc,
       mixtureOracle_qrom_advantage_le step A hinit w rq q hpos.le hlt.le hq_eq acc]
  · exact (Game.advantage_le_one _ _).trans <| NNReal.coe_le_coe.mp <| by
      simp only [NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
        Real.coe_sqrt, Real.coe_toNNReal _ hpos.le]
      nlinarith [show (1 : ℝ) ≤ A.queries by exact_mod_cast hqpos, Real.one_le_sqrt.mpr hge]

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
    let qf (a : ι × α × W) (_ : Fin 1 → α) (_ : Fin 1) := outX a
    let A' := seqQueryAugment x₀ w₀ qf A A.queries
    have hinit' := (norm_seqQueryAugment_init x₀ w₀ qf A A.queries).le.trans hinit
    let acc' := univ.filter fun e : SeqAugReg 1 ι α W =>
      pred (outX (seqAugOrig e)) (seqAugAcc e 0) (outZ (seqAugOrig e)) = true
    have heq (ν : PMF α) : Game.succProbability (productROGame addStep A hinit outX outZ pred ν) =
        Game.succProbability (randOracleGame addStep A' hinit' (PMF.pi fun _ => ν) id acc') := by
      simp only [succProbability_jointQromGame, id_eq]
      refine congrArg Real.toNNReal (sum_congr rfl fun H _ => congrArg _ ?_)
      simpa only [A', QuantumOracleAlg.run, seqQueryAugment_queries, acc', seqTrueAccAux,
        Nat.zero_lt_one, ↓reduceDIte, qf, show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl,
        Function.update_self] using
        (measureProb_seqQueryAugment_runAt_eq x₀ w₀ qf A A.queries H
          (fun a y => pred (outX a) (y 0) (outZ a) = true)).symm
    rw [← NNReal.coe_le_coe, Game.coe_advantage, heq p, heq q, ← Game.coe_advantage,
      NNReal.coe_le_coe]
    simpa only [A', seqQueryAugment_queries] using
      productOracle_qrom_advantage_le addStep A' hinit' p q acc'
  · have : IsEmpty (ι × α × W) := ⟨fun ⟨i, _, w⟩ => hne ⟨⟨i⟩, ⟨w⟩⟩⟩
    exact NNReal.coe_le_coe.mp <| by
      simp only [Game.coe_advantage, succProbability_jointQromGame, measureProb,
        Finset.univ_eq_empty, filter_empty, sum_empty, mul_zero, sum_const_zero,
        Real.toNNReal_zero, sub_self, abs_zero, NNReal.coe_zero]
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
  have hdist_nn : Real.toNNReal (dist ν (PMF.uniformOfFintype α)) ≤ δ :=
    Real.toNNReal_le_iff_le_coe.mpr (closeTo_coe_iff_dist_le.mp hδ)
  refine (show Game.succProbability (mrRealGame addStep A hinit outX outZ pred) =
      Game.succProbability (productROGame addStep A hinit outX outZ pred
        (PMF.uniformOfFintype α)) by
    simp only [mrRealGame, uniformROGame, succProbability_uniformROGameAt,
      succProbability_jointQromGame, QuantumOracleAlg.run, id_eq,
      Cslib.Probability.PMF.pi_uniformOfFintype, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum, Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul]).trans_le <|
    (dist_comm (PMF.uniformOfFintype α) ν ▸ Game.succProbability_le_add_of_advantage_le
      (productOracle_mrReal_advantage_le A hinit outX outZ pred (PMF.uniformOfFintype α) ν)
    ).trans <| add_le_add ((dfms19_measure_and_reprogram_pi addStep A hinit outX outZ pred ν
      ).trans (mul_le_mul' (by gcongr) (Game.succProbability_le_add_of_advantage_le <|
        (weightedMRSimGame_snd_advantage_le addStep A hinit outX outZ pred
          (PMF.pi fun _ : ι => ν) ν (PMF.uniformOfFintype α)).trans hdist_nn))) (by gcongr)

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
    exact CloseTo.of_le_apply (by norm_num) fun y => (hν_apply y).symm ▸ le_add_self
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
    rw [trapdoorMRSimGame, coe_succProbability_weightedMRSimGame]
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
