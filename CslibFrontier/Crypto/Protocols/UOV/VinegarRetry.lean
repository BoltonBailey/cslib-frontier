/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.BlockKey
public import CslibFrontier.Crypto.Protocols.UOV.Field
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Retry
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.Lipschitz
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformSubset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Bounded vinegar retries, exact preimage uniformity, and UOV retry-cap lifting

The UOV signing procedure in [UOV2026] (§3.1, pp. 11–13, and §3.2.1–3.2.3 / Figure 2,
pp. 13–17) repeatedly draws vinegar vectors up to a retry cap `K` until the resulting `m × m`
signing matrix `key.signingSystemMatrix u` is invertible (`IsUnit (key.signingSystemMatrix u).det`),
returning `none` if all `K` attempts yield singular systems. This module formalizes the exact
singularity bounds for random matrices, zero conditional bias and `CloseTo` error decay via
`Cslib.OracleComp.retrySome`, exact conditional preimage uniformity for `BlockKeyMaterial`,
unconditional uniform-`mixedBlock` distribution and Markov bad-key lifting for `blockKeyGen`, and
retry-cap lifting across `TrapdoorPreimageSystem` and `HashAndSign` reductions.

## Model scope and idealizations

* **Independent uniform vinegar draws vs. `Expand_v` counter expansion.** Real UOV (`UOV.Sign`,
  [UOV2026], §3.2.3, p. 15; Figure 2, p. 16) derives each candidate vinegar vector
  deterministically from a secret seed, `message`, `salt`, and retry counter `ctr` using
  `Expand_v` (modeled via PRF security in §3.2.2, p. 14). Here `blockVinegarAttempt` models each
  retry as an independent uniform sample `u ← Uniform(𝔽^v)`, and `blockKeyGen` samples algebraic
  `BlockKeyMaterial` directly without key-seed XOF expansion, byte packing, or signature
  serialization. Replacing pseudorandom `Expand_v` draws by uniform draws is not bridged here.
* **Figure 2 `K = 256` retry bound.** [UOV2026] Figure 2 (line 3, p. 16) explicitly fixes
  `ctr = 0 upto 255` (`K = 256` attempts; prose §3.2.3, p. 15 does not fix `K`). The concrete
  bounds (`f256_singularMatrixProb_pow_256_lt` and `f16_singularMatrixProb_pow_256_lt`) evaluate
  this exact `K = 256` cap.
* **Markov bad-key floor `((q - 1)⁻¹) / τ`.** Because
  `uniform_mixedBlock_vinegar_singularity_le` gives a per-key-pair average failure bound of
  `|𝔽|⁻¹ ^ v + (|𝔽| - 1)⁻¹`, the Markov key-tail bounds
  (`advantage_psExperimentReal_blockKeyRetry_cap_le` and
  `advantage_psExperimentReal_blockKeyRetry_conditioned_le`) carry an irreducible
  `((|𝔽| - 1)⁻¹) / τ` floor (`≈ 2⁻⁸ / τ` over `UOV.F256`, `≈ 2⁻³·⁹ / τ` over `UOV.F16`), not
  exponential decay in `v`. Tightening this via variance/Chernoff concentration over `u` is open
  (#4987).

## Main definitions

* `Cslib.Crypto.UOV.singularMatrixProb`: probability that a uniform `m × m` matrix over `𝔽` is
  singular.
* `Cslib.Crypto.UOV.extractOil`, `Cslib.Crypto.UOV.extractVinegar`,
  `Cslib.Crypto.UOV.equivVinegarOil`: exact coordinate decomposition inverse to `signatureVector O`.
* `Cslib.Crypto.UOV.solveBlockSignature`, `Cslib.Crypto.UOV.blockVinegarAttempt`,
  `Cslib.Crypto.UOV.blockVinegarRetrySign`, `Cslib.Crypto.UOV.blockKeyGen`,
  `Cslib.Crypto.UOV.blockKeyTrapdoorSystem`: bounded-retry `BlockKeyMaterial` signing and its
  concrete `TrapdoorPreimageSystem` instantiation.
* `Cslib.Crypto.UOV.goodVinegars`, `Cslib.Crypto.UOV.nonsingularPreimages`,
  `Cslib.Crypto.UOV.equivGoodVinegarsNonsingularPreimages`,
  `Cslib.Crypto.UOV.vinegarSingularityProb`: invertible vinegar set, target preimage set,
  explicit bijection between them, and per-key failure probability.
* `Cslib.Crypto.UOV.HashAndSign.retryTrapdoorSystem`: lifts any single-attempt
  `TrapdoorPreimageSystem` to `fuel` bounded retries via `OracleComp.retrySome`.

## Main results

* `Cslib.Crypto.UOV.singularMatrixProb_eq`, `Cslib.Crypto.UOV.singularMatrixProb_le`,
  `Cslib.Crypto.UOV.f256_singularMatrixProb_pow_256_lt`,
  `Cslib.Crypto.UOV.f16_singularMatrixProb_pow_256_lt`: exact matrix singularity probability
  `1 - ∏ k < m, (1 - q⁻¹ ^ (k + 1))`, its uniform upper bound `(q - 1)⁻¹`, and concrete 256-retry
  bounds for `UOV.F256` (`< 2⁻¹ ^ 2046`) and `UOV.F16` (`< 2⁻¹ ^ 1000`).
* `Cslib.Crypto.UOV.blockVinegarRetrySign_sound`,
  `Cslib.Crypto.UOV.filter_blockVinegarRetrySign_eq_uniform`: accepted signatures satisfy
  `key.publicMap s = target` and conditioned acceptance is exact uniform over
  `nonsingularPreimages key target`.
* `Cslib.Crypto.UOV.map_uniform_mixedBlock_signingSystemMatrix`,
  `Cslib.Crypto.UOV.uniform_mixedBlock_vinegar_singularity_le`,
  `Cslib.Crypto.UOV.uniform_mixedBlock_markov_vinegarSingularity_le`: uniform-`mixedBlock` signing
  matrix uniformity, joint `(mixedBlock, u)` failure bound `|𝔽|⁻¹ ^ v + (|𝔽| - 1)⁻¹`, and Markov
  bad-key tail bound (`ℝ≥0∞`-valued).
* `Cslib.Crypto.UOV.HashAndSign.advantage_psExperimentReal_retry_cap_le`,
  `Cslib.Crypto.UOV.HashAndSign.advantage_psExperimentReal_retry_conditioned_le`,
  `Cslib.Crypto.UOV.HashAndSign.advantage_psExperiment_retry_shift_le`: unconditional
  (no-`hgood`) retry-cap lifting across `Q`-query `PSDistinguisher`s.
* `Cslib.Crypto.UOV.HashAndSign.advantage_psExperimentReal_blockKeyRetry_cap_le`,
  `Cslib.Crypto.UOV.HashAndSign.advantage_psExperimentReal_blockKeyRetry_conditioned_le`:
  unconditional `BlockKeyMaterial` Markov bad-key + retry-cap lifting over `blockKeyGen`.
* `Cslib.Crypto.UOV.HashAndSign.eufCmaGame_saltedScheme_retryTrapdoorSystem_le`: worked composition
  combining `HashAndSign.eufCmaGame_saltedScheme_succProbability_le` with
  `advantage_psExperiment_retry_shift_le`.

## References

* [W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting
  Documentation*, v3.0, §3.1, pp. 11–13; §3.2.1–3.2.3 / Figure 2, pp. 13–17][UOV2026]
-/

public section

namespace Cslib.Crypto.UOV

open Cslib.OracleComp Cslib.Probability
open Matrix
open scoped ENNReal NNReal BigOperators

/-! ### 1. Finite-field matrix singularity bounds -/

section FiniteFieldMatrixSingularity

variable (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽]

private noncomputable def nonsingularMatrixEquivGL (m : ℕ) :
    {A : Matrix (Fin m) (Fin m) 𝔽 // IsUnit A.det} ≃ GL (Fin m) 𝔽 where
  toFun A := ((Matrix.isUnit_iff_isUnit_det A.val).mpr A.property).unit
  invFun g := ⟨g.val, (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Units.ext rfl

/-- Exact number of invertible `m × m` matrices over a finite field `𝔽`. -/
theorem card_nonsingularMatrices [DecidableEq 𝔽] (m : ℕ) :
    Fintype.card {A : Matrix (Fin m) (Fin m) 𝔽 // IsUnit A.det} =
      ∏ i : Fin m, (Fintype.card 𝔽 ^ m - Fintype.card 𝔽 ^ (i : ℕ)) := by
  classical
  rw [Fintype.card_congr (nonsingularMatrixEquivGL 𝔽 m), ← Nat.card_eq_fintype_card,
    Matrix.card_GL_field]

/-- Probability that a uniformly sampled `m × m` matrix over a finite field `𝔽` is singular. -/
noncomputable def singularMatrixProb (m : ℕ) : ℝ :=
  ((PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).toOuterMeasure {A | ¬ IsUnit A.det}).toReal

private theorem toReal_nonsingularMatrixProb (m : ℕ) :
    ((PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).toOuterMeasure
        {A | IsUnit A.det}).toReal =
      ∏ k ∈ Finset.range m, (1 - ((Fintype.card 𝔽 : ℝ)⁻¹) ^ (k + 1)) := by
  classical
  set q : ℕ := Fintype.card 𝔽
  have hq_pos : 0 < q := Fintype.card_pos
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hqR_ne : (q : ℝ) ≠ 0 := hqR_pos.ne'
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilt :
      ({A : Matrix (Fin m) (Fin m) 𝔽 | A ∈ ({A | IsUnit A.det} : Set _)} : Finset _).card =
        Fintype.card {A : Matrix (Fin m) (Fin m) 𝔽 // IsUnit A.det} := by
    rw [Fintype.card_subtype]
    rfl
  rw [hfilt]
  have hnum :
      (Fintype.card {A : Matrix (Fin m) (Fin m) 𝔽 // IsUnit A.det} : ℝ) =
        ∏ i : Fin m, ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ)) := by
    rw [card_nonsingularMatrices 𝔽 m, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hpow : q ^ (i : ℕ) ≤ q ^ m := Nat.pow_le_pow_right hq_pos i.isLt.le
    rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_pow]
  have hden : (Fintype.card (Matrix (Fin m) (Fin m) 𝔽) : ℝ) =
      ∏ _i : Fin m, (q : ℝ) ^ m := by
    have hc : Fintype.card (Matrix (Fin m) (Fin m) 𝔽) = q ^ (m * m) := by
      rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hc, Nat.cast_pow, pow_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hnum, hden, ← Finset.prod_div_distrib]
  have hterm :
      (∏ i : Fin m, ((q : ℝ) ^ m - (q : ℝ) ^ (i : ℕ)) / (q : ℝ) ^ m) =
        ∏ i : Fin m, (1 - ((q : ℝ)⁻¹) ^ (m - (i : ℕ))) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hqm : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m hqR_ne
    have hsplit : m - (i : ℕ) + (i : ℕ) = m := Nat.sub_add_cancel i.isLt.le
    rw [sub_div, div_self hqm, inv_pow, div_eq_mul_inv]
    congr 1
    calc
      (q : ℝ) ^ (i : ℕ) * ((q : ℝ) ^ m)⁻¹
        = (q : ℝ) ^ (i : ℕ) * ((q : ℝ) ^ (m - (i : ℕ) + (i : ℕ)))⁻¹ := by rw [hsplit]
      _ = (q : ℝ) ^ (i : ℕ) * ((q : ℝ) ^ (m - (i : ℕ)) * (q : ℝ) ^ (i : ℕ))⁻¹ := by
          rw [pow_add]
      _ = ((q : ℝ) ^ (m - (i : ℕ)))⁻¹ := by
          rw [mul_inv, mul_comm ((q : ℝ) ^ (m - (i : ℕ)))⁻¹, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ hqR_ne), one_mul]
  rw [hterm]
  have hrev :
      (∏ i : Fin m, (1 - ((q : ℝ)⁻¹) ^ (m - (i : ℕ)))) =
        ∏ i : Fin m, (1 - ((q : ℝ)⁻¹) ^ ((i : ℕ) + 1)) := by
    calc
      (∏ i : Fin m, (1 - ((q : ℝ)⁻¹) ^ (m - (i : ℕ))))
        = ∏ i : Fin m, (1 - ((q : ℝ)⁻¹) ^ (((Fin.revPerm i : Fin m) : ℕ) + 1)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 2
          simp only [Fin.revPerm_apply, Fin.val_rev]
          omega
      _ = ∏ i : Fin m, (1 - ((q : ℝ)⁻¹) ^ ((i : ℕ) + 1)) :=
          Equiv.prod_comp (Fin.revPerm (n := m)) fun i : Fin m => 1 - ((q : ℝ)⁻¹) ^ ((i : ℕ) + 1)
  rw [hrev, ← Fin.prod_univ_eq_prod_range]

/-- Exact formula for the singularity probability of a uniform `m × m` matrix over `𝔽`:
`1 - ∏ k < m, (1 - q⁻¹ ^ (k + 1))`. -/
theorem singularMatrixProb_eq (m : ℕ) :
    singularMatrixProb 𝔽 m =
      1 - ∏ k ∈ Finset.range m, (1 - ((Fintype.card 𝔽 : ℝ)⁻¹) ^ (k + 1)) := by
  have hsum := Probability.PMF.toOuterMeasure_toReal_add_compl
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)) {A | IsUnit A.det}
  have hcompl : ({A : Matrix (Fin m) (Fin m) 𝔽 | IsUnit A.det}ᶜ) = {A | ¬ IsUnit A.det} := rfl
  rw [toReal_nonsingularMatrixProb 𝔽 m, hcompl] at hsum
  have hs : singularMatrixProb 𝔽 m =
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).toOuterMeasure
        {A | ¬ IsUnit A.det}).toReal := rfl
  linarith

private theorem prod_one_sub_nonneg_and_le_one {n : ℕ} {a : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1) :
    0 ≤ ∏ k ∈ Finset.range n, (1 - a k) ∧ ∏ k ∈ Finset.range n, (1 - a k) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    refine ⟨mul_nonneg ih.1 (sub_nonneg.mpr (ha1 n)), ?_⟩
    have hmul : (∏ k ∈ Finset.range n, (1 - a k)) * (1 - a n) ≤ 1 * (1 - a n) :=
      mul_le_mul_of_nonneg_right ih.2 (sub_nonneg.mpr (ha1 n))
    linarith [ha0 n]

private theorem one_sub_prod_one_sub_le_sum {n : ℕ} {a : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1) :
    1 - ∏ k ∈ Finset.range n, (1 - a k) ≤ ∑ k ∈ Finset.range n, a k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprod_le : ∏ k ∈ Finset.range n, (1 - a k) ≤ 1 :=
      (prod_one_sub_nonneg_and_le_one ha0 ha1).2
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hstep : (∏ k ∈ Finset.range n, (1 - a k)) * a n ≤ 1 * a n :=
      mul_le_mul_of_nonneg_right hprod_le (ha0 n)
    linarith

private theorem sum_geom_succ_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, p ^ (k + 1) ≤ p / (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hgeom : (1 - p) * ∑ k ∈ Finset.range m, p ^ k = 1 - p ^ m := by
    rw [mul_comm, geom_sum_mul_neg]
  have hsum_le : ∑ k ∈ Finset.range m, p ^ k ≤ (1 - p)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ h1p, mul_comm]
    nlinarith [pow_nonneg hp0 m]
  calc
    ∑ k ∈ Finset.range m, p ^ (k + 1)
      = p * ∑ k ∈ Finset.range m, p ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ']
    _ ≤ p * (1 - p)⁻¹ := mul_le_mul_of_nonneg_left hsum_le hp0
    _ = p / (1 - p) := by rw [div_eq_mul_inv]

/-- Uniform upper bound `singularMatrixProb 𝔽 m ≤ (|𝔽| - 1)⁻¹` for every finite field `𝔽` and
matrix dimension `m`. -/
theorem singularMatrixProb_le (m : ℕ) :
    singularMatrixProb 𝔽 m ≤ ((Fintype.card 𝔽 : ℝ) - 1)⁻¹ := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < Fintype.card 𝔽 := by exact_mod_cast (by omega : 1 < Fintype.card 𝔽)
  have hq0 : (0 : ℝ) < Fintype.card 𝔽 := by linarith
  set p : ℝ := (Fintype.card 𝔽 : ℝ)⁻¹
  have hp0 : 0 ≤ p := inv_nonneg.mpr hq0.le
  have hp1 : p < 1 := inv_lt_one_of_one_lt₀ hq1
  have ha0 : ∀ k, 0 ≤ p ^ (k + 1) := fun k => pow_nonneg hp0 (k + 1)
  have ha1 : ∀ k, p ^ (k + 1) ≤ 1 := fun k => pow_le_one₀ hp0 hp1.le
  rw [singularMatrixProb_eq 𝔽 m]
  refine (one_sub_prod_one_sub_le_sum ha0 ha1).trans ?_
  refine (sum_geom_succ_le hp0 hp1 m).trans_eq ?_
  have hne0 : (Fintype.card 𝔽 : ℝ) ≠ 0 := hq0.ne'
  have hne1 : (Fintype.card 𝔽 : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne'
  dsimp only [p]
  field_simp [hne0, hne1]

/-- Extended-nonnegative singularity bound: the `PMF.uniformOfFintype` probability that an
`m × m` matrix over `𝔽` is singular is at most `(|𝔽| - 1)⁻¹`. -/
theorem toOuterMeasure_singularMatrices_le (m : ℕ) :
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).toOuterMeasure {A | ¬ IsUnit A.det} ≤
      ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hne_top :
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).toOuterMeasure {A | ¬ IsUnit A.det} ≠ ⊤ :=
    Probability.PMF.toOuterMeasure_ne_top _ _
  have hq2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  have hreal : singularMatrixProb 𝔽 m ≤ ((Fintype.card 𝔽 - 1 : ℕ) : ℝ)⁻¹ := by
    have hsub : ((Fintype.card 𝔽 - 1 : ℕ) : ℝ) = (Fintype.card 𝔽 : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    exact singularMatrixProb_le 𝔽 m
  have hof :
      ENNReal.ofReal (singularMatrixProb 𝔽 m) ≤
        ENNReal.ofReal ((Fintype.card 𝔽 - 1 : ℕ) : ℝ)⁻¹ :=
    ENNReal.ofReal_le_ofReal hreal
  rw [singularMatrixProb, ENNReal.ofReal_toReal hne_top, ENNReal.ofReal_inv_of_pos
    (by exact_mod_cast (by omega : 0 < Fintype.card 𝔽 - 1)), ENNReal.ofReal_natCast] at hof
  exact hof

end FiniteFieldMatrixSingularity

section ConcreteFieldBounds

/-- Over `UOV.F256` (`GF(256)`), a uniform `m × m` matrix is singular with real probability at
most `1 / 255`. -/
theorem f256_singularMatrixProb_le (m : ℕ) :
    singularMatrixProb F256 m ≤ (255 : ℝ)⁻¹ := by
  have h := singularMatrixProb_le F256 m
  have hcard : Fintype.card F256 = 256 := BinaryField.card (w := 8) (by decide)
  rw [hcard] at h
  exact h.trans_eq (by norm_num)

private theorem inv_255_pow_256_lt :
    ((255 : ℝ)⁻¹) ^ 256 < ((2 : ℝ)⁻¹) ^ 2046 := by
  have h16 : (256 / 255 : ℝ) ^ 16 < 16 / 15 := by norm_num
  have h256 : (256 / 255 : ℝ) ^ 256 < 4 := by
    have hpow : ((256 / 255 : ℝ) ^ 16) ^ 16 < (16 / 15 : ℝ) ^ 16 :=
      pow_lt_pow_left₀ h16 (by positivity) (by decide)
    have h16_4 : (16 / 15 : ℝ) ^ 16 < 4 := by norm_num
    calc
      (256 / 255 : ℝ) ^ 256 = ((256 / 255 : ℝ) ^ 16) ^ 16 := by ring
      _ < (16 / 15 : ℝ) ^ 16 := hpow
      _ < 4 := h16_4
  have hpow2 : (2 : ℝ) ^ 2046 < (255 : ℝ) ^ 256 := by
    have hmul : 4 * (2 : ℝ) ^ 2046 = (256 : ℝ) ^ 256 := by
      calc
        4 * (2 : ℝ) ^ 2046 = (2 : ℝ) ^ 2 * (2 : ℝ) ^ 2046 := by norm_num
        _ = (2 : ℝ) ^ (8 * 256) := by rw [← pow_add]
        _ = ((2 : ℝ) ^ 8) ^ 256 := by rw [pow_mul]
        _ = (256 : ℝ) ^ 256 := by norm_num
    have hmul_lt : 4 * (2 : ℝ) ^ 2046 < 4 * (255 : ℝ) ^ 256 := by
      rw [div_pow, div_lt_iff₀ (by positivity)] at h256
      rw [hmul]
      linarith
    exact lt_of_mul_lt_mul_left hmul_lt (by norm_num)
  rw [inv_pow, inv_pow, inv_lt_inv₀ (by positivity) (by positivity)]
  exact hpow2

/-- Over `UOV.F256` with an illustrative retry cap `K = 256`, the 256-retry matrix failure
probability `singularMatrixProb F256 m ^ 256` is strictly less than `2⁻¹ ^ 2046`. -/
theorem f256_singularMatrixProb_pow_256_lt (m : ℕ) :
    singularMatrixProb F256 m ^ 256 < ((2 : ℝ)⁻¹) ^ 2046 := by
  have hnonneg : 0 ≤ singularMatrixProb F256 m := ENNReal.toReal_nonneg
  have hpow : singularMatrixProb F256 m ^ 256 ≤ ((255 : ℝ)⁻¹) ^ 256 :=
    pow_le_pow_left₀ hnonneg (f256_singularMatrixProb_le m) 256
  exact hpow.trans_lt inv_255_pow_256_lt

/-- Over `UOV.F16` (`GF(16)`), a uniform `m × m` matrix is singular with real probability at most
`1 / 15`. -/
theorem f16_singularMatrixProb_le (m : ℕ) :
    singularMatrixProb F16 m ≤ (15 : ℝ)⁻¹ := by
  have h := singularMatrixProb_le F16 m
  have hcard : Fintype.card F16 = 16 := BinaryField.card (w := 4) (by decide)
  rw [hcard] at h
  exact h.trans_eq (by norm_num)

private theorem inv_15_pow_256_lt :
    ((15 : ℝ)⁻¹) ^ 256 < ((2 : ℝ)⁻¹) ^ 1000 := by
  have hstep : (2 : ℝ) ^ 125 < (15 : ℝ) ^ 32 := by norm_num
  have hpow : ((2 : ℝ) ^ 125) ^ 8 < ((15 : ℝ) ^ 32) ^ 8 :=
    pow_lt_pow_left₀ hstep (by positivity) (by decide)
  have hcmp : (2 : ℝ) ^ 1000 < (15 : ℝ) ^ 256 := by
    calc
      (2 : ℝ) ^ 1000 = ((2 : ℝ) ^ 125) ^ 8 := by rw [← pow_mul]
      _ < ((15 : ℝ) ^ 32) ^ 8 := hpow
      _ = (15 : ℝ) ^ 256 := by rw [← pow_mul]
  rw [inv_pow, inv_pow, inv_lt_inv₀ (by positivity) (by positivity)]
  exact hcmp

/-- Over `UOV.F16` with an illustrative retry cap `K = 256`, the 256-retry matrix failure
probability `singularMatrixProb F16 m ^ 256` is strictly less than `2⁻¹ ^ 1000`. -/
theorem f16_singularMatrixProb_pow_256_lt (m : ℕ) :
    singularMatrixProb F16 m ^ 256 < ((2 : ℝ)⁻¹) ^ 1000 := by
  have hnonneg : 0 ≤ singularMatrixProb F16 m := ENNReal.toReal_nonneg
  have hpow : singularMatrixProb F16 m ^ 256 ≤ ((15 : ℝ)⁻¹) ^ 256 :=
    pow_le_pow_left₀ hnonneg (f16_singularMatrixProb_le m) 256
  exact hpow.trans_lt inv_15_pow_256_lt

end ConcreteFieldBounds

/-! ### 2. `BlockKeyMaterial` bounded-retry vinegar signing and preimage uniformity -/

section BlockKeyVinegarRetry

/-- Extract the last `m` coordinates (`x ∈ R^m`) from `s ∈ R^{v + m}`. -/
def extractOil {R : Type*} {v m : ℕ} (s : Fin (v + m) → R) : Fin m → R :=
  fun j => s (Fin.natAdd v j)

/-- Recover the vinegar component `u = s_{0..v} - O *ᵥ x` from `s = [u + O x; x]`. -/
def extractVinegar {R : Type*} [CommRing R] {v m : ℕ}
    (O : Matrix (Fin v) (Fin m) R) (s : Fin (v + m) → R) : Fin v → R :=
  (fun i => s (Fin.castAdd m i)) - O *ᵥ extractOil s

@[simp]
theorem extractOil_signatureVector {R : Type*} [CommRing R] {v m : ℕ}
    (O : Matrix (Fin v) (Fin m) R) (u : Fin v → R) (x : Fin m → R) :
    extractOil (signatureVector O u x) = x := by
  ext j
  simp [extractOil, signatureVector_eq_append, Fin.append_right]

@[simp]
theorem extractVinegar_signatureVector {R : Type*} [CommRing R] {v m : ℕ}
    (O : Matrix (Fin v) (Fin m) R) (u : Fin v → R) (x : Fin m → R) :
    extractVinegar O (signatureVector O u x) = u := by
  ext i
  change (signatureVector O u x) (Fin.castAdd m i) -
      (O *ᵥ extractOil (signatureVector O u x)) i = u i
  rw [extractOil_signatureVector, signatureVector_eq_append, Fin.append_left]
  simp

@[simp]
theorem signatureVector_extractVinegar_extractOil {R : Type*} [CommRing R] {v m : ℕ}
    (O : Matrix (Fin v) (Fin m) R) (s : Fin (v + m) → R) :
    signatureVector O (extractVinegar O s) (extractOil s) = s := by
  ext k
  rw [signatureVector_eq_append]
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · simp [Fin.append_left, extractVinegar]
  · simp [Fin.append_right, extractOil]

/-- Equivalence `(u, x) ≃ signatureVector O u x` parameterizing `Fin (v + m) → R` by vinegar and
oil coordinates. -/
def equivVinegarOil {R : Type*} [CommRing R] (v m : ℕ)
    (O : Matrix (Fin v) (Fin m) R) : ((Fin v → R) × (Fin m → R)) ≃ (Fin (v + m) → R) where
  toFun ux := signatureVector O ux.1 ux.2
  invFun s := (extractVinegar O s, extractOil s)
  left_inv ux := Prod.ext (extractVinegar_signatureVector O ux.1 ux.2)
    (extractOil_signatureVector O ux.1 ux.2)
  right_inv s := signatureVector_extractVinegar_extractOil O s

section SolveBlock

variable {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] {v m : ℕ}

/-- Solve for the unique oil vector `x` when `key.signingSystemMatrix u` is invertible (`det ≠ 0`),
returning `some (signatureVector key.oilMatrix u x)` and `none` otherwise. -/
noncomputable def solveBlockSignature (key : BlockKeyMaterial 𝔽 v m)
    (target : Fin m → 𝔽) (u : Fin v → 𝔽) : Option (Fin (v + m) → 𝔽) :=
  if (key.signingSystemMatrix u).det ≠ 0 then
    some (signatureVector key.oilMatrix u
      ((key.signingSystemMatrix u)⁻¹ *ᵥ (target - vinegarEval key.vinegarBlock u)))
  else none

/-- Every accepted output `some s` of `solveBlockSignature key target u` solves
`key.publicMap s = target`, arises from the invertible vinegar `u`, and satisfies
`u = extractVinegar key.oilMatrix s`. -/
theorem solveBlockSignature_eq_some_iff (key : BlockKeyMaterial 𝔽 v m)
    (target : Fin m → 𝔽) (u : Fin v → 𝔽) (s : Fin (v + m) → 𝔽) :
    solveBlockSignature key target u = some s ↔
      IsUnit (key.signingSystemMatrix u).det ∧ key.publicMap s = target ∧
        u = extractVinegar key.oilMatrix s := by
  constructor
  · intro h
    unfold solveBlockSignature at h
    split_ifs at h with hdet
    cases h
    have hunit : IsUnit (key.signingSystemMatrix u).det := isUnit_iff_ne_zero.mpr hdet
    refine ⟨hunit, ?_, (extractVinegar_signatureVector _ _ _).symm⟩
    rw [key.publicMap_signatureVector_eq_iff, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, one_mulVec]
  · rintro ⟨hunit, hpub, rfl⟩
    have hdet : (key.signingSystemMatrix (extractVinegar key.oilMatrix s)).det ≠ 0 :=
      isUnit_iff_ne_zero.mp hunit
    unfold solveBlockSignature
    split_ifs
    congr 1
    have hlin : key.signingSystemMatrix (extractVinegar key.oilMatrix s) *ᵥ extractOil s =
        target - vinegarEval key.vinegarBlock (extractVinegar key.oilMatrix s) := by
      rw [← key.publicMap_signatureVector_eq_iff, signatureVector_extractVinegar_extractOil]
      exact hpub
    have hx :
        (key.signingSystemMatrix (extractVinegar key.oilMatrix s))⁻¹ *ᵥ
          (target - vinegarEval key.vinegarBlock (extractVinegar key.oilMatrix s)) =
          extractOil s := by
      rw [← hlin, mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, one_mulVec]
    rw [hx, signatureVector_extractVinegar_extractOil]

variable [Fintype 𝔽]

/-- Set of vinegar vectors `u` yielding an invertible signing system matrix `L u`. -/
@[expose] noncomputable def goodVinegars (key : BlockKeyMaterial 𝔽 v m) : Finset (Fin v → 𝔽) :=
  Finset.univ.filter fun u => (key.signingSystemMatrix u).det ≠ 0

/-- Set of valid preimages `s` of `target` whose recovered vinegar `u = extractVinegar O s` gives
an invertible signing system matrix. -/
@[expose] noncomputable def nonsingularPreimages (key : BlockKeyMaterial 𝔽 v m)
    (target : Fin m → 𝔽) : Finset (Fin (v + m) → 𝔽) :=
  Finset.univ.filter fun s =>
    key.publicMap s = target ∧ (key.signingSystemMatrix (extractVinegar key.oilMatrix s)).det ≠ 0

/-- Explicit equivalence between invertible vinegars `goodVinegars key` and nonsingular preimages
`nonsingularPreimages key target`. -/
noncomputable def equivGoodVinegarsNonsingularPreimages (key : BlockKeyMaterial 𝔽 v m)
    (target : Fin m → 𝔽) :
    {u // u ∈ goodVinegars key} ≃ {s // s ∈ nonsingularPreimages key target} where
  toFun u :=
    ⟨signatureVector key.oilMatrix u.val
        ((key.signingSystemMatrix u.val)⁻¹ *ᵥ (target - vinegarEval key.vinegarBlock u.val)), by
      have hdet : (key.signingSystemMatrix u.val).det ≠ 0 := (Finset.mem_filter.mp u.property).2
      have hs : solveBlockSignature key target u.val =
          some (signatureVector key.oilMatrix u.val
            ((key.signingSystemMatrix u.val)⁻¹ *ᵥ
              (target - vinegarEval key.vinegarBlock u.val))) := by
        simp [solveBlockSignature, hdet]
      obtain ⟨hunit, hpub, hu⟩ := (solveBlockSignature_eq_some_iff key target u.val _).mp hs
      unfold nonsingularPreimages
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hpub, ?_⟩
      rwa [← hu]⟩
  invFun s :=
    ⟨extractVinegar key.oilMatrix s.val, by
      have hs := Finset.mem_filter.mp s.property
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2⟩⟩
  left_inv u := Subtype.ext (extractVinegar_signatureVector _ _ _)
  right_inv s := by
    have hs := Finset.mem_filter.mp s.property
    have hunit : IsUnit (key.signingSystemMatrix (extractVinegar key.oilMatrix s.val)).det :=
      isUnit_iff_ne_zero.mpr hs.2.2
    have hsolve := (solveBlockSignature_eq_some_iff key target
      (extractVinegar key.oilMatrix s.val) s.val).mpr ⟨hunit, hs.2.1, rfl⟩
    unfold solveBlockSignature at hsolve
    split_ifs at hsolve
    exact Subtype.ext (Option.some.inj hsolve)

/-- Every target `target : Fin m → 𝔽` has the same number `(goodVinegars key).card` of
nonsingular-vinegar preimages. -/
theorem card_nonsingularPreimages (key : BlockKeyMaterial 𝔽 v m) (target : Fin m → 𝔽) :
    (nonsingularPreimages key target).card = (goodVinegars key).card := by
  rw [← Fintype.card_coe (nonsingularPreimages key target), ← Fintype.card_coe (goodVinegars key)]
  exact Fintype.card_congr (equivGoodVinegarsNonsingularPreimages key target).symm

/-- One random-vinegar signing attempt: sample `u ← Uniform(𝔽^v)` and run `solveBlockSignature`. -/
noncomputable def blockVinegarAttempt (key : BlockKeyMaterial 𝔽 v m)
    (target : Fin m → 𝔽) : ProbComp (Option (Fin (v + m) → 𝔽)) := do
  let u ← ProbComp.uniform (Fin v → 𝔽)
  return solveBlockSignature key target u

/-- `fuel`-attempt bounded vinegar retry signing for `BlockKeyMaterial`. -/
noncomputable def blockVinegarRetrySign (key : BlockKeyMaterial 𝔽 v m)
    (target : Fin m → 𝔽) (fuel : ℕ) : ProbComp (Option (Fin (v + m) → 𝔽)) :=
  retrySome (blockVinegarAttempt key target) fuel

/-- Probability that a uniformly sampled vinegar vector `u : Fin v → 𝔽` makes `key`'s signing
system matrix singular. -/
noncomputable def vinegarSingularityProb (key : BlockKeyMaterial 𝔽 v m) : ℝ≥0∞ :=
  (PMF.uniformOfFintype (Fin v → 𝔽)).toOuterMeasure
    {u | ¬ IsUnit (key.signingSystemMatrix u).det}

/-- Soundness of `blockVinegarRetrySign`: every returned `some s` maps under `key.publicMap` to
`target` and has an invertible vinegar system matrix. -/
theorem blockVinegarRetrySign_sound (key : BlockKeyMaterial 𝔽 v m) (target : Fin m → 𝔽)
    (fuel : ℕ) {s : Fin (v + m) → 𝔽}
    (hs : some s ∈ (ProbComp.eval (blockVinegarRetrySign key target fuel)).support) :
    key.publicMap s = target ∧
      IsUnit (key.signingSystemMatrix (extractVinegar key.oilMatrix s)).det := by
  have hatt := mem_support_eval_retrySome hs
  simp only [blockVinegarAttempt, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hatt
  obtain ⟨u, _, hu⟩ := hatt
  obtain ⟨hunit, hpub, rfl⟩ := (solveBlockSignature_eq_some_iff key target u s).mp hu.symm
  exact ⟨hpub, hunit⟩

/-- Single-attempt failure probability of `blockVinegarAttempt key target` equals
`vinegarSingularityProb key`, independently of `target`. -/
theorem eval_blockVinegarAttempt_none (key : BlockKeyMaterial 𝔽 v m) (target : Fin m → 𝔽) :
    ProbComp.eval (blockVinegarAttempt key target) none = vinegarSingularityProb key := by
  simp only [blockVinegarAttempt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    vinegarSingularityProb, PMF.toOuterMeasure_apply, PMF.bind_apply, PMF.pure_apply]
  congr 1 with u : 1
  unfold solveBlockSignature
  by_cases hdet : (key.signingSystemMatrix u).det ≠ 0
  · simp [hdet]
  · simp [not_ne_iff.mp hdet]

/-- All-attempts-fail probability of `blockVinegarRetrySign` equals
`vinegarSingularityProb key ^ fuel`. -/
theorem eval_blockVinegarRetrySign_none (key : BlockKeyMaterial 𝔽 v m) (target : Fin m → 𝔽)
    (fuel : ℕ) :
    ProbComp.eval (blockVinegarRetrySign key target fuel) none =
      vinegarSingularityProb key ^ fuel := by
  rw [blockVinegarRetrySign, eval_retrySome_none, eval_blockVinegarAttempt_none]

/-- Single-attempt acceptance mass at `some s`: uniform mass `(|𝔽| ^ v)⁻¹` on
`nonsingularPreimages key target` and `0` elsewhere. -/
theorem eval_blockVinegarAttempt_some (key : BlockKeyMaterial 𝔽 v m) (target : Fin m → 𝔽)
    (s : Fin (v + m) → 𝔽) :
    ProbComp.eval (blockVinegarAttempt key target) (some s) =
      if s ∈ nonsingularPreimages key target then ((Fintype.card 𝔽 ^ v : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  simp only [blockVinegarAttempt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fun, Fintype.card_fin]
  by_cases hs : s ∈ nonsingularPreimages key target
  · simp only [hs, ↓reduceIte]
    have hmem := Finset.mem_filter.mp hs
    have hunit : IsUnit (key.signingSystemMatrix (extractVinegar key.oilMatrix s)).det :=
      isUnit_iff_ne_zero.mpr hmem.2.2
    refine (tsum_eq_single (extractVinegar key.oilMatrix s) fun u hu => ?_).trans ?_
    · by_cases heq : some s = solveBlockSignature key target u
      · exfalso
        obtain ⟨_, _, hueq⟩ := (solveBlockSignature_eq_some_iff key target u s).mp heq.symm
        exact hu hueq
      · have hne : (some s = solveBlockSignature key target u) = False := eq_false heq
        simp [hne]
    · have hsol : solveBlockSignature key target (extractVinegar key.oilMatrix s) = some s :=
        (solveBlockSignature_eq_some_iff key target _ _).mpr ⟨hunit, hmem.2.1, rfl⟩
      simp [hsol]
  · simp only [hs, ↓reduceIte]
    rw [tsum_eq_zero_iff]
    intro u
    by_cases heq : some s = solveBlockSignature key target u
    · exfalso
      obtain ⟨hunit, hpub, hueq⟩ := (solveBlockSignature_eq_some_iff key target u s).mp heq.symm
      subst hueq
      exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpub, isUnit_iff_ne_zero.mp hunit⟩)
    · have hne : (some s = solveBlockSignature key target u) = False := eq_false heq
      simp [hne]

/-- Zero conditional bias for UOV `BlockKeyMaterial`: whenever `blockVinegarRetrySign key target
fuel` has positive acceptance probability, conditioning on acceptance yields the exact uniform
distribution over `nonsingularPreimages key target` (mapped via `some`). -/
theorem filter_blockVinegarRetrySign_eq_uniform (key : BlockKeyMaterial 𝔽 v m)
    (target : Fin m → 𝔽) {fuel : ℕ} (hfuel : 1 ≤ fuel)
    (hne : (nonsingularPreimages key target).Nonempty) :
    ∃ hretry : ∃ o ∈ ({o : Option (Fin (v + m) → 𝔽) | o.isSome = true} : Set _),
        o ∈ (ProbComp.eval (blockVinegarRetrySign key target fuel)).support,
      (ProbComp.eval (blockVinegarRetrySign key target fuel)).filter
          {o : Option (Fin (v + m) → 𝔽) | o.isSome = true} hretry =
        (PMF.uniformOfFinset (nonsingularPreimages key target) hne).map some := by
  have hatt_ne :
      ∃ o ∈ ({o : Option (Fin (v + m) → 𝔽) | o.isSome = true} : Set _),
        o ∈ (ProbComp.eval (blockVinegarAttempt key target)).support := by
    obtain ⟨s, hs⟩ := hne
    refine ⟨some s, rfl, ?_⟩
    rw [PMF.mem_support_iff, eval_blockVinegarAttempt_some]
    simp only [hs, ↓reduceIte]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hretry :
      ∃ o ∈ ({o : Option (Fin (v + m) → 𝔽) | o.isSome = true} : Set _),
        o ∈ (ProbComp.eval (blockVinegarRetrySign key target fuel)).support := by
    obtain ⟨s, hs⟩ := hne
    refine ⟨some s, rfl, ?_⟩
    rw [PMF.mem_support_iff, blockVinegarRetrySign, eval_retrySome_some,
      eval_blockVinegarAttempt_some]
    simp only [hs, ↓reduceIte]
    refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) ?_
    have h0 : 0 ∈ Finset.range fuel := Finset.mem_range.mpr (by omega)
    exact ne_of_gt (lt_of_lt_of_le (by simp)
      (Finset.single_le_sum (fun _ _ => zero_le) h0))
  refine ⟨hretry, ?_⟩
  change ((ProbComp.eval (retrySome (blockVinegarAttempt key target) fuel)).filter
    {o : Option (Fin (v + m) → 𝔽) | o.isSome = true} hretry) = _
  rw [filter_eval_retrySome_isSome _ hatt_ne hretry]
  set E : Finset (Option (Fin (v + m) → 𝔽)) := (nonsingularPreimages key target).image some
  have hE : E.Nonempty := hne.image some
  have hcond_eq : conditionedSome (blockVinegarAttempt key target) hatt_ne =
      PMF.uniformOfFinset E hE := by
    refine Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const hE
      (c := ((Fintype.card 𝔽 ^ v : ℕ) : ℝ≥0∞)⁻¹ *
        ((ProbComp.eval (blockVinegarAttempt key target)).toOuterMeasure
          {o : Option (Fin (v + m) → 𝔽) | o.isSome = true})⁻¹) fun o => ?_
    cases o with
    | none =>
      have hn : none ∉ E := by simp [E]
      simp [conditionedSome, PMF.filter_apply, Set.indicator_of_notMem, hn]
    | some s =>
      rw [conditionedSome, PMF.filter_apply, ← PMF.toOuterMeasure_apply,
        Set.indicator_of_mem
          (show (some s : Option (Fin (v + m) → 𝔽)) ∈ {o | o.isSome = true} from rfl),
        eval_blockVinegarAttempt_some]
      by_cases hs : s ∈ nonsingularPreimages key target
      · have hsE : some s ∈ E := Finset.mem_image_of_mem some hs
        simp [hs, hsE]
      · have hsE : some s ∉ E := by simpa [E] using hs
        simp [hs, hsE]
  rw [hcond_eq]
  ext o
  cases o with
  | none =>
    have hn : none ∉ E := by simp [E]
    simp [PMF.map_apply, hn, PMF.uniformOfFinset_apply]
  | some s =>
    have hcard : E.card = (nonsingularPreimages key target).card :=
      Finset.card_image_of_injective _ fun _ _ => Option.some.inj
    rw [PMF.uniformOfFinset_apply, PMF.map_apply, tsum_eq_single s]
    · simp only [↓reduceIte, PMF.uniformOfFinset_apply]
      by_cases hs : s ∈ nonsingularPreimages key target
      · have hsE : some s ∈ E := Finset.mem_image_of_mem some hs
        simp [hs, hsE, hcard]
      · have hsE : some s ∉ E := by simpa [E] using hs
        simp [hs, hsE]
    · intro a ha
      have hfalse : (some s = some a) = False :=
        eq_false fun h => ha (Option.some.inj h).symm
      simp only [hfalse, ↓reduceIte]

private def shiftMixedBlock {𝔽 : Type} [AddCommGroup 𝔽] [Mul 𝔽] {v m : ℕ}
    (k₀ : Fin v) (c : 𝔽) (R : Matrix (Fin m) (Fin m) 𝔽)
    (P₂ : Fin m → Matrix (Fin v) (Fin m) 𝔽) : Fin m → Matrix (Fin v) (Fin m) 𝔽 :=
  fun i => Matrix.of fun k j => P₂ i k j + if k = k₀ then c * R i j else 0

private def shiftMixedEquiv {𝔽 : Type} [Field 𝔽] {v m : ℕ}
    (k₀ : Fin v) (c : 𝔽) (R : Matrix (Fin m) (Fin m) 𝔽) :
    (Fin m → Matrix (Fin v) (Fin m) 𝔽) ≃ (Fin m → Matrix (Fin v) (Fin m) 𝔽) where
  toFun := shiftMixedBlock k₀ c R
  invFun := shiftMixedBlock k₀ (-c) R
  left_inv P₂ := by
    ext i k j
    simp only [shiftMixedBlock, Matrix.of_apply]
    split_ifs <;> ring
  right_inv P₂ := by
    ext i k j
    simp only [shiftMixedBlock, Matrix.of_apply]
    split_ifs <;> ring

private theorem signingSystemMatrix_shiftMixed {𝔽 : Type} [Field 𝔽] {v m : ℕ}
    (O : Matrix (Fin v) (Fin m) 𝔽) (P₁ : Fin m → Matrix (Fin v) (Fin v) 𝔽)
    (hP₁ : ∀ i, (P₁ i).IsUpperTriangular)
    {u : Fin v → 𝔽} {k₀ : Fin v} (hk₀ : u k₀ ≠ 0)
    (R : Matrix (Fin m) (Fin m) 𝔽) (P₂ : Fin m → Matrix (Fin v) (Fin m) 𝔽) :
    (BlockKeyMaterial.mk O P₁ (shiftMixedBlock k₀ (u k₀)⁻¹ R P₂) hP₁).signingSystemMatrix u =
      (BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u + R := by
  ext i j
  rw [Matrix.add_apply]
  simp only [BlockKeyMaterial.signingSystemMatrix, signingMatrix, linearizationMatrix,
    Matrix.of_apply, vecMul, dotProduct]
  have hterm : ∀ k : Fin v,
      u k * ((P₁ i + (P₁ i)ᵀ) * O + shiftMixedBlock k₀ (u k₀)⁻¹ R P₂ i) k j =
        u k * ((P₁ i + (P₁ i)ᵀ) * O + P₂ i) k j +
          if k = k₀ then R i j else 0 := by
    intro k
    simp only [Matrix.add_apply, shiftMixedBlock, Matrix.of_apply]
    by_cases hk : k = k₀
    · subst hk
      simp only [↓reduceIte]
      calc
        u k * (((P₁ i + (P₁ i)ᵀ) * O) k j + (P₂ i k j + (u k)⁻¹ * R i j))
          = u k * (((P₁ i + (P₁ i)ᵀ) * O) k j + P₂ i k j) +
              (u k * (u k)⁻¹) * R i j := by ring
        _ = u k * (((P₁ i + (P₁ i)ᵀ) * O) k j + P₂ i k j) + R i j := by
            rw [mul_inv_cancel₀ hk₀, one_mul]
    · simp [hk]
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Unconditional uniform-`mixedBlock` distribution theorem: fixing any oil matrix `O`, any
upper-triangular `P₁`, and any nonzero vinegar vector `u ≠ 0`, sampling `mixedBlock` uniformly makes
`key.signingSystemMatrix u` exactly uniformly distributed over `Matrix (Fin m) (Fin m) 𝔽`. -/
theorem map_uniform_mixedBlock_signingSystemMatrix {𝔽 : Type} [Field 𝔽] [Fintype 𝔽]
    {v m : ℕ} (O : Matrix (Fin v) (Fin m) 𝔽) (P₁ : Fin m → Matrix (Fin v) (Fin v) 𝔽)
    (hP₁ : ∀ i, (P₁ i).IsUpperTriangular) {u : Fin v → 𝔽} (hu : u ≠ 0) :
    (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)).map
        (fun P₂ => (BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u) =
      PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽) := by
  have hex : ∃ k₀ : Fin v, u k₀ ≠ 0 := Function.ne_iff.mp hu
  obtain ⟨k₀, hk₀⟩ := hex
  let base : (Fin m → Matrix (Fin v) (Fin m) 𝔽) → Matrix (Fin m) (Fin m) 𝔽 := fun P₂ =>
    (BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u
  have havg :
      (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)).map base =
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).bind fun R =>
          (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)).map
            (fun P₂ => base (shiftMixedEquiv k₀ (u k₀)⁻¹ R P₂)) := by
    have hconst : ∀ R : Matrix (Fin m) (Fin m) 𝔽,
        (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)).map
          (fun P₂ => base (shiftMixedEquiv k₀ (u k₀)⁻¹ R P₂)) =
        (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)).map base := by
      intro R
      rw [show (fun P₂ => base (shiftMixedEquiv k₀ (u k₀)⁻¹ R P₂)) =
          base ∘ shiftMixedEquiv k₀ (u k₀)⁻¹ R from rfl,
        ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
    simp_rw [hconst, PMF.bind_const]
  rw [havg]
  have hrewrite :
      (fun (R : Matrix (Fin m) (Fin m) 𝔽) =>
        (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)).map
          (fun P₂ => base (shiftMixedEquiv k₀ (u k₀)⁻¹ R P₂))) =
      fun R => (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)).map
        (fun P₂ => base P₂ + R) := by
    funext R
    congr 1 with P₂ : 1
    exact signingSystemMatrix_shiftMixed O P₁ hP₁ hk₀ R P₂
  rw [hrewrite]
  simp only [PMF.map]
  rw [PMF.bind_comm]
  have hinner : ∀ P₂ : Fin m → Matrix (Fin v) (Fin m) 𝔽,
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).bind
        (PMF.pure ∘ fun R => base P₂ + R) =
      PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽) := by
    intro P₂
    simpa [PMF.map, Function.comp_def] using
      PMF.uniformOfFintype_map_equiv (Equiv.addLeft (base P₂))
  simp only [Function.comp_def]
  have hbind : ∀ P₂ : Fin m → Matrix (Fin v) (Fin m) 𝔽,
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).bind
        (fun R => PMF.pure (base P₂ + R)) =
      PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽) := hinner
  simp_rw [hbind, PMF.bind_const]

/-- Unconditional fixed-`u ≠ 0` singularity probability over uniform `mixedBlock` is at most
`(|𝔽| - 1)⁻¹`. -/
theorem uniform_mixedBlock_singularity_le_of_ne_zero {𝔽 : Type} [Field 𝔽] [Fintype 𝔽]
    {v m : ℕ} (O : Matrix (Fin v) (Fin m) 𝔽)
    (P₁ : Fin m → Matrix (Fin v) (Fin v) 𝔽) (hP₁ : ∀ i, (P₁ i).IsUpperTriangular)
    {u : Fin v → 𝔽} (hu : u ≠ 0) :
    (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)).toOuterMeasure
        {P₂ | ¬ IsUnit ((BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u).det} ≤
      ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hmap := map_uniform_mixedBlock_signingSystemMatrix O P₁ hP₁ hu
  have hpre :
      {P₂ | ¬ IsUnit ((BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u).det} =
        (fun P₂ => (BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u) ⁻¹'
          {A | ¬ IsUnit A.det} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
  exact toOuterMeasure_singularMatrices_le 𝔽 m

/-- Unconditional joint `(mixedBlock, u)` singularity bound: fixing any `O` and `P₁`, sampling
uniform `P₂` and uniform `u : Fin v → 𝔽` yields a singular signing system matrix with probability
at most `|𝔽|⁻¹ ^ v + (|𝔽| - 1)⁻¹`. -/
theorem uniform_mixedBlock_vinegar_singularity_le {𝔽 : Type} [Field 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] {v m : ℕ} (O : Matrix (Fin v) (Fin m) 𝔽)
    (P₁ : Fin m → Matrix (Fin v) (Fin v) 𝔽) (hP₁ : ∀ i, (P₁ i).IsUpperTriangular) :
    ((PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)).bind fun P₂ =>
      PMF.pure (BlockKeyMaterial.mk O P₁ P₂ hP₁)).bind
        (fun key => (PMF.uniformOfFintype (Fin v → 𝔽)).map fun u =>
          decide (IsUnit (key.signingSystemMatrix u).det)) false ≤
      ((Fintype.card 𝔽 : ℝ≥0∞)⁻¹ ^ v + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  classical
  set U := PMF.uniformOfFintype (Fin v → 𝔽)
  set P := PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
  rw [PMF.bind_comm]
  have hlhs_eq :
      (U.bind fun u => P.bind fun P₂ =>
        PMF.pure (decide (IsUnit ((BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u).det)))
        false =
      ∑' u : Fin v → 𝔽, U u * P.toOuterMeasure
        {P₂ | ¬ IsUnit ((BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u).det} := by
    simp only [PMF.bind_apply, PMF.pure_apply]
    congr 1 with u : 1
    congr 1
    rw [PMF.toOuterMeasure_apply]
    congr 1 with P₂ : 1
    rw [Set.indicator_apply]
    by_cases hdet : IsUnit ((BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u).det
    · rw [decide_eq_true hdet]
      split_ifs with h <;> simp_all
    · rw [decide_eq_false hdet]
      split_ifs with h <;> simp_all
  rw [hlhs_eq]
  have hzero : (∑' u : Fin v → 𝔽, if u = 0 then U 0 else 0) = U 0 := by
    rw [tsum_eq_single (0 : Fin v → 𝔽)]
    · exact ite_eq_left_iff.mpr fun h => (h rfl).elim
    · intro u hu
      exact ite_eq_right_iff.mpr fun h => absurd h hu
  calc
    ∑' u : Fin v → 𝔽, U u * P.toOuterMeasure
        {P₂ | ¬ IsUnit ((BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u).det}
      ≤ ∑' u : Fin v → 𝔽, U u * (if u = 0 then (1 : ℝ≥0∞)
          else ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
        refine tsum_le_tsum fun u => mul_le_mul_of_nonneg_left ?_ zero_le
        by_cases hu : u = 0
        · rw [ite_eq_left_iff.mpr fun h => (h hu).elim]
          exact Probability.PMF.toOuterMeasure_le_one _ _
        · rw [ite_eq_right_iff.mpr fun h => absurd h hu]
          exact uniform_mixedBlock_singularity_le_of_ne_zero O P₁ hP₁ hu
    _ ≤ (∑' u : Fin v → 𝔽, if u = 0 then U 0 else 0) +
          ∑' u : Fin v → 𝔽, U u * ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [← tsum_add]
        refine tsum_le_tsum fun u => ?_
        by_cases hu : u = 0
        · subst hu
          simp
        · rw [ite_eq_right_iff.mpr fun h => absurd h hu,
            ite_eq_right_iff.mpr fun h => absurd h hu, zero_add]
    _ = ((Fintype.card 𝔽 : ℝ≥0∞)⁻¹) ^ v + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [hzero, ENNReal.tsum_mul_right, U.tsum_coe, one_mul]
        simp only [U, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_pow, ENNReal.inv_pow]

private theorem sum_vinegarSingularityProb_le {𝔽 : Type} [Field 𝔽] [Fintype 𝔽]
    {v m : ℕ} (O : Matrix (Fin v) (Fin m) 𝔽)
    (P₁ : Fin m → Matrix (Fin v) (Fin v) 𝔽) (hP₁ : ∀ i, (P₁ i).IsUpperTriangular) :
    ∑' P₂ : Fin m → Matrix (Fin v) (Fin m) 𝔽,
        (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽) P₂) *
          vinegarSingularityProb (BlockKeyMaterial.mk O P₁ P₂ hP₁) ≤
      ((Fintype.card 𝔽 : ℝ≥0∞)⁻¹ ^ v + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  classical
  set P := PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)
  have hjoint := uniform_mixedBlock_vinegar_singularity_le O P₁ hP₁
  have hjoint_eq :
      ((P.bind fun P₂ => PMF.pure (BlockKeyMaterial.mk O P₁ P₂ hP₁)).bind
        (fun key => (PMF.uniformOfFintype (Fin v → 𝔽)).map fun u =>
          decide (IsUnit (key.signingSystemMatrix u).det))) false =
      ∑' P₂, P P₂ * vinegarSingularityProb (BlockKeyMaterial.mk O P₁ P₂ hP₁) := by
    simp only [PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.map_apply,
      vinegarSingularityProb, PMF.toOuterMeasure_apply]
    congr 1 with P₂ : 1
    congr 1
    congr 1 with u : 1
    by_cases hdet : IsUnit ((BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u).det
    · rw [Set.indicator_of_notMem (not_not.mpr hdet), decide_eq_true hdet]
      simp
    · rw [Set.indicator_of_mem hdet, decide_eq_false hdet]
      simp
  rwa [hjoint_eq] at hjoint

/-- Markov key-tail bound in `ℝ≥0∞`: for any `t : ℝ≥0∞` (`t ≠ 0`), under uniform `mixedBlock`
(for any fixed `O`, `P₁`), the fraction of keys whose per-key `vinegarSingularityProb` is at least
`t` is at most `(|𝔽|⁻¹ ^ v + (|𝔽| - 1)⁻¹) / t`. -/
theorem uniform_mixedBlock_markov_vinegarSingularity_le {𝔽 : Type} [Field 𝔽] [Fintype 𝔽]
    {v m : ℕ} (O : Matrix (Fin v) (Fin m) 𝔽)
    (P₁ : Fin m → Matrix (Fin v) (Fin v) 𝔽) (hP₁ : ∀ i, (P₁ i).IsUpperTriangular)
    {t : ℝ≥0∞} (ht0 : t ≠ 0) (ht_top : t ≠ ⊤) :
    (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)).toOuterMeasure
        {P₂ | t ≤ vinegarSingularityProb (BlockKeyMaterial.mk O P₁ P₂ hP₁)} ≤
      (((Fintype.card 𝔽 : ℝ≥0∞)⁻¹) ^ v + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹) / t := by
  have hmarkov := Probability.PMF.mul_toOuterMeasure_le_tsum
    (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽))
    (fun P₂ => vinegarSingularityProb (BlockKeyMaterial.mk O P₁ P₂ hP₁)) t
  have hsum := sum_vinegarSingularityProb_le O P₁ hP₁
  rw [ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl ht_top), mul_comm]
  exact hmarkov.trans hsum

/-- Key generator for `BlockKeyMaterial 𝔽 v m`: draws the secret oil matrix `O`, upper-triangular
vinegar blocks `P₁`, and mixed blocks `P₂` independently and uniformly, returning
`(key.publicMap, key)`. -/
@[expose] noncomputable def blockKeyGen (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] (v m : ℕ) :
    ProbComp (MultivariateQuadraticMap 𝔽 (Fin (v + m)) (Fin m) × BlockKeyMaterial 𝔽 v m) :=
  letI : DecidablePred (fun P₁ : Fin m → Matrix (Fin v) (Fin v) 𝔽 =>
    ∀ i, (P₁ i).IsUpperTriangular) := Classical.decPred _
  letI : Nonempty {P₁ : Fin m → Matrix (Fin v) (Fin v) 𝔽 // ∀ i, (P₁ i).IsUpperTriangular} :=
    ⟨⟨0, fun _ _ _ _ => rfl⟩⟩
  do
    let O ← ProbComp.uniform (Matrix (Fin v) (Fin m) 𝔽)
    let P₁ ← ProbComp.uniform
      {P₁ : Fin m → Matrix (Fin v) (Fin v) 𝔽 // ∀ i, (P₁ i).IsUpperTriangular}
    let P₂ ← ProbComp.uniform (Fin m → Matrix (Fin v) (Fin m) 𝔽)
    let key : BlockKeyMaterial 𝔽 v m := ⟨O, P₁.val, P₂, P₁.property⟩
    return (key.publicMap, key)

/-- Concrete `TrapdoorPreimageSystem` for `BlockKeyMaterial 𝔽 v m`: uses `blockKeyGen`,
`BlockKeyMaterial.publicMap`, single-attempt `blockVinegarAttempt` signing, and uniform preimage
sampling on `𝔽^{v + m}`. Wrapping with `HashAndSign.retryTrapdoorSystem` yields `K`-attempt UOV
signing (`blockVinegarRetrySign`). -/
@[expose] noncomputable def blockKeyTrapdoorSystem (𝔽 : Type) [Field 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] (v m : ℕ) :
    HashAndSign.TrapdoorPreimageSystem (MultivariateQuadraticMap 𝔽 (Fin (v + m)) (Fin m))
      (BlockKeyMaterial 𝔽 v m) (Fin m → 𝔽) (Fin (v + m) → 𝔽) where
  keyGen := blockKeyGen 𝔽 v m
  eval P s := P s
  invert key target := blockVinegarAttempt key target
  samplePreimage _ := ProbComp.uniform (Fin (v + m) → 𝔽)

end SolveBlock

end BlockKeyVinegarRetry

/-! ### 3. `TrapdoorPreimageSystem` retry-cap lifting and `HashAndSign` composition -/

namespace HashAndSign

section RetryComposition

open Cslib.Crypto.Protocols

variable {PK SK Target Preimage : Type}

/-- Lift any single-attempt `TrapdoorPreimageSystem` (where `base.invert` returns `none` on a
singular draw) to a `fuel`-attempt bounded-retry system via `OracleComp.retrySome`. -/
@[expose] noncomputable def retryTrapdoorSystem
    (base : TrapdoorPreimageSystem PK SK Target Preimage) (fuel : ℕ) :
    TrapdoorPreimageSystem PK SK Target Preimage where
  keyGen := base.keyGen
  eval := base.eval
  invert sk y := retrySome (base.invert sk y) fuel
  samplePreimage := base.samplePreimage

/-- Real `PS` sampling pairs of `retryTrapdoorSystem base fuel₁` and
`retryTrapdoorSystem base fuel₂` are within `q ^ min fuel₁ fuel₂` unconditionally whenever single
attempts fail with probability at most `q`. -/
theorem closeTo_sampleRealPair_retryTrapdoorSystem [Fintype Target] [Nonempty Target]
    (base : TrapdoorPreimageSystem PK SK Target Preimage)
    {sk : SK} {q : ℝ≥0∞}
    (hfail : ∀ y, ProbComp.eval (base.invert sk y) none ≤ q) (fuel₁ fuel₂ : ℕ) :
    CloseTo (ProbComp.eval ((retryTrapdoorSystem base fuel₁).sampleRealPair sk))
      (ProbComp.eval ((retryTrapdoorSystem base fuel₂).sampleRealPair sk))
      (q ^ min fuel₁ fuel₂) := by
  simp only [TrapdoorPreimageSystem.sampleRealPair, retryTrapdoorSystem, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  refine CloseTo.bind_right (PMF.uniformOfFintype Target) fun y _ => ?_
  exact (closeTo_retrySome_retrySome (base.invert sk y) fuel₁ fuel₂ (hfail y)).map (y, ·)

/-- Real `PS` sampling pair of `retryTrapdoorSystem base fuel` is within `q ^ fuel` of sampling a
uniform `y : Target` and drawing from `totalConditionedSome (base.invert sk y)` unconditionally. -/
theorem closeTo_sampleRealPair_retry_conditioned [Fintype Target] [Nonempty Target]
    (base : TrapdoorPreimageSystem PK SK Target Preimage)
    {sk : SK} {q : ℝ≥0∞}
    (hfail : ∀ y, ProbComp.eval (base.invert sk y) none ≤ q) (fuel : ℕ) :
    CloseTo (ProbComp.eval ((retryTrapdoorSystem base fuel).sampleRealPair sk))
      ((PMF.uniformOfFintype Target).bind fun y =>
        (totalConditionedSome (base.invert sk y)).map (y, ·))
      (q ^ fuel) := by
  simp only [TrapdoorPreimageSystem.sampleRealPair, retryTrapdoorSystem, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  refine CloseTo.bind_right (PMF.uniformOfFintype Target) fun y _ => ?_
  exact (closeTo_retrySome_totalConditionedSome (base.invert sk y) fuel (hfail y)).map (y, ·)

/-- Retry-cap lifting on `psExperimentReal`: replacing `K₁` retries by `K₂` retries changes
the distinguishing advantage of any `Q`-query `PSDistinguisher` by at most `Q * q ^ min K₁ K₂`,
unconditionally whenever single-attempt inversion fails with probability at most `q` on every
supported secret key and target. -/
theorem advantage_psExperimentReal_retry_cap_le [Fintype Target] [Nonempty Target]
    (base : TrapdoorPreimageSystem PK SK Target Preimage)
    (D : PSDistinguisher PK Target Preimage) {Q : ℕ}
    (hQ : ∀ pk, (D pk).IsQueryBounded Q) {q : ℝ≥0}
    (hfail : ∀ keys ∈ (ProbComp.eval base.keyGen).support, ∀ y,
      ProbComp.eval (base.invert keys.2 y) none ≤ q)
    (K₁ K₂ : ℕ) :
    Experiment.advantage (psExperimentReal (retryTrapdoorSystem base K₁) D)
        (psExperimentReal (retryTrapdoorSystem base K₂) D) ≤
      (Q : ℝ≥0) * q ^ min K₁ K₂ := by
  refine Experiment.advantage_bind_le_of_support base.keyGen _ _ fun keys hkeys => ?_
  exact Experiment.advantage_run_of_isQueryBounded
    (fun _ => (retryTrapdoorSystem base K₁).sampleRealPair keys.2)
    (fun _ => (retryTrapdoorSystem base K₂).sampleRealPair keys.2)
    (hQ keys.1) (ε := q ^ min K₁ K₂) fun _ => by
      simpa only [ENNReal.coe_pow] using closeTo_sampleRealPair_retryTrapdoorSystem base
        (hfail keys hkeys) K₁ K₂

/-- Exact conditioned-`PMF` lifting on `psExperimentReal`: unconditionally for any `Q`-query
`PSDistinguisher`, running `psExperimentReal (retryTrapdoorSystem base K) D` is within
`Q * q ^ K` of answering `D`'s queries with rejection-free `totalConditionedSome`. -/
theorem advantage_psExperimentReal_retry_conditioned_le [Fintype Target] [Nonempty Target]
    (base : TrapdoorPreimageSystem PK SK Target Preimage)
    (D : PSDistinguisher PK Target Preimage) {Q : ℕ}
    (hQ : ∀ pk, (D pk).IsQueryBounded Q) {q : ℝ≥0}
    (hfail : ∀ keys ∈ (ProbComp.eval base.keyGen).support, ∀ y,
      ProbComp.eval (base.invert keys.2 y) none ≤ q)
    (K : ℕ) :
    Game.advantage (ProbComp.eval (psExperimentReal (retryTrapdoorSystem base K) D))
        ((ProbComp.eval base.keyGen).bind fun keys =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun _ =>
            (PMF.uniformOfFintype Target).bind fun y =>
              (totalConditionedSome (base.invert keys.2 y)).map (y, ·))
            (D keys.1)) ≤
      (Q : ℝ≥0) * q ^ K := by
  rw [← Game.closeTo_iff_advantage_le, psExperimentReal, ProbComp.eval_bind]
  refine CloseTo.bind_right (ProbComp.eval base.keyGen) fun keys hkeys => ?_
  have hLip :=
    (ProbOracleComp.LipschitzAt.of_isQueryBounded (hQ keys.1)
      (fun _ : Unit => ProbComp.eval ((retryTrapdoorSystem base K).sampleRealPair keys.2)))
      (fun _ : Unit => (PMF.uniformOfFintype Target).bind fun y =>
        (totalConditionedSome (base.invert keys.2 y)).map (y, ·))
      (q ^ K : ℝ≥0) fun _ => by
        simpa only [ENNReal.coe_pow] using closeTo_sampleRealPair_retry_conditioned base
          (hfail keys hkeys) K
  simpa only [ProbOracleComp.eval_run, OracleComp.evalWith_eq_interpret, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.coe_pow] using hLip

/-- Shifting retry cap from `K₁` to `K₂` transfers any `PS` advantage bound between
`psExperimentReal (retryTrapdoorSystem base K₁) D` and `psExperimentSim` up to additive loss
`Q * q ^ min K₁ K₂`. -/
theorem advantage_psExperiment_retry_shift_le [Fintype Target] [Nonempty Target]
    (base : TrapdoorPreimageSystem PK SK Target Preimage)
    (D : PSDistinguisher PK Target Preimage) {Q : ℕ}
    (hQ : ∀ pk, (D pk).IsQueryBounded Q) {q : ℝ≥0}
    (hfail : ∀ keys ∈ (ProbComp.eval base.keyGen).support, ∀ y,
      ProbComp.eval (base.invert keys.2 y) none ≤ q)
    (K₁ K₂ : ℕ) :
    Experiment.advantage (psExperimentReal (retryTrapdoorSystem base K₂) D)
        (psExperimentSim (retryTrapdoorSystem base K₂) D) ≤
      Experiment.advantage (psExperimentReal (retryTrapdoorSystem base K₁) D)
        (psExperimentSim (retryTrapdoorSystem base K₁) D) + (Q : ℝ≥0) * q ^ min K₁ K₂ := by
  have htri := Game.advantage_triangle
    (ProbComp.eval (psExperimentReal (retryTrapdoorSystem base K₂) D))
    (ProbComp.eval (psExperimentReal (retryTrapdoorSystem base K₁) D))
    (ProbComp.eval (psExperimentSim (retryTrapdoorSystem base K₁) D))
  have hcap := advantage_psExperimentReal_retry_cap_le base D hQ hfail K₂ K₁
  rw [min_comm] at hcap
  have hsim :
      psExperimentSim (retryTrapdoorSystem base K₂) D =
        psExperimentSim (retryTrapdoorSystem base K₁) D := rfl
  rw [hsim]
  refine htri.trans ?_
  rw [add_comm]
  exact add_le_add le_rfl hcap

private theorem closeTo_blockKeyGen_retry_of_markov {𝔽 : Type} [Field 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] {v m : ℕ}
    (D : PSDistinguisher (MultivariateQuadraticMap 𝔽 (Fin (v + m)) (Fin m))
      (Fin m → 𝔽) (Fin (v + m) → 𝔽))
    (rhsOracle : BlockKeyMaterial 𝔽 v m → PMF ((Fin m → 𝔽) × Option (Fin (v + m) → 𝔽)))
    (K Kexp : ℕ) {Q : ℕ} (hQ : ∀ pk, (D pk).IsQueryBounded Q)
    (hper : ∀ key : BlockKeyMaterial 𝔽 v m, ∀ {q : ℝ≥0∞},
      vinegarSingularityProb key ≤ q →
      CloseTo
        (ProbComp.eval ((retryTrapdoorSystem (blockKeyTrapdoorSystem 𝔽 v m) K).sampleRealPair key))
        (rhsOracle key) (q ^ Kexp))
    {τ : ℝ≥0} (hτ : 0 < τ) :
    CloseTo
      (ProbComp.eval (psExperimentReal
        (retryTrapdoorSystem (blockKeyTrapdoorSystem 𝔽 v m) K) D))
      ((ProbComp.eval (blockKeyGen 𝔽 v m)).bind fun keys =>
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle fun _ => rhsOracle keys.2)
          (D keys.1))
      (((Q : ℝ≥0) * τ ^ Kexp +
        (((Fintype.card 𝔽 : ℝ≥0)⁻¹) ^ v + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0)⁻¹) / τ : ℝ≥0)) := by
  classical
  set P := PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)
  rw [psExperimentReal, retryTrapdoorSystem, blockKeyTrapdoorSystem, blockKeyGen]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine CloseTo.bind_right (PMF.uniformOfFintype (Matrix (Fin v) (Fin m) 𝔽)) fun O _ => ?_
  refine CloseTo.bind_right _ fun P₁ _ => ?_
  let err : (Fin m → Matrix (Fin v) (Fin m) 𝔽) → ℝ≥0∞ := fun P₂ =>
    if (τ : ℝ≥0∞) ≤ vinegarSingularityProb (BlockKeyMaterial.mk O P₁.val P₂ P₁.property) then 1
    else (Q : ℝ≥0∞) * (τ : ℝ≥0∞) ^ Kexp
  have htsum_bound :
      (∑' P₂, P P₂ * err P₂) ≤
        (((Q : ℝ≥0) * τ ^ Kexp +
          (((Fintype.card 𝔽 : ℝ≥0)⁻¹) ^ v + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0)⁻¹) / τ : ℝ≥0)) := by
    have hmarkov := uniform_mixedBlock_markov_vinegarSingularity_le O P₁.val P₁.property
      (t := (τ : ℝ≥0∞)) (ENNReal.coe_ne_zero.mpr hτ.ne') ENNReal.coe_ne_top
    have hpt : ∀ P₂,
        P P₂ * err P₂ ≤
          (if (τ : ℝ≥0∞) ≤ vinegarSingularityProb (BlockKeyMaterial.mk O P₁.val P₂ P₁.property)
            then P P₂ else 0) + P P₂ * ((Q : ℝ≥0∞) * (τ : ℝ≥0∞) ^ Kexp) := by
      intro P₂
      dsimp only [err]
      split_ifs <;> simp
    calc
      ∑' P₂, P P₂ * err P₂
        ≤ ∑' P₂, ((if (τ : ℝ≥0∞) ≤
              vinegarSingularityProb (BlockKeyMaterial.mk O P₁.val P₂ P₁.property)
              then P P₂ else 0) + P P₂ * ((Q : ℝ≥0∞) * (τ : ℝ≥0∞) ^ Kexp)) :=
          tsum_le_tsum hpt
      _ = P.toOuterMeasure
            {P₂ | (τ : ℝ≥0∞) ≤
              vinegarSingularityProb (BlockKeyMaterial.mk O P₁.val P₂ P₁.property)} +
          (Q : ℝ≥0∞) * (τ : ℝ≥0∞) ^ Kexp := by
          rw [tsum_add, ENNReal.tsum_mul_right, P.tsum_coe, one_mul,
            PMF.toOuterMeasure_apply]
          congr 1
          refine tsum_congr fun P₂ => ?_
          rw [Set.indicator_apply]
          by_cases hmem :
              (τ : ℝ≥0∞) ≤ vinegarSingularityProb (BlockKeyMaterial.mk O P₁.val P₂ P₁.property)
          · simp [hmem]
          · simp [hmem]
      _ ≤ (((Fintype.card 𝔽 : ℝ≥0∞)⁻¹) ^ v + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹) / (τ : ℝ≥0∞) +
            (Q : ℝ≥0∞) * (τ : ℝ≥0∞) ^ Kexp := add_le_add hmarkov le_rfl
      _ = (((Q : ℝ≥0) * τ ^ Kexp +
            (((Fintype.card 𝔽 : ℝ≥0)⁻¹) ^ v + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0)⁻¹) / τ : ℝ≥0)) := by
          have hq2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
          have hcard_ne0 : (Fintype.card 𝔽 : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hcard1_ne0 : ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by omega)
          rw [add_comm]
          simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast,
            ENNReal.coe_div hτ.ne', ENNReal.coe_inv hcard_ne0, ENNReal.coe_inv hcard1_ne0]
  refine (CloseTo.bind_right_tsum P fun P₂ _ => ?_).mono htsum_bound
  simp only [ProbOracleComp.eval_run]
  let key : BlockKeyMaterial 𝔽 v m := ⟨O, P₁.val, P₂, P₁.property⟩
  dsimp only [err]
  split_ifs with hbad
  · intro event
    exact (Probability.PMF.toOuterMeasure_le_one _ event).trans (le_add_of_nonneg_left zero_le)
  · have hgood_le : vinegarSingularityProb key ≤ (τ : ℝ≥0∞) := le_of_not_ge hbad
    have hLip :=
      (ProbOracleComp.LipschitzAt.of_isQueryBounded (hQ key.publicMap)
        (fun _ : Unit => ProbComp.eval
          ((retryTrapdoorSystem (blockKeyTrapdoorSystem 𝔽 v m) K).sampleRealPair key)))
        (fun _ : Unit => rhsOracle key) ((τ : ℝ≥0∞) ^ Kexp) fun _ => hper key hgood_le
    simpa only [retryTrapdoorSystem, blockKeyTrapdoorSystem, blockKeyGen,
      OracleComp.evalWith_eq_interpret, ENNReal.coe_natCast] using hLip

/-- Concrete `BlockKeyMaterial` Markov bad-key + retry-cap lifting on `psExperimentReal`: over
`blockKeyGen 𝔽 v m`, shifting the retry cap from `K₁` to `K₂` moves any `Q`-query
`PSDistinguisher`'s output by at most `Q * τ ^ min K₁ K₂ + (|𝔽|⁻¹ ^ v + (|𝔽| - 1)⁻¹) / τ` for
every threshold `τ > 0`, combining `uniform_mixedBlock_markov_vinegarSingularity_le` with
`closeTo_sampleRealPair_retryTrapdoorSystem` without any per-key `hgood` assumption. Because the
joint failure bound retains `(q - 1)⁻¹` (`≈ 2⁻⁸` over `UOV.F256`, `≈ 2⁻³·⁹` over `UOV.F16`), this
Markov tail carries an irreducible `((q - 1)⁻¹) / τ` floor rather than exponential decay in `v`;
tightening via variance/Chernoff concentration over `u` is tracked in #4987. -/
theorem advantage_psExperimentReal_blockKeyRetry_cap_le {𝔽 : Type} [Field 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] {v m : ℕ}
    (D : PSDistinguisher (MultivariateQuadraticMap 𝔽 (Fin (v + m)) (Fin m))
      (Fin m → 𝔽) (Fin (v + m) → 𝔽))
    {Q : ℕ} (hQ : ∀ pk, (D pk).IsQueryBounded Q)
    {τ : ℝ≥0} (hτ : 0 < τ) (K₁ K₂ : ℕ) :
    Experiment.advantage
        (psExperimentReal (retryTrapdoorSystem (blockKeyTrapdoorSystem 𝔽 v m) K₁) D)
        (psExperimentReal (retryTrapdoorSystem (blockKeyTrapdoorSystem 𝔽 v m) K₂) D) ≤
      (Q : ℝ≥0) * τ ^ min K₁ K₂ +
        (((Fintype.card 𝔽 : ℝ≥0)⁻¹) ^ v + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0)⁻¹) / τ := by
  simp only [Experiment.advantage]
  rw [← Game.closeTo_iff_advantage_le]
  have hclose := closeTo_blockKeyGen_retry_of_markov D
    (fun key => ProbComp.eval
      ((retryTrapdoorSystem (blockKeyTrapdoorSystem 𝔽 v m) K₂).sampleRealPair key))
    K₁ (min K₁ K₂) hQ
    (fun key {q} hq => closeTo_sampleRealPair_retryTrapdoorSystem (blockKeyTrapdoorSystem 𝔽 v m)
      (fun y => (eval_blockVinegarAttempt_none key y).le.trans hq) K₁ K₂)
    hτ
  simpa only [psExperimentReal, retryTrapdoorSystem, blockKeyTrapdoorSystem, ProbComp.eval_bind,
    ProbOracleComp.eval_run, OracleComp.evalWith_eq_interpret] using hclose

/-- Concrete `BlockKeyMaterial` Markov bad-key + conditioned-`PMF` lifting on `psExperimentReal`:
over `blockKeyGen 𝔽 v m`, replacing `K`-retry `blockVinegarRetrySign` by rejection-free
`totalConditionedSome (blockVinegarAttempt key target)` changes any `Q`-query `PSDistinguisher`'s
acceptance probability by at most `Q * τ ^ K + (|𝔽|⁻¹ ^ v + (|𝔽| - 1)⁻¹) / τ` for every
threshold `τ > 0`. Like `advantage_psExperimentReal_blockKeyRetry_cap_le`, this Markov bound carries
an irreducible `((q - 1)⁻¹) / τ` floor (`≈ 2⁻⁸ / τ` over `UOV.F256`, `≈ 2⁻³·⁹ / τ` over `UOV.F16`;
variance/Chernoff tightening is tracked in #4987). -/
theorem advantage_psExperimentReal_blockKeyRetry_conditioned_le {𝔽 : Type} [Field 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] {v m : ℕ}
    (D : PSDistinguisher (MultivariateQuadraticMap 𝔽 (Fin (v + m)) (Fin m))
      (Fin m → 𝔽) (Fin (v + m) → 𝔽))
    {Q : ℕ} (hQ : ∀ pk, (D pk).IsQueryBounded Q)
    {τ : ℝ≥0} (hτ : 0 < τ) (K : ℕ) :
    Game.advantage
        (ProbComp.eval
          (psExperimentReal (retryTrapdoorSystem (blockKeyTrapdoorSystem 𝔽 v m) K) D))
        ((ProbComp.eval (blockKeyGen 𝔽 v m)).bind fun keys =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun _ =>
            (PMF.uniformOfFintype (Fin m → 𝔽)).bind fun y =>
              (totalConditionedSome (blockVinegarAttempt keys.2 y)).map (y, ·))
            (D keys.1)) ≤
      (Q : ℝ≥0) * τ ^ K +
        (((Fintype.card 𝔽 : ℝ≥0)⁻¹) ^ v + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0)⁻¹) / τ := by
  rw [← Game.closeTo_iff_advantage_le]
  exact closeTo_blockKeyGen_retry_of_markov D
    (fun key => (PMF.uniformOfFintype (Fin m → 𝔽)).bind fun y =>
      (totalConditionedSome (blockVinegarAttempt key y)).map (y, ·))
    K K hQ
    (fun key {q} hq => closeTo_sampleRealPair_retry_conditioned (blockKeyTrapdoorSystem 𝔽 v m)
      (fun y => (eval_blockVinegarAttempt_none key y).le.trans hq) K)
    hτ

/-- Worked composition of `HashAndSign.eufCmaGame_saltedScheme_succProbability_le` with
`advantage_psExperiment_retry_shift_le` (reusing `HashAndSign`'s salted EUF-CMA reduction rather
than introducing a new security reduction): shifting the retry cap from `K₁` to `K₂` adds at most
`q_S * q ^ min K₁ K₂` to the EUF-CMA bound for every `q_S`-signing-query forger. -/
theorem eufCmaGame_saltedScheme_retryTrapdoorSystem_le
    {M Salt : Type} [DecidableEq M] [DecidableEq Salt] [DecidableEq Target]
    [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target] [Finite Preimage]
    (base : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMSignature.Forger PK M (Salt × Option Preimage) (M × Salt) Target)
    (coinSampler : ProbComp A.Coins) (hcoins : A.coins = ProbComp.eval coinSampler)
    {q_S q_H : ℕ} (hA : A.CallBounded q_S q_H) {q : ℝ≥0}
    (hfail : ∀ keys ∈ (ProbComp.eval base.keyGen).support, ∀ y,
      ProbComp.eval (base.invert keys.2 y) none ≤ q)
    (K₁ K₂ : ℕ) :
    Game.succProbability
        (ROMSignature.eufCmaGame (saltedScheme (retryTrapdoorSystem base K₂) Salt) A) ≤
      (q_H + 1 : ℝ≥0) *
        Experiment.succProbability
          (Signature.targetExperiment (retryTrapdoorSystem base K₂).toRawScheme
            (fun _ => ProbComp.uniform Target)
            (saltedInverter (retryTrapdoorSystem base K₂) Salt q_H
              (liftForger A coinSampler))) +
      Experiment.advantage
        (psExperimentReal (retryTrapdoorSystem base K₁)
          (saltedPSDistinguisher (retryTrapdoorSystem base K₁) Salt (liftForger A coinSampler)))
        (psExperimentSim (retryTrapdoorSystem base K₁)
          (saltedPSDistinguisher (retryTrapdoorSystem base K₁) Salt (liftForger A coinSampler))) +
      (q_S : ℝ≥0) * q ^ min K₁ K₂ +
      ((q_S * q_H + q_S.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ := by
  have heuf := eufCmaGame_saltedScheme_succProbability_le
    (retryTrapdoorSystem base K₂) A coinSampler hcoins hA
  have hforger : ProbForgerCallBounded (liftForger A coinSampler) q_S q_H :=
    probForgerCallBounded_liftForger coinSampler hA
  have hQ : ∀ pk, (saltedPSDistinguisher (retryTrapdoorSystem base K₂) Salt
      (liftForger A coinSampler) pk).IsQueryBounded q_S :=
    saltedPSDistinguisher_queryBound (retryTrapdoorSystem base K₂) (liftForger A coinSampler)
      hforger
  have hshift := advantage_psExperiment_retry_shift_le base
    (saltedPSDistinguisher (retryTrapdoorSystem base K₂) Salt (liftForger A coinSampler))
    hQ hfail K₁ K₂
  have hD_eq :
      saltedPSDistinguisher (retryTrapdoorSystem base K₂) Salt (liftForger A coinSampler) =
        saltedPSDistinguisher (retryTrapdoorSystem base K₁) Salt (liftForger A coinSampler) := rfl
  rw [hD_eq] at hshift
  refine heuf.trans ?_
  calc
    _ ≤ (q_H + 1 : ℝ≥0) *
          Experiment.succProbability
            (Signature.targetExperiment (retryTrapdoorSystem base K₂).toRawScheme
              (fun _ => ProbComp.uniform Target)
              (saltedInverter (retryTrapdoorSystem base K₂) Salt q_H
                (liftForger A coinSampler))) +
        (Experiment.advantage
          (psExperimentReal (retryTrapdoorSystem base K₁)
            (saltedPSDistinguisher (retryTrapdoorSystem base K₁) Salt
              (liftForger A coinSampler)))
          (psExperimentSim (retryTrapdoorSystem base K₁)
            (saltedPSDistinguisher (retryTrapdoorSystem base K₁) Salt
              (liftForger A coinSampler))) +
          (q_S : ℝ≥0) * q ^ min K₁ K₂) +
        ((q_S * q_H + q_S.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ :=
      add_le_add (add_le_add le_rfl hshift) le_rfl
    _ = _ := by ring

end RetryComposition

end HashAndSign

end Cslib.Crypto.UOV
