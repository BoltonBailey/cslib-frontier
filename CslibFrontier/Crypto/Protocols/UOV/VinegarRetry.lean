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
public import CslibFrontier.Probability.PMF.NonsingularMatrix
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.Lipschitz
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Tactic.GameHop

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

* `Cslib.Crypto.UOV.f256_singularMatrixProb_pow_256_lt`,
  `Cslib.Crypto.UOV.f16_singularMatrixProb_pow_256_lt`: concrete 256-retry matrix singularity bounds
  for `UOV.F256` (`< 2⁻¹ ^ 2046`) and `UOV.F16` (`< 2⁻¹ ^ 1000`), built on
  `Cslib.Probability.PMF.singularMatrixProb_le`.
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

/-! ### 1. Concrete UOV field singularity bounds -/

section ConcreteFieldBounds

/-- Over `UOV.F256` (`GF(256)`), a uniform `m × m` matrix is singular with real probability at
most `1 / 255`. -/
theorem f256_singularMatrixProb_le (m : ℕ) :
    PMF.singularMatrixProb F256 m ≤ (255 : ℝ)⁻¹ :=
  (PMF.singularMatrixProb_le F256 m).trans_eq <| by
    rw [BinaryField.card (w := 8) (by decide)]
    norm_num

/-- Over `UOV.F256` with an illustrative retry cap `K = 256`, the 256-retry matrix failure
probability `PMF.singularMatrixProb F256 m ^ 256` is strictly less than `2⁻¹ ^ 2046`. -/
theorem f256_singularMatrixProb_pow_256_lt (m : ℕ) :
    PMF.singularMatrixProb F256 m ^ 256 < ((2 : ℝ)⁻¹) ^ 2046 :=
  (pow_le_pow_left₀ ENNReal.toReal_nonneg (f256_singularMatrixProb_le m) _).trans_lt <| by
    rw [show (2046 : ℕ) = 8 * 255 + 6 by rfl, pow_add, pow_mul]
    norm_num

/-- Over `UOV.F16` (`GF(16)`), a uniform `m × m` matrix is singular with real probability at most
`1 / 15`. -/
theorem f16_singularMatrixProb_le (m : ℕ) :
    PMF.singularMatrixProb F16 m ≤ (15 : ℝ)⁻¹ :=
  (PMF.singularMatrixProb_le F16 m).trans_eq <| by
    rw [BinaryField.card (w := 4) (by decide)]
    norm_num

/-- Over `UOV.F16` with an illustrative retry cap `K = 256`, the 256-retry matrix failure
probability `PMF.singularMatrixProb F16 m ^ 256` is strictly less than `2⁻¹ ^ 1000`. -/
theorem f16_singularMatrixProb_pow_256_lt (m : ℕ) :
    PMF.singularMatrixProb F16 m ^ 256 < ((2 : ℝ)⁻¹) ^ 1000 :=
  (pow_le_pow_left₀ ENNReal.toReal_nonneg (f16_singularMatrixProb_le m) _).trans_lt <| by
    rw [show (1000 : ℕ) = 4 * 250 by rfl, pow_mul]
    norm_num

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
  rw [extractVinegar, extractOil_signatureVector]
  ext i
  simp [signatureVector_eq_append, Fin.append_left]

@[simp]
theorem signatureVector_extractVinegar_extractOil {R : Type*} [CommRing R] {v m : ℕ}
    (O : Matrix (Fin v) (Fin m) R) (s : Fin (v + m) → R) :
    signatureVector O (extractVinegar O s) (extractOil s) = s := by
  ext k
  rw [signatureVector_eq_append]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
    simp [Fin.append_left, Fin.append_right, extractVinegar, extractOil]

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
  unfold solveBlockSignature
  split_ifs with hdet
  · have hunit : IsUnit (key.signingSystemMatrix u).det := isUnit_iff_ne_zero.mpr hdet
    simp only [Option.some.injEq, hunit, true_and]
    constructor
    · rintro rfl
      exact ⟨by rw [key.publicMap_signatureVector_eq_iff, mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hunit, one_mulVec], (extractVinegar_signatureVector _ _ _).symm⟩
    · rintro ⟨hpub, rfl⟩
      rw [← signatureVector_extractVinegar_extractOil key.oilMatrix s,
        key.publicMap_signatureVector_eq_iff] at hpub
      rw [← hpub, mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, one_mulVec,
        signatureVector_extractVinegar_extractOil]
  · simp [hdet, isUnit_iff_ne_zero]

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
  obtain ⟨u, hu⟩ := by simpa [blockVinegarAttempt] using mem_support_eval_retrySome hs
  obtain ⟨hunit, hpub, rfl⟩ := (solveBlockSignature_eq_some_iff key target u s).mp hu
  exact ⟨hpub, hunit⟩

/-- Single-attempt failure probability of `blockVinegarAttempt key target` equals
`vinegarSingularityProb key`, independently of `target`. -/
theorem eval_blockVinegarAttempt_none (key : BlockKeyMaterial 𝔽 v m) (target : Fin m → 𝔽) :
    ProbComp.eval (blockVinegarAttempt key target) none = vinegarSingularityProb key := by
  simp only [blockVinegarAttempt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    vinegarSingularityProb, PMF.toOuterMeasure_apply, PMF.bind_apply, PMF.pure_apply]
  refine tsum_congr fun u => ?_
  by_cases hdet : (key.signingSystemMatrix u).det = 0 <;> simp [solveBlockSignature, hdet]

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
    PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
  rw [tsum_eq_single (extractVinegar key.oilMatrix s) fun u hu => by
    simp [eq_comm, solveBlockSignature_eq_some_iff, hu]]
  simp [eq_comm, solveBlockSignature_eq_some_iff, nonsingularPreimages,
    isUnit_iff_ne_zero, and_comm]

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
  have hatt_pos : ProbComp.eval (blockVinegarAttempt key target) (some hne.choose) ≠ 0 := by
    simp [eval_blockVinegarAttempt_some, hne.choose_spec]
  have hatt_ne : ∃ o ∈ ({o : Option (Fin (v + m) → 𝔽) | o.isSome = true} : Set _),
      o ∈ (ProbComp.eval (blockVinegarAttempt key target)).support :=
    ⟨some hne.choose, rfl, (PMF.mem_support_iff _ _).mpr hatt_pos⟩
  have hretry : ∃ o ∈ ({o : Option (Fin (v + m) → 𝔽) | o.isSome = true} : Set _),
      o ∈ (ProbComp.eval (blockVinegarRetrySign key target fuel)).support :=
    ⟨some hne.choose, rfl, (PMF.mem_support_iff _ _).mpr <| by
      rw [blockVinegarRetrySign, eval_retrySome_some]
      exact mul_ne_zero hatt_pos <| mt Finset.sum_eq_zero_iff.mp fun h => by
        simpa using h 0 (Finset.mem_range.mpr hfuel)⟩
  refine ⟨hretry, ?_⟩
  dsimp only [blockVinegarRetrySign]
  rw [filter_eval_retrySome_isSome _ hatt_ne hretry]
  refine (Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const (hne.image some)
    (c := conditionedSome (blockVinegarAttempt key target) hatt_ne (some hne.choose))
    fun o => by
      rcases o with _ | s <;>
        simp [conditionedSome, PMF.filter_apply, eval_blockVinegarAttempt_some,
          hne.choose_spec]).trans
    (Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const (hne.image some)
      (c := ((nonsingularPreimages key target).card : ℝ≥0∞)⁻¹) fun o => by
        rcases o with _ | s <;> simp [PMF.map_apply, PMF.uniformOfFinset_apply]).symm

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
  simp only [Matrix.add_apply, BlockKeyMaterial.signingSystemMatrix, signingMatrix,
    linearizationMatrix, Matrix.of_apply, vecMul, dotProduct, shiftMixedBlock, ← add_assoc,
    mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, ← mul_assoc, mul_inv_cancel₀ hk₀, one_mul]

/-- Unconditional uniform-`mixedBlock` distribution theorem: fixing any oil matrix `O`, any
upper-triangular `P₁`, and any nonzero vinegar vector `u ≠ 0`, sampling `mixedBlock` uniformly makes
`key.signingSystemMatrix u` exactly uniformly distributed over `Matrix (Fin m) (Fin m) 𝔽`. -/
theorem map_uniform_mixedBlock_signingSystemMatrix {𝔽 : Type} [Field 𝔽] [Fintype 𝔽]
    {v m : ℕ} (O : Matrix (Fin v) (Fin m) 𝔽) (P₁ : Fin m → Matrix (Fin v) (Fin v) 𝔽)
    (hP₁ : ∀ i, (P₁ i).IsUpperTriangular) {u : Fin v → 𝔽} (hu : u ≠ 0) :
    (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)).map
        (fun P₂ => (BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u) =
      PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽) := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hu
  let base (P₂ : Fin m → Matrix (Fin v) (Fin m) 𝔽) :=
    (BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u
  have hshift (R) : (PMF.uniformOfFintype _).map (fun P₂ => base P₂ + R) =
      (PMF.uniformOfFintype _).map base := by
    rw [show (fun P₂ => base P₂ + R) = base ∘ shiftMixedEquiv k₀ (u k₀)⁻¹ R from
        funext fun P₂ => (signingSystemMatrix_shiftMixed O P₁ hP₁ hk₀ R P₂).symm,
      ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
  rw [show (PMF.uniformOfFintype _).map base = (PMF.uniformOfFintype _).bind fun R =>
        (PMF.uniformOfFintype _).map (fun P₂ => base P₂ + R) by simp_rw [hshift, PMF.bind_const]]
  refine (PMF.bind_comm _ _ _).trans ?_
  simp [show ∀ P₂, (PMF.uniformOfFintype _).bind (fun R => PMF.pure (base P₂ + R)) =
    PMF.uniformOfFintype _ from fun P₂ => PMF.uniformOfFintype_map_equiv (Equiv.addLeft (base P₂))]

/-- Unconditional fixed-`u ≠ 0` singularity probability over uniform `mixedBlock` is at most
`(|𝔽| - 1)⁻¹`. -/
theorem uniform_mixedBlock_singularity_le_of_ne_zero {𝔽 : Type} [Field 𝔽] [Fintype 𝔽]
    {v m : ℕ} (O : Matrix (Fin v) (Fin m) 𝔽)
    (P₁ : Fin m → Matrix (Fin v) (Fin v) 𝔽) (hP₁ : ∀ i, (P₁ i).IsUpperTriangular)
    {u : Fin v → 𝔽} (hu : u ≠ 0) :
    (PMF.uniformOfFintype (Fin m → Matrix (Fin v) (Fin m) 𝔽)).toOuterMeasure
        {P₂ | ¬ IsUnit ((BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u).det} ≤
      ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  change (PMF.uniformOfFintype _).toOuterMeasure
    ((fun P₂ => (BlockKeyMaterial.mk O P₁ P₂ hP₁).signingSystemMatrix u) ⁻¹'
      {A | ¬ IsUnit A.det}) ≤ _
  rw [← PMF.toOuterMeasure_map_apply, map_uniform_mixedBlock_signingSystemMatrix O P₁ hP₁ hu]
  exact PMF.toOuterMeasure_singularMatrices_le 𝔽 m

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
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
  rw [PMF.bind_comm, PMF.bind_apply]
  simpa only [Finset.card_singleton, Nat.cast_one, one_mul] using
    Probability.PMF.tsum_mul_le_card_mul_add (PMF.uniformOfFintype (Fin v → 𝔽))
      (ε := (Fintype.card 𝔽 : ℝ≥0∞)⁻¹ ^ v)
      (fun u => by simp [PMF.uniformOfFintype_apply, ENNReal.inv_pow]) {0}
      (B := ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹) fun u => by
        rw [show ((PMF.uniformOfFintype _).bind fun P₂ => PMF.pure (decide _)) false = _ from
          Probability.PMF.map_decide_apply_false _ _]
        split_ifs with hu
        · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans le_self_add
        · simpa only [zero_add] using
            uniform_mixedBlock_singularity_le_of_ne_zero O P₁ hP₁ (by simpa using hu)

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
  classical
  rw [ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl ht_top), mul_comm]
  refine (Probability.PMF.mul_toOuterMeasure_le_tsum _ _ t).trans ?_
  simpa only [PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, vinegarSingularityProb,
    Probability.PMF.map_decide_apply_false] using
    uniform_mixedBlock_vinegar_singularity_le O P₁ hP₁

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
  exact CloseTo.bind_right _ fun y _ =>
    (closeTo_retrySome_retrySome (base.invert sk y) fuel₁ fuel₂ (hfail y)).map (y, ·)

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
  exact CloseTo.bind_right _ fun y _ =>
    (closeTo_retrySome_totalConditionedSome (base.invert sk y) fuel (hfail y)).map (y, ·)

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
      (Q : ℝ≥0) * q ^ min K₁ K₂ :=
  Experiment.advantage_bind_le_of_support base.keyGen _ _ fun keys hkeys =>
    Experiment.advantage_run_of_isQueryBounded _ _ (hQ keys.1) (ε := q ^ min K₁ K₂) fun _ => by
      simpa only [ENNReal.coe_pow] using
        closeTo_sampleRealPair_retryTrapdoorSystem base (hfail keys hkeys) K₁ K₂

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
  simpa only [ProbOracleComp.eval_run, OracleComp.evalWith_eq_interpret, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.coe_pow] using
    (ProbOracleComp.LipschitzAt.of_isQueryBounded (hQ keys.1) _) _ (q ^ K : ℝ≥0) fun _ => by
      simpa only [ENNReal.coe_pow] using
        closeTo_sampleRealPair_retry_conditioned base (hfail keys hkeys) K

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
  have hcap := min_comm K₂ K₁ ▸ advantage_psExperimentReal_retry_cap_le base D hQ hfail K₂ K₁
  rw [show psExperimentSim (retryTrapdoorSystem base K₂) D =
      psExperimentSim (retryTrapdoorSystem base K₁) D from rfl]
  game_trans using [hcap, le_rfl]

private theorem advantage_blockKeyGen_retry_of_markov {𝔽 : Type} [Field 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] {v m : ℕ}
    (D : PSDistinguisher (MultivariateQuadraticMap 𝔽 (Fin (v + m)) (Fin m))
      (Fin m → 𝔽) (Fin (v + m) → 𝔽))
    (rhsOracle : BlockKeyMaterial 𝔽 v m → PMF ((Fin m → 𝔽) × Option (Fin (v + m) → 𝔽)))
    (K Kexp : ℕ) {Q : ℕ} (hQ : ∀ pk, (D pk).IsQueryBounded Q)
    (hper : ∀ key : BlockKeyMaterial 𝔽 v m, ∀ {q : ℝ≥0∞},
      (∀ y, ProbComp.eval (blockVinegarAttempt key y) none ≤ q) →
      CloseTo
        (ProbComp.eval ((retryTrapdoorSystem (blockKeyTrapdoorSystem 𝔽 v m) K).sampleRealPair key))
        (rhsOracle key) (q ^ Kexp))
    {τ : ℝ≥0} (hτ : 0 < τ) :
    Game.advantage
        (ProbComp.eval (psExperimentReal
          (retryTrapdoorSystem (blockKeyTrapdoorSystem 𝔽 v m) K) D))
        ((ProbComp.eval (blockKeyGen 𝔽 v m)).bind fun keys =>
          OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifOracle fun _ => rhsOracle keys.2)
            (D keys.1)) ≤
      (Q : ℝ≥0) * τ ^ Kexp +
        (((Fintype.card 𝔽 : ℝ≥0)⁻¹) ^ v + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0)⁻¹) / τ := by
  classical
  rw [← Game.closeTo_iff_advantage_le]
  simp only [psExperimentReal, retryTrapdoorSystem, blockKeyTrapdoorSystem, blockKeyGen,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  peel_binds O P₁
  let bad : Set (Fin m → Matrix (Fin v) (Fin m) 𝔽) :=
    {P₂ | (τ : ℝ≥0∞) ≤ vinegarSingularityProb ⟨O, P₁.val, P₂, P₁.property⟩}
  refine (CloseTo.bind_right_tsum _ (err := fun P₂ =>
    (Q : ℝ≥0∞) * (τ : ℝ≥0∞) ^ Kexp + bad.indicator 1 P₂) fun P₂ _ => ?_).mono ?_
  · simp only [ProbOracleComp.eval_run]
    by_cases hbad : P₂ ∈ bad
    · simpa only [Set.indicator_of_mem hbad, Pi.one_apply, ENNReal.coe_one] using
        (Game.closeTo_iff_advantage_le.mpr (Game.advantage_le_one _ _)).mono le_add_self
    · simpa only [Set.indicator_of_notMem hbad, add_zero, retryTrapdoorSystem,
        blockKeyTrapdoorSystem, blockKeyGen, OracleComp.evalWith_eq_interpret,
        ENNReal.coe_natCast] using
        (ProbOracleComp.LipschitzAt.of_isQueryBounded (hQ _) _) _ ((τ : ℝ≥0∞) ^ Kexp) fun _ =>
          hper ⟨O, P₁.val, P₂, P₁.property⟩ fun y =>
            (eval_blockVinegarAttempt_none _ y).trans_le (le_of_not_ge hbad)
  · simp only [mul_add, tsum_add, ← Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.coe_add, ENNReal.coe_mul,
      ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.coe_div hτ.ne',
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card 𝔽 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt Fintype.one_lt_card) :
        ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0) ≠ 0)]
    exact add_le_add le_rfl (uniform_mixedBlock_markov_vinegarSingularity_le O P₁.val P₁.property
      (ENNReal.coe_ne_zero.mpr hτ.ne') ENNReal.coe_ne_top)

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
  simpa only [Experiment.advantage, psExperimentReal, retryTrapdoorSystem, blockKeyTrapdoorSystem,
    ProbComp.eval_bind, ProbOracleComp.eval_run, OracleComp.evalWith_eq_interpret] using
    advantage_blockKeyGen_retry_of_markov D _ K₁ (min K₁ K₂) hQ
      (fun _ _ hq => closeTo_sampleRealPair_retryTrapdoorSystem _ hq K₁ K₂) hτ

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
        (((Fintype.card 𝔽 : ℝ≥0)⁻¹) ^ v + ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0)⁻¹) / τ :=
  advantage_blockKeyGen_retry_of_markov D _ K K hQ
    (fun _ _ hq => closeTo_sampleRealPair_retry_conditioned _ hq K) hτ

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
      ((q_S * q_H + q_S.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ :=
  (eufCmaGame_saltedScheme_succProbability_le
    (retryTrapdoorSystem base K₂) A coinSampler hcoins hA).trans <|
    (add_le_add (add_le_add le_rfl (advantage_psExperiment_retry_shift_le base
      (saltedPSDistinguisher (retryTrapdoorSystem base K₁) Salt (liftForger A coinSampler))
      (saltedPSDistinguisher_queryBound (retryTrapdoorSystem base K₂) _
        (probForgerCallBounded_liftForger coinSampler hA)) hfail K₁ K₂)) le_rfl).trans_eq
      (by ring)

end RetryComposition

end HashAndSign

end Cslib.Crypto.UOV
