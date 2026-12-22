/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import CslibFrontier.Probability.Distinguishing.CovarianceFloor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Basic

/-!
# A measured noise floor: a test that passes noise below the floor only with small probability

The bound of `Cslib.Probability.abs_measureReal_pi_multivariateGaussian_sub_le` needs the noise
covariance `K` of a trace to satisfy `K - σ² I ⪰ 0`. Besides a design-time certificate from a
netlist, the floor can be checked on the board itself: record `m` noise-only traces `x_i` of `d`
samples at the attacker's tap, independent and Gaussian with mean `0` and covariance `K`, and
accept when the sample second-moment matrix `S = Σ_i x_i x_iᵀ` satisfies `S - m q σ² I ⪰ 0`
(`Cslib.Probability.floorAccept`, stated as `m q σ² ‖v‖² ≤ Σ_i ⟪v, x_i⟫²` for every `v`), for a
margin `q ≥ 1`. (The unknown mean of a trace cancels in the difference of two traces recorded on
the same input: `(x - x') / √2` has mean `0` and covariance `K`.)

If `K - σ² I` is not positive semidefinite, the test accepts with probability at most
`β = √(q e^{1-q})^m` (`Cslib.Probability.measureReal_floorAccept_le`). The proof looks at one
direction only: some `v` has `vᵀ K v < σ² ‖v‖²`, the projections `⟪v, x_i⟫` are independent
`𝓝(0, vᵀ K v)`, and acceptance forces their sum of squares to exceed `m q σ² ‖v‖²`, a chi-squared
upper tail. The Chernoff bound for that tail,
`P(Σ_{i<m} Z_i² ≥ m q s) ≤ √(q e^{1-q})^m` for `Z_i ~ 𝓝(0, w)` with `w ≤ s`, is a private lemma
here, proved from the moment generating function of `Z²`
(`ProbabilityTheory.integral_exp_mul_sq_gaussianReal`) with the exponent `λ = (1 - 1/q) / (2 s)`.
No union bound over directions is needed, and `K` may be correlated.

Composition (`Cslib.Probability.abs_measureReal_floorAccept_prod_sub_le`): traces are released
only when the test passes, the test record is independent of the secret and of the attack traces,
and the attack traces have covariances `K'_j ⪰ K` (stationarity between the test and the attack,
a hypothesis). Then every test of the attacker on the released record has advantage at most
`max (√(N a² / (4 σ²))) β`: if `K ⪰ σ² I` the floor bound holds, and otherwise the record is
released with probability at most `β` (`Cslib.Probability.abs_measureReal_prod_inter_sub_le`).
The record released on acceptance is `(test record, attack record)`; on rejection the device
halts, an outcome with the same probability under both secrets, so only events inside the
acceptance set matter.

The statement is for one board with a fixed unknown `K`, tested on its own. The Gaussian law of
the measured noise is a hypothesis: a measurement sees the total noise, and only a Gaussian
component is covered by the floor bound.

## Main definitions

* `Cslib.Probability.floorAccept`: the test, with `Cslib.Probability.mem_floorAccept` and
  `Cslib.Probability.measurableSet_floorAccept`.

## Main results

* `Cslib.Probability.measureReal_floorAccept_le`: noise below the floor passes with probability at
  most `√(q e^{1-q})^m`.
* `Cslib.Probability.abs_measureReal_prod_inter_sub_le`: gating a record on an independent test.
* `Cslib.Probability.abs_measureReal_floorAccept_prod_sub_le_of_posSemidef`: the floor test gates
  any attack law whose advantage is at most `ε` when `K ⪰ σ² I`.
* `Cslib.Probability.abs_measureReal_floorAccept_prod_sub_le`: the advantage bound
  `max (√(N a² / (4 σ²))) (√(q e^{1-q})^m)`.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Matrix WithLp Real Set
open scoped ENNReal NNReal

/-- **Chi-squared upper tail.** For `m` independent `Z_i ~ 𝓝(0, w)` with `w ≤ s`, `0 < s` and
`1 ≤ q`, the sum of squares reaches `m q s` with probability at most `√(q e^{1-q})^m`. Chernoff
bound with `λ = (1 - 1/q) / (2 s)` and `𝔼 e^{λ Z²} = (1 - 2 λ w)^{-1/2} ≤ √q`. -/
private theorem measureReal_le_sum_sq_le {m : ℕ} {w : ℝ≥0} {q s : ℝ} (hq : 1 ≤ q) (hs : 0 < s)
    (hw : (w : ℝ) ≤ s) :
    (Measure.pi fun _ : Fin m => gaussianReal 0 w).real {z | m * q * s ≤ ∑ i, z i ^ 2} ≤
      √(q * exp (1 - q)) ^ m := by
  have hq0 : 0 < q := by linarith
  set t := (1 - q⁻¹) / (2 * s) with ht_def
  have hqi : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have hts : 2 * t * s = 1 - q⁻¹ := by rw [ht_def]; field_simp
  have htw : 2 * (t * w) ≤ 1 - q⁻¹ := by nlinarith
  have htw' : t * w < 1 / 2 := by have := inv_pos.2 hq0; linarith
  have hint := integrable_exp_mul_sq_gaussianReal htw'
  have hprod : (fun z : Fin m → ℝ => exp (t * ∑ i, z i ^ 2)) =
      fun z => ∏ i, exp (t * z i ^ 2) := by
    funext z; rw [Finset.mul_sum, Real.exp_sum]
  have hmgf : mgf (fun z : Fin m → ℝ => ∑ i, z i ^ 2) (Measure.pi fun _ => gaussianReal 0 w) t =
      (√(1 - 2 * (t * w)))⁻¹ ^ m := by
    rw [mgf, hprod, integral_fintype_prod_eq_pow (fun x => exp (t * x ^ 2)),
      integral_exp_mul_sq_gaussianReal htw', Fintype.card_fin]
  have hch := measure_ge_le_exp_mul_mgf (μ := Measure.pi fun _ : Fin m => gaussianReal 0 w)
    (X := fun z => ∑ i, z i ^ 2) ((m : ℝ) * q * s) ht0
    (by rw [hprod]; exact Integrable.fintype_prod fun _ => hint)
  refine hch.trans ?_
  rw [hmgf]
  have hexp : exp (-t * (m * q * s)) = exp (-(q - 1) / 2) ^ m := by
    rw [← Real.exp_natCast_mul]; congr 1
    have : t * s * q = (q - 1) / 2 := by
      have h2 : t * s = (1 - q⁻¹) / 2 := by linarith
      rw [h2]; field_simp
    linear_combination (-(m : ℝ)) * this
  have hsq : (√(1 - 2 * (t * w)))⁻¹ ≤ √q := by
    have h1 : q⁻¹ ≤ 1 - 2 * (t * w) := by linarith
    rw [inv_le_comm₀ (sqrt_pos.2 (by linarith [inv_pos.2 hq0])) (sqrt_pos.2 hq0),
      ← sqrt_inv]
    exact sqrt_le_sqrt h1
  rw [hexp, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  calc exp (-(q - 1) / 2) * (√(1 - 2 * (t * w)))⁻¹ ≤ exp (-(q - 1) / 2) * √q := by gcongr
    _ = √(q * exp (1 - q)) := by
      rw [sqrt_mul hq0.le, ← Real.exp_half, show (1 - q) / 2 = -(q - 1) / 2 by ring, mul_comm]

/-- **The floor test.** Accept `m` noise-only records `x_i` of `d` samples when
`m q σ² ‖v‖² ≤ Σ_i ⟪v, x_i⟫²` for every `v`, that is when `Σ_i x_i x_iᵀ - m q σ² I` is positive
semidefinite. -/
def floorAccept {m d : ℕ} (q σsq : ℝ) : Set (Fin m → Fin d → ℝ) :=
  {x | ∀ v : Fin d → ℝ, m * q * σsq * (v ⬝ᵥ v) ≤ ∑ i, (v ⬝ᵥ x i) ^ 2}

/-- Membership in the floor test. -/
theorem mem_floorAccept {m d : ℕ} {q σsq : ℝ} {x : Fin m → Fin d → ℝ} :
    x ∈ floorAccept q σsq ↔ ∀ v : Fin d → ℝ, m * q * σsq * (v ⬝ᵥ v) ≤ ∑ i, (v ⬝ᵥ x i) ^ 2 :=
  Iff.rfl

/-- The floor test is a closed, hence measurable, set of records. -/
theorem measurableSet_floorAccept {m d : ℕ} (q σsq : ℝ) :
    MeasurableSet (floorAccept (m := m) (d := d) q σsq) := by
  refine IsClosed.measurableSet ?_
  simp only [floorAccept, ofPred_forall]
  exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop)

/-- **Noise below the floor rarely passes.** If `m` independent noise-only records are Gaussian
with mean `0` and covariance `K`, and `K - σ² I` is not positive semidefinite, the floor test with
margin `q ≥ 1` accepts with probability at most `√(q e^{1-q})^m`. (The two hypotheses force
`σ² > 0`: otherwise `K - σ² I = K + (-σ²) I` is positive semidefinite.) -/
theorem measureReal_floorAccept_le {m d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    {q σsq : ℝ} (hq : 1 ≤ q) (hbad : ¬(K - σsq • 1).PosSemidef) :
    (Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).real
        (floorAccept q σsq) ≤ √(q * exp (1 - q)) ^ m := by
  obtain ⟨v, hv⟩ : ∃ v : Fin d → ℝ, v ⬝ᵥ K *ᵥ v < σsq * (v ⬝ᵥ v) := by
    by_contra! h
    refine hbad (PosSemidef.of_dotProduct_mulVec_nonneg
      (hK.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all σsq))) fun x => ?_)
    simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul] using h x
  have hKv : 0 ≤ v ⬝ᵥ K *ᵥ v := by simpa using hK.dotProduct_mulVec_nonneg v
  set w := (v ⬝ᵥ K *ᵥ v).toNNReal
  have hw : (w : ℝ) = v ⬝ᵥ K *ᵥ v := Real.coe_toNNReal _ hKv
  let p : (Fin m → Fin d → ℝ) → Fin m → ℝ := fun x i => v ⬝ᵥ x i
  have hp : Measurable p := by fun_prop
  have hlaw : (Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).map p =
      Measure.pi fun _ => gaussianReal 0 w := by
    rw [Measure.pi_map_pi (fun _ => by fun_prop)]
    congr 1; funext i
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have h := (measurePreserving_inner_multivariateGaussian (μ := 0) hK (toLp 2 v)).map_eq
    convert h using 2
    · funext x; simp [PiLp.inner_apply, dotProduct, mul_comm]
    · simp
  have hset : floorAccept q σsq ⊆ p ⁻¹' {z | m * q * (σsq * (v ⬝ᵥ v)) ≤ ∑ i, z i ^ 2} :=
    fun x hx => by simpa [p, mul_assoc] using hx v
  refine (measureReal_mono hset).trans ?_
  rw [← map_measureReal_apply hp (measurableSet_le measurable_const (by fun_prop)), hlaw]
  exact measureReal_le_sum_sq_le hq (hKv.trans_lt hv) (hw ▸ hv.le)

/-- Gating a record on an independent test, for a measurable test and a measurable event. -/
private theorem abs_measureReal_prod_inter_sub_le_of_measurableSet {T R : Type*}
    [MeasurableSpace T] [MeasurableSpace R] (τ : Measure T) [IsFiniteMeasure τ]
    (μ₀ μ₁ : Measure R) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {Acc : Set T}
    (hAcc : MeasurableSet Acc) {B : Set (T × R)} (hB : MeasurableSet B) {ε : ℝ}
    (hε : ∀ A, MeasurableSet A → |μ₀.real A - μ₁.real A| ≤ ε) :
    |(τ.prod μ₀).real (B ∩ Acc ×ˢ univ) - (τ.prod μ₁).real (B ∩ Acc ×ˢ univ)| ≤
      τ.real Acc * min ε 1 := by
  have hBA : MeasurableSet (B ∩ Acc ×ˢ univ) := hB.inter (hAcc.prod MeasurableSet.univ)
  have hreal : ∀ (μ : Measure R) [IsProbabilityMeasure μ], (τ.prod μ).real (B ∩ Acc ×ˢ univ) =
      ∫ t in Acc, μ.real (Prod.mk t ⁻¹' B) ∂τ := fun μ _ => by
    rw [measureReal_def, Measure.prod_apply hBA, ← integral_indicator hAcc,
      ← integral_toReal (measurable_measure_prodMk_left hBA).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)]
    congr 1; funext t
    by_cases ht : t ∈ Acc
    · have e : Prod.mk t ⁻¹' (B ∩ Acc ×ˢ univ) = Prod.mk t ⁻¹' B := by ext; simp [ht]
      simp [ht, e, measureReal_def]
    · have e : Prod.mk t ⁻¹' (B ∩ Acc ×ˢ univ) = ∅ := by ext; simp [ht]
      simp [ht, e]
  have hint : ∀ (μ : Measure R) [IsProbabilityMeasure μ],
      Integrable (fun t => μ.real (Prod.mk t ⁻¹' B)) τ := fun μ _ =>
    Integrable.of_bound (C := 1)
      ((measurable_measure_prodMk_left hB).ennreal_toReal.aestronglyMeasurable)
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [hreal, hreal, ← integral_sub (hint μ₀).integrableOn (hint μ₁).integrableOn,
    ← smul_eq_mul, ← setIntegral_const]
  refine abs_integral_le_integral_abs.trans
    (setIntegral_mono_on ?_ (integrable_const _).integrableOn hAcc ?_)
  · exact ((hint μ₀).sub (hint μ₁)).abs.integrableOn
  · intro t _
    refine le_min (hε _ (measurable_prodMk_left hB)) ?_
    exact abs_sub_le_of_nonneg_of_le measureReal_nonneg measureReal_le_one measureReal_nonneg
      measureReal_le_one

/-- **Gating a record on an independent test.** Let a test record `t ~ τ` be independent of the
secret and of the attacker's record `r ~ μ_b`, and release `(t, r)` only when `t ∈ Acc`. If every
measurable event has advantage at most `ε` on `μ_b`, every event `B` of the released pair has
advantage at most `τ(Acc) · min ε 1`. -/
theorem abs_measureReal_prod_inter_sub_le {T R : Type*} [MeasurableSpace T] [MeasurableSpace R]
    (τ : Measure T) [IsFiniteMeasure τ] (μ₀ μ₁ : Measure R) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (Acc : Set T) (B : Set (T × R)) {ε : ℝ}
    (hε : ∀ A, MeasurableSet A → |μ₀.real A - μ₁.real A| ≤ ε) :
    |(τ.prod μ₀).real (B ∩ Acc ×ˢ univ) - (τ.prod μ₁).real (B ∩ Acc ×ˢ univ)| ≤
      τ.real Acc * min ε 1 := by
  -- Pass to a measurable hull `M` of the released event for both laws, and of `Acc` for `τ`.
  set S := B ∩ Acc ×ˢ univ
  set M := toMeasurable (τ.prod μ₀) S ∩ toMeasurable (τ.prod μ₁) S
  have hS : S ⊆ M ∩ toMeasurable τ Acc ×ˢ univ := fun p hp =>
    ⟨⟨subset_toMeasurable _ _ hp, subset_toMeasurable _ _ hp⟩,
      subset_toMeasurable τ Acc hp.2.1, trivial⟩
  have hM : ∀ (ρ : Measure (T × R)) [IsFiniteMeasure ρ], M ⊆ toMeasurable ρ S →
      ρ.real (M ∩ toMeasurable τ Acc ×ˢ univ) = ρ.real S := fun ρ _ h =>
    le_antisymm ((measureReal_mono (inter_subset_left.trans h)).trans_eq
      (by rw [measureReal_def, measureReal_def, measure_toMeasurable])) (measureReal_mono hS)
  rw [← hM _ inter_subset_left, ← hM _ inter_subset_right,
    show τ.real Acc = τ.real (toMeasurable τ Acc) by
      rw [measureReal_def, measureReal_def, measure_toMeasurable]]
  exact abs_measureReal_prod_inter_sub_le_of_measurableSet τ μ₀ μ₁
    (measurableSet_toMeasurable _ _)
    ((measurableSet_toMeasurable _ _).inter (measurableSet_toMeasurable _ _)) hε

/-- **A measured floor gates any attack law.** Before the attack, `m` noise-only records of the
board are Gaussian with mean `0` and covariance `K`, independent of the secret and of the attack
record, and the attack record (law `μ_b`) is released only if the floor test with margin `q ≥ 1`
and level `σ²` accepts. If every measurable event of the attack record has advantage at most
`ε` whenever `K ⪰ σ² I`, then every event of the released record has advantage at most
`max ε (√(q e^{1-q})^m)`. -/
theorem abs_measureReal_floorAccept_prod_sub_le_of_posSemidef {m d : ℕ}
    {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef) {q σsq : ℝ} (hq : 1 ≤ q)
    {R : Type*} [MeasurableSpace R] (μ₀ μ₁ : Measure R) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {ε : ℝ}
    (hε : (K - σsq • 1).PosSemidef → ∀ A, MeasurableSet A → |μ₀.real A - μ₁.real A| ≤ ε)
    (B : Set ((Fin m → Fin d → ℝ) × R)) :
    |((Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).prod μ₀).real
          (B ∩ floorAccept q σsq ×ˢ univ) -
        ((Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).prod μ₁).real
          (B ∩ floorAccept q σsq ×ˢ univ)| ≤
      max ε (√(q * exp (1 - q)) ^ m) := by
  set τ := Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp
  by_cases hgood : (K - σsq • 1).PosSemidef
  · have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε hgood ∅ MeasurableSet.empty)
    refine (abs_measureReal_prod_inter_sub_le τ _ _ _ B (hε hgood)).trans ?_
    exact le_max_of_le_left ((mul_le_of_le_one_left (le_min hε0 zero_le_one)
      measureReal_le_one).trans (min_le_left _ _))
  · -- Both released probabilities lie in `[0, τ(Acc)]`, and `τ(Acc) ≤ β`.
    have hle : ∀ (μ : Measure R) [IsProbabilityMeasure μ],
        (τ.prod μ).real (B ∩ floorAccept q σsq ×ˢ univ) ≤ τ.real (floorAccept q σsq) :=
      fun μ _ => (measureReal_mono inter_subset_right).trans_eq
        (by rw [measureReal_prod_prod, probReal_univ, mul_one])
    exact le_max_of_le_right ((abs_sub_le_of_nonneg_of_le measureReal_nonneg (hle _)
      measureReal_nonneg (hle _)).trans (measureReal_floorAccept_le hK hq hgood))

/-- **A measured floor bounds the advantage.** Before the attack, `m` noise-only records of the
board are Gaussian with mean `0` and covariance `K`, independent of the secret and of the attack
traces, and the `N` attack traces are released only if the floor test with margin `q ≥ 1` and
level `σ² > 0` accepts. The attack traces are `s_b j` plus Gaussian noise with covariance
`K' j ⪰ K` (stationarity), independent across traces, and the signals differ by at most `a` per
trace. Then every event of the released record has advantage at most
`max (√(N a² / (4 σ²))) (√(q e^{1-q})^m)`. -/
theorem abs_measureReal_floorAccept_prod_sub_le {m N d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) {K' : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (hstat : ∀ j, (K' j - K).PosSemidef)
    {q σsq a : ℝ} (hq : 1 ≤ q) (hσ : 0 < σsq) {s₀ s₁ : Fin N → Fin d → ℝ}
    (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2)
    (B : Set ((Fin m → Fin d → ℝ) × (Fin N → Fin d → ℝ))) :
    |((Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) (K' j)).map ofLp)).real
          (B ∩ floorAccept q σsq ×ˢ univ) -
        ((Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) (K' j)).map ofLp)).real
          (B ∩ floorAccept q σsq ×ˢ univ)| ≤
      max √(N * a ^ 2 / (4 * σsq)) (√(q * exp (1 - q)) ^ m) :=
  abs_measureReal_floorAccept_prod_sub_le_of_posSemidef hK hq _ _ (fun hgood _ _ =>
    abs_measureReal_pi_multivariateGaussian_sub_le hσ
      (fun j => by simpa using (hstat j).add hgood) hs) B

/-!
## Examples

Two samples per trace with noise covariance `K = [[2, 1], [1, 2]]` (eigenvalues `1` and `3`), the
same on the test bench and in the attack. The floor test asks for `σ² = 1` with margin `q = 3` on
`4` noise-only records, so noise below the floor passes with probability at most
`(3 e⁻²)² ≤ 1/4`. With `25` attack traces whose means differ by at most `1/10` per trace, every
event of the released record has advantage at most `1/4`.
-/

/-- Four records with sample second-moment matrix `16 I` pass the test at `q = 3`, `σ² = 1`
(threshold `12 I`). -/
private example : ![![4, 0], ![0, 4], 0, 0] ∈ floorAccept (m := 4) (d := 2) 3 1 := by
  rw [mem_floorAccept]
  intro v
  simp [Fin.sum_univ_succ, dotProduct]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Records that vanish along the second coordinate fail the test, whatever their size along the
first: the direction `v = (0, 1)` sees no noise. -/
private example : ![![4, 0], 0, 0, 0] ∉ floorAccept (m := 4) (d := 2) 3 1 := by
  rw [mem_floorAccept]
  intro h
  have := h ![0, 1]
  norm_num [Fin.sum_univ_succ, dotProduct] at this

/-- Four noise-only test records gate `25` attack traces: advantage at most `1/4`. -/
private example {s₀ s₁ : Fin 25 → Fin 2 → ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ (1 / 10) ^ 2)
    (B : Set ((Fin 4 → Fin 2 → ℝ) × (Fin 25 → Fin 2 → ℝ))) :
    |((Measure.pi fun _ : Fin 4 => (multivariateGaussian 0 !![2, 1; 1, 2]).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) !![2, 1; 1, 2]).map ofLp)).real
          (B ∩ floorAccept 3 1 ×ˢ univ) -
        ((Measure.pi fun _ : Fin 4 => (multivariateGaussian 0 !![2, 1; 1, 2]).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) !![2, 1; 1, 2]).map ofLp)).real
          (B ∩ floorAccept 3 1 ×ˢ univ)| ≤
      1 / 4 := by
  -- `K - I` is the outer product of `(1, 1)` with itself.
  have hK : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    have h : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) =
        vecMulVec ![1, 1] (star ![1, 1]) + 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [vecMulVec]
    rw [h]
    exact (posSemidef_vecMulVec_self_star _).add PosSemidef.one
  -- `3 e⁻² ≤ 1/2`, from `e ≥ 1 + 1 + 1/2`.
  have he : 3 * Real.exp (1 - 3) ≤ 1 / 2 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (x := 1) zero_le_one
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [show (1 : ℝ) - 3 = -2 by norm_num, Real.exp_neg, h2, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    nlinarith
  refine (abs_measureReal_floorAccept_prod_sub_le hK (fun _ => by rw [sub_self]; exact .zero)
    (by norm_num) one_pos hs B).trans (max_le ?_ ?_)
  · rw [show ((25 : ℕ) : ℝ) * (1 / 10) ^ 2 / (4 * 1) = (1 / 4) ^ 2 by norm_num]
    exact (Real.sqrt_sq (by norm_num)).le
  · have h0 : 0 ≤ 3 * Real.exp (1 - 3) := by positivity
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt h0]
    calc (3 * Real.exp (1 - 3)) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ h0 he 2
      _ = 1 / 4 := by norm_num

end Cslib.Probability
