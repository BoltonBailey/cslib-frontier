/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.VectorField
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.Dynamics
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import Mathlib.Data.Set.Finite.List

/-!
# Continuous-time computation and the classes `CLOG` and `CP`

This module defines the continuous-time dynamical computation model and the logarithmic-time and
polynomial-time classes `CLOG` and `CP` of
[Ben-Hur, Siegelmann, and Fishman, §§4 and 7][BenHurSiegelmannFishman2002].

## Model overview

A `ContinuousTimeSystem encIn encOut D` solves a function `f : α → β` (or decides a language
`A : Set α` via `Turing.MultiTapeTM.indicator A` with `encOut = encBool`) on instances encoded by
`encIn : α ↪ List Bool`:

1. **Polynomial coordinates and uniform elementary vector field.** Each instance `a` has a
   structural size `k = shape a`, polynomially many real state coordinates `dim k > 0`, and
   polynomially many binary-encoded rational input parameters `params a : Fin (paramDim k) → ℚ`.
   The vector field `field k` satisfies `IsElementaryFamily` and obeys the uniformity discipline
   `D`.
2. **Uniform amplitude, rate, Jacobian `ℓ₁`, precision, and readout-margin bounds.** Together
   with `IsElementaryFamily`, a system satisfies uniform bounds on parameter magnitude
   (`exists_paramBound`), trajectory state amplitude (`exists_stateBound`), trajectory speed
   (`exists_speedBound`), trajectory Jacobian `ℓ₁` operator norm (`exists_jacobianL1Bound`),
   Jacobian spectral radius at every attractor (`exists_spectralBound`), and a uniform positive
   lower bound on the precision radius (`exists_precisionLowerBound`), while `ComputesFun`
   requires a uniform positive readout margin `η > 0` beyond `haltingRegion a`.
   These exclude unbounded absolute speeds, state magnitudes, attractor spectral radii, gated
   state-sum fast clocks `(w + δ) * G(K(x) z)`, high-gain feedforward readouts
   `r' = (∑ x_j) * z - r`, and exponentially small `2^{-poly(L)}` threshold margins around
   `1 / 2`.
   A family with a vanishing rate can still accelerate up to a constant rate. Global positive
   scalar rescaling preserves normalized time (`normalizedHaltingTime_rescale_invariant`).
3. **Uniform initialization.** The rational initial state `init a : Fin (dim k) → ℚ` is
   bit-computable in `D.initClass` (`LogspaceUniformAC 0` for `ac0Discipline`,
   `LogspaceUniformNC 1` for `nc1Discipline`, and `LogspaceUniformNCAll` for `cpDiscipline`,
   tightening Def. 4.3's `NC` initialization per §7 for the logarithmic-time classes).
4. **ODE flow, full-dimensional attracting basin, and quantized uniform readout.** The trajectory
   `trajectory a` is a forward integral curve (`IsIntegralCurveOn ... (Set.Ici 0)`) starting from
   `init a` inside a forward-invariant exponentially attracting basin `region a` containing an open
   neighborhood of `attractor a`, whose Jacobian is `Cslib.ForMathlib.Matrix.IsHurwitz` on every
   instance. Precision radii satisfy `ε₀ ≤ precision a < 1 / 2` for a uniform constant `ε₀ > 0`,
   and `ComputesFun` requires the quantized readout to agree with the target output on a uniform
   `η`-thickening `Metric.closedBall (attractor a) (precision a + η)` (`η > 0`) of the halting
   region. Output extraction thresholds coordinates at `1 / 2` (`thresholdBits`) and applies a
   `D.paramClass`-uniform discrete decoder `decode`, ruling out uncomputable readout collapse
   (`countable_CP`, `CP_ne_univ`).
5. **Characteristic-time normalization.** A fixed reference instance `ref : α` fixes the strictly
   positive characteristic time `refCharacteristicTime = τ_ref > 0`. The normalized halting time of
   `a` is `haltingTime / τ_ref`.

## Uniformity variants for `CLOG`

[Ben-Hur, Siegelmann, and Fishman, §7][BenHurSiegelmannFishman2002] suggest `AC⁰` operations as an
example of the stronger uniformity required for logarithmic continuous time, while the
[Complexity Zoo](https://complexityzoo.net/Complexity_Zoo:C#clog) summarizes the requirement as an
`NC¹` formula. Both are formalized explicitly:

* `CLOGAC0` / `FCLOGAC0` use `ac0Discipline` (`LogspaceUniformAC 0` field, parameter,
  initialization, and readout uniformity + constant unbounded-sum algebraic depth);
* `CLOG` / `FCLOG` use `nc1Discipline` (`LogspaceUniformNC 1` field, parameter, initialization,
  and readout uniformity + `O(log k)` fan-in-two algebraic depth);
* `CP` / `FCP` use `cpDiscipline` (`LogspaceUniformNCAll` uniformity) and polynomial normalized
  halting time.

Logarithmic time is measured against `Real.log (L + 2)` in the encoded input bit-length
`L = (encIn a).length`, keeping the logarithm strictly positive (`≥ log 2 > 0`) for all `L : ℕ`.

## Main definitions

* `Cslib.Complexity.ContinuousTime.thresholdBits`: per-coordinate `1 / 2`-threshold bit extraction.
* `Cslib.Complexity.ContinuousTime.ContinuousTimeSystem`: continuous-time dynamical computation
  with uniform elementary vector field, uniform rate, Jacobian `ℓ₁`, and precision bounds,
  discipline-matched initialization, full-dimensional attracting basins, quantized uniform readout,
  and fixed Hurwitz reference instance.
* `Cslib.Complexity.ContinuousTime.ContinuousTimeSystem.readout`, `refCharacteristicTime`,
  `normalizedHaltingTime`, `worstCaseNormalizedTime`, `ComputesFun`.
* `Cslib.Complexity.FCTIME`, `Cslib.Complexity.CTIME`: parametric continuous-time classes.
* `Cslib.Complexity.FCLOGAC0`, `Cslib.Complexity.CLOGAC0`: §7 `AC⁰`-uniform logarithmic classes.
* `Cslib.Complexity.FCLOG`, `Cslib.Complexity.CLOG`: `NC¹`-formula logarithmic classes.
* `Cslib.Complexity.FCP`, `Cslib.Complexity.CP`: continuous polynomial-time classes.

## Main results

* `Cslib.Complexity.ContinuousTime.normalizedHaltingTime_rescale_invariant`: exact invariance of
  normalized halting time under positive global scalar rescaling `F ↦ c • F`.
* `Cslib.Complexity.ContinuousTime.ContinuousTimeSystem.ComputesFun.readout_trajectory_eq`:
  after the halting time, the readout of the trajectory equals the target output.
* `Cslib.Complexity.FCTIME_mono_of_le_mul_add`, `Cslib.Complexity.CTIME_mono_of_le_mul_add`:
  monotonicity in the time bound.
* `Cslib.Complexity.FCLOGAC0_subset_FCLOG`, `Cslib.Complexity.CLOGAC0_subset_CLOG`:
  §7 `AC⁰`-uniform `CLOG` embeds in `NC¹`-formula `CLOG`.
* `Cslib.Complexity.FCLOG_subset_FCP`, `Cslib.Complexity.CLOG_subset_CP`: **`CLOG ⊆ CP`**.
* `Cslib.Complexity.countable_FCTIME_of_countable`, `Cslib.Complexity.countable_FCP`,
  `Cslib.Complexity.countable_CP`, `Cslib.Complexity.CP_ne_univ`: soundness / non-collapse of the
  continuous-time hierarchy.

## References

* [A. Ben-Hur, H. T. Siegelmann, S. Fishman, *A Theory of Complexity for Continuous Time Systems*,
  §§4 and 7][BenHurSiegelmannFishman2002]
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits.Boolean Turing.MultiTapeTM

/-- **Scale-invariance of normalized halting time** ([BenHurSiegelmannFishman2002], §4):
rescaling both the trajectory vector field and the reference vector field by the same global
constant `c > 0` leaves the ratio `haltingTime / characteristicTime` unchanged. -/
theorem normalizedHaltingTime_rescale_invariant {d dRef : ℕ}
    {γ : ℝ → (Fin d → ℝ)} {H : Set (Fin d → ℝ)}
    (hne : {T : ℝ | EntersAndStays γ H T}.Nonempty)
    {FRef : (Fin dRef → ℝ) → (Fin dRef → ℝ)} {xRef : Fin dRef → ℝ}
    (hdRef : 0 < dRef)
    (hDiff : DifferentiableAt ℝ FRef xRef)
    {c : ℝ} (hc : 0 < c) :
    haltingTime (fun t => γ (c * t)) H /
        characteristicTime (jacobianMatrix (fun y => c • FRef y) xRef) hdRef =
      haltingTime γ H / characteristicTime (jacobianMatrix FRef xRef) hdRef := by
  rw [haltingTime_rescale hne hc, jacobianMatrix_smul hDiff c,
    characteristicTime_smul hdRef hc, div_div_div_cancel_right₀ hc.ne']

/-- Per-coordinate `1 / 2`-threshold observation of a real state vector, extracting `1` bit per
coordinate. Paired with `ContinuousTimeSystem.exists_precisionLowerBound` and the uniform readout
margin in `ContinuousTimeSystem.ComputesFun`, this prevents resolving arbitrarily small margins
around `1 / 2` in constant time. -/
@[expose] noncomputable def thresholdBits {d : ℕ} (x : Fin d → ℝ) : List Bool :=
  List.ofFn fun i => decide (1 / 2 ≤ x i)

/-- A continuous-time dynamical system solving a problem on instances `α` (encoded by `encIn`)
with outputs in `β` (encoded by `encOut`), under uniformity discipline `D`
([BenHurSiegelmannFishman2002], §§4, 7). -/
structure ContinuousTimeSystem {α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (D : UniformityDiscipline) where
  /-- Structural size `k = shape a` indexing the ODE dimension and formula family. -/
  shape : α → ℕ
  /-- State-space dimension `dim k` (strictly positive, polynomially bounded in `k`). -/
  dim : ℕ → ℕ
  /-- Every state space has at least one coordinate. -/
  dim_pos : ∀ k, 0 < dim k
  /-- State-space dimension grows polynomially in `k`. -/
  dim_poly : PolynomiallyBounded dim
  /-- Number of rational input parameters `paramDim k`. -/
  paramDim : ℕ → ℕ
  /-- Parameter count grows polynomially in `k`. -/
  paramDim_poly : PolynomiallyBounded paramDim
  /-- Binary-encoded rational (or integer) input parameters extracted from `a`. -/
  params : ∀ a, Fin (paramDim (shape a)) → ℚ
  /-- Uniform bound on rational parameter magnitudes across all instances (preventing
  `2^L`-scaled fast-clock parameters). -/
  exists_paramBound : ∃ B : ℚ, ∀ a j, |params a j| ≤ B
  /-- Uniform vector field formula on `dim k` coordinates and `paramDim k` parameters. -/
  field : ∀ k, VectorFieldFormula (dim k) (paramDim k)
  /-- Syntactic elementary-formula restriction on `field`. -/
  elementary : IsElementaryFamily field
  /-- Uniform extraction of `shape a` in unary within `D.paramClass`. -/
  shape_uniform : BitComputableIn D.paramClass encIn encUnary shape
  /-- Uniform extraction of the rational parameters `params a` within `D.paramClass`. -/
  params_uniform : BitComputableIn D.paramClass encIn encRatList (fun a => List.ofFn (params a))
  /-- Uniform generation of the vector field formula within `D.fieldClass`. -/
  field_uniform : BitComputableIn D.fieldClass encUnary encFieldSpec
    (fun k => ⟨dim k, paramDim k, field k⟩)
  /-- Algebraic formula depth bound required by `D`. -/
  formula_depth : D.HasFormulaDepth field
  /-- Rational initial state `x₀(a)`. -/
  init : ∀ a, Fin (dim (shape a)) → ℚ
  /-- Initialization uniformity in `D.initClass` (`AC⁰` for `ac0Discipline`, `NC¹` for
  `nc1Discipline`, and `NC` for `cpDiscipline`). -/
  init_uniform : BitComputableIn D.initClass encIn encRatList (fun a => List.ofFn (init a))
  /-- Input-dependent attracting fixed point `x*(a)`. -/
  attractor : ∀ a, Fin (dim (shape a)) → ℝ
  /-- Forward-invariant attracting basin `R(a)` containing an open neighborhood of `attractor a`. -/
  region : ∀ a, Set (Fin (dim (shape a)) → ℝ)
  /-- Initial state lies inside the attracting basin. -/
  init_mem_region : ∀ a, (fun i => (init a i : ℝ)) ∈ region a
  /-- `region a` is a forward-invariant full-dimensional exponentially attracting basin for
  `attractor a`. -/
  attracts : ∀ a, AttractsExponentiallyOn (evalField (field (shape a)) (params a))
    (region a) (attractor a)
  /-- Certificate radius defining the halting neighborhood around `attractor a`. Carries no
  uniformity requirement, stays strictly below `1 / 2` (`precision_lt_half`), and satisfies a
  uniform positive lower bound `ε₀` (`exists_precisionLowerBound`). Together with the uniform
  positive readout margin `η` in `ComputesFun`, this excludes both coarse error radii `≥ 1 / 2`
  and `2^{-poly(L)}`-resolution threshold readouts near `1 / 2` in constant time. -/
  precision : α → ℝ
  /-- Precision radius stays strictly below `1 / 2` (excluding coarse error radii `≥ 1 / 2`). -/
  precision_lt_half : ∀ a, precision a < 1 / 2
  /-- Uniform positive lower bound on the precision radius across all instances (preventing
  vanishing halting radii that shrink toward `0` without paying `log (1 / precision a)`). -/
  exists_precisionLowerBound : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ a, ε₀ ≤ precision a
  /-- Designated forward ODE trajectory starting at `init a`. -/
  trajectory : ∀ a, ℝ → (Fin (dim (shape a)) → ℝ)
  /-- Initial condition `trajectory a 0 = init a`. -/
  trajectory_init : ∀ a, trajectory a 0 = fun i => (init a i : ℝ)
  /-- `trajectory a` is a forward integral curve of `evalField (field (shape a)) (params a)` on
  `[0, ∞)`. -/
  trajectory_isIntegralCurveOn : ∀ a,
    IsIntegralCurveOn (trajectory a) (fun _ => evalField (field (shape a)) (params a)) (Set.Ici 0)
  /-- Uniform state-amplitude bound along trajectories (preventing auxiliary-state clocks
  `z(t) = 2^{L^c}`). -/
  exists_stateBound : ∃ R : ℝ, ∀ a, ∀ t : ℝ, 0 ≤ t → ‖trajectory a t‖ ≤ R
  /-- Uniform velocity bound along trajectories. -/
  exists_speedBound : ∃ M : ℝ, ∀ a, ∀ t : ℝ, 0 ≤ t →
    ‖evalField (field (shape a)) (params a) (trajectory a t)‖ ≤ M
  /-- Uniform bound on the `ℓ₁` operator norm (maximum column `ℓ₁` sum `max_j ∑_i |∂F_i/∂x_j|`)
  of the Jacobian along every trajectory, blocking gated state-sum fast clocks
  `(w + δ) * G(K(x) z)` and high-gain feedforward readouts `r' = K(x) z - r`. -/
  exists_jacobianL1Bound : ∃ M : ℝ, ∀ a, ∀ t : ℝ, 0 ≤ t → ∀ j,
    ∑ i, |jacobianMatrix (evalField (field (shape a)) (params a)) (trajectory a t) i j| ≤ M
  /-- Hurwitz stability of the Jacobian at every instance's attractor (ruling out unstable
  saddles on non-reference instances and fixing a positive reference characteristic time). -/
  attractor_hurwitz : ∀ a,
    Cslib.ForMathlib.Matrix.IsHurwitz
      (jacobianMatrix (evalField (field (shape a)) (params a)) (attractor a))
  /-- Uniform bound on the Jacobian spectral radius at every attractor (preventing fast-clock
  local eigenvalue inflation relative to `τ_ref`). -/
  exists_spectralBound : ∃ M : ℝ, ∀ a, ∀ μ ∈ spectrum ℂ
      ((jacobianMatrix (evalField (field (shape a)) (params a)) (attractor a)).map
        (algebraMap ℝ ℂ)),
    ‖μ‖ ≤ M
  /-- Discrete decoder mapping thresholded state bits `thresholdBits x` to `β`. -/
  decode : List Bool → β
  /-- Uniformity of `decode` within `D.paramClass`, preventing non-computable readout collapse. -/
  decode_uniform : BitComputableIn D.paramClass encBits encOut decode
  /-- Fixed reference instance setting the clock unit. This requires a nonempty input type. -/
  ref : α

namespace ContinuousTimeSystem

variable {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {D : UniformityDiscipline}

/-- Quantized threshold readout `S.decode (thresholdBits x)` extracting a discrete output from
phase space via `1 / 2`-thresholded coordinate bits and the uniform decoder `S.decode`. -/
@[expose] noncomputable def readout (S : ContinuousTimeSystem encIn encOut D) {d : ℕ}
    (x : Fin d → ℝ) : β :=
  S.decode (thresholdBits x)

/-- The precision neighborhood `Metric.closedBall (S.attractor a) (S.precision a)`. -/
@[expose] def haltingRegion (S : ContinuousTimeSystem encIn encOut D) (a : α) :
    Set (Fin (S.dim (S.shape a)) → ℝ) :=
  Metric.closedBall (S.attractor a) (S.precision a)

/-- Raw halting time of `S` on instance `a`. -/
@[expose] noncomputable def haltingTimeAt (S : ContinuousTimeSystem encIn encOut D) (a : α) : ℝ :=
  haltingTime (S.trajectory a) (S.haltingRegion a)

/-- Every instance has a strictly positive precision radius, derived from
`exists_precisionLowerBound`. -/
theorem precision_pos (S : ContinuousTimeSystem encIn encOut D) (a : α) :
    0 < S.precision a :=
  let ⟨_, hε₀, hle⟩ := S.exists_precisionLowerBound
  lt_of_lt_of_le hε₀ (hle a)

/-- The entry-and-stay set for `S.trajectory a` in `S.haltingRegion a` is nonempty on every
instance `a`. -/
theorem nonempty_entersAndStays (S : ContinuousTimeSystem encIn encOut D) (a : α) :
    {T : ℝ | EntersAndStays (S.trajectory a) (S.haltingRegion a) T}.Nonempty :=
  nonempty_entersAndStays_of_convergesExponentially
    ((S.attracts a).exponential _ (S.init_mem_region a) (S.trajectory a) (S.trajectory_init a)
      (S.trajectory_isIntegralCurveOn a))
    (S.precision_pos a)

/-- The trajectory enters and stays in the halting region for all `t ≥ S.haltingTimeAt a`. -/
theorem entersAndStays_haltingTimeAt (S : ContinuousTimeSystem encIn encOut D) (a : α) :
    EntersAndStays (S.trajectory a) (S.haltingRegion a) (S.haltingTimeAt a) :=
  entersAndStays_haltingTime_of_closed (S.trajectory_isIntegralCurveOn a).continuousOn
    Metric.isClosed_closedBall (S.nonempty_entersAndStays a)

/-- Characteristic time `τ_ref > 0` determined by the Jacobian at the attractor of the fixed
reference instance `S.ref`. -/
@[expose] noncomputable def refCharacteristicTime (S : ContinuousTimeSystem encIn encOut D) : ℝ :=
  characteristicTime
    (jacobianMatrix (evalField (S.field (S.shape S.ref)) (S.params S.ref)) (S.attractor S.ref))
    (S.dim_pos (S.shape S.ref))

/-- The reference characteristic time `τ_ref` is strictly positive. -/
theorem refCharacteristicTime_pos (S : ContinuousTimeSystem encIn encOut D) :
    0 < S.refCharacteristicTime :=
  characteristicTime_pos (S.dim_pos (S.shape S.ref)) (S.attractor_hurwitz S.ref)

/-- Normalized halting time `t_halt(a) / τ_ref` of instance `a` measured in units of the fixed
reference instance's characteristic time. -/
@[expose] noncomputable def normalizedHaltingTime (S : ContinuousTimeSystem encIn encOut D)
    (a : α) : ℝ :=
  S.haltingTimeAt a / S.refCharacteristicTime

/-- The normalized halting time is always nonnegative. -/
theorem normalizedHaltingTime_nonneg (S : ContinuousTimeSystem encIn encOut D) (a : α) :
    0 ≤ S.normalizedHaltingTime a :=
  div_nonneg (haltingTime_nonneg _ _) S.refCharacteristicTime_pos.le

/-- Worst-case normalized halting time over all instances whose encoding has bit length `L`
(returning `0` when no instance has encoded length `L`, matching the nonnegative floor). -/
@[expose] noncomputable def worstCaseNormalizedTime (S : ContinuousTimeSystem encIn encOut D)
    (L : ℕ) : ℝ :=
  sSup ((S.normalizedHaltingTime '' {a : α | (encIn a).length = L}) ∪ {0})

private theorem finite_normalizedTimes_at_length (S : ContinuousTimeSystem encIn encOut D)
    (L : ℕ) :
    ((S.normalizedHaltingTime '' {a : α | (encIn a).length = L}) ∪ {0}).Finite := by
  have hfin : {a : α | (encIn a).length = L}.Finite :=
    (List.finite_length_eq Bool L).preimage_embedding encIn
  exact (hfin.image S.normalizedHaltingTime).union (Set.finite_singleton 0)

/-- The worst-case normalized halting time at any bit length `L` is nonnegative. -/
theorem worstCaseNormalizedTime_nonneg (S : ContinuousTimeSystem encIn encOut D) (L : ℕ) :
    0 ≤ S.worstCaseNormalizedTime L :=
  le_csSup (S.finite_normalizedTimes_at_length L).bddAbove (Set.mem_union_right _ rfl)

/-- Every instance `a` has normalized halting time at most the worst-case time at bit length
`(encIn a).length`. -/
theorem normalizedHaltingTime_le_worstCaseNormalizedTime (S : ContinuousTimeSystem encIn encOut D)
    (a : α) :
    S.normalizedHaltingTime a ≤ S.worstCaseNormalizedTime (encIn a).length :=
  le_csSup (S.finite_normalizedTimes_at_length (encIn a).length).bddAbove
    (Set.mem_union_left _ ⟨a, rfl, rfl⟩)

/-- A nonnegative envelope `B : ℕ → ℝ` bounds the worst-case normalized halting time at every bit
length `L` iff it bounds `S.normalizedHaltingTime a` for every instance `a`. -/
theorem worstCaseNormalizedTime_le_iff (S : ContinuousTimeSystem encIn encOut D) {B : ℕ → ℝ}
    (hB : ∀ L, 0 ≤ B L) :
    (∀ L, S.worstCaseNormalizedTime L ≤ B L) ↔
      ∀ a, S.normalizedHaltingTime a ≤ B (encIn a).length := by
  constructor
  · intro h a
    exact (S.normalizedHaltingTime_le_worstCaseNormalizedTime a).trans (h (encIn a).length)
  · intro h L
    refine csSup_le (Set.singleton_nonempty 0 |>.mono Set.subset_union_right) ?_
    rintro r (⟨a, ha, rfl⟩ | rfl)
    · rw [← ha]
      exact h a
    · exact hB L

/-- `S` computes `f : α → β` when there is a uniform positive readout margin `η > 0` such that
the quantized readout `S.readout` returns `f a` throughout the buffered neighborhood
`Metric.closedBall (S.attractor a) (S.precision a + η)` around the halting region on every
instance `a`. The uniform buffer `η > 0` prevents resolving arbitrarily small margins around
the `1 / 2` readout threshold in constant time, whether by letting `S.precision a` approach
`1 / 2` or by shifting `S.attractor a` toward `1 / 2 ± S.precision a`. -/
@[expose] def ComputesFun (S : ContinuousTimeSystem encIn encOut D) (f : α → β) : Prop :=
  ∃ η : ℝ, 0 < η ∧
    ∀ a, ∀ x ∈ Metric.closedBall (S.attractor a) (S.precision a + η), S.readout x = f a

/-- At the attractor itself, the readout returns `f a`. -/
theorem ComputesFun.readout_attractor_eq {S : ContinuousTimeSystem encIn encOut D} {f : α → β}
    (hS : S.ComputesFun f) (a : α) :
    S.readout (S.attractor a) = f a := by
  obtain ⟨η, hη, hread⟩ := hS
  exact hread a (S.attractor a) (Metric.mem_closedBall_self (by linarith [S.precision_pos a]))

/-- Once `t ≥ S.haltingTimeAt a`, the readout of `S.trajectory a t` equals `f a`. -/
theorem ComputesFun.readout_trajectory_eq {S : ContinuousTimeSystem encIn encOut D} {f : α → β}
    (hS : S.ComputesFun f) (a : α) {t : ℝ} (ht : S.haltingTimeAt a ≤ t) :
    S.readout (S.trajectory a t) = f a := by
  obtain ⟨η, hη, hread⟩ := hS
  have hmem : S.trajectory a t ∈ Metric.closedBall (S.attractor a) (S.precision a) :=
    (S.entersAndStays_haltingTimeAt a).2 t ht
  exact hread a _ (Metric.closedBall_subset_closedBall (by linarith) hmem)

private def toNC1 (S : ContinuousTimeSystem encIn encOut ac0Discipline) :
    ContinuousTimeSystem encIn encOut nc1Discipline where
  shape := S.shape
  dim := S.dim
  dim_pos := S.dim_pos
  dim_poly := S.dim_poly
  paramDim := S.paramDim
  paramDim_poly := S.paramDim_poly
  params := S.params
  exists_paramBound := S.exists_paramBound
  field := S.field
  elementary := S.elementary
  shape_uniform := S.shape_uniform.of_ac0_to_nc1
  params_uniform := S.params_uniform.of_ac0_to_nc1
  field_uniform := S.field_uniform.of_ac0_to_nc1
  formula_depth := hasFormulaDepth_nc1_of_ac0 S.formula_depth <| by
    obtain ⟨p, hp, hlen⟩ := S.field_uniform.polyOutLen
    exact ⟨p, hp, fun k => by simpa using hlen k⟩
  init := S.init
  init_uniform := S.init_uniform.of_ac0_to_nc1
  attractor := S.attractor
  region := S.region
  init_mem_region := S.init_mem_region
  attracts := S.attracts
  precision := S.precision
  precision_lt_half := S.precision_lt_half
  exists_precisionLowerBound := S.exists_precisionLowerBound
  trajectory := S.trajectory
  trajectory_init := S.trajectory_init
  trajectory_isIntegralCurveOn := S.trajectory_isIntegralCurveOn
  exists_stateBound := S.exists_stateBound
  exists_speedBound := S.exists_speedBound
  exists_jacobianL1Bound := S.exists_jacobianL1Bound
  attractor_hurwitz := S.attractor_hurwitz
  exists_spectralBound := S.exists_spectralBound
  decode := S.decode
  decode_uniform := S.decode_uniform.of_ac0_to_nc1
  ref := S.ref

private def toCP (S : ContinuousTimeSystem encIn encOut nc1Discipline) :
    ContinuousTimeSystem encIn encOut cpDiscipline where
  shape := S.shape
  dim := S.dim
  dim_pos := S.dim_pos
  dim_poly := S.dim_poly
  paramDim := S.paramDim
  paramDim_poly := S.paramDim_poly
  params := S.params
  exists_paramBound := S.exists_paramBound
  field := S.field
  elementary := S.elementary
  shape_uniform := S.shape_uniform.of_nc1_to_nc
  params_uniform := S.params_uniform.of_nc1_to_nc
  field_uniform := S.field_uniform.of_nc1_to_nc
  formula_depth := hasFormulaDepth_cp_of_nc1 S.formula_depth
  init := S.init
  init_uniform := S.init_uniform.of_nc1_to_nc
  attractor := S.attractor
  region := S.region
  init_mem_region := S.init_mem_region
  attracts := S.attracts
  precision := S.precision
  precision_lt_half := S.precision_lt_half
  exists_precisionLowerBound := S.exists_precisionLowerBound
  trajectory := S.trajectory
  trajectory_init := S.trajectory_init
  trajectory_isIntegralCurveOn := S.trajectory_isIntegralCurveOn
  exists_stateBound := S.exists_stateBound
  exists_speedBound := S.exists_speedBound
  exists_jacobianL1Bound := S.exists_jacobianL1Bound
  attractor_hurwitz := S.attractor_hurwitz
  exists_spectralBound := S.exists_spectralBound
  decode := S.decode
  decode_uniform := S.decode_uniform.of_nc1_to_nc
  ref := S.ref

private theorem attractor_eq_of_eq {d p : ℕ} (F : VectorFieldFormula d p) (u : Fin p → ℚ)
    (x₀ : Fin d → ℝ) {γ₁ γ₂ : ℝ → Fin d → ℝ} {x₁ x₂ : Fin d → ℝ}
    (h0₁ : γ₁ 0 = x₀) (h0₂ : γ₂ 0 = x₀)
    (hγ₁ : IsIntegralCurveOn γ₁ (fun _ => evalField F u) (Set.Ici 0))
    (hγ₂ : IsIntegralCurveOn γ₂ (fun _ => evalField F u) (Set.Ici 0))
    (hc₁ : ConvergesExponentially γ₁ x₁) (hc₂ : ConvergesExponentially γ₂ x₂) :
    x₁ = x₂ := by
  have heq : Set.EqOn γ₁ γ₂ (Set.Ici 0) :=
    eqOn_Ici_of_contDiff (contDiff_evalField F u) hγ₁ hγ₂ (h0₁.trans h0₂.symm)
  have ht₂ : Filter.Tendsto γ₁ Filter.atTop (nhds x₂) :=
    hc₂.tendsto.congr' (Filter.eventually_atTop.2 ⟨0, fun _ ht => (heq ht).symm⟩)
  exact tendsto_nhds_unique hc₁.tendsto ht₂

/-- Two systems with identical uniform specification data `(shape, field, params, init, decode)`
determine the exact same function on `α`, since polynomial ODE trajectories and their limits
are uniquely determined. -/
private theorem eq_of_uniformData_eq {S₁ S₂ : ContinuousTimeSystem encIn encOut D} {f₁ f₂ : α → β}
    (hf₁ : S₁.ComputesFun f₁) (hf₂ : S₂.ComputesFun f₂)
    (hshape : S₁.shape = S₂.shape)
    (hspec : (fun k => (⟨S₁.dim k, S₁.paramDim k, S₁.field k⟩ :
        Σ d, Σ p, VectorFieldFormula d p)) =
      fun k => ⟨S₂.dim k, S₂.paramDim k, S₂.field k⟩)
    (hparams : (fun a => List.ofFn (S₁.params a)) = fun a => List.ofFn (S₂.params a))
    (hinit : (fun a => List.ofFn (S₁.init a)) = fun a => List.ofFn (S₂.init a))
    (hdecode : S₁.decode = S₂.decode) : f₁ = f₂ := by
  cases S₁ with
  | mk sh₁ d₁ dp₁ dpo₁ p₁ ppo₁ par₁ pb₁ F₁ el₁ shu₁ paru₁ fu₁ fd₁ in₁ inu₁ att₁ reg₁ inr₁
      hatt₁ pr₁ prh₁ prl₁ tr₁ tri₁ tric₁ sb₁ spb₁ jb₁ ah₁ specb₁ dec₁ decu₁ ref₁ =>
  cases S₂ with
  | mk sh₂ d₂ dp₂ dpo₂ p₂ ppo₂ par₂ pb₂ F₂ el₂ shu₂ paru₂ fu₂ fd₂ in₂ inu₂ att₂ reg₂ inr₂
      hatt₂ pr₂ prh₂ prl₂ tr₂ tri₂ tric₂ sb₂ spb₂ jb₂ ah₂ specb₂ dec₂ decu₂ ref₂ =>
  dsimp only at hshape hspec hparams hinit hdecode
  subst hshape hdecode
  have hd : d₁ = d₂ := funext fun k => congrArg Sigma.fst (congrFun hspec k)
  subst hd
  have hp : p₁ = p₂ :=
    funext fun k => congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj (congrFun hspec k)).2)
  subst hp
  have hF : F₁ = F₂ :=
    funext fun k => eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (congrFun hspec k)).2)).2
  subst hF
  have hpar : par₁ = par₂ := funext fun a => List.ofFn_injective (congrFun hparams a)
  have hin : in₁ = in₂ := funext fun a => List.ofFn_injective (congrFun hinit a)
  subst hpar hin
  funext a
  have hatt : att₁ a = att₂ a :=
    attractor_eq_of_eq (F₁ (sh₁ a)) (par₁ a) (fun i => (in₁ a i : ℝ)) (tri₁ a) (tri₂ a)
      (tric₁ a) (tric₂ a)
      ((hatt₁ a).exponential _ (inr₁ a) (tr₁ a) (tri₁ a) (tric₁ a))
      ((hatt₂ a).exponential _ (inr₂ a) (tr₂ a) (tri₂ a) (tric₂ a))
  rw [← hf₁.readout_attractor_eq a, ← hf₂.readout_attractor_eq a]
  exact congrArg (dec₁ ∘ thresholdBits) hatt

end ContinuousTimeSystem

end Cslib.Complexity.ContinuousTime

namespace Cslib.Complexity

open Cslib.Circuits.Boolean Cslib.Complexity.ContinuousTime Turing.MultiTapeTM

variable {α β : Type}

/-! ### Continuous-time complexity classes: `FCTIME`, `CTIME`, `CLOG`, and `CP` -/

/-- Functions `f : α → β` computed by a `ContinuousTimeSystem` under uniformity discipline `D`
whose worst-case normalized halting time at input bit-length `L` is `O(T L)`, i.e. bounded by
`C₁ * T L + C₂` for constants `C₁, C₂ ≥ 0`. With no input there is no reference instance,
so this class and its decision specializations are empty. -/
@[expose] def FCTIME (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (D : UniformityDiscipline) (T : ℕ → ℝ) : Set (α → β) :=
  {f | ∃ (S : ContinuousTimeSystem encIn encOut D) (C₁ C₂ : ℝ),
    0 ≤ C₁ ∧ 0 ≤ C₂ ∧ S.ComputesFun f ∧
    ∀ a : α, S.normalizedHaltingTime a ≤ C₁ * T (encIn a).length + C₂}

/-- The clock reference witnesses nonemptiness of the domain even when the requested
resource bound and correctness specification would be vacuous. -/
theorem nonempty_of_mem_FCTIME {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {D : UniformityDiscipline} {T : ℕ → ℝ} {f : α → β} (h : f ∈ FCTIME encIn encOut D T) :
    Nonempty α := by
  obtain ⟨S, _⟩ := h
  exact ⟨S.ref⟩

/-- Decision problems `A : Set α` decided by a `ContinuousTimeSystem` under discipline `D` in
normalized time `O(T L)` (computing `Turing.MultiTapeTM.indicator A : α → Bool`). -/
@[expose] def CTIME (enc : α ↪ List Bool) (D : UniformityDiscipline) (T : ℕ → ℝ) :
    Set (Set α) :=
  {A | indicator A ∈ FCTIME enc encBool D T}

/-- Monotonicity of `FCTIME` under affine domination `T₁ L ≤ C * T₂ L + C` (`C ≥ 0`). -/
theorem FCTIME_mono_of_le_mul_add {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {D : UniformityDiscipline} {T₁ T₂ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ L, T₁ L ≤ C * T₂ L + C) :
    FCTIME encIn encOut D T₁ ⊆ FCTIME encIn encOut D T₂ := by
  rintro f ⟨S, C₁, C₂, hC₁, hC₂, hcomp, htime⟩
  refine ⟨S, C₁ * C, C₁ * C + C₂, mul_nonneg hC₁ hC, by positivity, hcomp, fun a => ?_⟩
  have h1 := htime a
  have h2 := mul_le_mul_of_nonneg_left (h (encIn a).length) hC₁
  linarith

/-- Monotonicity of `CTIME` under affine domination `T₁ L ≤ C * T₂ L + C` (`C ≥ 0`). -/
theorem CTIME_mono_of_le_mul_add {enc : α ↪ List Bool} {D : UniformityDiscipline}
    {T₁ T₂ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ L, T₁ L ≤ C * T₂ L + C) :
    CTIME enc D T₁ ⊆ CTIME enc D T₂ :=
  fun _ hA => FCTIME_mono_of_le_mul_add hC h hA

/-- **Function `CLOG` under §7 `AC⁰` uniformity** ([BenHurSiegelmannFishman2002], §7):
functions computed by `ac0Discipline` continuous-time systems (`LogspaceUniformAC 0` field,
parameter, initialization, and readout uniformity with constant unbounded-sum depth) with
normalized halting time `O(log (L + 2))` in the input bit-length `L`. -/
@[expose] noncomputable def FCLOGAC0 (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) :
    Set (α → β) :=
  FCTIME encIn encOut ac0Discipline fun L => Real.log ((L : ℝ) + 2)

/-- **Decision `CLOG` under §7 `AC⁰` uniformity** ([BenHurSiegelmannFishman2002], §7),
using `LogspaceUniformAC 0` uniformity for vector fields, parameters, initialization,
and readout. -/
@[expose] noncomputable def CLOGAC0 (enc : α ↪ List Bool) : Set (Set α) :=
  CTIME enc ac0Discipline fun L => Real.log ((L : ℝ) + 2)

/-- **Function `CLOG`** ([BenHurSiegelmannFishman2002], §§4 and 7;
[Complexity Zoo](https://complexityzoo.net/Complexity_Zoo:C#clog)):
functions computed by `nc1Discipline` continuous-time systems (`LogspaceUniformNC 1` vector field,
parameter, initialization, and readout uniformity with `O(log k)` fan-in-two formula depth) with
normalized halting time `O(log (L + 2))` in the input bit-length `L`. -/
@[expose] noncomputable def FCLOG (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) :
    Set (α → β) :=
  FCTIME encIn encOut nc1Discipline fun L => Real.log ((L : ℝ) + 2)

/-- **Continuous logarithmic time `CLOG`** ([BenHurSiegelmannFishman2002], §§4 and 7;
[Complexity Zoo](https://complexityzoo.net/Complexity_Zoo:C#clog)), using `LogspaceUniformNC 1`
uniformity for vector fields, parameters, initialization, and readout. -/
@[expose] noncomputable def CLOG (enc : α ↪ List Bool) : Set (Set α) :=
  CTIME enc nc1Discipline fun L => Real.log ((L : ℝ) + 2)

/-- **Function `CP`** ([BenHurSiegelmannFishman2002], §4): functions computed by `cpDiscipline`
continuous-time systems with normalized halting time polynomial in input bit-length `L`. -/
@[expose] def FCP (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Set (α → β) :=
  ⋃ k : ℕ, FCTIME encIn encOut cpDiscipline fun L => (((L : ℝ) + 1) ^ k)

/-- **Continuous polynomial time `CP`** ([BenHurSiegelmannFishman2002], §4). -/
@[expose] def CP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k : ℕ, CTIME enc cpDiscipline fun L => (((L : ℝ) + 1) ^ k)

/-- **§7 `AC⁰`-uniform `FCLOG` embeds in `NC¹`-formula `FCLOG`.** -/
theorem FCLOGAC0_subset_FCLOG {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} :
    FCLOGAC0 encIn encOut ⊆ FCLOG encIn encOut := by
  rintro f ⟨S, C₁, C₂, hC₁, hC₂, hcomp, htime⟩
  exact ⟨S.toNC1, C₁, C₂, hC₁, hC₂, hcomp, htime⟩

/-- **§7 `AC⁰`-uniform `CLOG` embeds in `NC¹`-formula `CLOG`.** -/
theorem CLOGAC0_subset_CLOG {enc : α ↪ List Bool} :
    CLOGAC0 enc ⊆ CLOG enc :=
  fun _ hA => FCLOGAC0_subset_FCLOG hA

/-- **`FCLOG ⊆ FCP`**: logarithmic normalized halting time is polynomial. -/
theorem FCLOG_subset_FCP {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} :
    FCLOG encIn encOut ⊆ FCP encIn encOut := by
  rintro f ⟨S, C₁, C₂, hC₁, hC₂, hcomp, htime⟩
  refine Set.mem_iUnion.mpr ⟨1, S.toCP, C₁, C₂, hC₁, hC₂, hcomp, fun a => ?_⟩
  have hlog : Real.log (((encIn a).length : ℝ) + 2) ≤ (((encIn a).length : ℝ) + 1) ^ 1 := by
    rw [pow_one]
    have hpos : (0 : ℝ) < ((encIn a).length : ℝ) + 2 := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hmul := mul_le_mul_of_nonneg_left hlog hC₁
  change S.normalizedHaltingTime a ≤ _
  linarith [htime a]

/-- **`CLOG ⊆ CP`**: continuous logarithmic time is contained in continuous polynomial time
([BenHurSiegelmannFishman2002], §7). -/
theorem CLOG_subset_CP {enc : α ↪ List Bool} :
    CLOG enc ⊆ CP enc := by
  intro A hA
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (FCLOG_subset_FCP hA)
  exact Set.mem_iUnion.mpr ⟨k, hk⟩

/-! ### Non-collapse / soundness: countability of `FCP` and `CP` -/

private theorem countable_LogspaceUniformNCAll : LogspaceUniformNCAll.Countable := by
  refine (countable_setOf_isDecidable encBits).mono fun A hA => ?_
  have hDS : A ∈ DSPACE encBits id := PolyL_subset_DSPACE_id (LogspaceUniformNCAll_subset_PolyL hA)
  obtain ⟨_, _, _, k, Q, hfin, tm, htm⟩ := mem_DSPACE_iff.mp hDS
  exact isDecidable_iff.mpr ⟨indicator A, isComputable_iff.mpr ⟨k, Q, hfin, tm, fun a =>
    (htm a).1⟩, fun a => by simp [indicator]⟩

/-- **General countability of `FCTIME`**: whenever the uniformity discipline's circuit classes are
countable, `FCTIME encIn encOut D T` is countable for every time bound `T`. -/
theorem countable_FCTIME_of_countable (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    {D : UniformityDiscipline} (hF : D.fieldClass.Countable) (hI : D.initClass.Countable)
    (hP : D.paramClass.Countable) (T : ℕ → ℝ) :
    (FCTIME encIn encOut D T).Countable := by
  have := (countable_setOf_bitComputableIn hP encIn encUnary).to_subtype
  have := (countable_setOf_bitComputableIn hF encUnary encFieldSpec).to_subtype
  have := (countable_setOf_bitComputableIn hP encIn encRatList).to_subtype
  have := (countable_setOf_bitComputableIn hI encIn encRatList).to_subtype
  have := (countable_setOf_bitComputableIn hP encBits encOut).to_subtype
  choose S hS using fun f : {f : α → β // f ∈ FCTIME encIn encOut D T} => f.property
  let pack (f : {f : α → β // f ∈ FCTIME encIn encOut D T}) :=
    ((⟨(S f).shape, (S f).shape_uniform⟩ : {g // BitComputableIn D.paramClass encIn encUnary g}),
     (⟨fun k => ⟨(S f).dim k, (S f).paramDim k, (S f).field k⟩, (S f).field_uniform⟩ :
        {g // BitComputableIn D.fieldClass encUnary encFieldSpec g}),
     (⟨fun a => List.ofFn ((S f).params a), (S f).params_uniform⟩ :
        {g // BitComputableIn D.paramClass encIn encRatList g}),
     (⟨fun a => List.ofFn ((S f).init a), (S f).init_uniform⟩ :
        {g // BitComputableIn D.initClass encIn encRatList g}),
     (⟨(S f).decode, (S f).decode_uniform⟩ :
        {g // BitComputableIn D.paramClass encBits encOut g}))
  have hinj : Function.Injective pack := fun f₁ f₂ h => by
    obtain ⟨_, _, _, _, hf₁, -⟩ := hS f₁
    obtain ⟨_, _, _, _, hf₂, -⟩ := hS f₂
    exact Subtype.ext (ContinuousTimeSystem.eq_of_uniformData_eq hf₁ hf₂
      (congrArg (fun t => t.1.val) h) (congrArg (fun t => t.2.1.val) h)
      (congrArg (fun t => t.2.2.1.val) h) (congrArg (fun t => t.2.2.2.1.val) h)
      (congrArg (fun t => t.2.2.2.2.val) h))
  exact Set.countable_coe_iff.mp hinj.countable

/-- **Soundness / countability of `FCP`**: only countably many functions lie in `FCP`, confirming
that the quantized uniform readout cannot encode arbitrary uncomputable predicates. -/
theorem countable_FCP (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) :
    (FCP encIn encOut).Countable :=
  Set.countable_iUnion fun k =>
    countable_FCTIME_of_countable encIn encOut countable_LogspaceUniformNCAll
      countable_LogspaceUniformNCAll countable_LogspaceUniformNCAll
      (fun L => (((L : ℝ) + 1) ^ k))

/-- **Soundness / countability of `CP`**: only countably many decision problems lie in `CP`. -/
theorem countable_CP (enc : α ↪ List Bool) : (CP enc).Countable := by
  have : Countable (FCP enc encBool) := (countable_FCP enc encBool).to_subtype
  let φ : {A // A ∈ CP enc} → {f // f ∈ FCP enc encBool} := fun A =>
    ⟨indicator A.val, by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp A.property
      exact Set.mem_iUnion.mpr ⟨k, hk⟩⟩
  have hφ : Function.Injective φ := fun A B h => Subtype.ext <| by
    ext a
    have ha := congrFun (congrArg Subtype.val h) a
    by_cases hA : a ∈ A.val <;> by_cases hB : a ∈ B.val <;> simp [φ, indicator, hA, hB] at ha ⊢
  exact Set.countable_coe_iff.mp hφ.countable

/-- **Non-collapse of the continuous-time hierarchy**: `CP encBits` (and hence `CLOG encBits` and
`CLOGAC0 encBits`) is a proper subset of `Set.univ`. -/
theorem CP_ne_univ : CP encBits ≠ Set.univ := by
  intro heq
  have huniv : (Set.univ : Set (Set (List Bool))).Countable := heq ▸ countable_CP encBits
  have hcnt : Countable (Set (List Bool)) := Set.countable_univ_iff.mp huniv
  have hcard : Cardinal.mk (Set (List Bool)) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hpow : Cardinal.mk (Set (List Bool)) = Cardinal.continuum := by
    rw [Cardinal.mk_set, Cardinal.mk_eq_aleph0 (List Bool), Cardinal.two_power_aleph0]
  exact (Cardinal.aleph0_lt_continuum.not_ge) (hpow ▸ hcard)

end Cslib.Complexity
