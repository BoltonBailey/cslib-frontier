/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SiteFlag
public import CslibFrontier.Probability.FlagCompletion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Scalar realizations of finite site flags

The joint upper tails on two grids at a site are the tails at the larger of the two
thresholds. Consequently the two finite flags have the same pair law as two roundings
of a single scalar random variable with the corresponding marginal
[OpenAI2026HamiltonianPermanent, Section 10.2].

## Main definitions

* `gridCut` and `gridSample` implement finite strict threshold tests with display levels.
* `gridValue` uses the cuts themselves as levels. `siteMesh` gives expanding uniform grids.
* `AdditiveSupplierValue.siteApprox` places the finite flag in the completion.
* `AdditiveSupplierValue.siteLimit` takes the limit of these approximations.

## Main results

* `delta_siteFlag` identifies the level increments in the finite sum.
* `integral_gridSample_mul` integrates a product of samples via their joint tails.
* `memLp_gridSample` gives every integrability exponent for a sampled measurable map.
* `monotone_siteMesh`, `abs_gridValue_mesh` and `tendsto_gridValue_mesh` give grid
  monotonicity, a uniform growth bound and pointwise convergence.
* `integral_sq_sub_eq` expands the second moment of a difference.
* `tendsto_integral_sq_gridValue_sub` passes to the limit on two grids.
* `AdditiveSupplierValue.pairing_siteFlag_eq_integral_of_joint` computes the mixed moment
  from the marginal and joint tails. The one-site specialization is
  `AdditiveSupplierValue.pairing_siteFlag_eq_integral`.
* `AdditiveSupplierValue.exists_siteFlag_limit` gives convergence at finite second moment.
* `AdditiveSupplierValue.dist_siteLimit_sq` computes the squared distance to the limit.
* `AdditiveSupplierValue.siteLimit_tip` identifies the cone tip with the base point.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory Finset Set Cslib.Order

namespace Cslib.SubspaceExpr

universe u

variable {K : Type u} [Field K] {Y : Type*}

/-- Accept the entire population at level zero and test strict exceedance at positive levels. -/
@[expose] def gridCut (a : ℕ → ℝ) : ℕ → Set ℝ
  | 0 => Set.univ
  | k + 1 => Ioi (a (k + 1))

private theorem measurableSet_gridCut (a : ℕ → ℝ) (k : ℕ) : MeasurableSet (gridCut a k) := by
  cases k <;> simp [gridCut]

/-- Read the displayed level of the bin containing a scalar, with clipping at the endpoints. -/
@[expose] noncomputable def gridSample (a v : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (gridCut a k).indicator (fun _ => delta v k) x

/-- A scalar rounded down to a finite grid, clipped to its endpoints. -/
noncomputable abbrev gridValue (a : ℕ → ℝ) := gridSample a a

theorem delta_siteFlag (y : Y) (a : ℕ → ℝ) {k n : ℕ} (hk : k < n + 1)
    (v : ℕ →o ℝ) :
    delta (siteFlag (K := K) y a n v).lev k = delta v k := by
  cases k with
  | zero => rw [delta, Flag.lev_of_lt _ hk]; rfl
  | succ k => rw [delta, Flag.lev_of_lt _ hk, Flag.lev_of_lt _ (show k < n + 1 by omega)]; rfl

theorem integral_gridSample_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X Z : Ω → ℝ) (hX : Measurable X) (hZ : Measurable Z)
    (a b v w : ℕ → ℝ) (m n : ℕ) :
    (∫ x, gridSample a v m (X x) * gridSample b w n (Z x) ∂μ) =
      ∑ k ∈ range (m + 1), ∑ l ∈ range (n + 1),
        delta v k * delta w l * μ.real (X ⁻¹' gridCut a k ∩ Z ⁻¹' gridCut b l) := by
  classical
  let term := fun k l =>
    (X ⁻¹' gridCut a k ∩ Z ⁻¹' gridCut b l).indicator (fun _ => delta v k * delta w l)
  have hset (k l) := (hX (measurableSet_gridCut a k)).inter (hZ (measurableSet_gridCut b l))
  have hint (k l) : Integrable (term k l) μ := (integrable_const _).indicator (hset k l)
  have heq (x : Ω) : gridSample a v m (X x) * gridSample b w n (Z x) =
      ∑ k ∈ range (m + 1), ∑ l ∈ range (n + 1), term k l x := by
    unfold gridSample
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    by_cases hk : X x ∈ gridCut a k <;> by_cases hl : Z x ∈ gridCut b l <;>
      simp [term, hk, hl, Set.indicator]
  simp_rw [heq]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hint k l]
  refine sum_congr rfl fun l _ => ?_
  dsimp only [term]
  rw [integral_indicator_const _ (hset k l), smul_eq_mul, mul_comm]

/-- A finite grid sample of a measurable map belongs to every Lᵖ over a finite measure. -/
theorem memLp_gridSample {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {p : ENNReal} (X : Ω → ℝ) (hX : Measurable X) (a v : ℕ → ℝ) (n : ℕ) :
    MemLp (fun x => gridSample a v n (X x)) p μ := by
  have h : MemLp (gridSample a v n) p (μ.map X) :=
    memLp_finsetSum _ fun k _ =>
      (memLp_const _).indicator (measurableSet_gridCut a k).nullMeasurableSet
  exact h.comp_of_map hX.aemeasurable

private theorem gridValue_of_top_lt {a : ℕ → ℝ} (ha : Monotone a) {n : ℕ} {x : ℝ}
    (hx : a n < x) : gridValue a n x = a n := by
  rw [gridValue, gridSample, ← sum_range_delta a n]
  refine sum_congr rfl fun k hk => ?_
  cases k with
  | zero => simp [gridCut]
  | succ k =>
    exact Set.indicator_of_mem (lt_of_le_of_lt (ha (by have := mem_range.mp hk; omega)) hx :
      x ∈ Ioi (a (k + 1))) _

private theorem gridValue_bounds {a : ℕ → ℝ} (ha : Monotone a) {d : ℝ} (hd : 0 ≤ d)
    (hstep : ∀ k, a (k + 1) - a k ≤ d) (n : ℕ) (x : ℝ) :
    max (a 0) (min x (a n)) - d ≤ gridValue a n x ∧ gridValue a n x ≤ max (a 0) (min x (a n)) := by
  induction n with
  | zero =>
    simp [gridValue, gridSample, gridCut, delta, hd]
  | succ n ih =>
    have h0 := ha (Nat.zero_le n)
    have hs := ha (Nat.le_succ n)
    by_cases h : a (n + 1) < x
    · rw [gridValue_of_top_lt ha h, min_eq_right h.le, max_eq_right (h0.trans hs)]
      exact ⟨by linarith, le_rfl⟩
    have hnext : gridValue a (n + 1) x = gridValue a n x := by
      rw [gridValue, gridSample, sum_range_succ]
      simp [gridCut, h, gridSample]
    rw [hnext, min_eq_left (le_of_not_gt h)]
    by_cases h' : a n < x
    · rw [gridValue_of_top_lt ha h', max_eq_right (h0.trans h'.le)]
      exact ⟨by linarith [hstep n, le_of_not_gt h], h'.le⟩
    · rwa [min_eq_left (le_of_not_gt h')] at ih

/-- Mesh points on the expanding interval from `-n` to `n`, at spacing `1/(n+1)`. -/
@[expose] noncomputable def siteMesh (n k : ℕ) : ℝ := -(n : ℝ) + k / (n + 1)

theorem monotone_siteMesh (n : ℕ) : Monotone (siteMesh n) :=
  fun _ _ h => add_le_add_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) _

private theorem mesh_bounds (n : ℕ) (x : ℝ) :
    max (-(n : ℝ)) (min x n) - 1 / (n + 1) ≤ gridValue (siteMesh n) (2 * n * (n + 1)) x ∧
      gridValue (siteMesh n) (2 * n * (n + 1)) x ≤ max (-(n : ℝ)) (min x n) := by
  have hs (k : ℕ) : siteMesh n (k + 1) - siteMesh n k ≤ 1 / (n + 1) := by
    simp [siteMesh, add_div]
  have ht : siteMesh n (2 * n * (n + 1)) = n := by
    simp [siteMesh, mul_div_cancel_right₀ _ (show (n : ℝ) + 1 ≠ 0 by positivity)]
    ring
  have hz : siteMesh n 0 = -(n : ℝ) := by simp [siteMesh]
  simpa only [ht, hz] using
    gridValue_bounds (monotone_siteMesh n) (by positivity) hs (2 * n * (n + 1)) x

theorem abs_gridValue_mesh (n : ℕ) (x : ℝ) :
    |gridValue (siteMesh n) (2 * n * (n + 1)) x| ≤ |x| + 1 := by
  obtain ⟨h₁, h₂⟩ := mesh_bounds n x
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hstep : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hu : max (-(n : ℝ)) (min x n) ≤ |x| :=
    max_le (by linarith [abs_nonneg x]) ((min_le_left _ _).trans (le_abs_self x))
  have hl : -|x| ≤ max (-(n : ℝ)) (min x n) :=
    le_max_of_le_right (le_min (neg_abs_le x) (by linarith [abs_nonneg x]))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A uniform quadratic bound for the squared rounded value. -/
private theorem sq_gridValue_mesh_le (n : ℕ) (x : ℝ) :
    gridValue (siteMesh n) (2 * n * (n + 1)) x ^ 2 ≤ 2 * (x ^ 2 + 1) := by
  refine (sq_le_sq.mpr ((abs_gridValue_mesh n x).trans (le_abs_self _))).trans ?_
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

open Filter Topology UniformSpace

theorem tendsto_gridValue_mesh (x : ℝ) :
    Tendsto (fun n => gridValue (siteMesh n) (2 * n * (n + 1)) x) atTop (𝓝 x) := by
  have hclip : ∀ᶠ n : ℕ in atTop, max (-(n : ℝ)) (min x n) = x := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|] with n hn
    rw [min_eq_left ((le_abs_self x).trans hn), max_eq_right (by linarith [neg_abs_le x])]
  have hlo : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
  refine hlo.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [hclip] with n hn
    simpa only [hn] using (mesh_bounds n x).1
  · filter_upwards [hclip] with n hn
    simpa only [hn] using (mesh_bounds n x).2

/-- Expand the squared difference of two square-integrable real functions. -/
theorem integral_sq_sub_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x - g x) ^ 2 ∂μ) =
      (∫ x, f x * f x ∂μ) + (∫ x, g x * g x ∂μ) - 2 * ∫ x, f x * g x ∂μ := by
  have hprod {u v : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      Integrable (fun x => u x * v x) μ := hu.integrable_mul hv
  rw [← integral_const_mul, ← integral_add (hprod hf hf) (hprod hg hg),
    ← integral_sub (f := fun x => f x * f x + g x * g x)
      ((hprod hf hf).add (hprod hg hg)) ((hprod hf hg).const_mul 2)]
  apply integral_congr_ae
  exact .of_forall fun x => by ring

/-- Rounding two square-integrable coordinates on independently refined grids
preserves their squared distance in the limit. -/
theorem tendsto_integral_sq_gridValue_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Z : Ω → ℝ}
    (hx : MemLp X 2 μ) (hz : MemLp Z 2 μ) :
    Tendsto (fun p : ℕ × ℕ => ∫ x,
      (gridValue (siteMesh p.1) (2 * p.1 * (p.1 + 1)) (X x) -
        gridValue (siteMesh p.2) (2 * p.2 * (p.2 + 1)) (Z x)) ^ 2 ∂μ)
      atTop (𝓝 (∫ x, (X x - Z x) ^ 2 ∂μ)) := by
  let g := fun n => gridValue (siteMesh n) (2 * n * (n + 1))
  have hg {F : Ω → ℝ} (hF : MemLp F 2 μ) (n) : MemLp (fun x => g n (F x)) 2 μ := by
    have h : MemLp (g n) 2 (μ.map F) := memLp_gridSample _ id measurable_id _ _ _
    exact h.comp_of_map hF.aestronglyMeasurable.aemeasurable
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => 4 * (X x ^ 2 + Z x ^ 2 + 2))
  · exact .of_forall fun p => ((hg hx p.1).sub (hg hz p.2)).integrable_sq.aestronglyMeasurable
  · exact .of_forall fun p => .of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_gridValue_mesh_le p.1 (X x), sq_gridValue_mesh_le p.2 (Z x),
        sq_nonneg (g p.1 (X x) + g p.2 (Z x))]
  · exact ((hx.integrable_sq.add hz.integrable_sq).add (integrable_const 2)).const_mul 4
  · rw [← prod_atTop_atTop_eq]
    exact .of_forall fun x => (((tendsto_gridValue_mesh (X x)).comp tendsto_fst).sub
      ((tendsto_gridValue_mesh (Z x)).comp tendsto_snd)).pow 2

namespace AdditiveSupplierValue

variable [TopologicalSpace Y] {C : SiteCone Y} (V : AdditiveSupplierValue.{u, 0} K C)

/-- Marginal tails and the positive joint cuts determine the pairing of two site grids
on a common probability space. The zero cuts account for the marginal terms. -/
theorem pairing_siteFlag_eq_integral_of_joint {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Z : Ω → ℝ} (hX : Measurable X)
    (hZ : Measurable Z) {y z : Y}
    {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b) (m n : ℕ)
    (v : ℕ →o ℝ) (w : ℕ →o ℝ)
    (hx : ∀ k < m, V.toDimCalculus.dim (PPExpr.atom (y, -a (k + 1))) =
      μ.real (X ⁻¹' Ioi (a (k + 1))))
    (hz : ∀ l < n, V.toDimCalculus.dim (PPExpr.atom (z, -b (l + 1))) =
      μ.real (Z ⁻¹' Ioi (b (l + 1))))
    (hjoint : ∀ k l, k < m → l < n →
      (siteFlag y a m v).pairDim (siteFlag z b n w) V.toDimCalculus (k + 1) (l + 1) =
        μ.real (X ⁻¹' Ioi (a (k + 1)) ∩ Z ⁻¹' Ioi (b (l + 1)))) :
    (siteFlag y a m v).pairing (siteFlag z b n w) V.toDimCalculus =
      ∫ x, gridSample a v m (X x) * gridSample b w n (Z x) ∂μ := by
  rw [integral_gridSample_mul μ X Z hX hZ, Flag.pairing]
  refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
  have hk' := mem_range.mp hk
  have hl' := mem_range.mp hl
  rw [delta_siteFlag y a hk' v, delta_siteFlag z b hl' w]
  congr 1
  cases k with
  | zero =>
    rw [Flag.pairDim_comm, Flag.pairDim_zero_right]
    cases l with
    | zero => simpa [Flag.thr, siteFlag, siteThreshold, gridCut] using V.dim_top
    | succ l =>
      rw [V.dim_siteFlag_thr z hb (by omega), hz l (by omega)]
      simp [gridCut]
  | succ k =>
    cases l with
    | zero =>
      rw [Flag.pairDim_zero_right, V.dim_siteFlag_thr y ha (by omega), hx k (by omega)]
      simp [gridCut]
    | succ l => exact hjoint k l (by omega) (by omega)

/-- A pair of finite flags on different grids at one site has the pairing of the two
scalar roundings in any realization of the site marginal. -/
theorem pairing_siteFlag_eq_integral (y : Y) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hlaw : ∀ t, V.toDimCalculus.dim (PPExpr.atom (y, -t)) = μ.real (Ioi t))
    {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b) (m n : ℕ)
    (v : ℕ →o ℝ := ⟨a, ha⟩) (w : ℕ →o ℝ := ⟨b, hb⟩) :
    (siteFlag y a m v).pairing (siteFlag y b n w) V.toDimCalculus =
      ∫ x, gridSample a v m x * gridSample b w n x ∂μ := by
  refine V.pairing_siteFlag_eq_integral_of_joint (μ := μ) measurable_id measurable_id
    ha hb m n v w (fun _ _ => hlaw _) (fun _ _ => hlaw _) ?_
  intro k l hk hl
  rw [V.pairDim_siteFlag_same_site y ha hb hk hl, hlaw, preimage_id, preimage_id, Ioi_inter_Ioi]

/-- The flag metric on two finite grids is their scalar mean squared rounding difference. -/
private theorem sqDist_siteFlag_eq_integral (y : Y) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hlaw : ∀ t, V.toDimCalculus.dim (PPExpr.atom (y, -t)) = μ.real (Ioi t))
    {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b) (m n : ℕ)
    (v : ℕ →o ℝ := ⟨a, ha⟩) (w : ℕ →o ℝ := ⟨b, hb⟩) :
    (siteFlag y a m v).sqDist (siteFlag y b n w) V.toDimCalculus =
      ∫ x, (gridSample a v m x - gridSample b w n x) ^ 2 ∂μ := by
  rw [Flag.sqDist, V.pairing_siteFlag_eq_integral y μ hlaw ha ha m m v v,
    V.pairing_siteFlag_eq_integral y μ hlaw hb hb n n w w,
    V.pairing_siteFlag_eq_integral y μ hlaw ha hb m n v w]
  have hA : MemLp (gridSample a v m) 2 μ := memLp_gridSample μ id measurable_id a v m
  have hB : MemLp (gridSample b w n) 2 μ := memLp_gridSample μ id measurable_id b w n
  exact (integral_sq_sub_eq hA hB).symm

/-- The finite flag on the `n`th expanding uniform grid, as a point of the completion. -/
@[expose] noncomputable def siteApprox (y : Y) (n : ℕ) : FlagCompletion V.toDimCalculus :=
  ((⟨siteFlag y (siteMesh n) (2 * n * (n + 1)) ⟨_, monotone_siteMesh n⟩⟩ :
    FlagSpace K (Y × ℝ) V.toDimCalculus) : FlagCompletion V.toDimCalculus)

/-- A site whose scalar marginal has a finite second moment defines a point of the flag
completion. Its finite grid approximations converge in the flag metric. -/
theorem exists_siteFlag_limit (y : Y) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hlaw : ∀ t, V.toDimCalculus.dim (PPExpr.atom (y, -t)) = μ.real (Ioi t))
    (hLp : MemLp (fun x : ℝ => x) 2 μ) :
    ∃ F : FlagCompletion V.toDimCalculus, Tendsto (V.siteApprox y) atTop (𝓝 F) := by
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  let g := fun n => gridValue (siteMesh n) (2 * n * (n + 1))
  have hconv : Tendsto (fun p : ℕ × ℕ => ∫ x, (g p.1 x - g p.2 x) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa [g] using tendsto_integral_sq_gridValue_sub hLp hLp
  have heq (p : ℕ × ℕ) : dist (V.siteApprox y p.1) (V.siteApprox y p.2) =
      √(∫ x, (g p.1 x - g p.2 x) ^ 2 ∂μ) := by
    rw [siteApprox, siteApprox, Completion.dist_eq, FlagSpace.dist_def]
    exact congrArg Real.sqrt (V.sqDist_siteFlag_eq_integral y μ hlaw
      (monotone_siteMesh p.1) (monotone_siteMesh p.2) _ _)
  simpa only [heq, Function.comp_apply, Real.sqrt_zero, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hconv

/-- The site flag in the metric completion, obtained as the limit of the expanding uniform
grids when the site has a square-integrable marginal. -/
@[expose] noncomputable def siteLimit (y : Y) : FlagCompletion V.toDimCalculus :=
  letI : Nonempty (FlagCompletion V.toDimCalculus) := ⟨FlagCompletion.base _⟩
  limUnder atTop (V.siteApprox y)

/-- The squared distance from a finite grid to the continuum site flag is precisely the scalar
mean squared rounding error. -/
theorem dist_siteLimit_sq (y : Y) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hlaw : ∀ t, V.toDimCalculus.dim (PPExpr.atom (y, -t)) = μ.real (Ioi t))
    (hLp : MemLp (fun x : ℝ => x) 2 μ) {a : ℕ → ℝ} (ha : Monotone a) (m : ℕ)
    (v : ℕ →o ℝ := ⟨a, ha⟩) :
    dist ((⟨siteFlag y a m v⟩ : FlagSpace K (Y × ℝ) V.toDimCalculus) : FlagCompletion _)
      (V.siteLimit y) ^ 2 = ∫ x, (gridSample a v m x - x) ^ 2 ∂μ := by
  let F : FlagSpace K (Y × ℝ) V.toDimCalculus := ⟨siteFlag y a m v⟩
  let g := fun n => gridValue (siteMesh n) (2 * n * (n + 1))
  have hF : MemLp (gridSample a v m) 2 μ := memLp_gridSample μ id measurable_id a v m
  have hg (n) : MemLp (g n) 2 μ :=
    memLp_gridSample μ id measurable_id _ _ _
  have hnum : Tendsto (fun n => ∫ x, (gridSample a v m x - g n x) ^ 2 ∂μ) atTop
      (𝓝 (∫ x, (gridSample a v m x - x) ^ 2 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => 4 * (x ^ 2 + 1) + 2 * gridSample a v m x ^ 2)
    · exact fun n => (hF.sub (hg n)).integrable_sq.aestronglyMeasurable
    · exact ((hLp.integrable_sq.add (integrable_const 1)).const_mul 4).add
        (hF.integrable_sq.const_mul 2)
    · exact fun n => .of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_gridValue_mesh_le n x, sq_nonneg (gridSample a v m x + g n x)]
    · exact .of_forall fun x => (tendsto_const_nhds.sub (tendsto_gridValue_mesh x)).pow 2
  have hlim : Tendsto (V.siteApprox y) atTop (𝓝 (V.siteLimit y)) :=
    tendsto_nhds_limUnder (V.exists_siteFlag_limit y μ hlaw hLp)
  apply tendsto_nhds_unique ((tendsto_const_nhds (x := (F : FlagCompletion _))).dist hlim |>.pow 2)
  refine hnum.congr fun n => ?_
  rw [siteApprox, Completion.dist_eq, FlagSpace.dist_def, Real.sq_sqrt (Flag.sqDist_nonneg _ _)]
  exact (V.sqDist_siteFlag_eq_integral y μ hlaw ha (monotone_siteMesh n) _ _ v).symm

/-- At the cone tip the grid flags converge to the zero flag, including the case where zero
is itself a grid point and the strict threshold at zero has dimension zero. -/
private theorem tendsto_siteApprox_tip :
    Tendsto (V.siteApprox C.tip) atTop (𝓝 (FlagCompletion.base V.toDimCalculus)) := by
  let μ : Measure ℝ := Measure.dirac 0
  have hlaw (t : ℝ) : V.toDimCalculus.dim (PPExpr.atom (C.tip, -t)) = μ.real (Ioi t) := by
    rw [V.dim_atom_tip]
    by_cases ht : t < 0 <;> simp [μ, Measure.real, Measure.dirac_apply' _ measurableSet_Ioi, ht]
  have hd (n : ℕ) : dist (V.siteApprox C.tip n) (FlagCompletion.base V.toDimCalculus) =
      |gridValue (siteMesh n) (2 * n * (n + 1)) 0| := by
    rw [← Real.sqrt_sq dist_nonneg]
    rw [siteApprox, FlagCompletion.dist_coe_base_sq, Flag.sqDist_zeroFlag]
    change √((siteFlag C.tip _ _ ⟨_, monotone_siteMesh n⟩).pairing
      (siteFlag C.tip _ _ ⟨_, monotone_siteMesh n⟩) V.toDimCalculus) = _
    rw [V.pairing_siteFlag_eq_integral C.tip μ hlaw (monotone_siteMesh n) (monotone_siteMesh n)]
    simp [μ, ← sq, Real.sqrt_sq_eq_abs]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [hd, abs_zero] using (tendsto_gridValue_mesh 0).abs

theorem siteLimit_tip : V.siteLimit C.tip = FlagCompletion.base V.toDimCalculus :=
  V.tendsto_siteApprox_tip.limUnder_eq

end AdditiveSupplierValue

end Cslib.SubspaceExpr
