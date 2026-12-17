/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.PiLinear
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance

/-!
# The diagonal rate of points in a ball, from the patch formula

[OpenAI, Lemma 2.2][OpenAI2026HamiltonianPermanent] bounds the diagonal rate `δ(A)` of `n ≥ 2`
sites in a ball of radius `r` of a geodesic metric space `Y`, placed at coordinate zero of
`Y × ℓ₂` with spectral prices, by `√(2π) r n φ(Φ⁻¹(1 - 1/n)) = O(r √(log n))`. This file
formalizes a step of that lemma, not the lemma itself. For any function `δ` on the finite sets of
`Y × E` with three properties, collected in `Cslib.DiagonalRate.Axioms`, it proves the explicit
order bound `δ(A) ≤ r (2 √(π log n) + 1)` for `n ≥ 1` sites
(`Cslib.DiagonalRate.Axioms.le_of_dist_le`). The properties, on nonempty sets, are monotonicity,
submodularity on intersecting sets, and the *patch formula*: `δ` is the mean width
`√(2π) 𝔼 max_{v ∈ V} ⟨v, G⟩` (`Cslib.DiagonalRate.meanWidth`) on every isometric copy of a finite
subset `V` of a convex Euclidean set. The paper takes submodularity from
[OpenAI2026EuclideanSpectrum, Proposition 5.2] and derives the patch formula from that paper's
flat law in the first half of its proof. For the diagonal rate of a spectral space,
monotonicity (`Cslib.PartyTensor.SpectralSpace.delta_mono`) is proved over every field. Over an
infinite field, a step of that proposition gives submodularity
(`Cslib.PartyTensor.SpectralSpace.delta_submod_of_infinite`), and
`Cslib.PartyTensor.SpectralSpace.diagonalAxioms_of_patch` reduces `Axioms` to the patch formula.
The patch formula, submodularity over a finite field and the sharper constant remain open in
[#8623](https://github.com/cslib-community/cslib-frontier/issues/8623).

The proof is the second half of the paper's. A base set `F` at the centre `o` gives
`δ(A) ≤ δ(F) + ∑_{a ∈ A} (δ(F ∪ {a}) - δ(F))` by monotonicity and submodularity. Here `F` is the
set of vertices of a cube `{-c, c}^j` in `j` Euclidean directions, where the paper takes a finite
net of a ball and lets its mesh go to zero; on either, the Gaussian maximum concentrates as
`j → ∞`. For each site `a`, the product of the geodesic `[o, a]` with the `j` directions is a
convex Euclidean patch containing `F` and `a`, on which the patch formula gives
`δ(F) = √(2π) c j 𝔼|G|` and the increment `√(2π) 𝔼 (d(o, a) G₀ - c ∑ |G_i|)₊`. With
`c = r t / (j 𝔼|G|)` the cube term `c ∑ |G_i|` has mean `r t` and mean deviation at most
`r t / (𝔼|G| √j)`, so `δ(A) ≤ √(2π) r (t + n 𝔼 (G - t)₊) + O(1/√j)`. Letting `j → ∞` and taking
`t = √(2 log n)`, where `n 𝔼 (G - t)₊ ≤ n φ(t) = 1/√(2π)`, gives the bound.

The ambient space is `Y × E` with the `ℓ²` product metric, for any real normed space `E` that
contains linear isometric copies of every `ℝ^k` (such as `ℓ₂`), and `Y` is geodesic in the sense
that any two points are joined by a unit-speed path.

## Main definitions

* `Cslib.DiagonalRate.meanWidth`: the mean width of a finite subset of `ℝ^k`.
* `Cslib.DiagonalRate.Axioms`: monotonicity, submodularity and the patch formula.

## Main results

* `Cslib.DiagonalRate.Axioms.le_of_dist_le`: `δ(A) ≤ r (2 √(π log n) + 1)`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 2.2][OpenAI2026HamiltonianPermanent]
* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*][OpenAI2026EuclideanSpectrum]
-/

public section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped RealInnerProductSpace

namespace Cslib.DiagonalRate

/-- The *mean width* of a finite set `V` of a Euclidean space, `√(2π) 𝔼 max_{v ∈ V} ⟨v, G⟩` for a
standard Gaussian vector `G` (`0` for the empty set). With this normalization a segment has mean
width its length. -/
@[expose] noncomputable def meanWidth {k : ℕ} (V : Finset (EuclideanSpace ℝ (Fin k))) : ℝ :=
  if h : V.Nonempty then
    √(2 * π) * ∫ x, V.sup' h (fun v => ⟪v, x⟫) ∂stdGaussian (EuclideanSpace ℝ (Fin k))
  else 0

/-- The properties of the *diagonal rate* `δ` that the second half of the proof of
[OpenAI, Lemma 2.2][OpenAI2026HamiltonianPermanent] uses, on nonempty sets, where the paper
defines `δ`: it is monotone; it is submodular on intersecting sets
[OpenAI2026EuclideanSpectrum, Proposition 5.2]; and on every isometric copy of a finite subset of
a convex Euclidean set it is the mean width (the paper's patch formula, which its proof derives
from the flat law of [OpenAI2026EuclideanSpectrum]). These are hypotheses here. For the diagonal
rate of a spectral space, monotonicity is proved over every field and submodularity over an
infinite field (`Cslib.PartyTensor.SpectralSpace.diagonalAxioms_of_patch`); the patch formula and
submodularity over a finite field remain open under #8623. -/
structure Axioms {X : Type*} [PseudoMetricSpace X] [DecidableEq X] (δ : Finset X → ℝ) : Prop where
  mono : ∀ ⦃S T : Finset X⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T
  submod : ∀ ⦃S T : Finset X⦄, (S ∩ T).Nonempty → δ (S ∪ T) + δ (S ∩ T) ≤ δ S + δ T
  patch : ∀ (k : ℕ) (C : Set (EuclideanSpace ℝ (Fin k))), Convex ℝ C →
    ∀ e : EuclideanSpace ℝ (Fin k) → X, (∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) →
      ∀ V : Finset (EuclideanSpace ℝ (Fin k)), V.Nonempty → ↑V ⊆ C →
        δ (V.image e) = meanWidth V

variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X] {δ : Finset X → ℝ}

/-- Adding points one at a time: by submodularity, adding `A` to a nonempty `F` costs at most the
sum of the costs of adding each point of `A` to `F` alone. -/
private theorem Axioms.le_add_sum (hδ : Axioms δ) {F : Finset X} (hF : F.Nonempty)
    (A : Finset X) : δ (F ∪ A) ≤ δ F + ∑ a ∈ A, (δ (insert a F) - δ F) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    have hS : F ⊆ (F ∪ A) ∩ insert a F := subset_inter subset_union_left (subset_insert _ _)
    have h := hδ.submod (hF.mono hS)
    rw [show (F ∪ A) ∪ insert a F = F ∪ insert a A by ext; simp] at h
    rw [sum_insert ha]
    linarith [hδ.mono hF hS]

/-! ### Gaussian integrals in coordinates -/

/-- `k` independent standard Gaussians. -/
private noncomputable abbrev gaussPi (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- The mean width in coordinates: `√(2π) 𝔼 max_{v ∈ V} ∑ g_i v_i` for independent standard
Gaussians `g_i`. -/
private theorem meanWidth_eq {k : ℕ} {V : Finset (EuclideanSpace ℝ (Fin k))} (hV : V.Nonempty) :
    meanWidth V = √(2 * π) * ∫ g, V.sup' hV (fun v => ∑ i, g i * v i) ∂gaussPi k := by
  rw [meanWidth, dite_eq_left hV, ← (measurePreserving_toLp_pi_gaussianReal (Fin k)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding]
  simp [PiLp.inner_apply, mul_comm]

/-- The largest of finitely many linear forms is integrable. -/
private theorem integrable_sup' {k : ℕ} {V : Finset (EuclideanSpace ℝ (Fin k))}
    (hV : V.Nonempty) : Integrable (fun g => V.sup' hV fun v => ∑ i, g i * v i) (gaussPi k) := by
  have h := sup'_induction hV (fun v g => ∑ i, g i * v i)
    (p := fun f => Integrable f (gaussPi k)) (fun f hf f' hf' => hf.sup hf') fun v _ => by
      simpa [dotProduct, mul_comm] using integrable_dotProduct_pi_gaussianReal 0 1 v.ofLp
  convert h using 1
  funext g
  rw [Finset.sup'_apply]

/-- Integrating a function of the last `j` of `j + 1` Gaussian coordinates. -/
private theorem integral_tail {j : ℕ} {F : (Fin j → ℝ) → ℝ}
    (hF : AEStronglyMeasurable F (gaussPi j)) :
    ∫ g, F (fun i => g i.succ) ∂gaussPi (j + 1) = ∫ h, F h ∂gaussPi j := by
  have hmp : MeasurePreserving (fun g : Fin (j + 1) → ℝ => fun i => g i.succ)
      (gaussPi (j + 1)) (gaussPi j) :=
    (measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussPi j)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => gaussianReal 0 1) 0)
  rw [← hmp.map_eq] at hF
  rw [← integral_map hmp.aemeasurable hF, hmp.map_eq]

private theorem memLp_abs_gaussianReal : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).abs

/-- The mean of `∑ |g_i|` is `j 𝔼|G|`. -/
private theorem integral_sum_abs (j : ℕ) :
    ∫ g, ∑ i, |g i| ∂gaussPi j = j * ∫ x, |x| ∂gaussianReal 0 1 := by
  rw [integral_finsetSum _ fun i _ => integrable_comp_eval (μ := fun _ : Fin j => gaussianReal 0 1)
    (i := i) (memLp_abs_gaussianReal.integrable one_le_two)]
  simp_rw [integral_comp_eval (μ := fun _ : Fin j => gaussianReal 0 1)
    continuous_abs.aestronglyMeasurable]
  simp

/-- **Concentration of `∑ |g_i|`**: its mean absolute deviation from its mean `j 𝔼|G|` is at most
its standard deviation, at most `√j`. -/
private theorem integral_abs_sum_abs_sub_le (j : ℕ) :
    ∫ g, |∑ i, |g i| - j * ∫ x, |x| ∂gaussianReal 0 1| ∂gaussPi j ≤ √j := by
  set S : (Fin j → ℝ) → ℝ := fun g => ∑ i, |g i|
  have hS : MemLp S 2 (gaussPi j) := by
    simpa [S] using memLp_finsetSum (μ := gaussPi j) univ (f := fun i (g : Fin j → ℝ) => |g i|)
      fun i _ => memLp_abs_gaussianReal.comp_measurePreserving (measurePreserving_eval _ i)
  have hvar : variance S (gaussPi j) ≤ j := by
    have h := variance_sum_pi (μ := fun _ : Fin j => gaussianReal 0 1) (X := fun _ x => |x|)
      fun _ => memLp_abs_gaussianReal
    rw [show (∑ i : Fin j, fun g : Fin j → ℝ => |g i|) = S by funext g; simp [S]] at h
    have h1 : variance (fun x : ℝ => |x|) (gaussianReal 0 1) ≤ 1 :=
      (variance_le_expectation_sq continuous_abs.aestronglyMeasurable).trans
        (by simp [sq_abs, integral_sq_gaussianReal])
    rw [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_of_le_one_right (Nat.cast_nonneg j) h1
  set Z : (Fin j → ℝ) → ℝ := fun g => |S g - j * ∫ x, |x| ∂gaussianReal 0 1|
  have hZ : MemLp Z 2 (gaussPi j) := (hS.sub (memLp_const _)).abs
  have hZsq : ∫ g, Z g ^ 2 ∂gaussPi j = variance S (gaussPi j) := by
    rw [variance_eq_integral hS.aestronglyMeasurable.aemeasurable, integral_sum_abs]
    simp [Z, S, sq_abs]
  have hnn := variance_nonneg Z (gaussPi j)
  rw [variance_eq_sub hZ,
    show ∫ g, (Z ^ 2) g ∂gaussPi j = ∫ g, Z g ^ 2 ∂gaussPi j from rfl, hZsq] at hnn
  exact le_sqrt_of_sq_le (by linarith)

/-! ### The cube and the apex -/

/-- The vertices of the cube `{-c, c}^j`. -/
private noncomputable def cube (j : ℕ) (c : ℝ) : Finset (EuclideanSpace ℝ (Fin j)) :=
  univ.image fun b : Fin j → Bool => WithLp.toLp 2 fun i => if b i then c else -c

private theorem cube_nonempty (j : ℕ) (c : ℝ) : (cube j c).Nonempty := univ_nonempty.image _

/-- The largest inner product with the cube `{-c, c}^j` is `c ∑ |g_i|`. -/
private theorem sup'_cube {j : ℕ} {c : ℝ} (hc : 0 ≤ c) (g : Fin j → ℝ) :
    (cube j c).sup' (cube_nonempty j c) (fun v => ∑ i, g i * v i) = c * ∑ i, |g i| := by
  rw [mul_sum]
  refine le_antisymm (sup'_le _ _ fun v hv => ?_) ?_
  · obtain ⟨b, -, rfl⟩ := mem_image.1 hv
    refine sum_le_sum fun i _ => (le_abs_self _).trans_eq ?_
    by_cases h : b i <;> simp [h, abs_mul, abs_of_nonneg hc, mul_comm]
  · have hb : (WithLp.toLp 2 fun i => if decide (0 ≤ g i) then c else -c) ∈ cube j c :=
      mem_image_of_mem _ (mem_univ _)
    refine (sum_congr rfl fun i _ => ?_).trans_le
      (le_sup' (fun v : EuclideanSpace ℝ (Fin j) => ∑ i, g i * v i) hb)
    by_cases h : 0 ≤ g i
    · simp [h, abs_of_nonneg h, mul_comm]
    · simp [h, abs_of_neg (not_le.1 h), mul_comm]

/-- The last `j` coordinates of a point of `ℝ^{j+1}`. -/
private noncomputable def tail {j : ℕ} (x : EuclideanSpace ℝ (Fin (j + 1))) :
    EuclideanSpace ℝ (Fin j) :=
  WithLp.toLp 2 fun i => x i.succ

/-- A point of `ℝ^j`, placed in the hyperplane `x₀ = 0` of `ℝ^{j+1}`. -/
private noncomputable def lift {j : ℕ} (w : EuclideanSpace ℝ (Fin j)) :
    EuclideanSpace ℝ (Fin (j + 1)) :=
  WithLp.toLp 2 (Fin.cons 0 w.ofLp)

/-- The point at height `d` on the first axis of `ℝ^{j+1}`. -/
private noncomputable def apex (j : ℕ) (d : ℝ) : EuclideanSpace ℝ (Fin (j + 1)) :=
  WithLp.toLp 2 (Fin.cons d 0)

private theorem sup'_image_lift_cube {j : ℕ} {c : ℝ} (hc : 0 ≤ c) (g : Fin (j + 1) → ℝ) :
    ((cube j c).image lift).sup' ((cube_nonempty j c).image _) (fun v => ∑ i, g i * v i) =
      c * ∑ i, |g (Fin.succ i)| := by
  rw [sup'_image, ← sup'_cube hc]
  simp [lift, Fin.sum_univ_succ]

/-- **The width of the base patch**: the lifted cube has mean width `√(2π) c j 𝔼|G|`. -/
private theorem meanWidth_image_lift_cube {j : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    meanWidth ((cube j c).image lift) = √(2 * π) * (c * (j * ∫ x, |x| ∂gaussianReal 0 1)) := by
  rw [meanWidth_eq ((cube_nonempty j c).image _)]
  simp_rw [sup'_image_lift_cube hc]
  rw [integral_const_mul, integral_tail (F := fun h => ∑ i, |h i|)
    (by fun_prop : Continuous fun h : Fin j → ℝ => ∑ i, |h i|).aestronglyMeasurable,
    integral_sum_abs]

/-- **The width added by the apex**: adding the point at height `d` adds
`√(2π) 𝔼 (d G₀ - c ∑ |G_i|)₊`. -/
private theorem meanWidth_insert_apex_sub {j : ℕ} {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    meanWidth (insert (apex j d) ((cube j c).image lift)) - meanWidth ((cube j c).image lift) =
      √(2 * π) * ∫ g, max (g 0 * d - c * ∑ i, |g (Fin.succ i)|) 0 ∂gaussPi (j + 1) := by
  have hne : ((cube j c).image lift).Nonempty := (cube_nonempty j c).image _
  rw [meanWidth_eq (insert_nonempty _ _), meanWidth_eq hne, ← mul_sub,
    ← integral_sub (integrable_sup' _) (integrable_sup' hne)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have happ : ∑ i, g i * apex j d i = g 0 * d := by simp [apex, Fin.sum_univ_succ]
  dsimp only
  rw [sup'_insert (H := hne), sup'_image_lift_cube hc, happ, ← max_sub_sub_right, sub_self]

/-- The pointwise comparison behind the apex estimate. -/
private theorem max_mul_sub_le {x d r t S : ℝ} (hd : 0 ≤ d) (hdr : d ≤ r) (hS : 0 ≤ S) :
    max (x * d - S) 0 ≤ r * max (x - t) 0 + |S - r * t| := by
  have h0 : 0 ≤ r * max (x - t) 0 := mul_nonneg (hd.trans hdr) (le_max_right _ _)
  have h1 : r * (x - t) ≤ r * max (x - t) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (hd.trans hdr)
  refine max_le ?_ (add_nonneg h0 (abs_nonneg _))
  rcases le_total x 0 with hx | hx
  · nlinarith [mul_nonneg (neg_nonneg.2 hx) hd, abs_nonneg (S - r * t)]
  · nlinarith [mul_le_mul_of_nonneg_left hdr hx, neg_abs_le (S - r * t)]

/-- **The apex estimate**: for `0 ≤ d ≤ r`, the added width is at most the Gaussian excess over
`t` at scale `r`, plus the mean deviation of `c ∑ |G_i|` from `r t`. -/
private theorem integral_max_le {j : ℕ} {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hdr : d ≤ r)
    (t : ℝ) : ∫ g, max (g 0 * d - c * ∑ i, |g (Fin.succ i)|) 0 ∂gaussPi (j + 1) ≤
      r * ∫ x, max (x - t) 0 ∂gaussianReal 0 1 + ∫ h, |c * ∑ i, |h i| - r * t| ∂gaussPi j := by
  have hP : Integrable (fun x : ℝ => max (x - t) 0) (gaussianReal 0 1) :=
    (((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const t)).pos_part
  have h1 : Integrable (fun g : Fin (j + 1) → ℝ => r * max (g 0 - t) 0) (gaussPi (j + 1)) :=
    (integrable_comp_eval (μ := fun _ : Fin (j + 1) => gaussianReal 0 1) (i := 0) hP).const_mul r
  have h2 : Integrable (fun g : Fin (j + 1) → ℝ => |c * ∑ i, |g (Fin.succ i)| - r * t|)
      (gaussPi (j + 1)) :=
    (((integrable_finsetSum _ fun i _ => integrable_comp_eval
      (μ := fun _ : Fin (j + 1) => gaussianReal 0 1) (i := i.succ)
      (memLp_abs_gaussianReal.integrable one_le_two)).const_mul c).sub (integrable_const _)).abs
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_right _ _) (h1.add h2)
    (ae_of_all _ fun g => max_mul_sub_le hd hdr (by positivity))).trans_eq ?_
  rw [integral_add' h1 h2, integral_const_mul,
    integral_comp_eval (μ := fun _ : Fin (j + 1) => gaussianReal 0 1) (i := 0)
      (f := fun x => max (x - t) 0) hP.aestronglyMeasurable,
    integral_tail (F := fun h => |c * ∑ i, |h i| - r * t|)
      (by fun_prop : Continuous fun h : Fin j → ℝ => |c * ∑ i, |h i| - r * t|).aestronglyMeasurable]

/-- **Concentration of the cube term**: with `c = r t / (j 𝔼|G|)`, the mean deviation of
`c ∑ |G_i|` from `r t` is at most `r t / (𝔼|G| √j)`. -/
private theorem integral_abs_sub_le {j : ℕ} (hj : 1 ≤ j) {r t : ℝ} (hrt : 0 ≤ r * t) :
    ∫ h, |r * t / (j * ∫ x, |x| ∂gaussianReal 0 1) * ∑ i, |h i| - r * t| ∂gaussPi j ≤
      r * t / ((∫ x, |x| ∂gaussianReal 0 1) * √j) := by
  have hm : 0 < ∫ x, |x| ∂gaussianReal 0 1 := by rw [integral_abs_gaussianReal]; positivity
  set m := ∫ x, |x| ∂gaussianReal 0 1
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  set c := r * t / (j * m)
  have hc : 0 ≤ c := by positivity
  have hfun : (fun h : Fin j → ℝ => |c * ∑ i, |h i| - r * t|) =
      fun h => c * |∑ i, |h i| - j * m| := by
    funext h
    rw [show r * t = c * (j * m) by simp only [c]; field_simp, ← mul_sub, abs_mul,
      abs_of_nonneg hc]
  rw [hfun, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (integral_abs_sum_abs_sub_le j) hc).trans_eq ?_
  have hsj := mul_self_sqrt hj'.le
  have : 0 < √(j : ℝ) := sqrt_pos.2 hj'
  simp only [c]
  field_simp
  linear_combination (r * t) * hsj

/-! ### The patches in `Y × E` -/

variable {Y E : Type*} [MetricSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The `ℓ²` distance of two points of `Y × E`. -/
private theorem dist_toLp (y y' : Y) (u u' : E) :
    dist (WithLp.toLp 2 (y, u)) (WithLp.toLp 2 (y', u')) = √(dist y y' ^ 2 + dist u u' ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  simp only [ENNReal.toReal_ofNat, rpow_two, sqrt_eq_rpow, one_div]
  rfl

/-- **The two patches of a point**: with a geodesic `γ` from `o` to `a` and Euclidean directions
`L`, the base set (the cube at `o`) and the base set with `(a, 0)` added are isometric copies of
the lifted cube and of the lifted cube with an apex at height `dist o a`, in the convex set
`[0, dist o a] × ℝ^j`. -/
private theorem Axioms.patch_eq [DecidableEq (WithLp 2 (Y × E))]
    {δ : Finset (WithLp 2 (Y × E)) → ℝ} (hδ : Axioms δ) {j : ℕ}
    (L : EuclideanSpace ℝ (Fin j) →ₗᵢ[ℝ] E) (c : ℝ) {o a : Y} {γ : ℝ → Y} (hγo : γ 0 = o)
    (hγa : γ (dist o a) = a)
    (hγ : ∀ s ∈ Icc 0 (dist o a), ∀ s' ∈ Icc 0 (dist o a), dist (γ s) (γ s') = |s - s'|) :
    δ ((cube j c).image fun w => WithLp.toLp 2 (o, L w)) = meanWidth ((cube j c).image lift) ∧
      δ (insert (WithLp.toLp 2 (a, 0)) ((cube j c).image fun w => WithLp.toLp 2 (o, L w))) =
        meanWidth (insert (apex j (dist o a)) ((cube j c).image lift)) := by
  set C := {x : EuclideanSpace ℝ (Fin (j + 1)) | x 0 ∈ Icc 0 (dist o a)}
  have hC : Convex ℝ C :=
    (convex_Icc 0 (dist o a)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap
  set e : EuclideanSpace ℝ (Fin (j + 1)) → WithLp 2 (Y × E) :=
    fun x => WithLp.toLp 2 (γ (x 0), L (tail x))
  have hiso : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y := fun x hx y hy => by
    simp only [e, dist_toLp, hγ _ hx _ hy, L.dist_map]
    rw [EuclideanSpace.dist_eq x y, Fin.sum_univ_succ, EuclideanSpace.dist_eq,
      sq_sqrt (by positivity)]
    simp [Real.dist_eq, sq_abs, tail]
  have hF : ((cube j c).image lift).image e = (cube j c).image fun w => WithLp.toLp 2 (o, L w) := by
    rw [Finset.image_image]
    congr 1 with w
    simp [e, lift, tail, hγo]
  have hsub : (↑((cube j c).image lift) : Set _) ⊆ C := by
    simp [C, Set.subset_def, lift]
  refine ⟨hF ▸ hδ.patch _ C hC e hiso _ ((cube_nonempty j c).image _) hsub, ?_⟩
  have hapex : WithLp.toLp 2 (a, (0 : E)) = e (apex j (dist o a)) := by
    simp [e, apex, tail, hγa, ← Pi.zero_def]
  rw [← hF, hapex, ← image_insert]
  refine hδ.patch _ C hC e hiso _ (insert_nonempty _ _) ?_
  rw [coe_insert]
  exact Set.insert_subset (by simp [C, apex]) hsub

/-- At `t = √(2 log n)`, `n 𝔼 (G - t)₊ ≤ n φ(t) = 1/√(2π)`. -/
private theorem mul_integral_max_sub_le {n : ℕ} (hn : 1 ≤ n) :
    n * ∫ x, max (x - √(2 * log n)) 0 ∂gaussianReal 0 1 ≤ (√(2 * π))⁻¹ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP := mul_nonneg (sqrt_nonneg (2 * log (n : ℝ)))
    (measureReal_nonneg (μ := gaussianReal 0 1) (s := Ioi (√(2 * log n))))
  rw [integral_max_sub_gaussianReal, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [sq_sqrt (by positivity [log_nonneg hn']), show -(2 * log (n : ℝ)) / 2 = -log n by ring,
    exp_neg, exp_log (by linarith)]
  have : (n : ℝ) * ((√(2 * π))⁻¹ * (n : ℝ)⁻¹) = (√(2 * π))⁻¹ := by field_simp
  nlinarith

/-- **[OpenAI, Lemma 2.2] at a fixed dimension**: `j` Euclidean directions give the bound up to an
error `n √(2π) r t / (𝔼|G| √j)`. -/
private theorem Axioms.le_of_dim [DecidableEq (WithLp 2 (Y × E))]
    {δ : Finset (WithLp 2 (Y × E)) → ℝ} (hδ : Axioms δ) {j : ℕ} (hj : 1 ≤ j)
    (L : EuclideanSpace ℝ (Fin j) →ₗᵢ[ℝ] E)
    (hY : ∀ a b : Y, ∃ γ : ℝ → Y, γ 0 = a ∧ γ (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ s' ∈ Icc 0 (dist a b), dist (γ s) (γ s') = |s - s'|)
    {o : Y} {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) {A : Finset Y} (hA0 : A.Nonempty)
    (hA : ∀ a ∈ A, dist o a ≤ r) :
    δ (A.image fun a => WithLp.toLp 2 (a, (0 : E))) ≤
      √(2 * π) * (r * t + #A * (r * ∫ x, max (x - t) 0 ∂gaussianReal 0 1)) +
        #A * √(2 * π) * r * t / (∫ x, |x| ∂gaussianReal 0 1) / √j := by
  have hm : 0 < ∫ x, |x| ∂gaussianReal 0 1 := by rw [integral_abs_gaussianReal]; positivity
  set m := ∫ x, |x| ∂gaussianReal 0 1
  set P := ∫ x, max (x - t) 0 ∂gaussianReal 0 1
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  set c := r * t / (j * m)
  have hc : 0 ≤ c := by positivity
  set F := (cube j c).image fun w => WithLp.toLp 2 (o, L w)
  have hF : F.Nonempty := (cube_nonempty j c).image _
  have hF0 : δ F = √(2 * π) * (r * t) := by
    obtain ⟨γ, hγo, hγa, hγ⟩ := hY o o
    rw [(hδ.patch_eq L c hγo hγa hγ).1, meanWidth_image_lift_cube hc]
    simp only [c]
    field_simp
    rfl
  have hstep : ∀ a ∈ A, δ (insert (WithLp.toLp 2 (a, 0)) F) - δ F ≤
      √(2 * π) * (r * P + r * t / (m * √j)) := by
    intro a ha
    obtain ⟨γ, hγo, hγa, hγ⟩ := hY o a
    obtain ⟨h1, h2⟩ := hδ.patch_eq L c hγo hγa hγ
    rw [h1, h2, meanWidth_insert_apex_sub hc]
    gcongr
    exact (integral_max_le hc dist_nonneg (hA a ha) t).trans
      (add_le_add le_rfl (integral_abs_sub_le hj (mul_nonneg hr ht)))
  calc δ (A.image fun a => WithLp.toLp 2 (a, (0 : E)))
      ≤ δ (F ∪ A.image fun a => WithLp.toLp 2 (a, (0 : E))) :=
        hδ.mono (hA0.image _) subset_union_right
    _ ≤ δ F + ∑ a' ∈ A.image (fun a => WithLp.toLp 2 (a, (0 : E))), (δ (insert a' F) - δ F) :=
        hδ.le_add_sum hF _
    _ ≤ δ F + ∑ a ∈ A, (δ (insert (WithLp.toLp 2 (a, 0)) F) - δ F) :=
        add_le_add le_rfl (sum_image_le_of_nonneg fun _ _ =>
          sub_nonneg.2 (hδ.mono hF (subset_insert _ _)))
    _ ≤ δ F + ∑ _a ∈ A, √(2 * π) * (r * P + r * t / (m * √j)) :=
        add_le_add le_rfl (sum_le_sum hstep)
    _ = _ := by
      rw [hF0, sum_const, nsmul_eq_mul]
      ring

/-- **A step of [OpenAI, Lemma 2.2][OpenAI2026HamiltonianPermanent], conditional on the patch
formula and submodularity; not the lemma itself.** For any `δ` on the finite sets of `Y × E`
satisfying `Cslib.DiagonalRate.Axioms`, where `Y` is a geodesic metric space and the real normed
space `E` contains linear isometric copies of every `ℝ^k`, `n ≥ 1` points of `Y` within distance
`r` of `o`, placed at coordinate zero of `E`, have `δ(A) ≤ r (2 √(π log n) + 1)`. The paper proves
the patch formula for the diagonal rate of spectral prices and takes submodularity from
[OpenAI2026EuclideanSpectrum, Proposition 5.2]. Monotonicity of that rate is proved over every
field and submodularity over an infinite field
(`Cslib.PartyTensor.SpectralSpace.diagonalAxioms_of_patch`), but the patch formula is not, so this
does not yet bound the diagonal rate of spectral prices. The paper's sharper constant
`√(2π) n φ(Φ⁻¹(1 - 1/n))` is not formalized (#8623). -/
theorem Axioms.le_of_dist_le [DecidableEq (WithLp 2 (Y × E))] {δ : Finset (WithLp 2 (Y × E)) → ℝ}
    (hδ : Axioms δ) (hE : ∀ k, Nonempty (EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E))
    (hY : ∀ a b : Y, ∃ γ : ℝ → Y, γ 0 = a ∧ γ (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ s' ∈ Icc 0 (dist a b), dist (γ s) (γ s') = |s - s'|)
    {o : Y} {r : ℝ} {A : Finset Y} (hA : ∀ a ∈ A, dist o a ≤ r) (hn : 1 ≤ #A) :
    δ (A.image fun a => WithLp.toLp 2 (a, (0 : E))) ≤ r * (2 * √(π * log #A) + 1) := by
  obtain ⟨a₀, ha₀⟩ := card_pos.1 hn
  have hr : 0 ≤ r := dist_nonneg.trans (hA a₀ ha₀)
  set t := √(2 * log #A)
  set P := ∫ x, max (x - t) 0 ∂gaussianReal 0 1
  set K := #A * √(2 * π) * r * t / ∫ x, |x| ∂gaussianReal 0 1
  have hlim : Filter.Tendsto (fun j : ℕ => √(2 * π) * (r * t + #A * (r * P)) + K / √j)
      Filter.atTop (nhds (√(2 * π) * (r * t + #A * (r * P)) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hle := ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun j hj =>
    hδ.le_of_dim hj (hE j).some hY hr (sqrt_nonneg _) ⟨a₀, ha₀⟩ hA⟩)
  have h2π : 0 < √(2 * π) := by positivity
  have hsq : √(2 * π) * t = 2 * √(π * log #A) := by
    rw [← sqrt_mul (by positivity), show 2 * π * (2 * log #A) = 2 ^ 2 * (π * log #A) by ring,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  calc δ (A.image fun a => WithLp.toLp 2 (a, (0 : E)))
      ≤ √(2 * π) * r * (t + #A * P) := by rw [add_zero] at hle; linarith
    _ ≤ √(2 * π) * r * (t + (√(2 * π))⁻¹) := by gcongr; exact mul_integral_max_sub_le hn
    _ = r * (2 * √(π * log #A) + 1) := by
      rw [← hsq]
      linear_combination r * mul_inv_cancel₀ h2π.ne'

end Cslib.DiagonalRate
