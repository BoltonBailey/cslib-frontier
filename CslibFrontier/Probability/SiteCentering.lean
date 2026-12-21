/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SitePairPrice
public import CslibFrontier.Probability.LogisticGrid
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import Mathlib.LinearAlgebra.Vandermonde
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogisticBias
import CslibFrontier.Probability.SiteDistance
import CslibFrontier.Probability.FlagCone
import CslibFrontier.Probability.ExteriorStar
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Vandermonde

/-!
# Centered indicators at midpoint biases

For the midpoint bias grid, the pairing with the average centered indicator at a site is
the pairing with a finite rounding of its continuum flag, divided by twice the window
radius. The flag metric and the logistic truncation estimate control the error in this
pairing [OpenAI2026HamiltonianPermanent, Section 10.3].

## Main result

* `AdditiveSupplierValue.exists_vandermonde_deficit_le_of_site_prices` combines barycentric
  centering with the midpoint error bound to control the Vandermonde deficit.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Equation (10.3)][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Cslib.Order MeasureTheory UniformSpace
open scoped BigOperators

namespace Cslib.SubspaceExpr

variable {K J : Type} [Field K]

private noncomputable def layerPair (D : DimCalculus K J) (H : PPExpr K J Unit) (Q : Flag K J) :
    ℝ := ∑ l ∈ range Q.n, delta Q.lev l * D.dim (H.inf (Q.thr l))

private theorem pairing_layers (D : DimCalculus K J) (F Q : Flag K J) :
    F.pairing Q D = ∑ k ∈ range F.n, delta F.lev k * layerPair D (F.thr k) Q := by
  unfold Flag.pairing layerPair
  simp only [Finset.mul_sum, Flag.pairDim, mul_assoc]

private theorem pairing_indicator (D : DimCalculus K J) (Q : Flag K J) (H : PPExpr K J Unit)
    (c : ℝ) : (Flag.indFlag H c).pairing Q D =
      -c * layerPair D PPExpr.top Q + layerPair D H Q := by
  rw [pairing_layers]
  change (∑ k ∈ range 2, _) = _
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  change ((0 : ℕ) - c) * layerPair D PPExpr.top Q +
    (((1 : ℕ) - c) - ((0 : ℕ) - c)) * layerPair D H Q = _
  push_cast
  ring

private theorem expect_pair_coe_eq (D : DimCalculus K J) {q : ℕ} (X : Fin q → Flag K J)
    (F : Flag K J) (r : ℝ) (h : ∀ T : Flag K J, (𝔼 j, (X j).pairing T D) = F.pairing T D / r)
    (Q : FlagCompletion D) :
    (𝔼 j, FlagCompletion.pair D Q ((⟨X j⟩ : FlagSpace K J D) : FlagCompletion D)) =
      FlagCompletion.pair D Q ((⟨F⟩ : FlagSpace K J D) : FlagCompletion D) / r := by
  have hcont (P : FlagCompletion D) : Continuous (fun Z : FlagCompletion D =>
      FlagCompletion.pair D Z P) := by
    have h : Continuous (fun Z : FlagCompletion D => (Z, P)) :=
      continuous_id.prodMk continuous_const
    exact (FlagCompletion.continuous_pair (D := D)).comp' (f := fun Z => (Z, P)) h
  induction Q using Completion.induction_on with
  | hp =>
    apply isClosed_eq
    · simp only [Fintype.expect_eq_sum_div_card]
      exact (continuous_finsetSum _ fun j _ => hcont _).div_const _
    · exact (hcont _).div_const _
  | ih T =>
    simp only [FlagCompletion.pair_coe, Flag.pairing_comm T.toFlag]
    exact h T.toFlag

namespace AdditiveSupplierValue

variable {Y : Type} [TopologicalSpace Y] {C : SiteCone Y}
  (V : AdditiveSupplierValue K C)

/-- Boundaries for nearest-grid-point rounding, with strict comparison at each midpoint. -/
private noncomputable def boundaries (a d : ℝ) (k : ℕ) : ℝ := a + (k - 1 / 2 : ℝ) * d

private theorem mono_boundaries (a : ℝ) {d : ℝ} (hd : 0 ≤ d) : Monotone (boundaries a d) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (Nat.cast_le.mpr h) _) hd) _

private noncomputable def endpoints (a d : ℝ) (hd : 0 ≤ d) : ℕ →o ℝ where
  toFun k := a + k * d
  monotone' _ _ h := add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hd) _

private theorem boundary_succ (a d : ℝ) (k : ℕ) :
    boundaries a d (k + 1) = a + (k + 1 / 2 : ℝ) * d := by
  unfold boundaries
  push_cast
  ring

private theorem delta_endpoints (a d : ℝ) (hd : 0 ≤ d) (k : ℕ) :
    delta (endpoints a d hd) (k + 1) = d := by
  change (a + ((k + 1 : ℕ) : ℝ) * d) - (a + k * d) = d
  push_cast
  ring

private theorem sample_endpoints (a d : ℝ) (hd : 0 ≤ d) (q : ℕ) (x : ℝ) :
    gridSample (boundaries a d) (endpoints a d hd) q x = Logistic.midpointRound a d q x := by
  rw [gridSample, Logistic.midpointRound, sum_range_succ']
  have hz : delta (endpoints a d hd) 0 = a := by change a + (0 : ℕ) * d = a; simp
  simp only [gridCut, Set.indicator_univ, hz, delta_endpoints, boundary_succ]
  rw [add_comm]
  exact congrArg (a + ·) (sum_congr rfl fun k _ => by simp [Set.indicator])

/-- The finite site flag whose scalar representative rounds to the nearest grid point.
The thresholds are at cell midpoints and the displayed values are cell endpoints. -/
private noncomputable def midpointFlag (y : Y) (a d : ℝ) (hd : 0 ≤ d) (q : ℕ) : Flag K (Y × ℝ) :=
  siteFlag y (boundaries a d) q (endpoints a d hd)

private theorem pairing_midpointFlag (y : Y) (Q : Flag K (Y × ℝ)) (a d : ℝ) (hd : 0 ≤ d)
    (q : ℕ) :
    (midpointFlag y a d hd q).pairing Q V.toDimCalculus =
      a * layerPair V.toDimCalculus PPExpr.top Q +
        d * ∑ k ∈ range q, layerPair V.toDimCalculus
          (PPExpr.atom (y, -(a + (k + 1 / 2 : ℝ) * d))) Q := by
  let F := midpointFlag (K := K) y a d hd q
  rw [pairing_layers]
  change (∑ k ∈ range (q + 1), delta F.lev k * layerPair _ (F.thr k) Q) = _
  rw [sum_range_succ', add_comm, Finset.mul_sum]
  congr 1
  · have hz : delta F.lev 0 = a := by
      refine (delta_siteFlag y (boundaries a d) (Nat.zero_lt_succ q)
        (endpoints a d hd)).trans ?_
      change a + (0 : ℕ) * d = a
      simp
    have htop : F.thr 0 = PPExpr.top := by rw [Flag.thr_of_lt _ F.pos]; rfl
    rw [hz, htop]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [show delta F.lev (k + 1) = d from
    (delta_siteFlag y (boundaries a d) (by omega : k + 1 < q + 1) (endpoints a d hd)).trans
      (delta_endpoints a d hd k)]
  congr 1
  refine sum_congr rfl fun l _ => congrArg _ ?_
  exact (V.dim_siteFlag_inf y (mono_boundaries a hd) (levels := endpoints a d hd)
    hk' (Q.thr l)).trans (by rw [boundary_succ])

private theorem mean_indicator_pair (y : Y) (Q : Flag K (Y × ℝ)) {M : ℝ} (hM : 0 < M)
    (s : ℝ) {q : ℕ} (hq : 0 < q) :
    (𝔼 j : Fin q, (Flag.indFlag (PPExpr.atom
      (y, M - ((j : ℝ) + 1 / 2) * (2 * M / q) - s)) (1 / 2 - s / (2 * M))).pairing
        Q V.toDimCalculus) =
      (midpointFlag y (s - M) (2 * M / q) (by positivity) q).pairing Q V.toDimCalculus /
        (2 * M) := by
  let d := 2 * M / q
  let a := s - M
  let c := 1 / 2 - s / (2 * M)
  let w := fun j : ℕ => layerPair V.toDimCalculus (PPExpr.atom (y, -(a + (j + 1 / 2 : ℝ) * d))) Q
  have hterm (j : Fin q) :
      (Flag.indFlag (PPExpr.atom (y, M - ((j : ℝ) + 1 / 2) * d - s)) c).pairing Q V.toDimCalculus =
        -c * layerPair V.toDimCalculus PPExpr.top Q + w j := by
    rw [pairing_indicator]
    simp only [w, a]
    congr 4
    ring
  change (𝔼 j : Fin q, (Flag.indFlag (PPExpr.atom (y, M - ((j : ℝ) + 1 / 2) * d - s)) c).pairing
    Q V.toDimCalculus) = _
  simp only [hterm, Fintype.expect_eq_sum_div_card, Fintype.card_fin, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, Fin.sum_univ_eq_sum_range w]
  rw [V.pairing_midpointFlag]
  change ((q : ℝ) * (-c * _) + ∑ j ∈ range q, w j) / q =
    (a * _ + d * ∑ j ∈ range q, w j) / (2 * M)
  dsimp only [a, c, d]
  field_simp
  ring

private theorem dist_midpointFlag_le (y : Y) (hlaw : ∀ t,
    V.toDimCalculus.dim (PPExpr.atom (y, -t)) = Logistic.measure.real (Set.Ioi t))
    {M s : ℝ} (hM : 0 < M) (hs : |s| ≤ M / 2) {q : ℕ} (hq : 0 < q) :
    dist ((⟨midpointFlag y (s - M) (2 * M / q) (by positivity) q⟩ :
      FlagSpace K (Y × ℝ) V.toDimCalculus) : FlagCompletion _) (V.siteLimit y) ≤
        2 * M / q + 4 * Real.exp (-(M / 4)) := by
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [midpointFlag, V.dist_siteLimit_sq y Logistic.measure hlaw Logistic.memLp_id
    (mono_boundaries (s - M) (by positivity : 0 ≤ 2 * M / q)) q (endpoints _ _ _)]
  simp_rw [sample_endpoints]
  have h := Logistic.integral_sq_round_error hs hq
  have he : Real.exp (-(M / 2)) = Real.exp (-(M / 4)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [he] at h
  refine h.trans ?_
  rw [show 2 * M / q = 2 * (M / q) by ring]
  nlinarith [mul_nonneg (by positivity : 0 ≤ M / q) (Real.exp_pos (-(M / 4))).le,
    sq_nonneg (M / q), sq_nonneg (Real.exp (-(M / 4)))]

/-- The one-site pairing estimate for the midpoint biases in decreasing order.
It holds against every test point in the flag completion. -/
private theorem mean_centeredInd_le_of_logistic (y : Y) (hlaw : ∀ t,
    V.toDimCalculus.dim (PPExpr.atom (y, -t)) = Logistic.measure.real (Set.Ioi t))
    {M s : ℝ} (hM : 0 < M) (hs : |s| ≤ M / 2) {q : ℕ} (hq : 0 < q)
    (Q : FlagCompletion V.toDimCalculus) :
    (𝔼 j : Fin q, FlagCompletion.pair _ Q
      (Flag.centeredInd (fun i : Fin q => PPExpr.atom
        (y, M - ((i : ℝ) + 1 / 2) * (2 * M / q) - s)) _ (1 / 2 - s / (2 * M)) j ())) ≤
      FlagCompletion.pair _ Q (V.siteLimit y) / (2 * M) +
        (1 / q + 2 * Real.exp (-(M / 4)) / M) * dist Q (FlagCompletion.base _) := by
  let D := V.toDimCalculus
  let F : FlagSpace K (Y × ℝ) D := ⟨midpointFlag y (s - M) (2 * M / q) (by positivity) q⟩
  have hcomm (P R : FlagCompletion D) : FlagCompletion.pair D P R = FlagCompletion.pair D R P := by
    rw [← FlagCompletion.pairing_base, CAT0.pairing_comm, FlagCompletion.pairing_base]
  have hmean : (𝔼 j : Fin q, FlagCompletion.pair _ Q
      (Flag.centeredInd (fun i : Fin q => PPExpr.atom
        (y, M - ((i : ℝ) + 1 / 2) * (2 * M / q) - s)) D (1 / 2 - s / (2 * M)) j ())) =
      FlagCompletion.pair D Q F / (2 * M) := by
    exact expect_pair_coe_eq D _ _ _ (fun T => V.mean_indicator_pair y T hM s hq) Q
  rw [hmean]
  have hbound := (FlagCompletion.insertionSpace D).abs_pair_sub_le F (V.siteLimit y) Q
  change |FlagCompletion.pair D F Q - FlagCompletion.pair D (V.siteLimit y) Q| ≤
    dist Q (FlagCompletion.base D) * dist (F : FlagCompletion D) (V.siteLimit y) at hbound
  rw [hcomm F Q, hcomm (V.siteLimit y) Q] at hbound
  have hd := mul_le_mul_of_nonneg_left (V.dist_midpointFlag_le y hlaw hM hs hq) (dist_nonneg
    (x := Q) (y := FlagCompletion.base D))
  have hp := (le_abs_self _).trans (hbound.trans hd)
  have hfac : (1 / q + 2 * Real.exp (-(M / 4)) / M) * (2 * M) =
      2 * M / q + 4 * Real.exp (-(M / 4)) := by field_simp; ring
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  rw [mul_right_comm _ (dist Q _) (2 * M), hfac]
  linarith [mul_comm (dist Q (FlagCompletion.base D)) (2 * M / q + 4 * Real.exp (-(M / 4)))]

/-- **Bias averaging from barycentric centering** [OpenAI2026HamiltonianPermanent,
Equations (10.2)–(10.3)]. Each site occurs once at each of the midpoint biases. A bijection
indexes the slots in any order. Unit logistic marginals and centering of the continuum flags
imply the estimate for their centered indicators, uniformly for `|s| ≤ M/2`. -/
private theorem mean_centeredInd_le_of_site_centering {ι : Type} [Fintype ι] [Nonempty ι] {N q : ℕ}
    (slots : Fin N ≃ ι × Fin q) (y : ι → Y) {M s : ℝ} (hM : 0 < M) (hs : |s| ≤ M / 2)
    (hq : 0 < q) (θ : Fin N → ℝ)
    (hθ : ∀ i, θ i = M - (((slots i).2 : ℝ) + 1 / 2) * (2 * M / q))
    (hlaw : ∀ i t, V.toDimCalculus.dim (PPExpr.atom (y i, -t)) = Logistic.measure.real (Set.Ioi t))
    (Q : FlagCompletion V.toDimCalculus)
    (hcenter : ∑ i, FlagCompletion.pair _ Q (V.siteLimit (y i)) ≤ 0) :
    (𝔼 i, FlagCompletion.pair _ Q
      (Flag.centeredInd (fun j => PPExpr.atom (y (slots j).1, θ j - s)) _
        (1 / 2 - s / (2 * M)) i ())) ≤
      (1 / q + 2 * Real.exp (-(M / 4)) / M) * dist Q (FlagCompletion.base _) := by
  let D := V.toDimCalculus
  let X := fun i j => Flag.centeredInd (fun k : Fin q => PPExpr.atom
    (y i, M - ((k : ℝ) + 1 / 2) * (2 * M / q) - s)) D (1 / 2 - s / (2 * M)) j ()
  have hreindex := Fintype.expect_equiv slots
    (fun i => FlagCompletion.pair D Q (Flag.centeredInd
      (fun j => PPExpr.atom (y (slots j).1, θ j - s)) D (1 / 2 - s / (2 * M)) i ()))
    (fun p => FlagCompletion.pair D Q (X p.1 p.2)) (fun i => by
      dsimp only [X, Flag.centeredInd]
      rw [hθ i])
  rw [hreindex, Fintype.expect_prod_type]
  have hle := Finset.expect_le_expect (s := (univ : Finset ι)) fun i _ =>
    V.mean_centeredInd_le_of_logistic (y i) (hlaw i) hM hs hq Q
  refine hle.trans ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.expect_div,
    Fintype.expect_eq_sum_div_card]
  exact add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg hcenter (Nat.cast_nonneg _)) (by positivity))

section NearStar

open Filter Topology Cslib.CAT0 Module

variable {Z : Type} [MetricSpace Z] [CompleteCAT0Space Z] {cone : SiteCone Z}

/-- The near-star bound for unit sites on the midpoint bias grid, given exterior pair prices
on the labelled lines. The site similarity gives
the barycentric centering (10.2), and midpoint rounding gives (10.3) at all the dyadic
thresholds in the Vandermonde estimate [OpenAI2026HamiltonianPermanent, Sections 10.2–10.3]. -/
theorem exists_vandermonde_deficit_le_of_site_prices [Infinite K] (W : AdditiveSupplierValue K cone)
    {ι : Type} [Fintype ι] {N b q L : ℕ} (slots : Fin N ≃ ι × Fin q)
    (hNb : N = 2 * b) (hb : 0 < b) (hNL : (N : ℝ) ≤ 2 ^ L)
    (y : ι → Z) (hbar : IsBarycenter (fun _ => 1) y cone.tip) (θ : Fin N → ℝ) {M : ℝ}
    (hM : 0 < M) (hθ : ∀ i, θ i = midpointGrid q M (slots i).2)
    (hunit : ∀ i, dist (y i) cone.tip = 1) (hprice : W.HasPairPrices) :
    ∃ t : Fin N → K, Function.Injective t ∧
      ∑ i, Real.softplus (θ i) -
          W.val (colSub (Matrix.rectVandermonde t 1 b).transpose) (fun i => (y (slots i).1, θ i)) ≤
        2 * (M * (1 + 2 * 1 + (L + 2) *
          ((√(5 * (N : ℝ)) + (1 / q + 2 * Real.exp (-(M / 4)) / M) * N) ^ 2 / (2 * N)))) +
          (N + b) * Real.exp (-M) := by
  let first := slots ⟨0, by omega⟩
  have : Nonempty ι := ⟨first.1⟩
  have hq := Fin.pos first.2
  have hatom (i : ι) (t : ℝ) :
      W.toDimCalculus.dim (PPExpr.atom (y i, t)) = Real.sigmoid t := by
    have h := hprice.dim_atom (y i) (-t)
    simpa only [neg_neg, hunit, Logistic.scaledMeasure_real_Ioi one_pos, div_one] using h
  have hlaw (i : ι) (t : ℝ) : W.toDimCalculus.dim (PPExpr.atom (y i, -t)) =
      Logistic.measure.real (Set.Ioi t) := by
    rw [hatom, Measure.real, Logistic.measure_Ioi, ENNReal.toReal_ofReal
      (Real.sigmoid_nonneg _)]
  apply W.exists_vandermonde_deficit_le_of_centering (fun i => y (slots i).1) θ hNb hb
    hNL _ _ _ (fun t ht =>
      hprice.tendsto_rootVal _ _ (iSup_colSub_transpose_rectVandermonde t ht (by omega)))
  · intro i
    rw [hθ]
    exact abs_midpointGrid_le hM.le _
  · exact fun i s => hatom _ _
  · intro j hj _ σ hσ Q
    have hpow : (2 : ℝ) ≤ 2 ^ j := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
    have hs : |σ * (M / 2 ^ j)| ≤ M / 2 := by
      rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul,
        abs_of_pos (by positivity)]
      gcongr
    have he : σ * (M / 2 ^ j) / (2 * M) = σ / 2 ^ (j + 1) := by
      rw [pow_succ]
      field_simp
    have hcent := FlagCompletion.sum_pair_nonpos (D := W.toDimCalculus) W.siteLimit
      (W.dist_siteLimit_of_pair_prices hprice)
      W.siteLimit_tip y hbar Q
    let reflect := slots.trans (Equiv.prodCongr (Equiv.refl ι) Fin.revPerm)
    have href (i : Fin N) : θ i = M - (((reflect i).2 : ℝ) + 1 / 2) * (2 * M / q) := by
      have hsum : ((slots i).2.rev : ℕ) + (slots i).2.val + 1 = q := by rw [Fin.val_rev]; omega
      have hsum' : ((reflect i).2 : ℝ) + ((slots i).2 : ℝ) + 1 = q := by exact_mod_cast hsum
      rw [hθ, midpointGrid]
      field_simp
      linarith only [hsum']
    simpa only [he, FlagCompletion.insertionSpace] using!
      W.mean_centeredInd_le_of_site_centering reflect y hM hs hq θ href hlaw Q hcent

end NearStar

end AdditiveSupplierValue

end Cslib.SubspaceExpr
