/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Minkowski–Hlawka theorem via prime-index lattices

This module proves the Minkowski–Hlawka theorem for Euclidean balls
(`ZLattice.exists_covolume_one_norm_ge`): in every dimension `n : ℕ`, if the centered open
Euclidean ball `B(0, R) ⊂ ℝⁿ` has volume strictly less than `2`, there exists a full-rank
unimodular lattice `Λ ⊂ ℝⁿ` (`covolume Λ volume = 1`) containing no nonzero vector of norm
strictly less than `R`.

For `n ≤ 1` (or `R ≤ 0`), the standard lattice `ℤⁿ` already works; for `n ≥ 2` and `0 < R`, the
proof follows Rogers's elementary prime-lattice averaging argument: for a large prime `p`,
averaging over the `pⁿ⁻¹` index-`p` sublattices `M_a = {x ∈ ℤⁿ | x₀ ≡ ∑ aᵢ xᵢ₊₁ (mod p)}`
(rescaled by `p⁻¹/ⁿ` to covolume `1`) counts each non-`p`-divisible integer point in `B(0, p¹/ⁿ R)`
with frequency at most `1 / p`. Disjoint unit cubes around integer points
(`ZLattice.card_int_ball_le`) bound the number of integer points in `B(0, p¹/ⁿ R)` by
`vol(B(0, p¹/ⁿ R + √n / 2)) < 2p`, so some `M_a` contains fewer than `2` nonzero points in the
ball—and by `±x` symmetry, none at all.

## Main results

* `ZLattice.card_int_ball_le`: integer points in `B(0, R) ⊂ ℝᵈ` number at most
  `volume.real (Metric.ball 0 (R + √d / 2))`.
* `ZLattice.exists_covolume_one_norm_ge`: the Minkowski–Hlawka theorem for centered Euclidean balls
  of volume `< 2` in every dimension `n : ℕ`.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal

namespace ZLattice

/-- A finite set of integer points in the open Euclidean ball `B(0, R) ⊂ ℝᵈ` has cardinality at
most `volume.real (Metric.ball 0 (R + √d / 2))`, via pairwise disjoint open unit cubes centered at
each integer point. -/
theorem card_int_ball_le {d : ℕ} {R : ℝ} (S : Finset (Fin d → ℤ))
    (hS : ∀ x ∈ S, ‖WithLp.toLp 2 (fun i ↦ (x i : ℝ))‖ < R) :
    (S.card : ℝ) ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + √d / 2)) := by
  let Q : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) := fun x ↦
    WithLp.ofLp ⁻¹' Set.univ.pi fun i ↦ Set.Ioo ((x i : ℝ) - 1 / 2) ((x i : ℝ) + 1 / 2)
  have hQmeas (x : Fin d → ℤ) : MeasurableSet (Q x) :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage (by fun_prop)
  have hQvol (x : Fin d → ℤ) : volume (Q x) = 1 := by
    rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
    simp only [add_sub_sub_cancel]
    norm_num
  have hQdisj : Set.PairwiseDisjoint (S : Set (Fin d → ℤ)) Q := fun x _ y _ hxy ↦
    Set.disjoint_left.mpr fun z hzx hzy ↦ hxy <| funext fun i ↦ sub_eq_zero.mp <|
      Int.abs_lt_one_iff.mp <| by
        have hx := hzx i (Set.mem_univ i)
        have hy := hzy i (Set.mem_univ i)
        exact_mod_cast (abs_lt.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩ :
          |(x i : ℝ) - y i| < 1)
  have hQsub : (⋃ x ∈ S, Q x) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + √d / 2) := by
    rintro z hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hxS, hzQ⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hdx : ‖z - WithLp.toLp 2 (fun i ↦ (x i : ℝ))‖ ≤ √d / 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, ‖(z - WithLp.toLp 2 (fun j ↦ (x j : ℝ))) i‖ ^ 2
          ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := by
            gcongr with i
            have hi := hzQ i (Set.mem_univ i)
            rw [PiLp.sub_apply, Real.norm_eq_abs, WithLp.ofLp_toLp]
            exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
        _ = (d : ℝ) / 2 ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            ring
    have htri := norm_add_le (z - WithLp.toLp 2 (fun i ↦ (x i : ℝ)))
      (WithLp.toLp 2 (fun i ↦ (x i : ℝ)))
    rw [sub_add_cancel] at htri
    linarith [hS x hxS]
  have hle : (S.card : ℝ≥0∞) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + √d / 2)) := by
    calc (S.card : ℝ≥0∞) = ∑ _x ∈ S, (1 : ℝ≥0∞) := by simp
      _ = ∑ x ∈ S, volume (Q x) := Finset.sum_congr rfl fun x _ ↦ (hQvol x).symm
      _ = volume (⋃ x ∈ S, Q x) := (measure_biUnion_finset hQdisj fun x _ ↦ hQmeas x).symm
      _ ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + √d / 2)) := measure_mono hQsub
  rw [Measure.real_def]
  simpa using ENNReal.toReal_mono measure_ball_lt_top.ne hle

private theorem card_zmod_hyperplane_le {k p : ℕ} [Fact p.Prime] (x : Fin (k + 2) → ZMod p)
    (hx : x ≠ 0) :
    (Finset.univ.filter fun a : Fin (k + 1) → ZMod p ↦
      x 0 = ∑ i : Fin (k + 1), a i * x i.succ).card ≤ p ^ k := by
  by_cases htail : ∀ i : Fin (k + 1), x i.succ = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext (Fin.cases h0 htail))
    have hemp : (Finset.univ.filter fun a : Fin (k + 1) → ZMod p ↦
        x 0 = ∑ i : Fin (k + 1), a i * x i.succ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun a _ ↦ by simp [htail, hx0]
    simp [hemp]
  · have hv : (fun i : Fin (k + 1) ↦ x i.succ) ≠ 0 := fun h ↦ htail fun i ↦ congrFun h i
    have hcard := Finset.card_filter_dotProduct_eq hv (x 0)
    simp only [dotProduct, Fintype.card_fin, ZMod.card, Nat.add_sub_cancel] at hcard
    simpa only [eq_comm] using hcard.le

/-- Prime-hyperplane avoidance: if `S ⊂ ℤ^(k + 2)` is negation-symmetric, has fewer than `2p`
elements, and contains no `p`-divisible vector, then some hyperplane
`x 0 ≡ ∑ i, a i * x i.succ (mod p)` avoids `S` completely. -/
private theorem exists_zmod_hyperplane_avoiding {k p : ℕ} [Fact p.Prime]
    (S : Finset (Fin (k + 2) → ℤ))
    (hcard : S.card < 2 * p) (hsym : ∀ x ∈ S, -x ∈ S)
    (hndvd : ∀ x ∈ S, (fun j ↦ (x j : ZMod p)) ≠ 0) :
    ∃ a : Fin (k + 1) → ZMod p,
      ∀ x ∈ S, (x 0 : ZMod p) ≠ ∑ i : Fin (k + 1), a i * (x i.succ : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hsum : ∑ a : Fin (k + 1) → ZMod p,
      (S.filter fun x ↦ (x 0 : ZMod p) = ∑ i : Fin (k + 1), a i * (x i.succ : ZMod p)).card <
      ∑ _a : Fin (k + 1) → ZMod p, 2 := by
    calc ∑ a : Fin (k + 1) → ZMod p,
            (S.filter fun x ↦ (x 0 : ZMod p) = ∑ i : Fin (k + 1), a i * (x i.succ : ZMod p)).card
        = ∑ x ∈ S, (Finset.univ.filter fun a : Fin (k + 1) → ZMod p ↦
            (x 0 : ZMod p) = ∑ i : Fin (k + 1), a i * (x i.succ : ZMod p)).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ ∑ _x ∈ S, p ^ k := by
          gcongr with x hx
          exact card_zmod_hyperplane_le _ (hndvd x hx)
      _ = S.card * p ^ k := by simp
      _ < (2 * p) * p ^ k := by gcongr
      _ = ∑ _a : Fin (k + 1) → ZMod p, 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            ZMod.card, Finset.prod_const, smul_eq_mul, pow_succ']
          ring
  obtain ⟨a, _, ha⟩ := Finset.exists_lt_of_sum_lt hsum
  refine ⟨a, fun x hxS hcong ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h0 ↦ hndvd x hxS (funext fun _ ↦ by simp [h0])
  have hne : x ≠ -x := fun h ↦ hx0 <| funext fun j ↦ by
    have hj : x j = -x j := congrFun h j
    change x j = 0
    omega
  have hmem : x ∈ S.filter fun z ↦
      (z 0 : ZMod p) = ∑ i : Fin (k + 1), a i * (z i.succ : ZMod p) :=
    Finset.mem_filter.mpr ⟨hxS, hcong⟩
  have hneg : -x ∈ S.filter fun z ↦
      (z 0 : ZMod p) = ∑ i : Fin (k + 1), a i * (z i.succ : ZMod p) :=
    Finset.mem_filter.mpr ⟨hsym x hxS, by
      simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, hcong]⟩
  have h2 : 2 ≤ (S.filter fun z ↦
      (z 0 : ZMod p) = ∑ i : Fin (k + 1), a i * (z i.succ : ZMod p)).card := by
    simpa [Finset.card_pair hne] using Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨hmem, Finset.singleton_subset_iff.mpr hneg⟩)
  omega

private theorem covolume_span_basis_eq_abs_det {n : ℕ}
    (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    covolume (Submodule.span ℤ (Set.range b)) volume =
      |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b| := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hv : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [Measure.real_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis _),
      OrthonormalBasis.coe_toBasis, e.volume_parallelepiped, ENNReal.toReal_one]
  rw [covolume_eq_det_mul_measureReal _ volume (b.restrictScalars ℤ) e.toBasis, hv, mul_one]
  exact congrArg (fun f ↦ |e.toBasis.det f|) (funext fun i ↦ by simp [Basis.restrictScalars_apply])

/-- Construction of the rescaled unimodular prime-index lattice in `ℝ^(k + 2)` from
`a : Fin (k + 1) → ZMod p`: its covolume is `1` and every vector has the form `c • x` with
`x ∈ ℤ^(k + 2)` satisfying `(x 0 : ZMod p) = ∑ i, a i * (x i.succ : ZMod p)`. -/
private theorem exists_prime_unimodular_lattice {k p : ℕ} [Fact p.Prime]
    (a : Fin (k + 1) → ZMod p) :
    let c : ℝ := ((p : ℝ) ^ ((k + 2 : ℕ) : ℝ)⁻¹)⁻¹
    ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (k + 2)))) (_ : DiscreteTopology Λ),
      IsZLattice ℝ Λ ∧ covolume Λ volume = 1 ∧
        ∀ v ∈ Λ, ∃ x : Fin (k + 2) → ℤ,
          v = c • WithLp.toLp 2 (fun j ↦ (x j : ℝ)) ∧
            (x 0 : ZMod p) = ∑ i : Fin (k + 1), a i * (x i.succ : ZMod p) := by
  intro c
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let e := EuclideanSpace.basisFun (Fin (k + 2)) ℝ
  let M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := Matrix.of fun r j ↦
    if r = 0 then (if h : j = 0 then c * p else c * ((a (j.pred h)).val : ℝ))
    else if r = j then c else 0
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun r j (hlt : j < r) ↦ by
        simp [M, ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hlt), ne_of_gt hlt],
      Fin.prod_univ_succ]
    simp only [M, ↓reduceIte, ↓reduceDIte, Fin.succ_ne_zero, Matrix.of_apply, Finset.prod_const,
      Finset.card_fin]
    have hcp : c ^ (k + 2) * (p : ℝ) = 1 := by
      rw [inv_pow, Real.rpow_inv_natCast_pow hp.le (Nat.succ_ne_zero _), inv_mul_cancel₀ hp.ne']
    linarith [show c * (p : ℝ) * c ^ (k + 1) = c ^ (k + 2) * (p : ℝ) by ring]
  let f : EuclideanSpace ℝ (Fin (k + 2)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    LinearEquiv.ofLinearMap (Matrix.toLin e.toBasis e.toBasis M)
      (Matrix.toLin e.toBasis e.toBasis M⁻¹)
      (by rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv M (hdet ▸ isUnit_one), Matrix.toLin_one])
      (by rw [← Matrix.toLin_mul, Matrix.nonsing_inv_mul M (hdet ▸ isUnit_one), Matrix.toLin_one])
  let b : Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))) := e.toBasis.map f
  have hmat : e.toBasis.toMatrix b = M := by
    ext r j
    rw [Basis.toMatrix_apply, Basis.map_apply]
    change (e.toBasis.repr (Matrix.toLin e.toBasis e.toBasis M (e.toBasis j))) r = M r j
    rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]
  refine ⟨Submodule.span ℤ (Set.range b), inferInstance, inferInstance, ?_, ?_⟩
  · rw [covolume_span_basis_eq_abs_det b, Basis.det_apply, hmat, hdet, abs_one]
  · intro v hv
    obtain ⟨w, hw⟩ := (b.restrictScalars ℤ).equivFun.symm.surjective ⟨v, hv⟩
    let x : Fin (k + 2) → ℤ := Fin.cases
      ((p : ℤ) * w 0 + ∑ i : Fin (k + 1), ((a i).val : ℤ) * w i.succ) (fun i ↦ w i.succ)
    have hv_eq : v = ∑ j : Fin (k + 2), (w j : ℝ) • b j := by
      simpa [Basis.equivFun_symm_apply, Int.cast_smul_eq_zsmul] using (congrArg Subtype.val hw).symm
    have hcoord (r j : Fin (k + 2)) : (b j).ofLp r = M r j := by
      simpa [e, Basis.toMatrix_apply] using congrFun (congrFun hmat r) j
    refine ⟨x, ?_, by simp [x]⟩
    ext r
    rw [hv_eq, Fin.sum_univ_succ]
    simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      hcoord]
    refine Fin.cases ?_ (fun i ↦ ?_) r
    · simp only [x, M, Fin.cases_zero, ↓reduceIte, ↓reduceDIte, Fin.succ_ne_zero, Fin.pred_succ,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Matrix.of_apply]
      rw [mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
    · simp only [x, M, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte,
        Fin.succ_inj, mul_zero, zero_add, Matrix.of_apply]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
      simp [mul_comm]

private theorem exists_prime_ball_volume_lt {k : ℕ} {R : ℝ} (hR : 0 < R)
    (hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) R) < 2) :
    ∃ p : ℕ, Nat.Prime p ∧ R ^ (k + 2) ≤ p ∧
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2)))
        ((p : ℝ) ^ ((k + 2 : ℕ) : ℝ)⁻¹ * R + √(k + 2 : ℕ) / 2)) < 2 * p := by
  have hball_eq (r : ℝ) (hr : 0 ≤ r) :
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) r) =
        r ^ (k + 2) * (√Real.pi ^ (k + 2) / Real.Gamma ((k + 2 : ℕ) / 2 + 1)) := by
    rw [Measure.real_def, EuclideanSpace.volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hcont : Continuous fun r : ℝ ↦
      r ^ (k + 2) * (√Real.pi ^ (k + 2) / Real.Gamma ((k + 2 : ℕ) / 2 + 1)) := by fun_prop
  obtain ⟨δ, hδ, hballδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    (2 - volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) R)) (sub_pos.mpr hvol)
  have hRδ : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) (R + δ / 2)) < 2 := by
    have hlt := hballδ (show dist (R + δ / 2) R < δ by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith)
    rw [Real.dist_eq, ← hball_eq (R + δ / 2) (by positivity), ← hball_eq R hR.le] at hlt
    linarith [(abs_lt.mp hlt).2]
  obtain ⟨p, hpN, hpPrime⟩ :=
    Nat.exists_infinite_primes (max ⌈R ^ (k + 2)⌉₊ ⌈(√(k + 2 : ℕ) / δ) ^ (k + 2)⌉₊ + 2)
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr hpPrime.pos
  have hpR : R ^ (k + 2) ≤ p := (Nat.le_ceil _).trans <| by
    exact_mod_cast le_trans (le_max_left _ _) (le_trans (Nat.le_add_right _ _) hpN)
  have hpδ : (√(k + 2 : ℕ) / δ) ^ (k + 2) ≤ p := (Nat.le_ceil _).trans <| by
    exact_mod_cast le_trans (le_max_right _ _) (le_trans (Nat.le_add_right _ _) hpN)
  refine ⟨p, hpPrime, hpR, ?_⟩
  have hrad : (p : ℝ) ^ ((k + 2 : ℕ) : ℝ)⁻¹ * R + √(k + 2 : ℕ) / 2 ≤
      (p : ℝ) ^ ((k + 2 : ℕ) : ℝ)⁻¹ * (R + δ / 2) := by
    have hsq : √(k + 2 : ℕ) / δ ≤ (p : ℝ) ^ ((k + 2 : ℕ) : ℝ)⁻¹ :=
      le_of_pow_le_pow_left₀ (Nat.succ_ne_zero _) (by positivity)
        (by rwa [Real.rpow_inv_natCast_pow hp.le (Nat.succ_ne_zero _)])
    have hhalf : √(k + 2 : ℕ) / δ * (δ / 2) ≤ (p : ℝ) ^ ((k + 2 : ℕ) : ℝ)⁻¹ * (δ / 2) := by
      gcongr
    linarith [show √(k + 2 : ℕ) / δ * (δ / 2) = √(k + 2 : ℕ) / 2 by field_simp]
  have h1 := measureReal_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin (k + 2)))))
    (Metric.ball_subset_ball (x := (0 : EuclideanSpace ℝ (Fin (k + 2)))) hrad)
    measure_ball_lt_top.ne
  rw [hball_eq ((p : ℝ) ^ ((k + 2 : ℕ) : ℝ)⁻¹ * (R + δ / 2)) (by positivity), mul_pow,
    Real.rpow_inv_natCast_pow hp.le (Nat.succ_ne_zero _), mul_assoc,
    ← hball_eq (R + δ / 2) (by positivity)] at h1
  exact h1.trans_lt (mul_comm 2 (p : ℝ) ▸ by gcongr)

private theorem exists_stdLattice_norm_ge (n : ℕ) {R : ℝ} (hR : n = 0 ∨ R ≤ 1) :
    ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology Λ),
      IsZLattice ℝ Λ ∧ covolume Λ volume = 1 ∧ ∀ x ∈ Λ, x ≠ 0 → R ≤ ‖x‖ := by
  let b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine ⟨Submodule.span ℤ (Set.range b), inferInstance, inferInstance, ?_, fun x hx hx0 ↦ ?_⟩
  · rw [covolume_span_basis_eq_abs_det b, Basis.det_self, abs_one]
  · rcases hR with rfl | hR1
    · exact absurd (Subsingleton.elim x 0) hx0
    · obtain ⟨w, hw⟩ := (b.restrictScalars ℤ).equivFun.symm.surjective ⟨x, hx⟩
      have hx_eq (i : Fin n) : x.ofLp i = (w i : ℝ) := by
        have hx_sum : x = ∑ j : Fin n, (w j : ℝ) • b j := by
          simpa [Basis.equivFun_symm_apply, Int.cast_smul_eq_zsmul] using
            (congrArg Subtype.val hw).symm
        simp [hx_sum, b, WithLp.ofLp_sum, EuclideanSpace.basisFun_apply, Pi.single_apply]
      obtain ⟨i, hi⟩ : ∃ i : Fin n, w i ≠ 0 := by
        by_contra! h
        exact hx0 (WithLp.ofLp_injective 2 (funext fun i ↦ by simp [hx_eq i, h i]))
      exact hR1.trans ((by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(w i : ℝ)|).trans
        (by simpa [hx_eq i, Real.norm_eq_abs] using PiLp.norm_apply_le x i))

/-- The Minkowski–Hlawka theorem: for every `n : ℕ` and every `R : ℝ` such that the centered open
Euclidean ball `B(0, R) ⊂ ℝⁿ` has volume strictly less than `2`, there exists a full-rank
unimodular lattice `Λ ⊂ ℝⁿ` (`covolume Λ volume = 1`) containing no nonzero vector of norm
strictly less than `R`. -/
theorem exists_covolume_one_norm_ge {n : ℕ} {R : ℝ}
    (hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) < 2) :
    ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology Λ),
      IsZLattice ℝ Λ ∧ covolume Λ volume = 1 ∧ ∀ x ∈ Λ, x ≠ 0 → R ≤ ‖x‖ := by
  rcases le_or_gt R 0 with hR0 | hR
  · exact exists_stdLattice_norm_ge n (Or.inr (by linarith))
  match n with
  | 0 => exact exists_stdLattice_norm_ge 0 (Or.inl rfl)
  | 1 =>
    refine exists_stdLattice_norm_ge 1 (Or.inr (le_of_lt ?_))
    have h1 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R) = 2 * R := by
      rw [Measure.real_def, EuclideanSpace.volume_ball, Fintype.card_fin, Nat.cast_one, pow_one,
        pow_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
        ← ENNReal.ofReal_mul hR.le, ENNReal.toReal_ofReal (by positivity)]
      field_simp
    linarith
  | k + 2 =>
    obtain ⟨p, hpPrime, hpR, hpvol⟩ := exists_prime_ball_volume_lt hR hvol
    have : Fact p.Prime := ⟨hpPrime⟩
    have hp : (0 : ℝ) < p := Nat.cast_pos.mpr hpPrime.pos
    let R' : ℝ := (p : ℝ) ^ ((k + 2 : ℕ) : ℝ)⁻¹ * R
    have hR'_le_p : R' ≤ p := le_of_pow_le_pow_left₀ (n := k + 2) (Nat.succ_ne_zero _) hp.le <| by
      rw [mul_pow, Real.rpow_inv_natCast_pow hp.le (Nat.succ_ne_zero _)]
      nlinarith [hpR, one_le_pow₀ (Nat.one_le_cast (α := ℝ).mpr hpPrime.one_le) (n := k),
        show (p : ℝ) ^ (k + 2) = (p : ℝ) * p * (p : ℝ) ^ k by ring]
    let B : ℤ := ⌈R'⌉
    let S : Finset (Fin (k + 2) → ℤ) :=
      (Fintype.piFinset fun _ : Fin (k + 2) ↦ Finset.Icc (-B) B).filter
        fun x ↦ x ≠ 0 ∧ ‖WithLp.toLp 2 (fun j ↦ (x j : ℝ))‖ < R'
    have hcoord (x : Fin (k + 2) → ℤ) (j : Fin (k + 2)) :
        |(x j : ℝ)| ≤ ‖WithLp.toLp 2 (fun i ↦ (x i : ℝ))‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (fun i ↦ (x i : ℝ))) j
    have hScard : S.card < 2 * p := by
      exact_mod_cast (card_int_ball_le S fun x hx ↦ (Finset.mem_filter.mp hx).2.2).trans_lt hpvol
    have hsym : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hpi, hx0, hnorm⟩
      have hneg : WithLp.toLp 2 (fun j ↦ ((-x) j : ℝ)) = -WithLp.toLp 2 (fun j ↦ (x j : ℝ)) :=
        WithLp.ofLp_injective 2 (funext fun j ↦ by simp)
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, neg_ne_zero.mpr hx0,
        by rwa [hneg, norm_neg]⟩
      have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hpi j)
      exact Finset.mem_Icc.mpr ⟨neg_le_neg hj.2, neg_le.mp hj.1⟩
    have hndvd : ∀ x ∈ S, (fun j ↦ (x j : ZMod p)) ≠ 0 := fun x hx h0 ↦ by
      rcases Finset.mem_filter.mp hx with ⟨_, hx0, hnorm⟩
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx0
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (x j₀) p).mp (congrFun h0 j₀)
      have hcast : (p : ℝ) ≤ |(x j₀ : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hj₀) (Int.natCast_dvd.mp hdvd)
      linarith [hcoord x j₀]
    obtain ⟨a, ha⟩ := exists_zmod_hyperplane_avoiding S hScard hsym hndvd
    obtain ⟨Λ, hD, hZ, hcov, hmem⟩ := exists_prime_unimodular_lattice a
    refine ⟨Λ, hD, hZ, hcov, fun v hv hv0 ↦ by_contra fun hlt ↦ ?_⟩
    push Not at hlt
    obtain ⟨x, rfl, hcong⟩ := hmem v hv
    have hx0 : x ≠ 0 := fun h0 ↦ hv0 (WithLp.ofLp_injective 2 (funext fun j ↦ by simp [h0]))
    have hxR' : ‖WithLp.toLp 2 (fun j ↦ (x j : ℝ))‖ < R' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hlt
      exact (inv_mul_lt_iff₀ (by positivity)).mp hlt
    refine ha x (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, hx0, hxR'⟩) hcong
    have hj : |(x j : ℝ)| ≤ B := ((hcoord x j).trans_lt hxR').le.trans (Int.le_ceil R')
    exact Finset.mem_Icc.mpr
      ⟨by exact_mod_cast (abs_le.mp hj).1, by exact_mod_cast (abs_le.mp hj).2⟩

end ZLattice
