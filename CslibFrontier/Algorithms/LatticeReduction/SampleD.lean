/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Foundations.Probability.Gaussian.Int
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Idealized Klein–GPV Randomized Nearest-Plane Sampler (`SampleD`)

This module provides an idealized noncomputable `PMF`-level formalization of the randomized
nearest-plane discrete Gaussian lattice sampler (`SampleD`, customarily attributed to
[GentryPeikertVaikuntanathan2008] and generalizing [Klein2000]). It serves as a mathematical
intermediate step using ideal `ZLattice.discreteGaussianInt` distributions rather than a strict-PPT
algorithm calling `Cslib.Probability.sampleZ` (tracked together with downstream worst-case and
signature landmarks in #6861, #1213, and #640; bibliographic metadata only was checked for the
cited papers, and full source PDFs were not inspected locally).

Given a linearly independent family `B : Fin n → E` in a finite-dimensional real inner product
space `E`, width `s > 0`, and arbitrary center `c : E`,
`Cslib.Algorithms.LatticeReduction.sampleD B hB s hs c` sweeps from coordinate `n - 1` down to
`0`, sampling integer coordinates from one-dimensional discrete Gaussians
`ZLattice.discreteGaussianInt` with widths `sᵢ = s / ‖gramSchmidt ℝ B i‖` and updated
Gram–Schmidt centers.

## Main definitions

* `Cslib.Algorithms.LatticeReduction.sampleDCenter`: descending Gram–Schmidt center `c'ᵢ(v)` seen
  at step `i` on path `v`.
* `Cslib.Algorithms.LatticeReduction.sampleD`: idealized descending randomized nearest-plane
  sampler returning `PMF (Submodule.span ℤ (Set.range B))`.

## Main results

* `Cslib.Algorithms.LatticeReduction.sampleD_apply_sum`: exact pointwise product mass formula
  against descending one-dimensional `ZLattice.discreteGaussianInt` conditionals.
* `Cslib.Algorithms.LatticeReduction.sampleD_apply_toReal_proj`: exact pointwise product mass
  formula against `InnerProductSpace.gramSchmidtProj`.
* `Cslib.Algorithms.LatticeReduction.sampleD_ge_ratio_mul_discreteGaussian`,
  `Cslib.Algorithms.LatticeReduction.sampleD_le_ratio_mul_discreteGaussian`: pointwise ratio lower
  and upper bounds `((1 - ε) / (1 + ε)) ^ n` and `((1 + ε) / (1 - ε)) ^ n` against
  `ZLattice.discreteGaussian`.
* `Cslib.Algorithms.LatticeReduction.sampleD_closeTo_discreteGaussian`: statistical closeness bound
  `1 - ((1 - ε) / (1 + ε)) ^ n` via the zero-covolume per-coordinate smoothing argument.
* `Cslib.Algorithms.LatticeReduction.sampleD_eq_discreteGaussian_one`: exact equality
  `sampleD = ZLattice.discreteGaussian` in dimension `n = 1`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for hard lattices and new
  cryptographic constructions*][GentryPeikertVaikuntanathan2008]
* [P. N. Klein, *Finding the closest lattice vector when it's unusually close*][Klein2000]
-/

public section

noncomputable section

open scoped ENNReal RealInnerProductSpace
open InnerProductSpace ProbabilityTheory MeasureTheory Cslib.Probability

namespace Cslib.Algorithms.LatticeReduction

/-! ### One-dimensional discrete Gaussian helpers -/

private theorem discreteGaussianInt_apply_toReal (s : ℝ) (hs : 0 < s) (c : ℝ) (z : ℤ) :
    (ZLattice.discreteGaussianInt s hs c z).toReal =
      gaussianWeight s ((z : ℝ) - c) / ZLattice.gaussianMass ZLattice.intLatticeReal s c := by
  have hw := gaussianWeight_pos s ((z : ℝ) - c)
  have hm := ZLattice.gaussianMass_pos ZLattice.intLatticeReal s hs c
  rw [ZLattice.discreteGaussianInt_apply]
  ennreal_to_real

private theorem gaussianMass_intLatticeReal_mem_Icc {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hη : ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s) (c : ℝ) :
    ZLattice.gaussianMass ZLattice.intLatticeReal s c ∈
      Set.Icc (s * (1 - ε)) (s * (1 + ε)) := by
  have h := ZLattice.gaussianMass_mem_Icc_of_smoothingParameter_le
    ZLattice.intLatticeReal s hs ε hε hη c
  simpa only [Module.finrank_self, pow_one, ZLattice.covolume_intLatticeReal, div_one] using h

/-! ### Lattice coordinate setup -/

section LatticeSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

private theorem norm_gramSchmidt_pos {B : Fin n → E} (hB : LinearIndependent ℝ B) (i : Fin n) :
    0 < ‖gramSchmidt ℝ B i‖ :=
  norm_pos_iff.mpr (gramSchmidt_ne_zero i hB)

private def intComb (B : Fin n → E) (z : Fin n → ℤ) : Submodule.span ℤ (Set.range B) :=
  ⟨∑ i : Fin n, z i • B i,
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩

private theorem intComb_bijective {B : Fin n → E} (hB : LinearIndependent ℝ B) :
    Function.Bijective (intComb B) := by
  refine ⟨fun z₁ z₂ h => ?_, fun v => ?_⟩
  · have hval : ∑ i : Fin n, ((z₁ i : ℝ) • B i) = ∑ i : Fin n, ((z₂ i : ℝ) • B i) := by
      simpa only [intComb, Subtype.mk.injEq, Int.cast_smul_eq_zsmul ℝ] using h
    have heq := Fintype.linearIndependent_iff.mp hB (fun i => (z₁ i : ℝ) - z₂ i) (by
      simp only [sub_smul, Finset.sum_sub_distrib, hval, sub_self])
    funext i
    exact_mod_cast sub_eq_zero.mp (heq i)
  · obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 v.property
    exact ⟨z, Subtype.ext hz⟩

private def intCombEquiv (B : Fin n → E) (hB : LinearIndependent ℝ B) :
    (Fin n → ℤ) ≃ Submodule.span ℤ (Set.range B) :=
  Equiv.ofBijective (intComb B) (intComb_bijective hB)

@[simp] private theorem intCombEquiv_apply {B : Fin n → E} (hB : LinearIndependent ℝ B)
    (z : Fin n → ℤ) :
    ((intCombEquiv B hB z : Submodule.span ℤ (Set.range B)) : E) = ∑ i : Fin n, z i • B i :=
  rfl

@[simp] private theorem intCombEquiv_symm_sum {B : Fin n → E} (hB : LinearIndependent ℝ B)
    (v : Submodule.span ℤ (Set.range B)) :
    (∑ i : Fin n, (intCombEquiv B hB).symm v i • B i) = (v : E) := by
  simpa only [intCombEquiv_apply] using
    congrArg Subtype.val ((intCombEquiv B hB).apply_symm_apply v)

end LatticeSetup

/-! ### Descending Klein–GPV `SampleD` recursion -/

section SampleDDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

private def sampleDCoords (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) : (k : ℕ) → (k ≤ n) → E → PMF (Fin k → ℤ)
  | 0, _, _ => PMF.pure Fin.elim0
  | k + 1, hk, c =>
    let idx : Fin n := ⟨k, hk⟩
    let s_k : ℝ := s / ‖gramSchmidt ℝ B idx‖
    let hs_k : 0 < s_k := div_pos hs (norm_gramSchmidt_pos hB idx)
    let c'_k : ℝ := ⟪gramSchmidt ℝ B idx, c⟫ / ‖gramSchmidt ℝ B idx‖ ^ 2
    (ZLattice.discreteGaussianInt s_k hs_k c'_k).bind fun a =>
      (sampleDCoords B hB s hs k (Nat.le_of_succ_le hk) (c - a • B idx)).map
        (fun rest => Fin.snoc rest a)

/-- Idealized `PMF`-level Klein–GPV randomized nearest-plane sampler `SampleD(B, s, c)` returning a
`PMF` on the lattice `Submodule.span ℤ (Set.range B)`. -/
def sampleD (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) : PMF (Submodule.span ℤ (Set.range B)) :=
  (sampleDCoords B hB s hs n le_rfl c).map (intCombEquiv B hB)

private def sampleDCoordsCenter (B : Fin n → E) {k : ℕ} (hk : k ≤ n) (c : E)
    (z : Fin k → ℤ) (i : Fin k) : ℝ :=
  let idx : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  ⟪gramSchmidt ℝ B idx,
    c - ∑ j : Fin k, if i < j then z j • B ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ else 0⟫ /
    ‖gramSchmidt ℝ B idx‖ ^ 2

/-- Gram–Schmidt center `c'ᵢ(v)` seen at step `i` on lattice point `v` during `sampleD`. -/
def sampleDCenter (B : Fin n → E) (hB : LinearIndependent ℝ B) (c : E)
    (v : Submodule.span ℤ (Set.range B)) (i : Fin n) : ℝ :=
  sampleDCoordsCenter B le_rfl c ((intCombEquiv B hB).symm v) i

private theorem sampleDCoords_apply_succ (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : k + 1 ≤ n) (c : E) (z : Fin (k + 1) → ℤ) :
    sampleDCoords B hB s hs (k + 1) hk c z =
      ZLattice.discreteGaussianInt (s / ‖gramSchmidt ℝ B ⟨k, hk⟩‖)
        (div_pos hs (norm_gramSchmidt_pos hB ⟨k, hk⟩))
        (⟪gramSchmidt ℝ B ⟨k, hk⟩, c⟫ / ‖gramSchmidt ℝ B ⟨k, hk⟩‖ ^ 2) (z (Fin.last k)) *
      sampleDCoords B hB s hs k (Nat.le_of_succ_le hk)
        (c - z (Fin.last k) • B ⟨k, hk⟩) (Fin.init z) := by
  classical
  rw [sampleDCoords, PMF.bind_apply, tsum_eq_single (z (Fin.last k))]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (Fin.init z)]
    · simp [Fin.snoc_init_self]
    · intro rest hne
      exact ite_eq_right fun heq =>
        hne (by simpa [Fin.init_snoc] using (congrArg Fin.init heq).symm)
  · intro a ha
    have hzero : ((sampleDCoords B hB s hs k (Nat.le_of_succ_le hk)
        (c - a • B ⟨k, hk⟩)).map (fun rest => Fin.snoc rest a)) z = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun rest => ?_
      exact ite_eq_right fun heq =>
        ha (by simpa [Fin.snoc_last] using (congrFun heq (Fin.last k)).symm)
    rw [hzero, mul_zero]

private theorem sampleDCoordsCenter_last (B : Fin n → E) {k : ℕ} (hk : k + 1 ≤ n) (c : E)
    (z : Fin (k + 1) → ℤ) :
    sampleDCoordsCenter B hk c z (Fin.last k) =
      ⟪gramSchmidt ℝ B ⟨k, hk⟩, c⟫ / ‖gramSchmidt ℝ B ⟨k, hk⟩‖ ^ 2 := by
  unfold sampleDCoordsCenter
  have hsum : (∑ j : Fin (k + 1),
      if Fin.last k < j then z j • B ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right (not_lt.mpr (Fin.le_last j))
  rw [hsum, sub_zero]
  rfl

private theorem sampleDCoordsCenter_castSucc (B : Fin n → E) {k : ℕ} (hk : k + 1 ≤ n) (c : E)
    (z : Fin (k + 1) → ℤ) (i : Fin k) :
    sampleDCoordsCenter B hk c z i.castSucc =
      sampleDCoordsCenter B (Nat.le_of_succ_le hk)
        (c - z (Fin.last k) • B ⟨k, hk⟩) (Fin.init z) i := by
  unfold sampleDCoordsCenter
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ↓reduceIte, Fin.val_castSucc,
    Fin.val_last, Fin.init_def]
  congr 2
  abel

private theorem sampleDCoords_apply (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : k ≤ n) (c : E) (z : Fin k → ℤ) :
    sampleDCoords B hB s hs k hk c z =
      ∏ i : Fin k,
        ZLattice.discreteGaussianInt (s / ‖gramSchmidt ℝ B ⟨i.val, lt_of_lt_of_le i.isLt hk⟩‖)
          (div_pos hs (norm_gramSchmidt_pos hB ⟨i.val, lt_of_lt_of_le i.isLt hk⟩))
          (sampleDCoordsCenter B hk c z i) (z i) := by
  induction k generalizing c with
  | zero =>
    have hz : z = Fin.elim0 := funext fun i => i.elim0
    subst hz
    simp [sampleDCoords]
  | succ k ih =>
    rw [sampleDCoords_apply_succ, Fin.prod_univ_castSucc, mul_comm,
      sampleDCoordsCenter_last, ih (Nat.le_of_succ_le hk)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sampleDCoordsCenter_castSucc]
    rfl

private theorem sub_sampleDCenter_eq (B : Fin n → E) (hB : LinearIndependent ℝ B) (c : E)
    (v : Submodule.span ℤ (Set.range B)) (i : Fin n) :
    ((intCombEquiv B hB).symm v i : ℝ) - sampleDCenter B hB c v i =
      ⟪gramSchmidt ℝ B i, (v : E) - c⟫ / ‖gramSchmidt ℝ B i‖ ^ 2 := by
  let z := (intCombEquiv B hB).symm v
  have hv : (v : E) = ∑ j : Fin n, z j • B j := (intCombEquiv_symm_sum hB v).symm
  have hsplit : ⟪gramSchmidt ℝ B i, (v : E)⟫ =
      (z i : ℝ) * ‖gramSchmidt ℝ B i‖ ^ 2 +
        ⟪gramSchmidt ℝ B i, ∑ j : Fin n, if i < j then z j • B j else 0⟫ := by
    rw [hv, inner_sum, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [lt_irrefl, ↓reduceIte, inner_zero_right, zero_add]
    rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, inner_gramSchmidt_self_right]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le), ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right,
        gramSchmidt_inv_triangular ℝ B hlt, mul_zero, inner_zero_right]
    · rw [ite_eq_left hgt]
  unfold sampleDCenter sampleDCoordsCenter
  dsimp only [Fin.eta]
  rw [inner_sub_right, inner_sub_right, hsplit]
  dsimp only [z]
  have hn0 : ‖gramSchmidt ℝ B i‖ ≠ 0 := (norm_gramSchmidt_pos hB i).ne'
  field_simp [hn0]
  ring

private theorem prod_gaussianWeight_eq (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) (v : Submodule.span ℤ (Set.range B)) :
    (∏ i : Fin n, gaussianWeight (s / ‖gramSchmidt ℝ B i‖)
        (((intCombEquiv B hB).symm v i : ℝ) - sampleDCenter B hB c v i)) =
      gaussianWeight s ((v : E) - gramSchmidtProj B c) := by
  have hv_mem : (v : E) ∈ Submodule.span ℝ (Set.range B) :=
    Submodule.span_le_restrictScalars ℤ ℝ (Set.range B) v.property
  have hproj : (v : E) - gramSchmidtProj B c = gramSchmidtProj B ((v : E) - c) := by
    rw [gramSchmidtProj_sub, gramSchmidtProj_eq_self_of_mem_span hv_mem]
  simp only [gaussianWeight, ← Real.exp_sum, hproj, norm_sq_gramSchmidtProj, Real.norm_eq_abs,
    sq_abs]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_sampleDCenter_eq B hB c v i]
  have hni : ‖gramSchmidt ℝ B i‖ ≠ 0 := (norm_gramSchmidt_pos hB i).ne'
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hni, hs0]

/-- Pointwise product mass formula for `sampleD` at `∑ i, z i • B i` in terms of the descending
one-dimensional `ZLattice.discreteGaussianInt` conditionals. -/
theorem sampleD_apply_sum (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) (z : Fin n → ℤ) :
    sampleD B hB s hs c
        ⟨∑ i : Fin n, z i • B i,
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ =
      ∏ i : Fin n,
        ZLattice.discreteGaussianInt (s / ‖gramSchmidt ℝ B i‖)
          (div_pos hs (norm_pos_iff.mpr (gramSchmidt_ne_zero i hB)))
          (⟪gramSchmidt ℝ B i, c - ∑ j : Fin n, if i < j then z j • B j else 0⟫ /
            ‖gramSchmidt ℝ B i‖ ^ 2) (z i) := by
  classical
  have heval : sampleD B hB s hs c (intCombEquiv B hB z) =
      sampleDCoords B hB s hs n le_rfl c z := by
    rw [sampleD, PMF.map_apply, tsum_eq_single z]
    · simp
    · intro w hw
      exact ite_eq_right fun h => hw ((intCombEquiv B hB).injective h.symm)
  have hpt : (⟨∑ i : Fin n, z i • B i,
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
      Submodule.span ℤ (Set.range B)) = intCombEquiv B hB z :=
    Subtype.ext (intCombEquiv_apply hB z).symm
  rw [hpt]
  simpa only [sampleDCoords_apply, sampleDCoordsCenter, Fin.eta] using heval

/-- Exact pointwise product probability formula for `sampleD` at arbitrary center `c : E`. -/
theorem sampleD_apply_toReal_proj (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) (v : Submodule.span ℤ (Set.range B)) :
    (sampleD B hB s hs c v).toReal =
      gaussianWeight s ((v : E) - gramSchmidtProj B c) /
        ∏ i : Fin n, ZLattice.gaussianMass ZLattice.intLatticeReal
          (s / ‖gramSchmidt ℝ B i‖) (sampleDCenter B hB c v i) := by
  classical
  have heval : sampleD B hB s hs c v =
      sampleDCoords B hB s hs n le_rfl c ((intCombEquiv B hB).symm v) := by
    rw [sampleD, PMF.map_apply, tsum_eq_single ((intCombEquiv B hB).symm v)]
    · simp
    · intro z hz
      exact ite_eq_right fun h => hz ((intCombEquiv B hB).injective (by simpa using h.symm))
  rw [heval, sampleDCoords_apply, ENNReal.toReal_prod]
  have hterm (i : Fin n) :
      (ZLattice.discreteGaussianInt (s / ‖gramSchmidt ℝ B i‖)
        (div_pos hs (norm_gramSchmidt_pos hB i))
        (sampleDCenter B hB c v i) ((intCombEquiv B hB).symm v i)).toReal =
      gaussianWeight (s / ‖gramSchmidt ℝ B i‖)
        (((intCombEquiv B hB).symm v i : ℝ) - sampleDCenter B hB c v i) /
      ZLattice.gaussianMass ZLattice.intLatticeReal
        (s / ‖gramSchmidt ℝ B i‖) (sampleDCenter B hB c v i) :=
    discreteGaussianInt_apply_toReal _ _ _ _
  simp_rw [show ∀ i : Fin n, sampleDCoordsCenter B le_rfl c ((intCombEquiv B hB).symm v) i =
    sampleDCenter B hB c v i from fun _ => rfl, hterm, Finset.prod_div_distrib,
    prod_gaussianWeight_eq B hB s hs c v]

/-- Every lattice point lies in the support of `sampleD`. -/
@[simp] theorem sampleD_support (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (c : E) :
    (sampleD B hB s hs c).support = Set.univ := by
  ext v
  simp only [PMF.mem_support_iff, Set.mem_univ, iff_true]
  intro h0
  have hpos : 0 < (sampleD B hB s hs c v).toReal := by
    rw [sampleD_apply_toReal_proj]
    exact div_pos (gaussianWeight_pos _ _) (Finset.prod_pos fun i _ =>
      ZLattice.gaussianMass_pos _ _ (div_pos hs (norm_gramSchmidt_pos hB i)) _)
  rw [h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

end SampleDDef

/-! ### Closeness of `SampleD` to the target discrete Gaussian -/

section SampleDCloseness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

private theorem discreteGaussian_eq_proj (B : Fin n → E)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))] (s : ℝ) (hs : 0 < s) (c : E) :
    ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c =
      ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs (gramSchmidtProj B c) := by
  let L := Submodule.span ℤ (Set.range B)
  have hfactor (v : L) :
      gaussianWeight s ((v : E) - c) =
        gaussianWeight s (c - gramSchmidtProj B c) *
          gaussianWeight s ((v : E) - gramSchmidtProj B c) := by
    have hv : (v : E) ∈ Submodule.span ℝ (Set.range B) :=
      Submodule.span_le_restrictScalars ℤ ℝ (Set.range B) v.property
    simp only [gaussianWeight, ← Real.exp_add, norm_sq_sub_eq_gramSchmidtProj_add hv c]
    congr 1
    ring
  have hmass : ZLattice.gaussianMass L s c =
      gaussianWeight s (c - gramSchmidtProj B c) *
        ZLattice.gaussianMass L s (gramSchmidtProj B c) := by
    simp only [ZLattice.gaussianMass, hfactor, tsum_mul_left]
  ext v
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [ZLattice.discreteGaussian_apply_toReal, ZLattice.discreteGaussian_apply_toReal,
    hfactor v, hmass, mul_div_mul_left _ _ (gaussianWeight_pos _ _).ne']

omit [FiniteDimensional ℝ E] in
private theorem sampleD_denom_mem_Icc (B : Fin n → E) (hB : LinearIndependent ℝ B)
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    (c : E) (v : Submodule.span ℤ (Set.range B)) :
    (∏ i : Fin n, ZLattice.gaussianMass ZLattice.intLatticeReal
        (s / ‖gramSchmidt ℝ B i‖) (sampleDCenter B hB c v i)) ∈
      Set.Icc
        ((∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖) * (1 - ε) ^ n)
        ((∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖) * (1 + ε) ^ n) := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have hstep (i : Fin n) := gaussianMass_intLatticeReal_mem_Icc
    (div_pos hs (norm_gramSchmidt_pos hB i)) hε0 (hη i) (sampleDCenter B hB c v i)
  refine ⟨?_, ?_⟩
  · calc (∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖) * (1 - ε) ^ n
        = ∏ i : Fin n, (s / ‖gramSchmidt ℝ B i‖) * (1 - ε) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := by
          gcongr with i _
          exact (hstep i).1
  · calc _ ≤ ∏ i : Fin n, (s / ‖gramSchmidt ℝ B i‖) * (1 + ε) := by
          refine Finset.prod_le_prod₀ (fun i _ => (ZLattice.gaussianMass_pos _ _
              (div_pos hs (norm_gramSchmidt_pos hB i)) _).le)
            (fun i _ => (hstep i).2)
      _ = (∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖) * (1 + ε) ^ n := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem gaussianMass_proj_mem_Icc (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    (c : E) :
    ZLattice.gaussianMass (Submodule.span ℤ (Set.range B)) s (gramSchmidtProj B c) ∈
      Set.Icc
        ((∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖) * (1 - ε) ^ n)
        ((∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖) * (1 + ε) ^ n) := by
  let L := Submodule.span ℤ (Set.range B)
  let P := sampleD B hB s hs c
  let A := ∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖
  let ZP (v : L) := ∏ i : Fin n, ZLattice.gaussianMass ZLattice.intLatticeReal
    (s / ‖gramSchmidt ℝ B i‖) (sampleDCenter B hB c v i)
  have hPsum : Summable (fun v : L => (P v).toReal) :=
    ENNReal.summable_toReal (by rw [P.tsum_coe]; exact ENNReal.one_ne_top)
  have hPone : ∑' v : L, (P v).toReal = 1 := by
    have hcoe := P.tsum_coe
    ennreal_to_real at hcoe
    exact hcoe
  have hZP_pos (v : L) : 0 < ZP v := Finset.prod_pos fun i _ =>
    ZLattice.gaussianMass_pos _ _ (div_pos hs (norm_gramSchmidt_pos hB i)) _
  have hw_eq (v : L) :
      gaussianWeight s ((v : E) - gramSchmidtProj B c) = (P v).toReal * ZP v := by
    rw [sampleD_apply_toReal_proj B hB s hs c v, div_mul_cancel₀ _ (hZP_pos v).ne']
  have hsumW : Summable (fun v : L => (P v).toReal * ZP v) := by
    simpa only [← hw_eq] using ZLattice.summable_gaussianWeight L s hs (gramSchmidtProj B c)
  have hmass :
      ZLattice.gaussianMass L s (gramSchmidtProj B c) = ∑' v : L, (P v).toReal * ZP v :=
    tsum_congr hw_eq
  rw [hmass]
  refine ⟨?_, ?_⟩
  · calc A * (1 - ε) ^ n = ∑' v : L, (P v).toReal * (A * (1 - ε) ^ n) := by
          rw [tsum_mul_right, hPone, one_mul]
      _ ≤ ∑' v : L, (P v).toReal * ZP v :=
          (hPsum.mul_right _).tsum_le_tsum (fun v => mul_le_mul_of_nonneg_left
            (sampleD_denom_mem_Icc B hB s hs ε hε0 hε1 hη c v).1 ENNReal.toReal_nonneg) hsumW
  · calc ∑' v : L, (P v).toReal * ZP v
        ≤ ∑' v : L, (P v).toReal * (A * (1 + ε) ^ n) :=
          hsumW.tsum_le_tsum (fun v => mul_le_mul_of_nonneg_left
            (sampleD_denom_mem_Icc B hB s hs ε hε0 hε1 hη c v).2 ENNReal.toReal_nonneg)
            (hPsum.mul_right _)
      _ = A * (1 + ε) ^ n := by rw [tsum_mul_right, hPone, one_mul]

private theorem sampleD_toReal_mem_Icc (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    (c : E) (v : Submodule.span ℤ (Set.range B)) :
    (sampleD B hB s hs c v).toReal ∈ Set.Icc
      (((1 - ε) / (1 + ε)) ^ n *
        (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c v).toReal)
      (((1 + ε) / (1 - ε)) ^ n *
        (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c v).toReal) := by
  let L := Submodule.span ℤ (Set.range B)
  let A := ∏ i : Fin n, s / ‖gramSchmidt ℝ B i‖
  let ZP := ∏ i : Fin n, ZLattice.gaussianMass ZLattice.intLatticeReal
    (s / ‖gramSchmidt ℝ B i‖) (sampleDCenter B hB c v i)
  let ZQ := ZLattice.gaussianMass L s (gramSchmidtProj B c)
  have hZP_mem := sampleD_denom_mem_Icc B hB s hs ε hε0 hε1 hη c v
  have hZQ_mem := gaussianMass_proj_mem_Icc B hB s hs ε hε0 hε1 hη c
  have hZP_pos : 0 < ZP := Finset.prod_pos fun i _ =>
    ZLattice.gaussianMass_pos _ _ (div_pos hs (norm_gramSchmidt_pos hB i)) _
  have hZQ_pos : 0 < ZQ := ZLattice.gaussianMass_pos L s hs (gramSchmidtProj B c)
  have hratio_lo : ((1 - ε) / (1 + ε)) ^ n ≤ ZQ / ZP := by
    rw [div_pow, div_le_div_iff₀ (pow_pos (by linarith) n) hZP_pos]
    have hmul : (1 - ε) ^ n * ZP ≤ (1 - ε) ^ n * (A * (1 + ε) ^ n) :=
      mul_le_mul_of_nonneg_left hZP_mem.2 (pow_nonneg (by linarith) n)
    have hmul2 : A * (1 - ε) ^ n * (1 + ε) ^ n ≤ ZQ * (1 + ε) ^ n :=
      mul_le_mul_of_nonneg_right hZQ_mem.1 (pow_nonneg (by linarith) n)
    linarith
  have hratio_hi : ZQ / ZP ≤ ((1 + ε) / (1 - ε)) ^ n := by
    rw [div_pow, div_le_div_iff₀ hZP_pos (pow_pos (by linarith) n)]
    have hmul : ZQ * (1 - ε) ^ n ≤ A * (1 + ε) ^ n * (1 - ε) ^ n :=
      mul_le_mul_of_nonneg_right hZQ_mem.2 (pow_nonneg (by linarith) n)
    have hmul2 : (1 + ε) ^ n * (A * (1 - ε) ^ n) ≤ (1 + ε) ^ n * ZP :=
      mul_le_mul_of_nonneg_left hZP_mem.1 (pow_nonneg (by linarith) n)
    linarith
  have hscaled : (sampleD B hB s hs c v).toReal =
      ZQ / ZP * (ZLattice.discreteGaussian L s hs c v).toReal := by
    rw [discreteGaussian_eq_proj B s hs c, ZLattice.discreteGaussian_apply_toReal,
      sampleD_apply_toReal_proj]
    change gaussianWeight s ((v : E) - gramSchmidtProj B c) / ZP =
      ZQ / ZP * (gaussianWeight s ((v : E) - gramSchmidtProj B c) / ZQ)
    field_simp [hZP_pos.ne', hZQ_pos.ne']
  rw [hscaled]
  exact ⟨mul_le_mul_of_nonneg_right hratio_lo ENNReal.toReal_nonneg,
    mul_le_mul_of_nonneg_right hratio_hi ENNReal.toReal_nonneg⟩

/-- Sharp pointwise ratio lower bound for `sampleD` against `ZLattice.discreteGaussian`. -/
theorem sampleD_ge_ratio_mul_discreteGaussian (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    (c : E) (v : Submodule.span ℤ (Set.range B)) :
    ENNReal.ofReal (((1 - ε) / (1 + ε)) ^ n) *
        ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c v ≤
      sampleD B hB s hs c v := by
  have hreal := (sampleD_toReal_mem_Icc B hB s hs ε hε0 hε1 hη c v).1
  have hnn : 0 ≤ ((1 - ε) / (1 + ε)) ^ n := pow_nonneg (div_nonneg (by linarith) (by linarith)) n
  ennreal_to_real using hreal

/-- Sharp pointwise ratio upper bound for `sampleD` against `ZLattice.discreteGaussian`, pairing
with `sampleD_ge_ratio_mul_discreteGaussian`. -/
theorem sampleD_le_ratio_mul_discreteGaussian (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    (c : E) (v : Submodule.span ℤ (Set.range B)) :
    sampleD B hB s hs c v ≤
      ENNReal.ofReal (((1 + ε) / (1 - ε)) ^ n) *
        ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c v := by
  have hreal := (sampleD_toReal_mem_Icc B hB s hs ε hε0 hε1 hη c v).2
  have hnn : 0 ≤ ((1 + ε) / (1 - ε)) ^ n := pow_nonneg (div_nonneg (by linarith) (by linarith)) n
  ennreal_to_real using hreal

/-- Whenever `0 < ε < 1` and `s / ‖gramSchmidt ℝ B i‖ ≥ η_ε(ℤ)` for every `i`, `sampleD B hB s hs c`
is within statistical distance `1 - ((1 - ε) / (1 + ε)) ^ n` (`< 1`) of
`ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c`. -/
theorem sampleD_closeTo_discreteGaussian (B : Fin n → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B i‖)
    (c : E) :
    CloseTo (sampleD B hB s hs c)
      (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c)
      (ENNReal.ofReal (1 - ((1 - ε) / (1 + ε)) ^ n)) := by
  have hle1 : ((1 - ε) / (1 + ε)) ^ n ≤ 1 :=
    pow_le_one₀ (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith))
  refine CloseTo.of_le_apply (sub_nonneg.mpr hle1) fun v => ?_
  simpa only [sub_sub_cancel] using
    sampleD_ge_ratio_mul_discreteGaussian B hB s hs ε hε0 hε1 hη c v

end SampleDCloseness

/-! ### Exact 1-D identity -/

section DimensionOne

/-- In dimension `n = 1`, `sampleD` coincides identically with `ZLattice.discreteGaussian` at every
positive width `s > 0` and every center `c` (with zero smoothing error). -/
theorem sampleD_eq_discreteGaussian_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : Fin 1 → E) (hB : LinearIndependent ℝ B)
    [DiscreteTopology (Submodule.span ℤ (Set.range B))]
    (s : ℝ) (hs : 0 < s) (c : E) :
    sampleD B hB s hs c =
      ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c := by
  let L := Submodule.span ℤ (Set.range B)
  have hconst (v : L) :
      sampleDCenter B hB c v 0 = ⟪gramSchmidt ℝ B 0, c⟫ / ‖gramSchmidt ℝ B 0‖ ^ 2 := by
    simpa [sampleDCenter] using sampleDCoordsCenter_last B (le_rfl : 1 ≤ 1) c
      ((intCombEquiv B hB).symm v)
  let Z₀ := ZLattice.gaussianMass ZLattice.intLatticeReal
    (s / ‖gramSchmidt ℝ B 0‖) (⟪gramSchmidt ℝ B 0, c⟫ / ‖gramSchmidt ℝ B 0‖ ^ 2)
  have hZ₀ : 0 < Z₀ :=
    ZLattice.gaussianMass_pos _ _ (div_pos hs (norm_gramSchmidt_pos hB 0)) _
  have hP (v : L) :
      (sampleD B hB s hs c v).toReal =
        gaussianWeight s ((v : E) - gramSchmidtProj B c) / Z₀ := by
    rw [sampleD_apply_toReal_proj, Fin.prod_univ_one, hconst v]
  have hZQ : ZLattice.gaussianMass L s (gramSchmidtProj B c) = Z₀ := by
    have hPone : ∑' v : L, (sampleD B hB s hs c v).toReal = 1 := by
      have hcoe := (sampleD B hB s hs c).tsum_coe
      ennreal_to_real at hcoe
      exact hcoe
    have hsum : ZLattice.gaussianMass L s (gramSchmidtProj B c) =
        ∑' v : L, (sampleD B hB s hs c v).toReal * Z₀ :=
      tsum_congr fun v => by rw [hP v, div_mul_cancel₀ _ hZ₀.ne']
    rw [hsum, tsum_mul_right, hPone, one_mul]
  ext v
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [discreteGaussian_eq_proj B s hs c, ZLattice.discreteGaussian_apply_toReal, hP v, hZQ]

end DimensionOne

end Cslib.Algorithms.LatticeReduction
