/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.Dual
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Integer lattice bases, fine discrete grid, and parallelepiped representatives

This module provides the lattice-geometric foundation for the finite distributional core of the
Micciancio–Regev `IncGDD` to `ℓ₂`-SIS reduction ([MicciancioRegev2007], §2 and §5.2):

* Full-rank integer lattice bases `intCol`, `intLattice`, real cast `matR`, and rank transport
  `intColCast`.
* The fine discrete grid `gridLattice n q = (1 / q) ℤⁿ` and dual-mass monotonicity from
  `intLattice B` to `gridLattice n q`.
* Fundamental parallelepiped reduction `modParallelepiped B x = B * frac(B⁻¹ x)` and its
  canonical finite set of grid representatives `GridRep B q` (`G_q ∩ P(B)`), together with the
  exact cardinality formula `Fintype.card (GridRep B q) = q ^ n * |det B|`.

## Main definitions

* `Cslib.Crypto.SIS.MR07.intCol`, `intLattice`, `gridLattice`, `matR`, `intColCast`: integer
  lattice bases, the fine grid `G_q = (1 / q) ℤⁿ`, and column-norm transport.
* `Cslib.Crypto.SIS.MR07.modParallelepiped`: parallelepiped reduction `x mod P(B)`.
* `Cslib.Crypto.SIS.MR07.GridRep`, `GridRep.toVec`: finite set of grid representatives
  `G_q ∩ P(B)`.

## Main results

* `Cslib.Crypto.SIS.MR07.linearIndependent_intCol_iff_det_ne_zero`, `isZLattice_intLattice`,
  `finrank_intLattice`, `isZLattice_gridLattice`: column linear-independence characterization,
  full-rank `ℤ`-lattice instances, and ambient rank equality.
* `Cslib.Crypto.SIS.MR07.mem_intLattice_iff`, `mem_dual_intLattice_iff`, `mem_gridLattice_iff`:
  primal, dual, and fine-grid basis membership characterizations.
* `Cslib.Crypto.SIS.MR07.gaussianMass_dual_gridLattice_le`: dual-mass monotonicity from
  `intLattice B` to `gridLattice n q`.
* `Cslib.Crypto.SIS.MR07.modParallelepiped_idemp`, `modParallelepiped_mem_of_le`,
  `modParallelepiped_abs_le`: idempotence, superlattice preservation, and coordinate bounds on
  `P(B)`.
* `Cslib.Crypto.SIS.MR07.card_gridRep`: exact cardinality `Fintype.card (GridRep B q) =
  q ^ n * |det B|`.
* `Cslib.Crypto.SIS.MR07.covolume_intLattice`, `finrank_dual_intLattice`: covolume formula
  `ZLattice.covolume (intLattice B) = |det B|` and dual-lattice rank equality.

## Implementation notes

* Setting the discretization grid to `G_q = (1 / q) ℤⁿ` at the SIS modulus `q` follows the prose
  remark in [MicciancioRegev2007] (§2, p. 8) and gives `intLattice B ≤ gridLattice n q` directly
  for every integer matrix `B`.
* `GridRep B q` stores integer numerator coordinates `u : Fin n → ℤ` together with an explicit
  coordinate box `|u i| ≤ q * ∑ j, |B i j|` so `Fintype (GridRep B q)` is constructed from a
  finite box without invoking compactness arguments.
* Integer quotient cardinalities for both `GridRep B q` (here) and `SublatticeQuot B S` (in
  `CslibFrontier/Crypto/Computational/SIS/MR07Core/Combine.lean`) factor through the shared lemma
  `card_quot_range_mulVecLin`.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], §2 (p. 8) and §5.2 (pp. 20–24 of the December 27, 2005 author's
  copy).
-/

public section

namespace Cslib.Crypto.SIS.MR07

open ZLattice Module MeasureTheory ProbabilityTheory
open scoped _root_.Matrix BigOperators RealInnerProductSpace

variable {n : ℕ}

/-! ### Integer lattice bases and fine discrete grid -/

/-- Column `j` of an integer matrix `B` viewed in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def intCol (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (B i j : ℝ)

/-- Integer lattice `L(B) ⊂ ℝⁿ` spanned by the columns of `B`. -/
@[expose] def intLattice (B : Matrix (Fin n) (Fin n) ℤ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (intCol B))

/-- Fine discrete grid lattice `G_q = (1 / q) ℤⁿ ⊂ ℝⁿ`. [MicciancioRegev2007] §2 (p. 8) remarks in
prose on fine-grid discretization; setting `G_q = (1 / q) ℤⁿ` at the SIS modulus `q` is this
module's representation choice. -/
@[expose] noncomputable def gridLattice (n q : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range fun j : Fin n =>
    ((q : ℝ)⁻¹ : ℝ) • EuclideanSpace.basisFun (Fin n) ℝ j)

/-- Real matrix cast of an integer matrix. -/
abbrev matR (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  B.map Int.cast

/-- Embed an integer vector in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable abbrev toVecℤ (v : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (v i : ℝ)

/-- Embed a `G_q` grid integer coordinate vector `(1 / q) • v` in `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable abbrev gridVec (q : ℕ) (u : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  ((q : ℝ)⁻¹ : ℝ) • toVecℤ u

/-- The real cast of an integer matrix with nonzero determinant has unit determinant. -/
private theorem isUnit_matR_det {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    IsUnit (matR B).det := by
  have hdet : (matR B).det = (B.det : ℝ) := by
    simpa [matR] using ((Int.castRingHom ℝ).map_det B).symm
  rw [isUnit_iff_ne_zero, hdet]
  exact Int.cast_ne_zero.mpr hB

/-- Right-inverse identity `matR B * (matR B)⁻¹ = 1` for `B.det ≠ 0`. -/
theorem matR_mul_inv {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    matR B * (matR B)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (matR B) (isUnit_matR_det hB)

/-- Left-inverse identity `(matR B)⁻¹ * matR B = 1` for `B.det ≠ 0`. -/
theorem matR_inv_mul {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    (matR B)⁻¹ * matR B = 1 :=
  Matrix.nonsing_inv_mul (matR B) (isUnit_matR_det hB)

/-- Embedding integer vectors into `EuclideanSpace ℝ (Fin n)` is injective. -/
theorem toVecℤ_injective : Function.Injective (toVecℤ (n := n)) :=
  fun _ _ h => funext fun i => Int.cast_injective (congrArg (fun v => v i) h)

private theorem gridVec_injective {q : ℕ} (hq : 0 < q) :
    Function.Injective (gridVec (n := n) q) :=
  fun _ _ h => toVecℤ_injective
    (smul_right_injective _ (inv_ne_zero (Nat.cast_ne_zero.mpr hq.ne')) h)

private theorem gridVec_mul_nat {q : ℕ} (hq : 0 < q) (v : Fin n → ℤ) :
    gridVec q (fun i => (q : ℤ) * v i) = toVecℤ v := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  ext i
  simp [inv_mul_cancel_left₀ hq0]

/-- Real coordinates of `toVecℤ (B *ᵥ k)` equal `matR B *ᵥ (Int.cast ∘ k)`. -/
theorem ofLp_toVecℤ_mulVec (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n → ℤ) :
    WithLp.ofLp (toVecℤ (B *ᵥ k)) = matR B *ᵥ fun j => (k j : ℝ) := by
  funext i
  simp [matR, Matrix.mulVec, dotProduct]

/-- Squared Euclidean norm of `toVecℤ z` expressed as the sum of coordinate squares. -/
theorem norm_sq_toVecℤ {m : ℕ} (z : Fin m → ℤ) :
    ∑ j : Fin m, (z j : ℝ) ^ 2 = ‖toVecℤ z‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- The columns of an invertible integer matrix `B` form an `ℝ`-basis of
`EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def intColBasis (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  Basis.ofEquivFun
    { toFun := fun x => (matR B)⁻¹ *ᵥ WithLp.ofLp x
      map_add' := fun _ _ => Matrix.mulVec_add _ _ _
      map_smul' := fun _ _ => Matrix.mulVec_smul _ _ _
      invFun := fun v => WithLp.toLp 2 (matR B *ᵥ v)
      left_inv := fun x => by
        ext i
        change (matR B *ᵥ ((matR B)⁻¹ *ᵥ WithLp.ofLp x)) i = x i
        rw [Matrix.mulVec_mulVec, matR_mul_inv hB, Matrix.one_mulVec]
      right_inv := fun v => by
        change (matR B)⁻¹ *ᵥ (matR B *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, matR_inv_mul hB, Matrix.one_mulVec] }

private theorem coe_intColBasis (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    ⇑(intColBasis B hB) = intCol B := by
  ext j i
  simp [intColBasis, intCol, matR]

private theorem intLattice_eq_span_basis (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    intLattice B = Submodule.span ℤ (Set.range (intColBasis B hB)) := by
  rw [intLattice, coe_intColBasis]

/-- Real linear independence of the columns `intCol M` is equivalent to `M.det ≠ 0`. -/
theorem linearIndependent_intCol_iff_det_ne_zero (M : Matrix (Fin n) (Fin n) ℤ) :
    LinearIndependent ℝ (intCol M) ↔ M.det ≠ 0 := by
  refine ⟨fun hli hdet0 => ?_, fun hdet =>
    coe_intColBasis M hdet ▸ (intColBasis M hdet).linearIndependent⟩
  have hcast : (matR M).det = (M.det : ℝ) := by
    simpa [matR] using ((Int.castRingHom ℝ).map_det M).symm
  obtain ⟨c, hc_ne, hmul⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr (by rw [hcast, hdet0, Int.cast_zero])
  refine hc_ne (funext (Fintype.linearIndependent_iff.mp hli c ?_))
  ext i
  simpa [matR, Matrix.mulVec, dotProduct, intCol, mul_comm] using congrFun hmul i

private theorem intLattice_le_span_basisFun (B : Matrix (Fin n) (Fin n) ℤ) :
    (intLattice B : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  refine SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have heq : intCol B j = ∑ i : Fin n, B i j • b i := by
    ext i
    simp [intCol, b, EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [SetLike.mem_coe, heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Every integer lattice `intLattice B` is discrete in `EuclideanSpace ℝ (Fin n)`. -/
instance discreteTopology_intLattice (B : Matrix (Fin n) (Fin n) ℤ) :
    DiscreteTopology (intLattice B) :=
  DiscreteTopology.of_subset
    (inferInstance : DiscreteTopology
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)))
    (intLattice_le_span_basisFun B)

/-- Full-rank integer lattices are full-rank `ℤ`-lattices in `EuclideanSpace ℝ (Fin n)`. -/
theorem isZLattice_intLattice {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    IsZLattice ℝ (intLattice B) :=
  ⟨(intLattice_eq_span_basis B hB).symm ▸ IsZLattice.span_top⟩

/-- Rank of a full-rank integer lattice equals the ambient dimension `n`. -/
theorem finrank_intLattice {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    Module.finrank ℤ (intLattice B) = n := by
  have := isZLattice_intLattice hB
  rw [ZLattice.rank ℝ (intLattice B), finrank_euclideanSpace_fin]

/-- Rank of the dual of a full-rank integer lattice equals the ambient dimension `n`. -/
theorem finrank_dual_intLattice {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    Module.finrank ℤ
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) =
      n := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have : DiscreteTopology (LinearMap.BilinForm.dualSubmodule
      (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) :=
    ZLattice.discreteTopology_dualSubmodule (intLattice B)
  have : IsZLattice ℝ (LinearMap.BilinForm.dualSubmodule
      (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) :=
    ZLattice.isZLattice_dualSubmodule (intLattice B)
  rw [ZLattice.rank ℝ _, finrank_euclideanSpace_fin]

/-- The covolume of a full-rank integer lattice equals `|det B|`. -/
theorem covolume_intLattice {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    ZLattice.covolume (intLattice B) = |(B.det : ℝ)| := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let b := intColBasis B hB
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hfd : IsAddFundamentalDomain (intLattice B) (ZSpan.fundamentalDomain b) volume := by
    rw [intLattice_eq_span_basis B hB]
    exact ZSpan.isAddFundamentalDomain b volume
  have hvol : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      Measure.real_def, OrthonormalBasis.coe_toBasis, e.volume_parallelepiped]
    simp
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (intLattice B) volume hfd,
    ZSpan.measureReal_fundamentalDomain b volume e.toBasis, hvol, mul_one]
  have hdet : e.toBasis.det b = (matR B).det := by
    rw [Module.Basis.det_apply]
    congr 1
    ext i j
    simp [Module.Basis.toMatrix_apply, b, intColBasis, matR, e]
  have hcast : (matR B).det = (B.det : ℝ) := by
    simpa [matR] using ((Int.castRingHom ℝ).map_det B).symm
  rw [hdet, hcast]

/-- Transport the columns of `S` across `finrank_intLattice hB` to match `Fin (finrank ℤ L)`. -/
@[expose] noncomputable def intColCast (B S : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    Fin (Module.finrank ℤ (intLattice B)) → EuclideanSpace ℝ (Fin n) :=
  intCol S ∘ Fin.cast (finrank_intLattice hB)

/-- Transporting `intCol S` across `finrank_intLattice` preserves its Pi supremum norm. -/
theorem norm_intColCast (B S : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    ‖intColCast B S hB‖ = ‖intCol S‖ := by
  refine le_antisymm ?_ ?_ <;> rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)] <;> intro i
  · exact norm_le_pi_norm (intCol S) _
  · simpa [intColCast] using norm_le_pi_norm (intColCast B S hB)
      (Fin.cast (finrank_intLattice hB).symm i)

/-- The `ℝ`-basis of the fine grid `G_q = (1 / q) ℤⁿ`. -/
private noncomputable def gridBasis (n q : ℕ) (hq : 0 < q) :
    Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.unitsSMul
    (fun _ => Units.mk0 ((q : ℝ)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.mpr hq.ne')))

private theorem gridLattice_eq_span_basis {q : ℕ} (hq : 0 < q) :
    gridLattice n q = Submodule.span ℤ (Set.range (gridBasis n q hq)) :=
  congrArg (Submodule.span ℤ) <| congrArg Set.range <| funext fun _ => by
    simp [gridBasis, Basis.unitsSMul_apply]

private theorem gridLattice_zero_eq_bot (n : ℕ) : gridLattice n 0 = ⊥ :=
  Submodule.span_eq_bot.mpr fun _ ⟨_, hj⟩ => by simpa using hj.symm

/-- The fine grid `G_q = (1 / q) ℤⁿ` is discrete for every `q : ℕ`. -/
instance discreteTopology_gridLattice (n q : ℕ) : DiscreteTopology (gridLattice n q) :=
  q.eq_zero_or_pos.elim
    (fun hq0 => hq0 ▸ (gridLattice_zero_eq_bot n).symm ▸
      (inferInstance : DiscreteTopology (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))))
    (fun hq => (gridLattice_eq_span_basis hq).symm ▸
      (inferInstance : DiscreteTopology (Submodule.span ℤ (Set.range (gridBasis n q hq)))))

/-- The fine grid `G_q = (1 / q) ℤⁿ` is a full-rank `ℤ`-lattice for `q > 0`. -/
theorem isZLattice_gridLattice {q : ℕ} (hq : 0 < q) :
    IsZLattice ℝ (gridLattice n q) :=
  ⟨(gridLattice_eq_span_basis hq).symm ▸ IsZLattice.span_top⟩

/-- Characterization of membership in `intLattice B`. -/
theorem mem_intLattice_iff (B : Matrix (Fin n) (Fin n) ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ intLattice B ↔ ∃ k : Fin n → ℤ, x = WithLp.toLp 2 (fun i => ((B *ᵥ k) i : ℝ)) := by
  rw [intLattice, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun k => ?_
  have hsum : WithLp.toLp 2 (fun i => ((B *ᵥ k) i : ℝ)) = ∑ j : Fin n, k j • intCol B j := by
    ext i
    simp [intCol, Matrix.mulVec, dotProduct, mul_comm]
  rw [eq_comm, hsum]

/-- Dual-lattice basis characterization: for any full-rank integer matrix `B`, the inner-product
dual `(intLattice B)*` consists precisely of `(matR B)⁻¹ᵀ *ᵥ c` for `c : Fin n → ℤ`. -/
theorem mem_dual_intLattice_iff {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B) ↔
      ∃ c : Fin n → ℤ, WithLp.ofLp x = (matR B)⁻¹ᵀ *ᵥ fun j => (c j : ℝ) := by
  rw [show intLattice B =
        Submodule.span ℤ (Set.range fun j : Fin n => WithLp.toLp 2 fun i => matR B i j) from rfl,
    ZLattice.dualSubmodule_span_matrix_cols (B := matR B) (isUnit_matR_det hB).ne_zero,
    Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c => ?_
  have hsum : WithLp.toLp 2 ((matR B)⁻¹ᵀ *ᵥ fun j => (c j : ℝ)) =
      ∑ j : Fin n, c j • WithLp.toLp 2 fun i => (matR B)⁻¹ᵀ i j := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [← hsum, eq_comm]
  exact ⟨congrArg WithLp.ofLp, fun h => by ext i; exact congrFun h i⟩

/-- Characterization of membership in `gridLattice n q`. -/
theorem mem_gridLattice_iff {q : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ gridLattice n q ↔
      ∃ u : Fin n → ℤ, x = ((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 (fun i => (u i : ℝ)) := by
  rw [gridLattice, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun u => ?_
  have hsum : ((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 (fun i => (u i : ℝ)) =
      ∑ j : Fin n, u j • (((q : ℝ)⁻¹ : ℝ) • EuclideanSpace.basisFun (Fin n) ℝ j) := by
    ext i
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply, mul_comm]
  rw [eq_comm, hsum]

/-- Every integer lattice is contained in the fine grid `G_q` for `q > 0`. -/
theorem intLattice_le_gridLattice {q : ℕ} (hq : 0 < q) (B : Matrix (Fin n) (Fin n) ℤ) :
    intLattice B ≤ gridLattice n q := by
  intro x hx
  obtain ⟨k, rfl⟩ := (mem_intLattice_iff B x).1 hx
  exact (mem_gridLattice_iff _).2 ⟨fun i => (q : ℤ) * (B *ᵥ k) i, (gridVec_mul_nat hq _).symm⟩

/-- Dual-mass monotonicity from `intLattice B` to the fine grid `gridLattice n q`. -/
theorem gaussianMass_dual_gridLattice_le {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {q : ℕ} (hq : 0 < q) {s : ℝ} (hs : 0 < s) :
    gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
        (gridLattice n q)) (1 / s) 0 - 1 ≤
      gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
        (intLattice B)) (1 / s) 0 - 1 := by
  have := isZLattice_intLattice hB
  have := isZLattice_gridLattice (n := n) hq
  have := discreteTopology_dualSubmodule (intLattice B)
  have := discreteTopology_dualSubmodule (gridLattice n q)
  -- Reversing `intLattice B ≤ gridLattice n q` gives `(gridLattice n q)* ≤ (intLattice B)*`.
  have hsub : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
      (gridLattice n q) ≤
      LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B) :=
    fun _ hw y hy => hw y (intLattice_le_gridLattice hq B hy)
  have hinv : 0 < 1 / s := one_div_pos.mpr hs
  refine sub_le_sub_right ?_ 1
  exact (summable_gaussianWeight _ (1 / s) hinv 0).tsum_le_tsum_of_inj
    (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
    (fun _ _ => (gaussianWeight_pos _ _).le) (fun _ => le_rfl)
    (summable_gaussianWeight _ (1 / s) hinv 0)

/-! ### Fundamental parallelepiped reduction -/

/-- Parallelepiped representative `x mod P(B) = B * frac(B⁻¹ x)` for invertible `B`. -/
@[expose] noncomputable def modParallelepiped (B : Matrix (Fin n) (Fin n) ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let Bℝ : Matrix (Fin n) (Fin n) ℝ := B.map Int.cast
  let ξ := Bℝ⁻¹ *ᵥ (WithLp.ofLp x)
  WithLp.toLp 2 (Bℝ *ᵥ fun k => ξ k - (Int.floor (ξ k) : ℝ))

/-- Parallelepiped reduction maps `0` to `0`. -/
theorem modParallelepiped_zero (B : Matrix (Fin n) (Fin n) ℤ) :
    modParallelepiped B 0 = 0 := by
  ext i
  simp [modParallelepiped, Matrix.mulVec, dotProduct]

/-- Basis coordinates of `modParallelepiped B x` are the coordinatewise fractional parts of
`(matR B)⁻¹ *ᵥ x`. -/
theorem inv_mulVec_modParallelepiped {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (matR B)⁻¹ *ᵥ WithLp.ofLp (modParallelepiped B x) =
      fun k => Int.fract (((matR B)⁻¹ *ᵥ WithLp.ofLp x) k) := by
  change (matR B)⁻¹ *ᵥ (matR B *ᵥ fun k => _ - (Int.floor _ : ℝ)) = _
  rw [Matrix.mulVec_mulVec, matR_inv_mul hB, Matrix.one_mulVec]
  rfl

/-- Every vector differs from its parallelepiped reduction by an element of `intLattice B`. -/
theorem sub_modParallelepiped_mem {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) : x - modParallelepiped B x ∈ intLattice B := by
  set ξ := (matR B)⁻¹ *ᵥ WithLp.ofLp x
  refine (mem_intLattice_iff B _).2 ⟨fun k => Int.floor (ξ k), ?_⟩
  ext i
  have hx : WithLp.ofLp x = matR B *ᵥ ξ := by
    simp [ξ, Matrix.mulVec_mulVec, matR_mul_inv hB]
  rw [PiLp.sub_apply, modParallelepiped]
  change (WithLp.ofLp x - matR B *ᵥ (fun k => ξ k - (Int.floor (ξ k) : ℝ))) i = _
  rw [hx, ← Matrix.mulVec_sub]
  simp [matR, Matrix.mulVec, dotProduct]

/-- Parallelepiped reduction is invariant under translation by `intLattice B`. -/
theorem modParallelepiped_add_mem {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ intLattice B) :
    modParallelepiped B (x + y) = modParallelepiped B x := by
  obtain ⟨m, rfl⟩ := (mem_intLattice_iff B y).1 hy
  have hinv : (matR B)⁻¹ *ᵥ WithLp.ofLp (x + toVecℤ (B *ᵥ m)) =
      (matR B)⁻¹ *ᵥ WithLp.ofLp x + fun k => (m k : ℝ) := by
    change (matR B)⁻¹ *ᵥ (WithLp.ofLp x + WithLp.ofLp (toVecℤ (B *ᵥ m))) = _
    rw [Matrix.mulVec_add, ofLp_toVecℤ_mulVec, Matrix.mulVec_mulVec, matR_inv_mul hB,
      Matrix.one_mulVec]
  unfold modParallelepiped
  dsimp only
  rw [hinv]
  congr 2
  funext k
  simp [Int.floor_add_intCast]

/-- Reducing modulo the fundamental parallelepiped `P(B)` is idempotent for `B.det ≠ 0`. -/
theorem modParallelepiped_idemp {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    modParallelepiped B (modParallelepiped B x) = modParallelepiped B x := by
  have h := inv_mulVec_modParallelepiped hB x
  unfold modParallelepiped
  dsimp only
  change WithLp.toLp 2 (matR B *ᵥ fun k =>
    ((matR B)⁻¹ *ᵥ WithLp.ofLp (modParallelepiped B x)) k -
      (Int.floor (((matR B)⁻¹ *ᵥ WithLp.ofLp (modParallelepiped B x)) k) : ℝ)) = _
  rw [h]
  congr 2
  funext k
  change Int.fract _ - (Int.floor (Int.fract _) : ℝ) = _
  rw [Int.floor_fract, Int.cast_zero, sub_zero, Int.fract]

/-- Two vectors have the same parallelepiped representative iff their difference lies in
`intLattice B`. -/
theorem modParallelepiped_eq_iff_sub_mem {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (x y : EuclideanSpace ℝ (Fin n)) :
    modParallelepiped B x = modParallelepiped B y ↔ x - y ∈ intLattice B := by
  refine ⟨fun h => ?_, fun h => by rw [← add_sub_cancel y x, modParallelepiped_add_mem hB h]⟩
  have hdiff : x - y = (x - modParallelepiped B x) - (y - modParallelepiped B y) := by
    rw [h]
    abel
  rw [hdiff]
  exact Submodule.sub_mem _ (sub_modParallelepiped_mem hB x) (sub_modParallelepiped_mem hB y)

/-- Reducing modulo `P(B)` preserves membership in any superlattice `L ≥ intLattice B`. -/
theorem modParallelepiped_mem_of_le {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hBL : intLattice B ≤ L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ L) : modParallelepiped B x ∈ L := by
  rw [← sub_sub_cancel x (modParallelepiped B x)]
  exact Submodule.sub_mem _ hx (hBL (sub_modParallelepiped_mem hB x))

/-- Coordinatewise bound `|(modParallelepiped B x) i| ≤ ∑ j, |B i j|` on `P(B)`. -/
theorem modParallelepiped_abs_le (B : Matrix (Fin n) (Fin n) ℤ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |(modParallelepiped B x) i| ≤ ∑ j : Fin n, |(B i j : ℝ)| := by
  unfold modParallelepiped
  dsimp only [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le

/-! ### Finite grid representatives `GridRep` and integer quotient cardinality -/

/-- Canonical finite set of representatives `G_q ∩ P(B)`. -/
@[expose] def GridRep (B : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) : Type :=
  { u : Fin n → ℤ //
      (∀ i, |u i| ≤ (q : ℤ) * ∑ j : Fin n, |B i j|) ∧
      modParallelepiped B (((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 (fun i => (u i : ℝ))) =
        ((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 (fun i => (u i : ℝ)) }

/-- Embed a `GridRep B q` element into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def GridRep.toVec {B : Matrix (Fin n) (Fin n) ℤ} {q : ℕ}
    (c : GridRep B q) : EuclideanSpace ℝ (Fin n) :=
  ((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 (fun i => (c.val i : ℝ))

/-- Every `GridRep B q` representative is fixed by `modParallelepiped B`. -/
theorem GridRep.modParallelepiped_toVec {B : Matrix (Fin n) (Fin n) ℤ} {q : ℕ}
    (c : GridRep B q) : modParallelepiped B c.toVec = c.toVec :=
  c.property.2

/-- Every `GridRep B q` representative lies in the fine grid `gridLattice n q`. -/
theorem GridRep.mem_gridLattice {B : Matrix (Fin n) (Fin n) ℤ} {q : ℕ}
    (c : GridRep B q) : c.toVec ∈ gridLattice n q :=
  (mem_gridLattice_iff _).2 ⟨c.val, rfl⟩

/-- Extensionality for `GridRep B q` via embedded vectors `toVec` when `q > 0`. -/
theorem GridRep.ext_toVec {B : Matrix (Fin n) (Fin n) ℤ} {q : ℕ} (hq : 0 < q)
    {c₁ c₂ : GridRep B q} (h : c₁.toVec = c₂.toVec) : c₁ = c₂ :=
  Subtype.ext (gridVec_injective hq h)

/-- Subtracting numerator coordinates of grid points corresponds to subtracting embedded vectors. -/
private theorem gridVec_sub (q : ℕ) (u v : Fin n → ℤ) :
    gridVec q (u - v) = gridVec q u - gridVec q v := by
  ext i
  simp [sub_eq_add_neg, mul_add]

private theorem gridRep_zero_mem (B : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) :
    (∀ i, |(0 : Fin n → ℤ) i| ≤ (q : ℤ) * ∑ j : Fin n, |B i j|) ∧
      modParallelepiped B (((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 fun i : Fin n =>
        (((0 : Fin n → ℤ) i : ℤ) : ℝ)) =
        ((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 fun i : Fin n => (((0 : Fin n → ℤ) i : ℤ) : ℝ) := by
  have hz : (((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 fun i : Fin n => (((0 : Fin n → ℤ) i : ℤ) : ℝ)) =
      0 := by
    ext i
    simp
  refine ⟨fun _ => ?_, ?_⟩
  · simpa only [Pi.zero_apply, abs_zero] using
      mul_nonneg (Nat.cast_nonneg q) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · rw [hz, modParallelepiped_zero]

/-- `GridRep B q` is always nonempty (`0` is a representative). -/
instance (B : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) : Nonempty (GridRep B q) :=
  ⟨⟨0, gridRep_zero_mem B q⟩⟩

/-- `GridRep B q` is finite (explicit coordinate box). -/
noncomputable instance (B : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) :
    Fintype (GridRep B q) :=
  let M : Fin n → ℤ := fun i => (q : ℤ) * ∑ j : Fin n, |B i j|
  letI : Finite (GridRep B q) := Finite.of_injective
    (fun c : GridRep B q => (fun i => ⟨c.val i, Finset.mem_Icc.mpr (abs_le.mp (c.property.1 i))⟩ :
      ∀ i : Fin n, { x : ℤ // x ∈ Finset.Icc (-M i) (M i) }))
    fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  Fintype.ofFinite (GridRep B q)

/-- Construct the `GridRep B q` element representing `modParallelepiped B x` for `x ∈ G_q`. -/
noncomputable def mkGridRep (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (q : ℕ) (hq : 0 < q) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ gridLattice n q) :
    GridRep B q :=
  let hw := modParallelepiped_mem_of_le hB (intLattice_le_gridLattice hq B) hx
  let u := Classical.choose ((mem_gridLattice_iff _).1 hw)
  have hu : modParallelepiped B x = ((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 fun i => (u i : ℝ) :=
    Classical.choose_spec ((mem_gridLattice_iff _).1 hw)
  ⟨u, fun i => by
      have h1 := modParallelepiped_abs_le B x i
      rw [hu, PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hq)), inv_mul_le_iff₀ (Nat.cast_pos.mpr hq)] at h1
      exact_mod_cast (by simpa [Int.cast_abs, Int.cast_sum] using h1 :
        (|u i| : ℝ) ≤ ((q : ℤ) * ∑ j : Fin n, |B i j| : ℤ)),
    by rw [← hu, modParallelepiped_idemp hB]⟩

/-- The embedded vector of `mkGridRep B hB q hq x hx` is `modParallelepiped B x`. -/
theorem mkGridRep_toVec (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (q : ℕ) (hq : 0 < q) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ gridLattice n q) :
    (mkGridRep B hB q hq x hx).toVec = modParallelepiped B x :=
  (Classical.choose_spec ((mem_gridLattice_iff _).1
    (modParallelepiped_mem_of_le hB (intLattice_le_gridLattice hq B) hx))).symm

/-- Scale an integer matrix by a natural number `q`. -/
private def scaleMat (q : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  (q : ℤ) • B

private theorem mem_range_scaleMat_iff {q : ℕ} (hq : 0 < q) (B : Matrix (Fin n) (Fin n) ℤ)
    (u : Fin n → ℤ) :
    u ∈ LinearMap.range (scaleMat q B).mulVecLin ↔ gridVec q u ∈ intLattice B := by
  rw [mem_intLattice_iff]
  have hmul (k : Fin n → ℤ) : (scaleMat q B).mulVecLin k = fun i => (q : ℤ) * (B *ᵥ k) i :=
    Matrix.smul_mulVec (q : ℤ) B k
  refine ⟨fun ⟨k, hk⟩ => ⟨k, by rw [← hk, hmul, gridVec_mul_nat hq]⟩,
    fun ⟨k, hk⟩ => ⟨k, gridVec_injective hq ?_⟩⟩
  rw [hmul, gridVec_mul_nat hq]
  exact hk.symm

/-- `GridRep B q` is in bijection with `(Fin n → ℤ) ⧸ range ((scaleMat q B).mulVecLin)`. -/
private noncomputable def gridRepEquivQuot {q : ℕ} (hq : 0 < q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    GridRep B q ≃ ((Fin n → ℤ) ⧸ LinearMap.range (scaleMat q B).mulVecLin) :=
  Equiv.ofBijective (fun c : GridRep B q => Submodule.Quotient.mk c.val)
    ⟨fun c₁ c₂ h => by
      rw [Submodule.Quotient.eq, mem_range_scaleMat_iff hq B, gridVec_sub] at h
      exact GridRep.ext_toVec hq <| by
        rw [← c₁.modParallelepiped_toVec, ← c₂.modParallelepiped_toVec]
        exact (modParallelepiped_eq_iff_sub_mem hB _ _).2 h,
    fun z => Quotient.inductionOn z fun u => by
      set c := mkGridRep B hB q hq (gridVec q u) ((mem_gridLattice_iff _).2 ⟨u, rfl⟩)
      refine ⟨c, ?_⟩
      change Submodule.Quotient.mk c.val = Submodule.Quotient.mk u
      rw [Submodule.Quotient.eq, mem_range_scaleMat_iff hq B, gridVec_sub]
      change c.toVec - gridVec q u ∈ intLattice B
      rw [← modParallelepiped_eq_iff_sub_mem hB, c.modParallelepiped_toVec, mkGridRep_toVec]⟩

/-- Cardinality of the integer quotient `ℤⁿ ⧸ M ℤⁿ` equals `|det M|` for `M.det ≠ 0`. -/
theorem card_quot_range_mulVecLin (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.det ≠ 0) :
    Nat.card ((Fin n → ℤ) ⧸ LinearMap.range M.mulVecLin) = M.det.natAbs := by
  set bN := (Pi.basisFun ℤ (Fin n)).map
    (LinearEquiv.ofInjective M.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hM))
  -- Apply `Submodule.natAbs_det_basis_change` between the standard basis and `M`'s image basis.
  rw [← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin n)) _ bN,
    Pi.basisFun_det_apply]
  have hmat : Matrix.of (Subtype.val ∘ bN) = Mᵀ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, Matrix.transpose_apply, bN, Basis.map_apply,
      Pi.basisFun_apply]
    change (M *ᵥ Pi.single i 1) j = M j i
    simp [Matrix.mulVec_single]
  rw [hmat, Matrix.det_transpose]

/-- Exact cardinality `Fintype.card (GridRep B q) = q^n * |det B|`. -/
theorem card_gridRep {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {q : ℕ} (hq : 0 < q) :
    Fintype.card (GridRep B q) = q ^ n * B.det.natAbs := by
  have hMdet : (scaleMat q B).det = (q : ℤ) ^ n * B.det := by
    rw [scaleMat, Matrix.det_smul, Fintype.card_fin]
  have hMne : (scaleMat q B).det ≠ 0 :=
    hMdet ▸ mul_ne_zero (pow_ne_zero n (Int.natCast_ne_zero.mpr hq.ne')) hB
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (gridRepEquivQuot hq B hB),
    card_quot_range_mulVecLin _ hMne, hMdet, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]

end Cslib.Crypto.SIS.MR07
