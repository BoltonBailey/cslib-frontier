/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.MeasureTheory.Group.AddCircle

import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Modulus-dimension switching lattice geometry and joint-law closeness

This module provides the lattice-geometric and discrete-Gaussian foundation for the
modulus-dimension switching reduction of Brakerski, Langlois, Peikert, Regev, and Stehlé
(STOC 2013, Section 3: Equation (3.1), Claim 2.1, and the discrete switching kernel underlying
Lemma 3.5 and Corollary 3.2), adapted natively to `cslib-frontier`'s discrete Gaussian
(`ZLattice.discreteGaussian`), smoothing parameter (`ZLattice.smoothingParameter`), and fine
grid lattice (`Cslib.Crypto.SIS.MR07.gridLattice`), following the formalization in
`anthropics/formal-math` (module `QL.Cited.BLPRS13.Switch`, commit `6bb031d7`).

Given an integer matrix `G : Matrix (Fin n') (Fin n) ℤ` and moduli `q, q'`, the switching
lattice is `Λ = (1 / q') Gᵀ ℤ^{n'} + ℤⁿ` (`switchLattice G q'`). Given `a : Fin n → ZMod q`:

1. Sample `w ~ D_{Λ, r, zmodRep a}` on `Λ` centered at `a / q`.
2. Sample `a' : Fin n' → ZMod q'` uniformly among solutions of `Gᵀ a' ≡ w (mod ℤⁿ)`.

Above the smoothing parameters of `switchLattice G q'` and `gridLattice n q`, the induced joint
law `switchJointPMF` on `(a, f, a')` (where `f = w - a / q`) is within half-`L¹` statistical
distance `4 * ε` of the idealized `switchModelPMF` that draws `a'` uniformly and samples the
preimage on `gridLattice n q` centered at `(1 / q') Gᵀ a'`. In particular, the switched
coefficient vector `a'` is within statistical distance `4 * ε` of uniform. For `G = 1` (pure
modulus switching with `q' ≤ q`), `switchLattice 1 q' = gridLattice n q'`, every fiber is a
singleton, and the single smoothing condition `η_ε(gridLattice n q') ≤ r` suffices.

No continuous noise convolution, rounding, finite-precision sampling algorithm, or Turing
machine implementation is claimed in this foundation layer. The `gridLattice` coordinate and
smoothing-parameter exports are consumed by `CslibFrontier.Crypto.Computational.LWE.ExtendedLWE`
(and the stacked reduction layer).

## Main definitions

* `Cslib.Crypto.LWE.ModulusSwitch.fracVecLin`, `zmodRep`, `switchImage`, `gridCoord`,
  `gridMod`: rational embeddings and `gridLattice` coordinate maps.
* `Cslib.Crypto.LWE.ModulusSwitch.switchLattice`: the lattice `(1 / q') Gᵀ ℤ^{n'} + ℤⁿ`, with
  unconditional `DiscreteTopology` and `IsZLattice ℝ`.
* `Cslib.Crypto.LWE.ModulusSwitch.switchSolutions`: finite fiber `{a' | Gᵀ a' ≡ v (mod ℤⁿ)}`.
* `Cslib.Crypto.LWE.ModulusSwitch.switchPairPMF`, `switchCoeffPMF`, `switchJointPMF`,
  `tripleMap`, `switchModelPMF`: the discrete switching kernel and idealized comparison law.

## Main results

* `Cslib.Crypto.LWE.ModulusSwitch.gridLattice_eq_smul_intLattice`, `mem_gridLattice_iff`,
  `gridCoord_fracVecLin`, `fracVecLin_gridCoord_of_mem`, `gridMod_add_of_mem`,
  `covolume_gridLattice_eq`, `smoothingParameter_gridLattice`,
  `smoothingParameter_gridLattice_le_of_le`: scaling, coordinates, covolume, and monotonicity of
  `gridLattice` smoothing parameters.
* `Cslib.Crypto.LWE.ModulusSwitch.switchLattice_one`, `switchSolutions_nonempty`,
  `card_switchSolutions`, `switchSolutions_one`, `switchCoeffPMF_one`: fiber equicardinality
  and pure modulus-switching (`G = 1`) simplification.
* `Cslib.Crypto.LWE.ModulusSwitch.closeTo_switchJoint_switchModel`: joint-law closeness
  within half-`L¹` distance `4 * ε`.
* `Cslib.Crypto.LWE.ModulusSwitch.closeTo_bind_switchCoeffPMF_uniform` and
  `closeTo_bind_switchCoeffPMF_one_uniform`: uniformity of the switched coefficient vector.
* `Cslib.Crypto.LWE.ModulusSwitch.phase_eq_switched_add_inner`: exact phase congruence on
  `UnitAddCircle` linking `⟨gridMod q v, s⟩ / q` to
  `⟨a', G s⟩ / q' + ⟪toVecℤ s, v - switchImage G a'⟫`.

## References

* Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical hardness of
  learning with errors*, STOC 2013, Section 2 (Claim 2.1) and Section 3 (Equation (3.1),
  Lemma 3.5, and Corollary 3.2).
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], Claim 3.8.
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], §2.
-/

public section

namespace Cslib.Crypto.LWE.ModulusSwitch

open MeasureTheory ProbabilityTheory ZLattice Cslib.Crypto.SIS.MR07 Cslib.Probability
open Cslib.ForMathlib.ZLattice (covolume_smul)
open scoped _root_.Matrix BigOperators ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### Lattice geometry and grid coordinates -/

section LatticeGeometry

variable {n n' : ℕ}

/-- `ℤ`-linear embedding `u ↦ (1 / q) • toVecℤ u` into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def fracVecLin (q : ℕ) : (Fin n → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin n) where
  toFun u := ((q : ℝ)⁻¹ : ℝ) • toVecℤ u
  map_add' u v := by
    ext j
    simp [mul_add]
  map_smul' c u := by
    ext j
    simp [mul_left_comm]

/-- Canonical representative in `[0, 1)ⁿ` of `a : Fin n → ZMod q`. -/
@[expose] noncomputable def zmodRep {q : ℕ} (a : Fin n → ZMod q) : EuclideanSpace ℝ (Fin n) :=
  fracVecLin q fun j => ((a j).val : ℤ)

/-- Canonical representative of `(1 / q') • Gᵀ a'` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def switchImage (G : Matrix (Fin n') (Fin n) ℤ) {q' : ℕ}
    (a' : Fin n' → ZMod q') : EuclideanSpace ℝ (Fin n) :=
  fracVecLin q' (Gᵀ *ᵥ fun i => ((a' i).val : ℤ))

/-- Recover integer coordinates of a point in `gridLattice n q = (1 / q) ℤⁿ`. -/
@[expose] noncomputable def gridCoord (q : ℕ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℤ :=
  ⌊(q : ℝ) * x j⌋

/-- Residue modulo `q` of the integer coordinates of a point in `gridLattice n q`. -/
@[expose] noncomputable def gridMod (q : ℕ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ZMod q :=
  (gridCoord q x j : ZMod q)

/-- The switching lattice `Λ = (1 / q') Gᵀ ℤ^{n'} + ℤⁿ ⊂ ℝⁿ`. -/
@[expose] noncomputable def switchLattice (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (fracVecLin q' ∘ₗ Gᵀ.mulVecLin) ⊔ intLattice (1 : Matrix (Fin n) (Fin n) ℤ)

private theorem fracVecLin_apply (q : ℕ) (u : Fin n → ℤ) (j : Fin n) :
    fracVecLin q u j = (u j : ℝ) / q := by
  simp [fracVecLin, div_eq_inv_mul]

private theorem fracVecLin_mul (q : ℕ) [NeZero q] (z : Fin n → ℤ) :
    fracVecLin q (fun j => (q : ℤ) * z j) = toVecℤ z := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  ext j
  simp [fracVecLin_apply, mul_div_cancel_left₀ _ hq]

private theorem mem_intLattice_one_iff (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ intLattice (1 : Matrix (Fin n) (Fin n) ℤ) ↔ ∃ z : Fin n → ℤ, x = toVecℤ z := by
  rw [mem_intLattice_iff]
  simp [toVecℤ]

private theorem fracVecLin_mem_intLattice_iff {q : ℕ} [NeZero q] {u : Fin n → ℤ} :
    fracVecLin q u ∈ intLattice (1 : Matrix (Fin n) (Fin n) ℤ) ↔ ∀ j, (u j : ZMod q) = 0 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [mem_intLattice_one_iff]
  constructor
  · rintro ⟨z, hz⟩ j
    have hj : (u j : ℝ) / q = (z j : ℝ) := by
      simpa [fracVecLin_apply] using congrArg (fun v => v j) hz
    have hmul : u j = (q : ℤ) * z j := by
      have : (u j : ℝ) = (q : ℝ) * (z j : ℝ) := by
        rw [div_eq_iff hq, mul_comm] at hj
        exact hj
      exact_mod_cast this
    rw [hmul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  · intro h
    choose z hz using fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd (u j) q).mp (h j)
    exact ⟨z, by rw [show u = fun j => (q : ℤ) * z j from funext hz, fracVecLin_mul]⟩

/-- `gridLattice n q` is the scaled standard integer lattice `(q : ℝ)⁻¹ • intLattice 1`. -/
theorem gridLattice_eq_smul_intLattice (q : ℕ) :
    gridLattice n q = ((q : ℝ)⁻¹ : ℝ) • intLattice (1 : Matrix (Fin n) (Fin n) ℤ) := by
  unfold gridLattice intLattice
  rw [Submodule.smul_span, Set.smul_set_range]
  congr 1
  ext x
  simp only [Set.mem_range]
  refine exists_congr fun j => ?_
  have hcol : intCol (1 : Matrix (Fin n) (Fin n) ℤ) j = EuclideanSpace.basisFun (Fin n) ℝ j := by
    ext i
    by_cases hij : i = j <;> simp [intCol, hij, Matrix.one_apply]
  rw [hcol]

/-- Membership in `gridLattice n q` is equivalent to having the form `fracVecLin q u`. -/
theorem mem_gridLattice_iff {q : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ gridLattice n q ↔ ∃ u : Fin n → ℤ, x = fracVecLin q u := by
  rw [gridLattice_eq_smul_intLattice, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_intLattice_one_iff y).mp hy
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨toVecℤ u, (mem_intLattice_one_iff _).mpr ⟨u, rfl⟩, rfl⟩

/-- `gridMod q` recovers `u mod q` on `fracVecLin q u`. -/
theorem gridMod_fracVecLin (q : ℕ) [NeZero q] (u : Fin n → ℤ) :
    gridMod q (fracVecLin q u) = fun j => (u j : ZMod q) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  funext j
  simp [gridMod, gridCoord, fracVecLin_apply, mul_div_cancel₀ _ hq]

/-- `gridCoord q` recovers `u` on `fracVecLin q u`. -/
theorem gridCoord_fracVecLin (q : ℕ) [NeZero q] (u : Fin n → ℤ) :
    gridCoord q (fracVecLin q u) = u := by
  ext i
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  change ⌊(q : ℝ) * ((q : ℝ)⁻¹ * (u i : ℝ))⌋ = u i
  rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul, Int.floor_intCast]

/-- `fracVecLin q` is the left inverse of `gridCoord q` on `gridLattice n q`. -/
theorem fracVecLin_gridCoord_of_mem (q : ℕ) [NeZero q] {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ gridLattice n q) : fracVecLin q (gridCoord q y) = y := by
  obtain ⟨u, rfl⟩ := (mem_gridLattice_iff y).mp hy
  rw [gridCoord_fracVecLin]

/-- `gridMod q` is additive on elements of `gridLattice n q`. -/
theorem gridMod_add_of_mem (q : ℕ) [NeZero q] {y v : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ gridLattice n q) (hv : v ∈ gridLattice n q) :
    gridMod q (y + v) = gridMod q y + gridMod q v := by
  obtain ⟨u, rfl⟩ := (mem_gridLattice_iff y).mp hy
  obtain ⟨w, rfl⟩ := (mem_gridLattice_iff v).mp hv
  rw [← map_add (fracVecLin q), gridMod_fracVecLin, gridMod_fracVecLin, gridMod_fracVecLin]
  ext i
  simp [Pi.add_apply]

/-- The covolume of `gridLattice k q` equals `(q : ℝ)⁻¹ ^ k`. -/
theorem covolume_gridLattice_eq (k q : ℕ) [NeZero q] :
    covolume (gridLattice k q) volume = (q : ℝ)⁻¹ ^ k := by
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have _ := isZLattice_intLattice (n := k) (B := 1) (by simp)
  have _ := discreteTopology_intLattice (n := k)
  have hcov1 : covolume (intLattice (1 : Matrix (Fin k) (Fin k) ℤ)) volume = 1 := by
    rw [covolume_intLattice (by simp), Matrix.det_one, Int.cast_one, abs_one]
  rw [gridLattice_eq_smul_intLattice q,
    covolume_smul (intLattice (1 : Matrix (Fin k) (Fin k) ℤ)) (inv_ne_zero hq.ne') volume, hcov1,
    abs_of_pos (inv_pos.mpr hq), mul_one, finrank_euclideanSpace_fin]

/-- The smoothing parameter of `gridLattice n q` scales as `q⁻¹` times that of `ℤⁿ`. -/
theorem smoothingParameter_gridLattice (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε) :
    smoothingParameter (gridLattice n q) ε =
      (q : ℝ)⁻¹ * smoothingParameter (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ε := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have _ : IsZLattice ℝ (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) :=
    isZLattice_intLattice (by simp)
  rw [gridLattice_eq_smul_intLattice q,
    smoothingParameter_smul _ (inv_ne_zero hq.ne') hε, abs_of_pos (inv_pos.mpr hq)]

/-- Increasing the grid modulus decreases the smoothing parameter of `gridLattice`. -/
theorem smoothingParameter_gridLattice_le_of_le {q q' : ℕ} [NeZero q'] (hq : q' ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    smoothingParameter (gridLattice n q) ε ≤ smoothingParameter (gridLattice n q') ε := by
  have _ : NeZero q := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q') hq)⟩
  rw [smoothingParameter_gridLattice q hε, smoothingParameter_gridLattice q' hε]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Nat.cast_pos.mpr (NeZero.pos q')) (Nat.cast_le.mpr hq))
    (smoothingParameter_nonneg _ _)

/-- Every switching lattice `switchLattice G q'` is contained in `gridLattice n q'`. -/
theorem switchLattice_le_gridLattice (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ) [NeZero q'] :
    switchLattice G q' ≤ gridLattice n q' := by
  refine sup_le ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact (mem_gridLattice_iff _).mpr ⟨Gᵀ *ᵥ x, rfl⟩
  · intro x hx
    obtain ⟨z, rfl⟩ := (mem_intLattice_one_iff x).mp hx
    exact (mem_gridLattice_iff _).mpr ⟨fun j => (q' : ℤ) * z j, (fracVecLin_mul q' z).symm⟩

/-- Every switching lattice is discrete, since it lies inside `gridLattice n q'`. -/
instance discreteTopology_switchLattice (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ) [NeZero q'] :
    DiscreteTopology (switchLattice G q') :=
  DiscreteTopology.of_subset (discreteTopology_gridLattice n q')
    (switchLattice_le_gridLattice G q')

/-- Every `gridLattice m q` is countable (discrete subspace of separable Euclidean space). -/
instance countable_gridLattice (m q : ℕ) : Countable (gridLattice m q) :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-- Every switching lattice is a full-rank `ℤ`-lattice in `EuclideanSpace ℝ (Fin n)`. -/
theorem isZLattice_switchLattice (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ) [NeZero q'] :
    IsZLattice ℝ (switchLattice G q') := by
  have _ : IsZLattice ℝ (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) :=
    isZLattice_intLattice (by simp)
  refine ⟨top_unique ?_⟩
  calc (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      = Submodule.span ℝ (intLattice (1 : Matrix (Fin n) (Fin n) ℤ) : Set _) :=
        (IsZLattice.span_top (K := ℝ)).symm
    _ ≤ Submodule.span ℝ (switchLattice G q' : Set _) :=
        Submodule.span_mono (le_sup_right : intLattice 1 ≤ switchLattice G q')

/-- For `G = 1` (pure modulus switching), the switching lattice is `gridLattice n q'`. -/
theorem switchLattice_one (q' : ℕ) [NeZero q'] :
    switchLattice (1 : Matrix (Fin n) (Fin n) ℤ) q' = gridLattice n q' := by
  refine le_antisymm (switchLattice_le_gridLattice 1 q') ?_
  intro x hx
  obtain ⟨u, rfl⟩ := (mem_gridLattice_iff x).mp hx
  exact Submodule.mem_sup_left ⟨u, by simp⟩

/-! ### Solution sets `Gᵀ a' ≡ v (mod ℤⁿ)` -/

open scoped Classical in
/-- Finite set of solutions `a' : Fin n' → ZMod q'` to `Gᵀ a' ≡ v (mod ℤⁿ)`. -/
@[expose] noncomputable def switchSolutions (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ) [NeZero q']
    (v : EuclideanSpace ℝ (Fin n)) : Finset (Fin n' → ZMod q') :=
  Finset.univ.filter fun a' =>
    switchImage G a' - v ∈ intLattice (1 : Matrix (Fin n) (Fin n) ℤ)

private theorem switchImage_sub_mem {G : Matrix (Fin n') (Fin n) ℤ} {q' : ℕ} [NeZero q']
    {a' : Fin n' → ZMod q'} {x : Fin n' → ℤ} (h : ∀ i, (x i : ZMod q') = a' i) :
    switchImage G a' - fracVecLin q' (Gᵀ *ᵥ x) ∈ intLattice (1 : Matrix (Fin n) (Fin n) ℤ) := by
  rw [switchImage, ← map_sub, fracVecLin_mem_intLattice_iff]
  intro j
  simp [Matrix.mulVec, dotProduct, h]

/-- Every point of `switchLattice G q'` has at least one solution `a'`. -/
theorem switchSolutions_nonempty {G : Matrix (Fin n') (Fin n) ℤ} {q' : ℕ} [NeZero q']
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ switchLattice G q') :
    (switchSolutions G q' v).Nonempty := by
  classical
  obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  refine ⟨fun i => (x i : ZMod q'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  change switchImage G (fun i => (x i : ZMod q')) - (fracVecLin q' (Gᵀ *ᵥ x) + w) ∈ intLattice 1
  rw [← sub_sub]
  exact sub_mem (switchImage_sub_mem fun _ => rfl) hw

/-- Every nonempty fiber `switchSolutions G q' v` has the same cardinality as the kernel. -/
theorem card_switchSolutions {G : Matrix (Fin n') (Fin n) ℤ} {q' : ℕ} [NeZero q']
    {v : EuclideanSpace ℝ (Fin n)} {a' : Fin n' → ZMod q'} (h : a' ∈ switchSolutions G q' v) :
    (switchSolutions G q' v).card = (switchSolutions G q' 0).card := by
  refine (Finset.card_equiv (Equiv.addRight a') fun x => ?_).symm
  have hadd : switchImage G (x + a') - (switchImage G x + switchImage G a') ∈
      intLattice (1 : Matrix (Fin n) (Fin n) ℤ) := by
    have hrhs : switchImage G x + switchImage G a' =
        fracVecLin q' (Gᵀ *ᵥ ((fun i => ((x i).val : ℤ)) + fun i => ((a' i).val : ℤ))) := by
      rw [Matrix.mulVec_add, map_add]
      rfl
    rw [hrhs]
    exact switchImage_sub_mem fun i => by simp
  simp only [switchSolutions, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_addRight, sub_zero] at h ⊢
  rw [← (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)).add_mem_iff_left (add_mem hadd h)]
  convert Iff.rfl using 2
  abel

/-- For `G = 1`, `fracVecLin q' y` has the unique solution `fun j => (y j : ZMod q')`. -/
theorem switchSolutions_one {q' : ℕ} [NeZero q'] (y : Fin n → ℤ) :
    switchSolutions (1 : Matrix (Fin n) (Fin n) ℤ) q' (fracVecLin q' y) =
      {fun j => (y j : ZMod q')} := by
  ext a'
  simp only [switchSolutions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    switchImage, Matrix.transpose_one, Matrix.one_mulVec, ← map_sub,
    fracVecLin_mem_intLattice_iff]
  simp [sub_eq_zero, funext_iff]

end LatticeGeometry

/-! ### Discrete switching kernel and joint-law closeness -/

section SwitchingKernel

variable {n n' : ℕ}

private theorem bind_map_pair_apply {α β : Type*} (p : PMF α) (f : α → PMF β) (a : α) (b : β) :
    (p.bind fun x => (f x).map fun y => (x, y)) (a, b) = p a * f a b := by
  simp only [PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single a (fun x hx => by simp [Ne.symm hx]),
    tsum_eq_single b (fun y hy => by simp [Ne.symm hy])]
  simp

/-- Sample `(w, a')` where `w ~ D_{Λ, r, zmodRep a}` and `a'` is uniform in
`switchSolutions G q' w`, returning the offset `f = w - zmodRep a` paired with `a'`. -/
@[expose] noncomputable def switchPairPMF {q : ℕ} (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ)
    [NeZero q'] (r : ℝ) (hr : 0 < r) (a : Fin n → ZMod q) :
    PMF (EuclideanSpace ℝ (Fin n) × (Fin n' → ZMod q')) :=
  (discreteGaussian (switchLattice G q') r hr (zmodRep a)).bind fun w =>
    (PMF.uniformOfFinset (switchSolutions G q' (w : EuclideanSpace ℝ (Fin n)))
      (switchSolutions_nonempty w.property)).map fun a' =>
        ((w : EuclideanSpace ℝ (Fin n)) - zmodRep a, a')

/-- Marginal distribution of the switched coefficient vector `a' : Fin n' → ZMod q'` given `a`. -/
@[expose] noncomputable def switchCoeffPMF {q : ℕ} (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ)
    [NeZero q'] (r : ℝ) (hr : 0 < r) (a : Fin n → ZMod q) : PMF (Fin n' → ZMod q') :=
  (switchPairPMF G q' r hr a).map Prod.snd

/-- For `G = 1`, `switchCoeffPMF` reduces directly to taking `gridMod q'` of a discrete Gaussian
on `gridLattice n q'` centered at `zmodRep a`. -/
theorem switchCoeffPMF_one {q q' : ℕ} [NeZero q'] (r : ℝ) (hr : 0 < r) (a : Fin n → ZMod q) :
    switchCoeffPMF (1 : Matrix (Fin n) (Fin n) ℤ) q' r hr a =
      (discreteGaussian (gridLattice n q') r hr (zmodRep a)).map
        (fun w : gridLattice n q' => gridMod q' (w : EuclideanSpace ℝ (Fin n))) := by
  have hlat : switchLattice (1 : Matrix (Fin n) (Fin n) ℤ) q' = gridLattice n q' :=
    switchLattice_one q'
  unfold switchCoeffPMF switchPairPMF
  rw [PMF.map_bind]
  have hstep : ∀ w : switchLattice (1 : Matrix (Fin n) (Fin n) ℤ) q',
      ((PMF.uniformOfFinset (switchSolutions (1 : Matrix (Fin n) (Fin n) ℤ) q'
        (w : EuclideanSpace ℝ (Fin n))) (switchSolutions_nonempty w.property)).map
        fun a' => ((w : EuclideanSpace ℝ (Fin n)) - zmodRep a, a')).map Prod.snd =
      PMF.pure (gridMod q' (w : EuclideanSpace ℝ (Fin n))) := by
    intro w
    have hw' : (w : EuclideanSpace ℝ (Fin n)) ∈ gridLattice n q' := by
      rw [← hlat]
      exact w.property
    obtain ⟨y, hy⟩ := (mem_gridLattice_iff (w : EuclideanSpace ℝ (Fin n))).mp hw'
    have hsol : switchSolutions (1 : Matrix (Fin n) (Fin n) ℤ) q'
        (w : EuclideanSpace ℝ (Fin n)) = {gridMod q' (w : EuclideanSpace ℝ (Fin n))} := by
      rw [hy, switchSolutions_one, gridMod_fracVecLin]
    rw [PMF.map_comp, show (Prod.snd ∘ fun a' : Fin n → ZMod q' =>
        ((w : EuclideanSpace ℝ (Fin n)) - zmodRep a, a')) = id from rfl, PMF.map_id]
    ext b
    simp only [PMF.uniformOfFinset_apply, hsol, Finset.mem_singleton, Finset.card_singleton,
      Nat.cast_one, inv_one, PMF.pure_apply]
    by_cases hb : b = gridMod q' (w : EuclideanSpace ℝ (Fin n)) <;> simp [hb]
  simp_rw [hstep]
  ext b
  let e : switchLattice (1 : Matrix (Fin n) (Fin n) ℤ) q' ≃ gridLattice n q' :=
    Equiv.subtypeEquivRight fun x => by rw [hlat]
  simp only [PMF.bind_apply, PMF.pure_apply, PMF.map_apply]
  rw [← e.tsum_eq]
  refine tsum_congr fun w => ?_
  have hmass : gaussianMass (switchLattice (1 : Matrix (Fin n) (Fin n) ℤ) q') r (zmodRep a) =
      gaussianMass (gridLattice n q') r (zmodRep a) :=
    e.tsum_eq fun z => gaussianWeight r ((z : EuclideanSpace ℝ (Fin n)) - zmodRep a)
  by_cases hb : b = gridMod q' (w : EuclideanSpace ℝ (Fin n))
  · simp [hb, discreteGaussian_apply, hmass, e]
  · simp [hb, e]

/-- Joint law of `(a, f, a')` produced by drawing `a ~ Uniform` and `(f, a') ~ switchPairPMF`. -/
@[expose] noncomputable def switchJointPMF (q : ℕ) [NeZero q] (G : Matrix (Fin n') (Fin n) ℤ)
    (q' : ℕ) [NeZero q'] (r : ℝ) (hr : 0 < r) :
    PMF ((Fin n → ZMod q) × EuclideanSpace ℝ (Fin n) × (Fin n' → ZMod q')) :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun a =>
    (switchPairPMF G q' r hr a).map fun p => (a, p)

/-- Bijective encoding `(a', v) ↦ (gridMod q v, switchImage G a' - v, a')` on `gridLattice n q`. -/
@[expose] noncomputable def tripleMap (q : ℕ) (G : Matrix (Fin n') (Fin n) ℤ) {q' : ℕ}
    (p : (Fin n' → ZMod q') × gridLattice n q) :
    (Fin n → ZMod q) × EuclideanSpace ℝ (Fin n) × (Fin n' → ZMod q') :=
  (gridMod q (p.2 : EuclideanSpace ℝ (Fin n)),
    switchImage G p.1 - (p.2 : EuclideanSpace ℝ (Fin n)), p.1)

/-- Idealized joint law: draw `a' ~ Uniform` and `v ~ D_{gridLattice n q, r, switchImage G a'}`. -/
@[expose] noncomputable def switchModelPMF (q : ℕ) (G : Matrix (Fin n') (Fin n) ℤ)
    (q' : ℕ) [NeZero q'] (r : ℝ) (hr : 0 < r) :
    PMF ((Fin n → ZMod q) × EuclideanSpace ℝ (Fin n) × (Fin n' → ZMod q')) :=
  ((PMF.uniformOfFintype (Fin n' → ZMod q')).bind fun a' =>
    (discreteGaussian (gridLattice n q) r hr (switchImage G a')).map fun v => (a', v)).map
      (tripleMap q G)

private theorem injective_tripleMap (q : ℕ) (G : Matrix (Fin n') (Fin n) ℤ) {q' : ℕ} :
    Function.Injective (tripleMap q G (q' := q')) := by
  rintro ⟨a₁, v₁⟩ ⟨a₂, v₂⟩ h
  simp only [tripleMap, Prod.mk.injEq] at h
  rcases h with ⟨-, hsub, rfl⟩
  exact Prod.ext rfl (Subtype.ext (sub_right_injective hsub))

open scoped Classical in
private theorem switchJointPMF_apply (q : ℕ) [NeZero q] (G : Matrix (Fin n') (Fin n) ℤ) (q' : ℕ)
    [NeZero q'] (r : ℝ) (hr : 0 < r) (a : Fin n → ZMod q) (f : EuclideanSpace ℝ (Fin n))
    (a' : Fin n' → ZMod q') :
    switchJointPMF q G q' r hr (a, f, a') =
      if hw : zmodRep a + f ∈ switchLattice G q' then
        (Fintype.card (Fin n → ZMod q) : ℝ≥0∞)⁻¹ *
          discreteGaussian (switchLattice G q') r hr (zmodRep a) ⟨zmodRep a + f, hw⟩ *
          PMF.uniformOfFinset (switchSolutions G q' (zmodRep a + f))
            (switchSolutions_nonempty hw) a'
      else 0 := by
  rw [switchJointPMF, bind_map_pair_apply, PMF.uniformOfFintype_apply, switchPairPMF,
    PMF.bind_apply]
  have hinner : ∀ w : switchLattice G q',
      ((PMF.uniformOfFinset (switchSolutions G q' (w : EuclideanSpace ℝ (Fin n)))
        (switchSolutions_nonempty w.property)).map fun b =>
          ((w : EuclideanSpace ℝ (Fin n)) - zmodRep a, b)) (f, a') =
      if (w : EuclideanSpace ℝ (Fin n)) = zmodRep a + f then
        PMF.uniformOfFinset (switchSolutions G q' (w : EuclideanSpace ℝ (Fin n)))
          (switchSolutions_nonempty w.property) a'
      else 0 := by
    intro w
    rw [PMF.map_apply, tsum_eq_single a' (fun b hb => by simp [Ne.symm hb])]
    simp [eq_sub_iff_add_eq', eq_comm]
  simp_rw [hinner]
  by_cases hw : zmodRep a + f ∈ switchLattice G q'
  · rw [dite_eq_left hw, tsum_eq_single ⟨zmodRep a + f, hw⟩ (fun w hne => by
      simp [show (w : EuclideanSpace ℝ (Fin n)) ≠ zmodRep a + f from fun h => hne (Subtype.ext h)])]
    simp [mul_assoc]
  · rw [dite_eq_right hw, tsum_eq_zero_iff.mpr fun w => by
      simp [show (w : EuclideanSpace ℝ (Fin n)) ≠ zmodRep a + f from fun h => hw (h ▸ w.property)],
      mul_zero]

private theorem switchJointPMF_eq_zero_of_not_mem_range {q q' : ℕ} [NeZero q] [NeZero q']
    (G : Matrix (Fin n') (Fin n) ℤ) (r : ℝ) (hr : 0 < r)
    {p : (Fin n → ZMod q) × EuclideanSpace ℝ (Fin n) × (Fin n' → ZMod q')}
    (hp : p ∉ Set.range (tripleMap q G (q' := q'))) :
    switchJointPMF q G q' r hr p = 0 := by
  by_contra hne
  rcases p with ⟨a, f, a'⟩
  rw [switchJointPMF_apply] at hne
  split_ifs at hne with hw
  · obtain ⟨z, hz⟩ := (mem_intLattice_one_iff (switchImage G a' - (zmodRep a + f))).mp
      (not_not.mp fun hnot => hne (by simp [PMF.uniformOfFinset_apply, switchSolutions, hnot]))
    let u : Fin n → ℤ := (fun j => ((a j).val : ℤ)) + fun j => (q : ℤ) * z j
    refine hp ⟨(a', ⟨fracVecLin q u, (mem_gridLattice_iff _).mpr ⟨u, rfl⟩⟩), ?_⟩
    simp only [tripleMap, Prod.mk.injEq, gridMod_fracVecLin, and_true]
    refine ⟨funext fun j => by simp [u], ?_⟩
    rw [map_add, fracVecLin_mul, ← zmodRep, ← hz]
    abel
  · exact hne rfl

private theorem switchModelPMF_tripleMap {q q' : ℕ} [NeZero q']
    (G : Matrix (Fin n') (Fin n) ℤ) (r : ℝ) (hr : 0 < r)
    (a' : Fin n' → ZMod q') (v : gridLattice n q) :
    switchModelPMF q G q' r hr (tripleMap q G (a', v)) =
      (Fintype.card (Fin n' → ZMod q') : ℝ≥0∞)⁻¹ *
        discreteGaussian (gridLattice n q) r hr (switchImage G a') v := by
  rw [switchModelPMF, PMF.map_apply]
  refine (tsum_eq_single (a', v) fun z hz => ?_).trans ?_
  · exact ite_eq_right fun h => (hz (injective_tripleMap q G h).symm).elim
  · simp only [ite_true, bind_map_pair_apply, PMF.uniformOfFintype_apply]

private theorem switchJointPMF_tripleMap {q q' : ℕ} [NeZero q] [NeZero q']
    (G : Matrix (Fin n') (Fin n) ℤ) (r : ℝ) (hr : 0 < r)
    (a' : Fin n' → ZMod q') (v : gridLattice n q) :
    switchJointPMF q G q' r hr (tripleMap q G (a', v)) =
      (Fintype.card (Fin n → ZMod q) : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal (gaussianWeight r (switchImage G a' - (v : EuclideanSpace ℝ (Fin n)))) /
          ENNReal.ofReal (gaussianMass (switchLattice G q') r
            (zmodRep (gridMod q (v : EuclideanSpace ℝ (Fin n)))))) *
        ((switchSolutions G q' 0).card : ℝ≥0∞)⁻¹ := by
  have hlifted : zmodRep (gridMod q (v : EuclideanSpace ℝ (Fin n))) -
      (v : EuclideanSpace ℝ (Fin n)) ∈ intLattice (1 : Matrix (Fin n) (Fin n) ℤ) := by
    obtain ⟨u, hu⟩ := (mem_gridLattice_iff (v : EuclideanSpace ℝ (Fin n))).mp v.property
    rw [hu, gridMod_fracVecLin, zmodRep, ← map_sub, fracVecLin_mem_intLattice_iff]
    exact fun j => by simp
  have hw : zmodRep (gridMod q (v : EuclideanSpace ℝ (Fin n))) +
      (switchImage G a' - (v : EuclideanSpace ℝ (Fin n))) ∈ switchLattice G q' := by
    have himg : switchImage G a' ∈ switchLattice G q' :=
      Submodule.mem_sup_left ⟨fun i => ((a' i).val : ℤ), rfl⟩
    convert add_mem himg (Submodule.mem_sup_right hlifted) using 1
    abel
  have hsol : a' ∈ switchSolutions G q'
      (zmodRep (gridMod q (v : EuclideanSpace ℝ (Fin n))) +
        (switchImage G a' - (v : EuclideanSpace ℝ (Fin n)))) := by
    simp only [switchSolutions, Finset.mem_filter, Finset.mem_univ, true_and]
    convert neg_mem hlifted using 1
    abel
  rw [tripleMap, switchJointPMF_apply, dite_eq_left hw, discreteGaussian_apply,
    PMF.uniformOfFinset_apply, ite_eq_left hsol, card_switchSolutions hsol]
  dsimp only
  rw [add_sub_cancel_left]

/-- Pointwise dominance between two PMFs that agree up to a bounded multiplicative factor
implies `CloseTo` (BLPRS '13 Claim 2.1). -/
private theorem closeTo_of_sandwich {α : Type*} {μ ν : PMF α} {c₁ c₂ ε : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hε : 0 ≤ ε) (hgap : 1 - ε ≤ c₁ / c₂)
    (h : ∀ p, ENNReal.ofReal c₁ * ν p ≤ μ p ∧ μ p ≤ ENNReal.ofReal c₂ * ν p) :
    CloseTo μ ν (ENNReal.ofReal ε) := by
  have hc2_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c₂ := by
    calc (1 : ℝ≥0∞) = ∑' p, μ p := (PMF.tsum_coe μ).symm
      _ ≤ ∑' p, ENNReal.ofReal c₂ * ν p := tsum_le_tsum fun p => (h p).2
      _ = ENNReal.ofReal c₂ * ∑' p, ν p := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal c₂ := by rw [PMF.tsum_coe, mul_one]
  have hc2_one : 1 ≤ c₂ := (ENNReal.ofReal_le_ofReal_iff hc₂.le).mp (by simpa using hc2_ge)
  have h1sub : 1 - ε ≤ c₁ := hgap.trans (div_le_self hc₁.le hc2_one)
  refine CloseTo.of_le_apply hε fun p => ?_
  calc ENNReal.ofReal (1 - ε) * ν p ≤ ENNReal.ofReal c₁ * ν p := by gcongr
    _ ≤ μ p := (h p).1

/-- Pointwise ratio sandwich on `tripleMap q G (a', v)` from smoothing-parameter mass bounds. -/
private theorem sandwich_tripleMap {q q' : ℕ} [NeZero q] [NeZero q']
    (G : Matrix (Fin n') (Fin n) ℤ) (r : ℝ) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hΛ : smoothingParameter (switchLattice G q') ε ≤ r)
    (hG : smoothingParameter (gridLattice n q) ε ≤ r)
    {CΛ CG K₀ : ℝ} (hCΛ : 0 < CΛ) (hCG : 0 < CG) (hK₀ : 0 < K₀)
    (hCΛ_eq : CΛ = r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) / covolume (switchLattice G q'))
    (hCG_eq : CG = r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) / covolume (gridLattice n q))
    (hK₀_eq : K₀ = (Fintype.card (Fin n' → ZMod q') : ℝ) * CG /
      ((Fintype.card (Fin n → ZMod q) : ℝ) * ((switchSolutions G q' 0).card : ℝ) * CΛ))
    (a' : Fin n' → ZMod q') (v : gridLattice n q) :
    ENNReal.ofReal (K₀ * ((1 - ε) / (1 + ε))) *
        switchModelPMF q G q' r hr (tripleMap q G (a', v)) ≤
      switchJointPMF q G q' r hr (tripleMap q G (a', v)) ∧
    switchJointPMF q G q' r hr (tripleMap q G (a', v)) ≤
      ENNReal.ofReal (K₀ * ((1 + ε) / (1 - ε))) *
        switchModelPMF q G q' r hr (tripleMap q G (a', v)) := by
  have _ : IsZLattice ℝ (switchLattice G q') := isZLattice_switchLattice G q'
  have _ : IsZLattice ℝ (gridLattice n q) := isZLattice_gridLattice (NeZero.pos q)
  have h1sub : 0 < 1 - ε := by linarith
  set mΛ := gaussianMass (switchLattice G q') r (zmodRep (gridMod q (v : EuclideanSpace ℝ (Fin n))))
  set mG := gaussianMass (gridLattice n q) r (switchImage G a')
  have hMΛ := hCΛ_eq ▸ gaussianMass_mem_Icc_of_smoothingParameter_le _ r hr ε hε hΛ
    (zmodRep (gridMod q (v : EuclideanSpace ℝ (Fin n))))
  have hMG := hCG_eq ▸ gaussianMass_mem_Icc_of_smoothingParameter_le _ r hr ε hε hG
    (switchImage G a')
  have hMΛ_pos : 0 < mΛ := gaussianMass_pos _ r hr _
  have hMG_pos : 0 < mG := gaussianMass_pos _ r hr _
  have hratio : (switchJointPMF q G q' r hr (tripleMap q G (a', v))).toReal =
      (K₀ * (CΛ / CG) * (mG / mΛ)) *
      (switchModelPMF q G q' r hr (tripleMap q G (a', v))).toReal := by
    rw [switchJointPMF_tripleMap, switchModelPMF_tripleMap, discreteGaussian_apply]
    simp only [gaussianWeight, norm_sub_rev (v : EuclideanSpace ℝ (Fin n))]
    ennreal_to_real
    rw [hK₀_eq]
    dsimp only [mΛ, mG] at hMΛ_pos hMG_pos ⊢
    field_simp
  have hlo : K₀ * ((1 - ε) / (1 + ε)) ≤ K₀ * (CΛ / CG) * (mG / mΛ) := by
    have hq := div_le_div₀ hMG_pos.le hMG.1 hMΛ_pos hMΛ.2
    exact (by field_simp : K₀ * ((1 - ε) / (1 + ε)) = K₀ * (CΛ / CG) *
      (CG * (1 - ε) / (CΛ * (1 + ε)))) ▸ mul_le_mul_of_nonneg_left hq (by positivity)
  have hhi : K₀ * (CΛ / CG) * (mG / mΛ) ≤ K₀ * ((1 + ε) / (1 - ε)) := by
    have hq := div_le_div₀ (by positivity) hMG.2 (by positivity) hMΛ.1
    exact (by field_simp : K₀ * (CΛ / CG) * (CG * (1 + ε) / (CΛ * (1 - ε))) =
      K₀ * ((1 + ε) / (1 - ε))) ▸ mul_le_mul_of_nonneg_left hq (by positivity)
  have hj := PMF.apply_ne_top (switchJointPMF q G q' r hr) (tripleMap q G (a', v))
  have hm := PMF.apply_ne_top (switchModelPMF q G q' r hr) (tripleMap q G (a', v))
  refine ⟨(ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) hj).mp ?_,
    (ENNReal.toReal_le_toReal hj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm)).mp ?_⟩
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hratio]
    exact mul_le_mul_of_nonneg_right hlo ENNReal.toReal_nonneg
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hratio]
    exact mul_le_mul_of_nonneg_right hhi ENNReal.toReal_nonneg

/-- BLPRS '13 Equation (3.1) and Claim 2.1: under smoothing on both `switchLattice G q'` and
`gridLattice n q`, the switching joint law `(a, f, a')` is within half-`L¹` statistical distance
`4 * ε` of the idealized model law. -/
theorem closeTo_switchJoint_switchModel {q q' : ℕ} [NeZero q] [NeZero q']
    (G : Matrix (Fin n') (Fin n) ℤ) (r : ℝ) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε)
    (hΛ : smoothingParameter (switchLattice G q') ε ≤ r)
    (hG : smoothingParameter (gridLattice n q) ε ≤ r) :
    CloseTo (switchJointPMF q G q' r hr) (switchModelPMF q G q' r hr) (ENNReal.ofReal (4 * ε)) := by
  by_cases hε1 : ε < 1
  · have _ : IsZLattice ℝ (switchLattice G q') := isZLattice_switchLattice G q'
    have _ : IsZLattice ℝ (gridLattice n q) := isZLattice_gridLattice (NeZero.pos q)
    have h1sub : 0 < 1 - ε := by linarith
    set CΛ : ℝ := r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) / covolume (switchLattice G q')
    set CG : ℝ := r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) / covolume (gridLattice n q)
    have hCΛ : 0 < CΛ := div_pos (pow_pos hr _) (covolume_pos (switchLattice G q') volume)
    have hCG : 0 < CG := div_pos (pow_pos hr _) (covolume_pos (gridLattice n q) volume)
    have hcard0 : (0 : ℝ) < (switchSolutions G q' 0).card :=
      Nat.cast_pos.mpr (switchSolutions_nonempty (zero_mem _)).card_pos
    set K₀ : ℝ := (Fintype.card (Fin n' → ZMod q') : ℝ) * CG /
      ((Fintype.card (Fin n → ZMod q) : ℝ) * ((switchSolutions G q' 0).card : ℝ) * CΛ)
    have hK₀ : 0 < K₀ := by positivity
    refine closeTo_of_sandwich (c₁ := K₀ * ((1 - ε) / (1 + ε))) (c₂ := K₀ * ((1 + ε) / (1 - ε)))
      (by positivity) (by positivity) (by positivity) ?_ fun p => ?_
    · rw [le_div_iff₀ (by positivity)]
      field_simp
      nlinarith [sq_nonneg ε]
    · by_cases hmem : p ∈ Set.range (tripleMap q G (q' := q'))
      · obtain ⟨⟨a', v⟩, rfl⟩ := hmem
        exact sandwich_tripleMap G r hr hε hε1 hΛ hG hCΛ hCG hK₀ rfl rfl rfl a' v
      · have hj0 := switchJointPMF_eq_zero_of_not_mem_range G r hr hmem
        have hm0 : switchModelPMF q G q' r hr p = 0 := by
          rw [switchModelPMF, PMF.map_apply]
          exact tsum_eq_zero_iff.mpr fun z => ite_eq_right fun h => (hmem ⟨z, h.symm⟩).elim
        simp [hj0, hm0]
  · refine CloseTo.of_le_apply (by positivity) fun p => ?_
    rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    exact zero_le

/-- Uniformity of the switched coefficient vector `a'`: binding `Uniform(Fin n → ZMod q)` through
`switchCoeffPMF G q' r hr` is within half-`L¹` statistical distance `4 * ε` of uniform. -/
theorem closeTo_bind_switchCoeffPMF_uniform {q q' : ℕ} [NeZero q] [NeZero q']
    (G : Matrix (Fin n') (Fin n) ℤ) (r : ℝ) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε)
    (hΛ : smoothingParameter (switchLattice G q') ε ≤ r)
    (hG : smoothingParameter (gridLattice n q) ε ≤ r) :
    CloseTo ((PMF.uniformOfFintype (Fin n → ZMod q)).bind (switchCoeffPMF G q' r hr))
      (PMF.uniformOfFintype (Fin n' → ZMod q')) (ENNReal.ofReal (4 * ε)) := by
  have hL : (switchJointPMF q G q' r hr).map (fun t => t.2.2) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind (switchCoeffPMF G q' r hr) := by
    simp only [switchJointPMF, PMF.map_bind, PMF.map_comp]
    rfl
  have hR : (switchModelPMF q G q' r hr).map (fun t => t.2.2) =
      PMF.uniformOfFintype (Fin n' → ZMod q') := by
    simp only [switchModelPMF, PMF.map_comp, PMF.map_bind, Function.comp_def, tripleMap]
    have hconst : ∀ a' : Fin n' → ZMod q',
        (discreteGaussian (gridLattice n q) r hr (switchImage G a')).map (fun _ => a') =
          PMF.pure a' := fun a' => by
      ext b
      by_cases hb : b = a'
      · simp [hb, PMF.map_apply, PMF.pure_apply, PMF.tsum_coe]
      · simp [hb, PMF.map_apply, PMF.pure_apply]
    simp [hconst]
  rw [← hL, ← hR]
  exact (closeTo_switchJoint_switchModel G r hr hε hΛ hG).map _

/-- Pure modulus-switching specialization (`G = 1`, `q' ≤ q`) of coefficient uniformity under the
single smoothing condition `η_ε(gridLattice n q') ≤ r`. -/
theorem closeTo_bind_switchCoeffPMF_one_uniform {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q' ≤ q)
    (r : ℝ) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε)
    (hr' : smoothingParameter (gridLattice n q') ε ≤ r) :
    CloseTo ((PMF.uniformOfFintype (Fin n → ZMod q)).bind
        (switchCoeffPMF (1 : Matrix (Fin n) (Fin n) ℤ) q' r hr))
      (PMF.uniformOfFintype (Fin n → ZMod q')) (ENNReal.ofReal (4 * ε)) :=
  closeTo_bind_switchCoeffPMF_uniform 1 r hr hε (switchLattice_one q' ▸ hr')
    ((smoothingParameter_gridLattice_le_of_le hq hε).trans hr')

/-! ### Exact switched-phase congruence on `UnitAddCircle` -/

/-- Exact phase identity on `UnitAddCircle` relating `⟨gridMod q v, s⟩ / q` to
`⟨a', G *ᵥ s⟩ / q' + ⟪toVecℤ s, v - switchImage G a'⟫`. -/
theorem phase_eq_switched_add_inner {q q' : ℕ} [NeZero q] [NeZero q']
    (G : Matrix (Fin n') (Fin n) ℤ) (s : Fin n → ℤ) (a' : Fin n' → ZMod q') (v : gridLattice n q) :
    ((((∑ j : Fin n, (gridMod q (v : EuclideanSpace ℝ (Fin n)) j).val *
      ((s j : ZMod q)).val : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) =
    ((((∑ i : Fin n', (a' i).val * (((G *ᵥ s) i : ZMod q')).val : ℕ) : ℝ) / (q' : ℝ) : ℝ) :
      UnitAddCircle) +
      ((⟪toVecℤ s, (v : EuclideanSpace ℝ (Fin n)) - switchImage G a'⟫ : ℝ) : UnitAddCircle) := by
  have hmod_coe : ∀ (m k : ℕ) [NeZero m] (x y : Fin k → ℤ),
      ((((∑ i : Fin k, ((x i : ZMod m)).val * ((y i : ZMod m)).val : ℕ) : ℝ) / (m : ℝ) : ℝ) :
        UnitAddCircle) =
      ((((∑ i : Fin k, (x i : ℝ) * (y i : ℝ)) / (m : ℝ) : ℝ)) : UnitAddCircle) := by
    intro m k _ x y
    let ka : ℤ := ∑ i : Fin k, (((x i : ZMod m)).val : ℤ) * (((y i : ZMod m)).val : ℤ)
    let kb : ℤ := ∑ i : Fin k, x i * y i
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (ka - kb) m).mp (by simp [ka, kb])
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hreal : ((∑ i : Fin k, ((x i : ZMod m)).val * ((y i : ZMod m)).val : ℕ) : ℝ) / m =
        (∑ i : Fin k, (x i : ℝ) * (y i : ℝ)) / m + (c : ℝ) := by
      have hka : ((∑ i : Fin k, ((x i : ZMod m)).val * ((y i : ZMod m)).val : ℕ) : ℝ) = ka := by
        simp [ka]
      have hkb : (∑ i : Fin k, (x i : ℝ) * (y i : ℝ)) = kb := by simp [kb]
      have hcr : (ka : ℝ) = kb + m * c := by exact_mod_cast (show ka = kb + m * c by linarith)
      rw [hka, hkb, hcr, add_div, mul_div_cancel_left₀ _ hm]
    have hc0 : ((c : ℝ) : UnitAddCircle) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨c, by simp⟩)
    rw [hreal, AddCircle.coe_add, hc0, add_zero]
  obtain ⟨u, hu⟩ := (mem_gridLattice_iff (v : EuclideanSpace ℝ (Fin n))).mp v.property
  rw [hu, gridMod_fracVecLin, hmod_coe q n u s]
  have ha'_sum : (∑ i : Fin n', (a' i).val * (((G *ᵥ s) i : ZMod q')).val) =
      ∑ i : Fin n', ((((a' i).val : ℤ) : ZMod q')).val * (((G *ᵥ s) i : ZMod q')).val :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [ha'_sum, hmod_coe q' n' (fun i => ((a' i).val : ℤ)) (G *ᵥ s), ← AddCircle.coe_add]
  congr 1
  have h1 : ⟪toVecℤ s, fracVecLin q u⟫ = (∑ j : Fin n, (u j : ℝ) * (s j : ℝ)) / q := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, fracVecLin_apply, Finset.sum_div,
      mul_div_assoc, mul_comm]
  have h2 : ⟪toVecℤ s, switchImage G a'⟫ =
      (∑ i : Fin n', (((a' i).val : ℤ) : ℝ) * (((G *ᵥ s) i : ℤ) : ℝ)) / q' := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, switchImage,
      fracVecLin_apply, Matrix.mulVec, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul,
      Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [inner_sub_right, h1, h2]
  ring

end SwitchingKernel

/-! ### Concrete non-vacuity witnesses -/

/-- Concrete fiber check in dimension `1`: `fracVecLin 2 ![3]` has unique solution `![1]`. -/
private example :
    switchSolutions (1 : Matrix (Fin 1) (Fin 1) ℤ) 2 (fracVecLin 2 ![3]) = {![(1 : ZMod 2)]} := by
  rw [switchSolutions_one]
  ext f
  simp only [Finset.mem_singleton, funext_iff, Fin.forall_fin_one, Matrix.cons_val_zero]
  decide +revert

/-- Non-vacuity witness for pure modulus switching (`q = 4 → q' = 2`, `n = 1`): the switched
coefficient distribution is within statistical distance `4 / 100` of uniform on `Fin 1 → ZMod 2`. -/
private example :
    ∃ (r : ℝ) (hr : 0 < r),
      CloseTo ((PMF.uniformOfFintype (Fin 1 → ZMod 4)).bind
          (switchCoeffPMF (1 : Matrix (Fin 1) (Fin 1) ℤ) 2 r hr))
        (PMF.uniformOfFintype (Fin 1 → ZMod 2)) (ENNReal.ofReal (4 / 100)) := by
  have _ : IsZLattice ℝ (gridLattice 1 2) := isZLattice_gridLattice (by decide)
  let r : ℝ := smoothingParameter (gridLattice 1 2) (1 / 100) + 1
  have hr : 0 < r := by
    have hnn : 0 ≤ smoothingParameter (gridLattice 1 2) (1 / 100) := smoothingParameter_nonneg _ _
    linarith
  refine ⟨r, hr, ?_⟩
  have h := closeTo_bind_switchCoeffPMF_one_uniform (n := 1) (q := 4) (q' := 2) (by decide) r hr
    (by norm_num : (0 : ℝ) < 1 / 100) (by
      dsimp only [r]
      linarith)
  simpa only [show (4 : ℝ) * (1 / 100) = 4 / 100 by norm_num] using h

end Cslib.Crypto.LWE.ModulusSwitch
