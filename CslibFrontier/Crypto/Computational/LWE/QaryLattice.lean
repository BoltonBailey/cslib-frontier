/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Lattice.QaryKernel
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

import CslibFrontier.Foundations.Analysis.Lattice.Dual

/-!
# `q`-ary kernel and span lattices in Euclidean space

This module defines the Euclidean integer-vector embedding `intVec`, the `q`-ary kernel lattice
`Λ^⊥(A) = { z ∈ ℤ^N : A z ≡ 0 (mod q) }` (`kernelLattice A`), and the `q`-ary span lattice
`Λ_q(A) = { z ∈ ℤ^N : ∃ s, Aᵀ s ≡ z (mod q) }` (`qSpanLattice A`) in `EuclideanSpace ℝ (Fin N)`,
together with their discreteness, full-rank `ℤ`-lattice instances, and exact inner-product duality
(`(q⁻¹ • Λ_q(A))* = Λ^⊥(A)`, `(Λ_q(A))* = q⁻¹ • Λ^⊥(A)`, and `(Λ^⊥(A))* = q⁻¹ • Λ_q(A)`).

## Main definitions

* `Cslib.Crypto.LWE.intVec`: Euclidean embedding `ℤ^N → EuclideanSpace ℝ (Fin N)`.
* `Cslib.Crypto.LWE.kernelLattice`, `Cslib.Crypto.LWE.qSpanLattice`: the `q`-ary kernel and span
  lattices in `EuclideanSpace ℝ (Fin N)`.

## Main results

* `Cslib.Crypto.LWE.one_le_norm_intVec`: every nonzero integer vector has Euclidean norm at least
  `1`.
* `Cslib.Crypto.LWE.dualSubmodule_qSpanLattice_scaled`,
  `Cslib.Crypto.LWE.dualSubmodule_qSpanLattice`,
  `Cslib.Crypto.LWE.dualSubmodule_kernelLattice`: exact primal–dual relations between
  `qSpanLattice A` and `kernelLattice A`.

## References

* [Anthropic, *A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small
  noise rates*][AnthropicLattices2026P03], §5.1 (p. 27), §12 (pp. 47–48), and §19.1 (pp. 77–78).
-/

public section

noncomputable section

namespace Cslib.Crypto.LWE

open Matrix Module ZLattice
open scoped Pointwise RealInnerProductSpace

/-- Embed an integer vector `z : Fin N → ℤ` into `EuclideanSpace ℝ (Fin N)`. -/
@[expose] def intVec {N : ℕ} (z : Fin N → ℤ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => (z i : ℝ)

@[simp]
theorem intVec_apply {N : ℕ} (z : Fin N → ℤ) (i : Fin N) : intVec z i = (z i : ℝ) :=
  rfl

theorem intVec_zero {N : ℕ} : intVec (0 : Fin N → ℤ) = 0 :=
  WithLp.ofLp_injective 2 (funext fun _ => Int.cast_zero)

theorem intVec_add {N : ℕ} (z w : Fin N → ℤ) : intVec (z + w) = intVec z + intVec w :=
  WithLp.ofLp_injective 2 (funext fun i => Int.cast_add (z i) (w i))

theorem intVec_zsmul {N : ℕ} (c : ℤ) (z : Fin N → ℤ) : intVec (c • z) = c • intVec z :=
  WithLp.ofLp_injective 2 (funext fun i => by simp [intVec])

theorem intVec_injective {N : ℕ} : Function.Injective (@intVec N) :=
  fun _ _ h => funext fun i => Int.cast_injective (congrFun (congrArg WithLp.ofLp h) i)

theorem one_le_norm_intVec {N : ℕ} {z : Fin N → ℤ} (hz : z ≠ 0) : 1 ≤ ‖intVec z‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact (show (1 : ℝ) ≤ |(z i : ℝ)| by exact_mod_cast Int.one_le_abs hi).trans
    (PiLp.norm_apply_le (intVec z) i)

/-- The `q`-ary kernel lattice `Λ^⊥(A) = { z ∈ ℤ^N : A z ≡ 0 (mod q) }` in
`EuclideanSpace ℝ (Fin N)`. -/
def kernelLattice {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin N)) where
  carrier := {x | ∃ z : Fin N → ℤ, InKernelLattice A z ∧ x = intVec z}
  zero_mem' := ⟨0, by
    have h0 : (Int.cast ∘ (0 : Fin N → ℤ) : Fin N → ZMod q) = 0 := by
      ext i
      simp
    rw [InKernelLattice, h0, mulVec_zero], intVec_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    refine ⟨z + w, ?_, (intVec_add z w).symm⟩
    have hadd : (Int.cast ∘ (z + w) : Fin N → ZMod q) = (Int.cast ∘ z) + (Int.cast ∘ w) := by
      ext i
      simp
    rw [InKernelLattice, hadd, mulVec_add, hz, hw, add_zero]
  smul_mem' := by
    rintro c _ ⟨z, hz, rfl⟩
    refine ⟨c • z, ?_, (intVec_zsmul c z).symm⟩
    have hsmul : (Int.cast ∘ (c • z) : Fin N → ZMod q) = (c : ZMod q) • (Int.cast ∘ z) := by
      ext i
      simp
    rw [InKernelLattice, hsmul, mulVec_smul, hz, smul_zero]

/-- The `q`-ary span lattice `Λ_q(A) = { z ∈ ℤ^N : ∃ s, Aᵀ s ≡ z (mod q) }` in
`EuclideanSpace ℝ (Fin N)`. -/
def qSpanLattice {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin N)) where
  carrier := {x | ∃ z : Fin N → ℤ, (∃ s, Aᵀ *ᵥ s = fun j => (z j : ZMod q)) ∧ x = intVec z}
  zero_mem' := ⟨0, ⟨0, by
    ext j
    simp⟩, intVec_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨z, ⟨s, hs⟩, rfl⟩ ⟨w, ⟨t, ht⟩, rfl⟩
    refine ⟨z + w, ⟨s + t, ?_⟩, (intVec_add z w).symm⟩
    rw [mulVec_add, hs, ht]
    ext j
    simp
  smul_mem' := by
    rintro c _ ⟨z, ⟨s, hs⟩, rfl⟩
    refine ⟨c • z, ⟨(c : ZMod q) • s, ?_⟩, (intVec_zsmul c z).symm⟩
    rw [mulVec_smul, hs]
    ext j
    simp

theorem mem_kernelLattice {k N q : ℕ} {A : Matrix (Fin k) (Fin N) (ZMod q)}
    {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ kernelLattice A ↔ ∃ z : Fin N → ℤ, InKernelLattice A z ∧ x = intVec z :=
  Iff.rfl

theorem mem_qSpanLattice {k N q : ℕ} {A : Matrix (Fin k) (Fin N) (ZMod q)}
    {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ qSpanLattice A ↔
      ∃ z : Fin N → ℤ, (∃ s, Aᵀ *ᵥ s = fun j => (z j : ZMod q)) ∧ x = intVec z :=
  Iff.rfl

/-- Any `ℤ`-submodule of `EuclideanSpace ℝ (Fin N)` consisting of integer vectors is discrete. -/
private theorem discreteTopology_of_subset_intVec {N : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin N)))
    (hL : ∀ x ∈ L, ∃ z : Fin N → ℤ, x = intVec z) : DiscreteTopology L := by
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_iff]
  rintro x rfl
  refine ⟨1, one_pos, fun y hy => by_contra fun hy0 => ?_⟩
  obtain ⟨z, hz⟩ := hL y.val y.property
  have hz0 : z ≠ 0 := fun h0 => hy0 (Subtype.ext (by simp [hz, h0, intVec_zero]))
  rw [Metric.mem_ball, Subtype.dist_eq, ZeroMemClass.coe_zero, dist_zero_right] at hy
  linarith [hz ▸ one_le_norm_intVec hz0]

private theorem basisFun_eq_inv_smul_intVec {N q : ℕ} [NeZero q] (j : Fin N) :
    (EuclideanSpace.basisFun (Fin N) ℝ) j =
      (q : ℝ)⁻¹ • intVec (fun i => if i = j then (q : ℤ) else 0) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  ext i
  by_cases h : i = j <;> simp [EuclideanSpace.basisFun_apply, h, hq]

/-- Any discrete `ℤ`-submodule containing `q • e_j` for every standard basis vector is full-rank. -/
private theorem isZLattice_of_q_mul_single {N q : ℕ} [NeZero q]
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin N))) [DiscreteTopology L]
    (hmem : ∀ j : Fin N, intVec (fun i => if i = j then (q : ℤ) else 0) ∈ L) :
    IsZLattice ℝ L := by
  refine ⟨eq_top_iff.mpr fun x _ => ?_⟩
  rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr x]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  rw [basisFun_eq_inv_smul_intVec (q := q)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hmem j))

private theorem q_single_mem_qSpanLattice {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q))
    (j : Fin N) : intVec (fun i => if i = j then (q : ℤ) else 0) ∈ qSpanLattice A :=
  ⟨fun i => if i = j then (q : ℤ) else 0, ⟨0, funext fun i => by
    simp only [mulVec_zero, Pi.zero_apply]
    split_ifs <;> simp⟩, rfl⟩

instance discreteTopology_kernelLattice {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) :
    DiscreteTopology (kernelLattice A) :=
  discreteTopology_of_subset_intVec (kernelLattice A) fun _ ⟨z, _, hx⟩ => ⟨z, hx⟩

instance isZLattice_kernelLattice {k N q : ℕ} [NeZero q] (A : Matrix (Fin k) (Fin N) (ZMod q)) :
    IsZLattice ℝ (kernelLattice A) :=
  isZLattice_of_q_mul_single (kernelLattice A) fun j =>
    ⟨fun i => if i = j then (q : ℤ) else 0, by
      ext r
      simp only [mulVec, dotProduct, Function.comp_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs <;> simp, rfl⟩

instance discreteTopology_qSpanLattice {k N q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) :
    DiscreteTopology (qSpanLattice A) :=
  discreteTopology_of_subset_intVec (qSpanLattice A) fun _ ⟨z, _, hx⟩ => ⟨z, hx⟩

instance isZLattice_qSpanLattice {k N q : ℕ} [NeZero q] (A : Matrix (Fin k) (Fin N) (ZMod q)) :
    IsZLattice ℝ (qSpanLattice A) :=
  isZLattice_of_q_mul_single (qSpanLattice A) (q_single_mem_qSpanLattice A)

private theorem mem_one_inner_inv_smul_intVec_iff {N q : ℕ} [NeZero q] (z u : Fin N → ℤ) :
    innerₗ (EuclideanSpace ℝ (Fin N)) (intVec u) ((q : ℝ)⁻¹ • intVec z) ∈
      (1 : Submodule ℤ ℝ) ↔ ((∑ j : Fin N, u j * z j : ℤ) : ZMod q) = 0 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [Submodule.mem_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [innerₗ_apply_apply, PiLp.inner_apply, PiLp.smul_apply, intVec_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial, algebraMap_int_eq, eq_intCast, dvd_iff_exists_eq_mul_right,
    show (∑ j : Fin N, (q : ℝ)⁻¹ * (z j : ℝ) * (u j : ℝ)) =
        (q : ℝ)⁻¹ * ((∑ j : Fin N, u j * z j : ℤ) : ℝ) by
      simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring]
  refine exists_congr fun m => ?_
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hq]
  exact_mod_cast Iff.rfl

/-- The inner-product dual of `q⁻¹ • Λ_q(A)` is `Λ^⊥(A)`. -/
theorem dualSubmodule_qSpanLattice_scaled {k N q : ℕ} [NeZero q]
    (A : Matrix (Fin k) (Fin N) (ZMod q)) :
    LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin N)))
      ((q : ℝ)⁻¹ • qSpanLattice A) = kernelLattice A := by
  ext x
  rw [LinearMap.BilinForm.mem_dualSubmodule, mem_kernelLattice]
  constructor
  · intro hx
    have hcoord (j : Fin N) : ∃ m : ℤ, x j = (m : ℝ) := by
      obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hx _ <|
        (basisFun_eq_inv_smul_intVec (q := q) j).symm ▸
          Submodule.smul_mem_pointwise_smul _ _ _ (q_single_mem_qSpanLattice A j))
      exact ⟨m, by
        simpa [innerₗ_apply_apply, PiLp.inner_apply, EuclideanSpace.basisFun_apply] using hm.symm⟩
    choose u hu using hcoord
    have hx_eq : x = intVec u := WithLp.ofLp_injective 2 (funext hu)
    refine ⟨u, funext fun i => ?_, hx_eq⟩
    let z : Fin N → ℤ := fun j => ((A i j).val : ℤ)
    have hz : (q : ℝ)⁻¹ • intVec z ∈ (q : ℝ)⁻¹ • qSpanLattice A :=
      Submodule.smul_mem_pointwise_smul _ _ _ ⟨z, ⟨Pi.single i 1, funext fun j => by
        simp [z, mulVec, dotProduct, transpose_apply, Pi.single_apply]⟩, rfl⟩
    simpa only [mulVec, dotProduct, Function.comp_apply, Pi.zero_apply, Int.cast_sum, Int.cast_mul,
      z, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm] using
      (mem_one_inner_inv_smul_intVec_iff (q := q) z u).mp (hx_eq ▸ hx _ hz)
  · rintro ⟨u, hu, rfl⟩ _ hy
    obtain ⟨_, ⟨z, ⟨s, hs⟩, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hy
    refine (mem_one_inner_inv_smul_intVec_iff (q := q) z u).mpr ?_
    simpa only [hs, dotProduct, Function.comp_apply, Int.cast_sum, Int.cast_mul] using
      (show (Int.cast ∘ u : Fin N → ZMod q) ⬝ᵥ (Aᵀ *ᵥ s) = 0 by
        rw [dotProduct_mulVec, vecMul_transpose, hu, zero_dotProduct])

/-- The inner-product dual of `Λ_q(A)` is `q⁻¹ • Λ^⊥(A)`. -/
theorem dualSubmodule_qSpanLattice {k N q : ℕ} [NeZero q]
    (A : Matrix (Fin k) (Fin N) (ZMod q)) :
    LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin N))) (qSpanLattice A) =
      (q : ℝ)⁻¹ • kernelLattice A := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h := congrArg ((q : ℝ)⁻¹ • ·) (dualSubmodule_qSpanLattice_scaled A)
  rwa [ZLattice.dualSubmodule_smul _ (inv_ne_zero hq), inv_inv, inv_smul_smul₀ hq] at h

/-- The inner-product dual of `Λ^⊥(A)` is `q⁻¹ • Λ_q(A)`. -/
theorem dualSubmodule_kernelLattice {k N q : ℕ} [NeZero q]
    (A : Matrix (Fin k) (Fin N) (ZMod q)) :
    LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin N))) (kernelLattice A) =
      (q : ℝ)⁻¹ • qSpanLattice A := by
  have hq : (q : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have : DiscreteTopology ↑((q : ℝ)⁻¹ • qSpanLattice A) := discreteTopology_smul _ _
  have : IsZLattice ℝ ((q : ℝ)⁻¹ • qSpanLattice A) := isZLattice_smul _ hq
  rw [← dualSubmodule_qSpanLattice_scaled A, dualSubmodule_dualSubmodule]

end Cslib.Crypto.LWE
