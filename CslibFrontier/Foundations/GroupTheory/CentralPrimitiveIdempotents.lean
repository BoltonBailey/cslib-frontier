/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection

/-!
# Central Primitive Group Idempotents and Character Orthogonality

This module formalizes the central primitive idempotents
`e_ρ = (dim V / |G|) • ∑ g : G, χ_ρ(g⁻¹) • g` in the group algebra `k[G]` (`MonoidAlgebra k G`)
for finite-dimensional representations of a finite group `G` over a field `k` with `|G| ≠ 0` in `k`,
with strictly zero analytic (`Real` / `Complex`) imports.

## Main definitions

* `Cslib.GroupTheory.centralIdempotent`: the central group-algebra element
  `((dim V : k) * (|G| : k)⁻¹) • ∑ g : G, MonoidAlgebra.single g (ρ.character g⁻¹)`.
* `Cslib.GroupTheory.matrixRep`: converts a matrix group homomorphism
  `G →* Matrix (Fin d) (Fin d) k` into a `Representation k G (Fin d → k)`.
* `Cslib.GroupTheory.matrixCentralIdempotentFun`: computable coefficient function
  `(d : k) * (Fintype.card G : k)⁻¹ * (ρ g⁻¹).trace` for concrete matrix representations.
* `Cslib.GroupTheory.asAlgebraHomIntertwining`: lifts `σ.asAlgebraHom z` for central `z` to an
  `IntertwiningMap σ σ`.

## Main results

* `Cslib.GroupTheory.mem_center_of_conjInvariant`,
  `Cslib.GroupTheory.centralIdempotent_mem_center`,
  `Cslib.GroupTheory.centralIdempotent_mul_comm`: centrality in `MonoidAlgebra k G`.
* `Cslib.GroupTheory.coeff_mul_centralIdempotent`: exact coefficient extraction formula
  `(a * centralIdempotent ρ).coeff g = (d_ρ / |G|) * trace (ρ g⁻¹ ∘ₗ ρ.asAlgebraHom a)`.
* `Cslib.GroupTheory.asAlgebraHom_centralIdempotent_eq_zero_of_finrank`,
  `Cslib.GroupTheory.asAlgebraHom_centralIdempotent_eq_one_of_finrank`,
  `Cslib.GroupTheory.asAlgebraHom_centralIdempotent_eq_zero`,
  `Cslib.GroupTheory.asAlgebraHom_centralIdempotent_eq_one`: action on absolutely irreducible and
  `IsIrreducible` representations over algebraically closed fields.
* `Cslib.GroupTheory.centralIdempotent_mul_self_of_finrank`,
  `Cslib.GroupTheory.centralIdempotent_mul_eq_zero_of_finrank`,
  `Cslib.GroupTheory.centralIdempotent_mul_self`,
  `Cslib.GroupTheory.centralIdempotent_mul_eq_zero`,
  `Cslib.GroupTheory.centralIdempotent_ne_zero`,
  `Cslib.GroupTheory.centralIdempotent_primitive_of_finrank`,
  `Cslib.GroupTheory.centralIdempotent_primitive`: idempotence, pairwise orthogonality,
  non-vanishing, and central primitivity in `MonoidAlgebra k G`.
* `Cslib.GroupTheory.sum_char_inv_mul_char_eq_zero_of_finrank`,
  `Cslib.GroupTheory.sum_char_inv_mul_char_self_of_finrank`: character convolution orthogonality.
* `Cslib.GroupTheory.sum_centralIdempotent_eq_one`,
  `Cslib.GroupTheory.eq_sum_mul_centralIdempotent`,
  `Cslib.GroupTheory.finrank_range_asAlgebraHom_centralIdempotent`,
  `Cslib.GroupTheory.finrank_eq_sum_mul_finrank_intertwiningMap`: partition of unity in `k[G]`
  and isotypic projection decomposition for complete orthogonal families over characteristic-zero
  fields.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.GroupTheory

open scoped MonoidAlgebra BigOperators
open MonoidAlgebra Representation Module

section Definitions

/-- The central idempotent `e_ρ = (dim V / |G|) ∑ g : G, χ_ρ(g⁻¹) g` in `MonoidAlgebra k G`
associated to a finite-dimensional representation `ρ : Representation k G V`. -/
@[expose] noncomputable def centralIdempotent {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : MonoidAlgebra k G :=
  ((Module.finrank k V : k) * (Fintype.card G : k)⁻¹) •
    ∑ g : G, MonoidAlgebra.single g (ρ.character g⁻¹)

/-- Interpret a matrix group homomorphism `G →* Matrix (Fin d) (Fin d) k` as a linear
`Representation k G (Fin d → k)`. -/
@[expose] def matrixRep {k G : Type*} [CommRing k] [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) k) : Representation k G (Fin d → k) where
  toFun g := Matrix.mulVecLin (ρ g)
  map_one' := by simp only [map_one, Matrix.mulVecLin_one]; rfl
  map_mul' g h := by simp only [map_mul, Matrix.mulVecLin_mul]; rfl

/-- Computable coefficient function `(d / |G|) * trace(ρ(g⁻¹))` of the central idempotent
associated to a matrix representation `ρ : G →* Matrix (Fin d) (Fin d) k`. -/
@[expose] def matrixCentralIdempotentFun {k G : Type*} [Field k] [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) k) (g : G) : k :=
  (d : k) * (Fintype.card G : k)⁻¹ * (ρ g⁻¹).trace

@[simp]
theorem matrixRep_character {k G : Type*} [Field k] [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) k) (g : G) :
    (matrixRep ρ).character g = (ρ g).trace := by
  simp only [Representation.character, matrixRep, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.trace_mulVecLin_eq]

theorem coeff_sum_single {k G : Type*} [Semiring k] [Fintype G]
    (f : G → k) (x : G) :
    (∑ g : G, MonoidAlgebra.single g (f g)).coeff x = f x := by
  classical
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, sum_apply,
    Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem centralIdempotent_coeff {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (g : G) :
    (centralIdempotent ρ).coeff g =
      (Module.finrank k V : k) * (Fintype.card G : k)⁻¹ * ρ.character g⁻¹ := by
  simp only [centralIdempotent, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_sum_single]

theorem centralIdempotent_coeff_one {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) :
    (centralIdempotent ρ).coeff 1 =
      (Module.finrank k V : k) ^ 2 * (Fintype.card G : k)⁻¹ := by
  rw [centralIdempotent_coeff, inv_one, Representation.char_one]
  ring

theorem centralIdempotent_matrixRep_coeff {k G : Type*} [Field k] [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) k) (g : G) :
    (centralIdempotent (matrixRep ρ)).coeff g = matrixCentralIdempotentFun ρ g := by
  rw [centralIdempotent_coeff, matrixRep_character, Module.finrank_fin_fun]
  rfl

theorem centralIdempotent_eq_of_equiv {k G V W : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) :
    centralIdempotent ρ = centralIdempotent σ := by
  have hdim : Module.finrank k V = Module.finrank k W := e.toLinearEquiv.finrank_eq
  have hchar : ρ.character = σ.character := Representation.char_iso e
  simp only [centralIdempotent, hdim, hchar]

end Definitions

section Center

/-- Any conjugacy-invariant function on a finite group `G` defines a central element of
`MonoidAlgebra k G`. -/
theorem mem_center_of_conjInvariant {k G : Type*} [CommSemiring k] [Group G] [Fintype G]
    (f : G → k) (hf : ∀ g h : G, f (h * g * h⁻¹) = f g) :
    (∑ g : G, MonoidAlgebra.single g (f g)) ∈ Subalgebra.center k (MonoidAlgebra k G) := by
  rw [Subalgebra.mem_center_iff]
  intro b
  induction b using MonoidAlgebra.induction_on with
  | of h =>
    simp only [MonoidAlgebra.of_apply, Finset.mul_sum, Finset.sum_mul,
      MonoidAlgebra.single_mul_single, one_mul, mul_one]
    refine Fintype.sum_equiv ((Equiv.mulLeft h).trans (Equiv.mulRight h⁻¹)) _ _ fun g => ?_
    simp only [Equiv.coe_trans, Function.comp_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
    have hconj : h * g * h⁻¹ * h = h * g := by
      rw [mul_assoc (h * g), inv_mul_cancel, mul_one]
    rw [hconj, hf g h]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | smul r x hx => simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hx]

/-- `centralIdempotent ρ` lies in the center of `MonoidAlgebra k G`. -/
theorem centralIdempotent_mem_center {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) :
    centralIdempotent ρ ∈ Subalgebra.center k (MonoidAlgebra k G) := by
  apply Subalgebra.smul_mem
  apply mem_center_of_conjInvariant
  intro g h
  have hinv : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [hinv, Representation.char_conj]

/-- `centralIdempotent ρ` commutes with every element of `MonoidAlgebra k G`. -/
theorem centralIdempotent_mul_comm {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (x : MonoidAlgebra k G) :
    x * centralIdempotent ρ = centralIdempotent ρ * x :=
  (Subalgebra.mem_center_iff.mp (centralIdempotent_mem_center ρ)) x

end Center

section ConvolutionAndTrace

/-- Explicit finite-group convolution formula for multiplication in `MonoidAlgebra k G`. -/
theorem coeff_mul_eq_sum {k G : Type*} [Semiring k] [Group G] [Fintype G]
    (a b : MonoidAlgebra k G) (z : G) :
    (a * b).coeff z = ∑ x : G, a.coeff x * b.coeff (x⁻¹ * z) := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rw [Finset.sum_eq_single (x⁻¹ * z)]
  · simp only [mul_inv_cancel_left, ↓reduceIte]
  · intro y _ hy
    have hne : x * y ≠ z := fun h => hy (by rw [← h, inv_mul_cancel_left])
    simp only [hne, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ (x⁻¹ * z)) h

/-- Coefficient of `a * centralIdempotent ρ` at `g : G` via trace of `ρ g⁻¹ ∘ₗ ρ.asAlgebraHom a`. -/
theorem coeff_mul_centralIdempotent {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (a : MonoidAlgebra k G) (g : G) :
    (a * centralIdempotent ρ).coeff g =
      (Module.finrank k V : k) * (Fintype.card G : k)⁻¹ *
        LinearMap.trace k V (ρ g⁻¹ ∘ₗ ρ.asAlgebraHom a) := by
  rw [coeff_mul_eq_sum]
  simp_rw [centralIdempotent_coeff]
  have hsum_coeff :
      ∑ x : G, a.coeff x * ((Module.finrank k V : k) * (Fintype.card G : k)⁻¹ *
        ρ.character (x⁻¹ * g)⁻¹) =
      (Module.finrank k V : k) * (Fintype.card G : k)⁻¹ *
        ∑ x : G, a.coeff x * ρ.character (g⁻¹ * x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_inv_rev, inv_inv]
    ring
  rw [hsum_coeff]
  congr 1
  have ha : a = ∑ x : G, MonoidAlgebra.single x (a.coeff x) := by
    ext y
    rw [coeff_sum_single]
  conv_rhs =>
    rw [ha, map_sum]
    simp only [Representation.asAlgebraHom_single]
    rw [← Module.End.mul_eq_comp, Finset.mul_sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Module.End.mul_eq_comp, LinearMap.comp_smul, LinearMap.map_smul, smul_eq_mul]
  congr 1
  simp only [Representation.character, map_mul, Module.End.mul_eq_comp]

/-- Coefficient of `centralIdempotent ρ * a` at `g : G` via trace of `ρ g⁻¹ ∘ₗ ρ.asAlgebraHom a`. -/
theorem coeff_centralIdempotent_mul {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (a : MonoidAlgebra k G) (g : G) :
    (centralIdempotent ρ * a).coeff g =
      (Module.finrank k V : k) * (Fintype.card G : k)⁻¹ *
        LinearMap.trace k V (ρ g⁻¹ ∘ₗ ρ.asAlgebraHom a) := by
  rw [← centralIdempotent_mul_comm, coeff_mul_centralIdempotent]

/-- Trace of `σ.asAlgebraHom (centralIdempotent ρ)` in terms of the character inner product. -/
theorem trace_asAlgebraHom_centralIdempotent {k G V W : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (σ : Representation k G W) :
    LinearMap.trace k W (σ.asAlgebraHom (centralIdempotent ρ)) =
      (Module.finrank k V : k) *
        ((Fintype.card G : k)⁻¹ * ∑ g : G, σ.character g * ρ.character g⁻¹) := by
  simp only [centralIdempotent, map_smul, _root_.map_sum, Representation.asAlgebraHom_single,
    smul_eq_mul]
  have htr : ∑ g : G, ρ.character g⁻¹ * LinearMap.trace k W (σ g) =
      ∑ g : G, σ.character g * ρ.character g⁻¹ := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_comm]
    rfl
  rw [htr]
  ring

/-- Any central element `z` of `MonoidAlgebra k G` maps under `σ.asAlgebraHom` to an intertwining
endomorphism of `σ`. -/
@[expose] noncomputable def asAlgebraHomIntertwining {k G W : Type*} [Field k] [Group G]
    [AddCommGroup W] [Module k W] (σ : Representation k G W)
    (z : MonoidAlgebra k G) (hz : z ∈ Subalgebra.center k (MonoidAlgebra k G)) :
    IntertwiningMap σ σ :=
  LinearMap.intertwiningMap_of_isIntertwiningMap σ σ (σ.asAlgebraHom z) fun g w => by
    have hcomm : MonoidAlgebra.single g (1 : k) * z = z * MonoidAlgebra.single g (1 : k) :=
      (Subalgebra.mem_center_iff.mp hz) _
    have hmap := congrArg σ.asAlgebraHom hcomm
    simp only [map_mul, Representation.asAlgebraHom_single_one] at hmap
    exact congrArg (fun f : Module.End k W => f w) hmap.symm

@[simp]
theorem asAlgebraHomIntertwining_toLinearMap {k G W : Type*} [Field k] [Group G]
    [AddCommGroup W] [Module k W] (σ : Representation k G W)
    (z : MonoidAlgebra k G) (hz : z ∈ Subalgebra.center k (MonoidAlgebra k G)) :
    (asAlgebraHomIntertwining σ z hz).toLinearMap = σ.asAlgebraHom z :=
  rfl

end ConvolutionAndTrace

section ActionOnIrreps

private theorem asAlgebraHom_eq_smul_id_of_finrank_one {k G W : Type*} [Field k] [Group G]
    [AddCommGroup W] [Module k W]
    (σ : Representation k G W)
    (h_end : Module.finrank k (IntertwiningMap σ σ) = 1)
    (z : MonoidAlgebra k G) (hz : z ∈ Subalgebra.center k (MonoidAlgebra k G)) :
    ∃ c : k, σ.asAlgebraHom z = c • LinearMap.id := by
  have hne : (IntertwiningMap.id σ : IntertwiningMap σ σ) ≠ 0 := by
    intro h0
    have hx0 : ∀ x : W, x = 0 := fun x => by
      have h := DFunLike.congr_fun h0 x
      simpa only [IntertwiningMap.id_apply, IntertwiningMap.coe_zero, Pi.zero_apply] using h
    have : Subsingleton (IntertwiningMap σ σ) := ⟨fun f g =>
      IntertwiningMap.ext (LinearMap.ext fun x => by
        rw [hx0 (f.toLinearMap x), hx0 (g.toLinearMap x)])⟩
    have hrank0 : Module.finrank k (IntertwiningMap σ σ) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' (IntertwiningMap.id σ) hne).mp h_end
      (asAlgebraHomIntertwining σ z hz)
  refine ⟨c, ?_⟩
  have hlin := congrArg IntertwiningMap.toLinearMap hc
  rw [IntertwiningMap.toLinearMap_smul, IntertwiningMap.toLinearMap_id,
    asAlgebraHomIntertwining_toLinearMap] at hlin
  exact hlin.symm

/-- Action of `centralIdempotent ρ` on an absolutely irreducible representation `σ` disjoint
from `ρ` (`finrank (IntertwiningMap σ σ) = 1`, `finrank (IntertwiningMap ρ σ) = 0`). -/
theorem asAlgebraHom_centralIdempotent_eq_zero_of_finrank {k G V W : Type*} [Field k] [Group G]
    [Fintype G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [Invertible (Nat.card G : k)]
    (h_end : Module.finrank k (IntertwiningMap σ σ) = 1)
    (h_hom : Module.finrank k (IntertwiningMap ρ σ) = 0)
    (hdim : (Module.finrank k W : k) ≠ 0) :
    σ.asAlgebraHom (centralIdempotent ρ) = 0 := by
  obtain ⟨c, hc⟩ := asAlgebraHom_eq_smul_id_of_finrank_one σ h_end (centralIdempotent ρ)
    (centralIdempotent_mem_center ρ)
  have htr1 : LinearMap.trace k W (σ.asAlgebraHom (centralIdempotent ρ)) =
      c * (Module.finrank k W : k) := by
    rw [hc, LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul]
  have htr2 : LinearMap.trace k W (σ.asAlgebraHom (centralIdempotent ρ)) = 0 := by
    rw [trace_asAlgebraHom_centralIdempotent]
    have hcard : (Fintype.card G : k)⁻¹ * ∑ g : G, σ.character g * ρ.character g⁻¹ =
        (Module.finrank k (IntertwiningMap ρ σ) : k) := by
      have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
      rwa [← Fintype.card_eq_nat_card] at h
    rw [hcard, h_hom, Nat.cast_zero, mul_zero]
  have hc0 : c = 0 := by
    have : c * (Module.finrank k W : k) = 0 := htr1.symm.trans htr2
    exact (mul_eq_zero.mp this).resolve_right hdim
  rw [hc, hc0, zero_smul]

/-- Action of `centralIdempotent ρ` on `ρ` itself when `finrank (IntertwiningMap ρ ρ) = 1`. -/
theorem asAlgebraHom_centralIdempotent_eq_one_of_finrank {k G V : Type*} [Field k] [Group G]
    [Fintype G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V)
    [Invertible (Nat.card G : k)]
    (h_end : Module.finrank k (IntertwiningMap ρ ρ) = 1)
    (hdim : (Module.finrank k V : k) ≠ 0) :
    ρ.asAlgebraHom (centralIdempotent ρ) = 1 := by
  obtain ⟨c, hc⟩ := asAlgebraHom_eq_smul_id_of_finrank_one ρ h_end (centralIdempotent ρ)
    (centralIdempotent_mem_center ρ)
  have htr1 : LinearMap.trace k V (ρ.asAlgebraHom (centralIdempotent ρ)) =
      c * (Module.finrank k V : k) := by
    rw [hc, LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul]
  have htr2 : LinearMap.trace k V (ρ.asAlgebraHom (centralIdempotent ρ)) =
      (Module.finrank k V : k) := by
    rw [trace_asAlgebraHom_centralIdempotent]
    have hcard : (Fintype.card G : k)⁻¹ * ∑ g : G, ρ.character g * ρ.character g⁻¹ = 1 := by
      have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
      rw [h_end, Nat.cast_one, ← Fintype.card_eq_nat_card] at h
      exact h
    rw [hcard, mul_one]
  have hc1 : c = 1 := by
    have hmul : c * (Module.finrank k V : k) = 1 * (Module.finrank k V : k) := by
      rw [one_mul]; exact htr1.symm.trans htr2
    exact mul_right_cancel₀ hdim hmul
  rw [hc, hc1, one_smul]
  rfl

/-- Over an algebraically closed field with `|G| invertible`, `centralIdempotent ρ` annihilates
every non-isomorphic irreducible representation `σ`. -/
theorem asAlgebraHom_centralIdempotent_eq_zero {k G V W : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [IsIrreducible ρ] [IsIrreducible σ] [IsEmpty (ρ.Equiv σ)]
    [IsAlgClosed k] [Invertible (Nat.card G : k)] [NeZero (Module.finrank k W : k)] :
    σ.asAlgebraHom (centralIdempotent ρ) = 0 :=
  asAlgebraHom_centralIdempotent_eq_zero_of_finrank ρ σ
    (IsIrreducible.finrank_intertwiningMap_self σ)
    Module.finrank_zero_of_subsingleton
    (NeZero.ne _)

/-- Over an algebraically closed field with `|G| invertible`, `centralIdempotent ρ` acts as the
identity on `ρ`. -/
theorem asAlgebraHom_centralIdempotent_eq_one {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V)
    [IsIrreducible ρ] [IsAlgClosed k] [Invertible (Nat.card G : k)]
    [NeZero (Module.finrank k V : k)] :
    ρ.asAlgebraHom (centralIdempotent ρ) = 1 :=
  asAlgebraHom_centralIdempotent_eq_one_of_finrank ρ
    (IsIrreducible.finrank_intertwiningMap_self ρ)
    (NeZero.ne _)

end ActionOnIrreps

section AlgebraOrthogonalityAndPrimitivity

/-- **Idempotence in `MonoidAlgebra k G`** for any representation with
`finrank k (IntertwiningMap ρ ρ) = 1`. -/
theorem centralIdempotent_mul_self_of_finrank {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V)
    [Invertible (Nat.card G : k)]
    (h_end : Module.finrank k (IntertwiningMap ρ ρ) = 1)
    (hdim : (Module.finrank k V : k) ≠ 0) :
    centralIdempotent ρ * centralIdempotent ρ = centralIdempotent ρ := by
  ext g
  rw [coeff_mul_centralIdempotent,
    asAlgebraHom_centralIdempotent_eq_one_of_finrank ρ h_end hdim, Module.End.one_eq_id,
    LinearMap.comp_id, ← Representation.character, centralIdempotent_coeff]

/-- **Orthogonality in `MonoidAlgebra k G`** for disjoint absolutely irreducible representations. -/
theorem centralIdempotent_mul_eq_zero_of_finrank {k G V W : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [Invertible (Nat.card G : k)]
    (h_end : Module.finrank k (IntertwiningMap σ σ) = 1)
    (h_hom : Module.finrank k (IntertwiningMap ρ σ) = 0)
    (hdim : (Module.finrank k W : k) ≠ 0) :
    centralIdempotent ρ * centralIdempotent σ = 0 := by
  ext g
  rw [coeff_mul_centralIdempotent,
    asAlgebraHom_centralIdempotent_eq_zero_of_finrank ρ σ h_end h_hom hdim,
    LinearMap.comp_zero, map_zero, mul_zero, MonoidAlgebra.coeff_zero, zero_apply]

/-- Over an algebraically closed field with `|G| invertible`, `centralIdempotent ρ` is idempotent
in `MonoidAlgebra k G`. -/
theorem centralIdempotent_mul_self {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V)
    [IsIrreducible ρ] [IsAlgClosed k] [Invertible (Nat.card G : k)]
    [NeZero (Module.finrank k V : k)] :
    centralIdempotent ρ * centralIdempotent ρ = centralIdempotent ρ :=
  centralIdempotent_mul_self_of_finrank ρ
    (IsIrreducible.finrank_intertwiningMap_self ρ)
    (NeZero.ne _)

/-- Over an algebraically closed field with `|G| invertible`, distinct irreducible representations
have orthogonal central idempotents in `MonoidAlgebra k G`. -/
theorem centralIdempotent_mul_eq_zero {k G V W : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [IsIrreducible ρ] [IsIrreducible σ] [IsEmpty (ρ.Equiv σ)]
    [IsAlgClosed k] [Invertible (Nat.card G : k)] [NeZero (Module.finrank k W : k)] :
    centralIdempotent ρ * centralIdempotent σ = 0 :=
  centralIdempotent_mul_eq_zero_of_finrank ρ σ
    (IsIrreducible.finrank_intertwiningMap_self σ)
    Module.finrank_zero_of_subsingleton
    (NeZero.ne _)

/-- `centralIdempotent ρ ≠ 0` whenever `(dim V : k) ≠ 0` and `(|G| : k) ≠ 0`. -/
theorem centralIdempotent_ne_zero {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V)
    (hdim : (Module.finrank k V : k) ≠ 0) (hcard : (Fintype.card G : k) ≠ 0) :
    centralIdempotent ρ ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x : MonoidAlgebra k G => x.coeff 1) h0
  rw [centralIdempotent_coeff_one, MonoidAlgebra.coeff_zero, zero_apply] at h1
  have hpow : (Module.finrank k V : k) ^ 2 ≠ 0 := pow_ne_zero 2 hdim
  have hinv : (Fintype.card G : k)⁻¹ ≠ 0 := inv_ne_zero hcard
  exact mul_ne_zero hpow hinv h1

/-- **Central primitivity**: `centralIdempotent ρ` cannot be decomposed as a sum of two nonzero
orthogonal central idempotents in `MonoidAlgebra k G`. -/
theorem centralIdempotent_primitive_of_finrank {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V)
    [Invertible (Nat.card G : k)]
    (h_end : Module.finrank k (IntertwiningMap ρ ρ) = 1)
    (hdim : (Module.finrank k V : k) ≠ 0)
    {a b : MonoidAlgebra k G}
    (ha : a ∈ Subalgebra.center k (MonoidAlgebra k G))
    (hb : b ∈ Subalgebra.center k (MonoidAlgebra k G))
    (ha2 : a * a = a) (hb2 : b * b = b) (hab : a * b = 0)
    (hsum : centralIdempotent ρ = a + b) :
    a = 0 ∨ b = 0 := by
  have h_ann : ∀ x : MonoidAlgebra k G,
      x * centralIdempotent ρ = x → ρ.asAlgebraHom x = 0 → x = 0 := by
    intro x hx hmap
    rw [← hx]
    ext g
    rw [coeff_mul_centralIdempotent, hmap, LinearMap.comp_zero, map_zero, mul_zero,
      MonoidAlgebra.coeff_zero, zero_apply]
  have hae : a * centralIdempotent ρ = a := by
    rw [hsum, mul_add, ha2, hab, add_zero]
  have hbe : b * centralIdempotent ρ = b := by
    have hba : b * a = 0 := by
      rw [Subalgebra.mem_center_iff.mp ha b, hab]
    rw [hsum, mul_add, hba, hb2, zero_add]
  obtain ⟨ca, hca⟩ := asAlgebraHom_eq_smul_id_of_finrank_one ρ h_end a ha
  obtain ⟨cb, hcb⟩ := asAlgebraHom_eq_smul_id_of_finrank_one ρ h_end b hb
  have hid_ne : (LinearMap.id : V →ₗ[k] V) ≠ 0 := by
    intro h0
    have htr := congrArg (LinearMap.trace k V) h0
    rw [LinearMap.trace_id, map_zero] at htr
    exact hdim htr
  have ha_sq : (ca * ca) • (LinearMap.id : V →ₗ[k] V) = ca • LinearMap.id := by
    calc (ca * ca) • (LinearMap.id : V →ₗ[k] V)
        = (ca • (LinearMap.id : V →ₗ[k] V)) * (ca • LinearMap.id) := by
            simp only [Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.comp_smul,
              LinearMap.id_comp, smul_smul]
      _ = ρ.asAlgebraHom (a * a) := by rw [map_mul, hca]
      _ = ca • LinearMap.id := by rw [ha2, hca]
  have hca_sq : ca * ca = ca := smul_left_injective k hid_ne ha_sq
  have hca_01 : ca = 0 ∨ ca = 1 := by
    have : ca * (ca - 1) = 0 := by
      rw [mul_sub, mul_one, sub_eq_zero]
      exact hca_sq
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hca_01 with rfl | rfl
  · left
    exact h_ann a hae (by rw [hca, zero_smul])
  · right
    have hsum_act := congrArg ρ.asAlgebraHom hsum
    rw [asAlgebraHom_centralIdempotent_eq_one_of_finrank ρ h_end hdim, map_add, hca, hcb,
      one_smul, Module.End.one_eq_id] at hsum_act
    have hcb0 : cb • (LinearMap.id : V →ₗ[k] V) = 0 := by
      have := congrArg (fun T : V →ₗ[k] V => T - LinearMap.id) hsum_act
      rw [sub_self, add_sub_cancel_left] at this
      exact this.symm
    exact h_ann b hbe (by rw [hcb, hcb0])

/-- Over an algebraically closed field with `|G| invertible`, `centralIdempotent ρ` is centrally
primitive in `MonoidAlgebra k G`. -/
theorem centralIdempotent_primitive {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V)
    [IsIrreducible ρ] [IsAlgClosed k] [Invertible (Nat.card G : k)]
    [NeZero (Module.finrank k V : k)]
    {a b : MonoidAlgebra k G}
    (ha : a ∈ Subalgebra.center k (MonoidAlgebra k G))
    (hb : b ∈ Subalgebra.center k (MonoidAlgebra k G))
    (ha2 : a * a = a) (hb2 : b * b = b) (hab : a * b = 0)
    (hsum : centralIdempotent ρ = a + b) :
    a = 0 ∨ b = 0 :=
  centralIdempotent_primitive_of_finrank ρ
    (IsIrreducible.finrank_intertwiningMap_self ρ) (NeZero.ne _)
    ha hb ha2 hb2 hab hsum

end AlgebraOrthogonalityAndPrimitivity

section CharacterConvolution

/-- Character convolution orthogonality for disjoint representations:
`|G|⁻¹ ∑ x, χ_ρ(x⁻¹) χ_σ(z⁻¹ x) = 0`. -/
theorem sum_char_inv_mul_char_eq_zero_of_finrank {k G V W : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [Invertible (Nat.card G : k)]
    (h_end : Module.finrank k (IntertwiningMap σ σ) = 1)
    (h_hom : Module.finrank k (IntertwiningMap ρ σ) = 0)
    (hdimV : (Module.finrank k V : k) ≠ 0)
    (hdimW : (Module.finrank k W : k) ≠ 0)
    (z : G) :
    (Fintype.card G : k)⁻¹ * ∑ x : G, ρ.character x⁻¹ * σ.character (z⁻¹ * x) = 0 := by
  have hmul := congrArg (fun a : MonoidAlgebra k G => a.coeff z)
    (centralIdempotent_mul_eq_zero_of_finrank ρ σ h_end h_hom hdimW)
  rw [coeff_mul_eq_sum, MonoidAlgebra.coeff_zero, zero_apply] at hmul
  simp only [centralIdempotent_coeff] at hmul
  have hfactor :
      ∑ x : G,
        ((Module.finrank k V : k) * (Fintype.card G : k)⁻¹ * ρ.character x⁻¹) *
        ((Module.finrank k W : k) * (Fintype.card G : k)⁻¹ * σ.character (x⁻¹ * z)⁻¹) =
      ((Module.finrank k V : k) * (Module.finrank k W : k) * (Fintype.card G : k)⁻¹) *
        ((Fintype.card G : k)⁻¹ * ∑ x : G, ρ.character x⁻¹ * σ.character (z⁻¹ * x)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_inv_rev, inv_inv]
    ring
  rw [hfactor] at hmul
  have hcard : (Fintype.card G : k) ≠ 0 := by
    rw [Fintype.card_eq_nat_card]
    exact Invertible.ne_zero _
  have hpref : (Module.finrank k V : k) * (Module.finrank k W : k) * (Fintype.card G : k)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hdimV hdimW) (inv_ne_zero hcard)
  exact (mul_eq_zero.mp hmul).resolve_left hpref

/-- Character convolution self-identity:
`(dim V / |G|) ∑ x, χ_ρ(x⁻¹) χ_ρ(z⁻¹ x) = χ_ρ(z⁻¹)`. -/
theorem sum_char_inv_mul_char_self_of_finrank {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V)
    [Invertible (Nat.card G : k)]
    (h_end : Module.finrank k (IntertwiningMap ρ ρ) = 1)
    (hdim : (Module.finrank k V : k) ≠ 0)
    (z : G) :
    (Module.finrank k V : k) * (Fintype.card G : k)⁻¹ *
      ∑ x : G, ρ.character x⁻¹ * ρ.character (z⁻¹ * x) = ρ.character z⁻¹ := by
  have hmul := congrArg (fun a : MonoidAlgebra k G => a.coeff z)
    (centralIdempotent_mul_self_of_finrank ρ h_end hdim)
  rw [coeff_mul_eq_sum] at hmul
  simp only [centralIdempotent_coeff] at hmul
  have hfactor :
      ∑ x : G,
        ((Module.finrank k V : k) * (Fintype.card G : k)⁻¹ * ρ.character x⁻¹) *
        ((Module.finrank k V : k) * (Fintype.card G : k)⁻¹ * ρ.character (x⁻¹ * z)⁻¹) =
      ((Module.finrank k V : k) * (Fintype.card G : k)⁻¹) *
        ((Module.finrank k V : k) * (Fintype.card G : k)⁻¹ *
          ∑ x : G, ρ.character x⁻¹ * ρ.character (z⁻¹ * x)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_inv_rev, inv_inv]
    ring
  rw [hfactor] at hmul
  have hcard : (Fintype.card G : k) ≠ 0 := by
    rw [Fintype.card_eq_nat_card]
    exact Invertible.ne_zero _
  have hpref : (Module.finrank k V : k) * (Fintype.card G : k)⁻¹ ≠ 0 :=
    mul_ne_zero hdim (inv_ne_zero hcard)
  exact mul_left_cancel₀ hpref hmul

/-- Over an algebraically closed field with `|G| invertible`, character convolution of
non-isomorphic irreducible representations vanishes pointwise. -/
theorem sum_char_inv_mul_char_eq_zero {k G V W : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [IsIrreducible ρ] [IsIrreducible σ] [IsEmpty (ρ.Equiv σ)]
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    [NeZero (Module.finrank k V : k)] [NeZero (Module.finrank k W : k)]
    (z : G) :
    (Fintype.card G : k)⁻¹ * ∑ x : G, ρ.character x⁻¹ * σ.character (z⁻¹ * x) = 0 :=
  sum_char_inv_mul_char_eq_zero_of_finrank ρ σ
    (IsIrreducible.finrank_intertwiningMap_self σ)
    Module.finrank_zero_of_subsingleton (NeZero.ne _) (NeZero.ne _) z

/-- Over an algebraically closed field with `|G| invertible`, self-convolution of an irreducible
character reproduces `( |G| / dim V ) • χ_ρ`. -/
theorem sum_char_inv_mul_char_self {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V)
    [IsIrreducible ρ] [IsAlgClosed k] [Invertible (Nat.card G : k)]
    [NeZero (Module.finrank k V : k)] (z : G) :
    (Module.finrank k V : k) * (Fintype.card G : k)⁻¹ *
      ∑ x : G, ρ.character x⁻¹ * ρ.character (z⁻¹ * x) = ρ.character z⁻¹ :=
  sum_char_inv_mul_char_self_of_finrank ρ
    (IsIrreducible.finrank_intertwiningMap_self ρ) (NeZero.ne _) z

end CharacterConvolution

section CompletenessAndIsotypic

private theorem trace_mul_left_monoidAlgebra {k G : Type*} [Field k] [Group G] [Fintype G]
    (a : MonoidAlgebra k G) :
    LinearMap.trace k (MonoidAlgebra k G) (LinearMap.mul k (MonoidAlgebra k G) a) =
      (Fintype.card G : k) * a.coeff 1 := by
  classical
  let b := MonoidAlgebra.basis G k
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  have hdiag : ∀ g : G,
      (LinearMap.toMatrix b b (LinearMap.mul k (MonoidAlgebra k G) a)) g g = a.coeff 1 := by
    intro g
    rw [LinearMap.toMatrix_apply]
    change (a * MonoidAlgebra.single g (1 : k)).coeff g = a.coeff 1
    rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul 1 (fun m _ => mul_eq_right), mul_one]
  simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem finrank_ne_zero_of_finrank_intertwiningMap_eq_one {k G V : Type*}
    [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (h_end : Module.finrank k (IntertwiningMap ρ ρ) = 1) :
    (Module.finrank k V : k) ≠ 0 := by
  have hpos : 0 < Module.finrank k (IntertwiningMap ρ ρ) := by
    rw [h_end]; exact Nat.one_pos
  obtain ⟨f, hf0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp hpos
  have hV_nt : Nontrivial V := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hf0 (IntertwiningMap.ext (LinearMap.ext fun _ => Subsingleton.elim _ _))
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')

/-- **Completeness (Partition of Unity) in `k[G]`**: any finite family of pairwise orthogonal
absolutely irreducible representations whose squared dimensions sum to `|G|` over a
characteristic-zero field satisfies `∑ i, centralIdempotent (ρ i) = 1`. -/
theorem sum_centralIdempotent_eq_one {k G ι : Type*} [Field k] [CharZero k] [Group G] [Fintype G]
    [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i))
    (h_end : ∀ i, Module.finrank k (IntertwiningMap (ρ i) (ρ i)) = 1)
    (h_hom : ∀ i j, i ≠ j → Module.finrank k (IntertwiningMap (ρ i) (ρ j)) = 0)
    (h_sum_sq : ∑ i : ι, Module.finrank k (V i) ^ 2 = Fintype.card G) :
    ∑ i : ι, centralIdempotent (ρ i) = 1 := by
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    rw [← Fintype.card_eq_nat_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero)
  have hdim_ne : ∀ i : ι, (Module.finrank k (V i) : k) ≠ 0 :=
    fun i => finrank_ne_zero_of_finrank_intertwiningMap_eq_one (ρ i) (h_end i)
  have h_idem : ∀ i : ι, centralIdempotent (ρ i) * centralIdempotent (ρ i) =
      centralIdempotent (ρ i) := fun i =>
    centralIdempotent_mul_self_of_finrank (ρ i) (h_end i) (hdim_ne i)
  have h_orth : ∀ i j : ι, i ≠ j → centralIdempotent (ρ i) * centralIdempotent (ρ j) = 0 :=
    fun i j hij =>
      centralIdempotent_mul_eq_zero_of_finrank (ρ i) (ρ j) (h_end j) (h_hom i j hij) (hdim_ne j)
  set s : MonoidAlgebra k G := ∑ i : ι, centralIdempotent (ρ i)
  have hs_sq : s * s = s := by
    classical
    calc s * s
        = ∑ i : ι, centralIdempotent (ρ i) * ∑ j : ι, centralIdempotent (ρ j) :=
            Finset.sum_mul ..
      _ = ∑ i : ι, ∑ j : ι, centralIdempotent (ρ i) * centralIdempotent (ρ j) :=
            Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
      _ = s := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · exact h_idem i
            · intro j _ hji
              exact h_orth i j hji.symm
            · intro hi; exact absurd (Finset.mem_univ i) hi
  let y : MonoidAlgebra k G := 1 - s
  have hy_sq : y * y = y := by
    calc (1 - s) * (1 - s)
        = (1 - s) - (s - s * s) := by
            rw [sub_mul, one_mul, mul_sub, mul_one]
      _ = 1 - s := by rw [hs_sq, sub_self, sub_zero]
  let P : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G := LinearMap.mul k (MonoidAlgebra k G) y
  have hP_idem : IsIdempotentElem P := by
    change P * P = P
    refine LinearMap.ext fun x => ?_
    change y * (y * x) = y * x
    rw [← mul_assoc, hy_sq]
  have hy_coeff_one : y.coeff 1 = 0 := by
    have hcard_ne : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hs_coeff_one : s.coeff 1 = 1 := by
      simp only [s, MonoidAlgebra.coeff_sum, sum_apply,
        centralIdempotent_coeff_one, ← Finset.sum_mul]
      have hcast : ∑ i : ι, (Module.finrank k (V i) : k) ^ 2 = (Fintype.card G : k) := by
        exact_mod_cast h_sum_sq
      rw [hcast, mul_inv_cancel₀ hcard_ne]
    simp only [y, MonoidAlgebra.coeff_sub, sub_apply, MonoidAlgebra.coeff_one_one,
      hs_coeff_one, sub_self]
  have hP_tr : LinearMap.trace k (MonoidAlgebra k G) P = 0 := by
    rw [trace_mul_left_monoidAlgebra, hy_coeff_one, mul_zero]
  have : FiniteDimensional k (MonoidAlgebra k G) :=
    (MonoidAlgebra.basis G k).finiteDimensional_of_finite
  have hP0 : P = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hP_idem hP_tr
  have hy0 : y = 0 := by
    have h1 := LinearMap.congr_fun hP0 (1 : MonoidAlgebra k G)
    simpa only [P, LinearMap.mul_apply', mul_one, LinearMap.zero_apply] using h1
  exact (sub_eq_zero.mp hy0).symm

/-- **Group-algebra central decomposition**: every `a : MonoidAlgebra k G` splits orthogonally
along a complete family of central primitive idempotents. -/
theorem eq_sum_mul_centralIdempotent {k G ι : Type*} [Field k] [CharZero k] [Group G] [Fintype G]
    [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i))
    (h_end : ∀ i, Module.finrank k (IntertwiningMap (ρ i) (ρ i)) = 1)
    (h_hom : ∀ i j, i ≠ j → Module.finrank k (IntertwiningMap (ρ i) (ρ j)) = 0)
    (h_sum_sq : ∑ i : ι, Module.finrank k (V i) ^ 2 = Fintype.card G)
    (a : MonoidAlgebra k G) :
    a = ∑ i : ι, a * centralIdempotent (ρ i) := by
  rw [← Finset.mul_sum, sum_centralIdempotent_eq_one ρ h_end h_hom h_sum_sq, mul_one]

/-- **Convolution decoupling** along two orthogonal central idempotents. -/
theorem mul_centralIdempotent_decoupling_of_finrank {k G V W : Type*} [Field k] [Group G]
    [Fintype G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [Invertible (Nat.card G : k)]
    (h_end : Module.finrank k (IntertwiningMap σ σ) = 1)
    (h_hom : Module.finrank k (IntertwiningMap ρ σ) = 0)
    (hdim : (Module.finrank k W : k) ≠ 0)
    (a b : MonoidAlgebra k G) :
    (a * centralIdempotent ρ) * (b * centralIdempotent σ) = 0 := by
  calc (a * centralIdempotent ρ) * (b * centralIdempotent σ)
      = a * (centralIdempotent ρ * b) * centralIdempotent σ := by simp only [mul_assoc]
    _ = a * (b * centralIdempotent ρ) * centralIdempotent σ := by
          rw [centralIdempotent_mul_comm ρ b]
    _ = (a * b) * (centralIdempotent ρ * centralIdempotent σ) := by simp only [mul_assoc]
    _ = 0 := by rw [centralIdempotent_mul_eq_zero_of_finrank ρ σ h_end h_hom hdim, mul_zero]

/-- **Isotypic projection multiplicity formula**: for any finite-dimensional representation `τ`
and any absolutely irreducible `ρ`, the range of `τ.asAlgebraHom (centralIdempotent ρ)` has
dimension `dim(V) * dim(Hom_G(ρ, τ))`. -/
theorem finrank_range_asAlgebraHom_centralIdempotent {k G V U : Type*} [Field k] [CharZero k]
    [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (ρ : Representation k G V) (τ : Representation k G U)
    (h_end : Module.finrank k (IntertwiningMap ρ ρ) = 1) :
    Module.finrank k (LinearMap.range (τ.asAlgebraHom (centralIdempotent ρ))) =
      Module.finrank k V * Module.finrank k (IntertwiningMap ρ τ) := by
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    rw [← Fintype.card_eq_nat_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero)
  have hdim_ne : (Module.finrank k V : k) ≠ 0 :=
    finrank_ne_zero_of_finrank_intertwiningMap_eq_one ρ h_end
  have hidem : IsIdempotentElem (τ.asAlgebraHom (centralIdempotent ρ)) := by
    change τ.asAlgebraHom (centralIdempotent ρ) * τ.asAlgebraHom (centralIdempotent ρ) = _
    rw [← map_mul, centralIdempotent_mul_self_of_finrank ρ h_end hdim_ne]
  have htr1 : LinearMap.trace k U (τ.asAlgebraHom (centralIdempotent ρ)) =
      (Module.finrank k (LinearMap.range (τ.asAlgebraHom (centralIdempotent ρ))) : k) :=
    (LinearMap.IsIdempotentElem.isProj_range _ hidem).trace
  have htr2 : LinearMap.trace k U (τ.asAlgebraHom (centralIdempotent ρ)) =
      ((Module.finrank k V * Module.finrank k (IntertwiningMap ρ τ) : ℕ) : k) := by
    have hcard := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ τ
    rw [← Fintype.card_eq_nat_card] at hcard
    rw [trace_asAlgebraHom_centralIdempotent, hcard, Nat.cast_mul]
  exact Nat.cast_injective (htr1.symm.trans htr2)

/-- **Isotypic dimension sum**: any finite-dimensional representation `τ` over a
characteristic-zero field decomposes by dimension along a complete family of irreps as
`dim U = ∑ i, dim(Vᵢ) * dim(Hom_G(ρᵢ, τ))`. -/
theorem finrank_eq_sum_mul_finrank_intertwiningMap {k G ι U : Type*} [Field k] [CharZero k]
    [Group G] [Fintype G] [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (ρ : ∀ i, Representation k G (V i)) (τ : Representation k G U)
    (h_end : ∀ i, Module.finrank k (IntertwiningMap (ρ i) (ρ i)) = 1)
    (h_hom : ∀ i j, i ≠ j → Module.finrank k (IntertwiningMap (ρ i) (ρ j)) = 0)
    (h_sum_sq : ∑ i : ι, Module.finrank k (V i) ^ 2 = Fintype.card G) :
    Module.finrank k U =
      ∑ i : ι, Module.finrank k (V i) * Module.finrank k (IntertwiningMap (ρ i) τ) := by
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    rw [← Fintype.card_eq_nat_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero)
  have hsum_id : ∑ i : ι, τ.asAlgebraHom (centralIdempotent (ρ i)) = LinearMap.id := by
    rw [← map_sum, sum_centralIdempotent_eq_one ρ h_end h_hom h_sum_sq, map_one]
    rfl
  have htr : (Module.finrank k U : k) =
      ∑ i : ι, (Module.finrank k (V i) : k) *
        (Module.finrank k (IntertwiningMap (ρ i) τ) : k) := by
    rw [← LinearMap.trace_id (R := k) (M := U), ← hsum_id, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcard := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (ρ i) τ
    rw [← Fintype.card_eq_nat_card] at hcard
    rw [trace_asAlgebraHom_centralIdempotent, hcard]
  exact_mod_cast htr

end CompletenessAndIsotypic

end Cslib.GroupTheory
