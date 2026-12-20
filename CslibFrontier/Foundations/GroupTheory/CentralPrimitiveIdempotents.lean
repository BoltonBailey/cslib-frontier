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
    (∑ g : G, MonoidAlgebra.single g (f g)) ∈ Subalgebra.center k (MonoidAlgebra k G) :=
  Subalgebra.mem_center_iff.mpr fun b => by
    induction b using MonoidAlgebra.induction_on with
    | of h =>
      simp only [MonoidAlgebra.of_apply, Finset.mul_sum, Finset.sum_mul,
        MonoidAlgebra.single_mul_single, one_mul, mul_one]
      refine Fintype.sum_equiv ((Equiv.mulLeft h).trans (Equiv.mulRight h⁻¹)) _ _ fun g => ?_
      simp only [Equiv.coe_trans, Function.comp_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight,
        inv_mul_cancel_right, hf g h]
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | smul r x hx => simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hx]

/-- `centralIdempotent ρ` lies in the center of `MonoidAlgebra k G`. -/
theorem centralIdempotent_mem_center {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) :
    centralIdempotent ρ ∈ Subalgebra.center k (MonoidAlgebra k G) :=
  Subalgebra.smul_mem _ (mem_center_of_conjInvariant (fun g => ρ.character g⁻¹) fun g h => by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, Representation.char_conj]) _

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
  simp only [← eq_inv_mul_iff_mul_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Coefficient of `a * centralIdempotent ρ` at `g : G` via trace of `ρ g⁻¹ ∘ₗ ρ.asAlgebraHom a`. -/
theorem coeff_mul_centralIdempotent {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (a : MonoidAlgebra k G) (g : G) :
    (a * centralIdempotent ρ).coeff g =
      (Module.finrank k V : k) * (Fintype.card G : k)⁻¹ *
        LinearMap.trace k V (ρ g⁻¹ ∘ₗ ρ.asAlgebraHom a) := by
  rw [coeff_mul_eq_sum]
  have ha : a = ∑ x : G, MonoidAlgebra.single x (a.coeff x) := by
    ext y
    rw [coeff_sum_single]
  conv_rhs =>
    rw [ha, map_sum, ← Module.End.mul_eq_comp, Finset.mul_sum, _root_.map_sum]
  simp only [centralIdempotent_coeff, mul_inv_rev, inv_inv, Finset.mul_sum,
    Representation.asAlgebraHom_single, Algebra.mul_smul_comm, ← map_mul, LinearMap.map_smul,
    smul_eq_mul, Representation.character]
  exact Finset.sum_congr rfl fun _ _ => by ring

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
    smul_eq_mul, Representation.character, mul_comm (LinearMap.trace k V _), mul_assoc]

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

private theorem trace_asAlgebraHom_centralIdempotent_eq_mul_finrank {k G V W : Type*}
    [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [Invertible (Nat.card G : k)] :
    LinearMap.trace k W (σ.asAlgebraHom (centralIdempotent ρ)) =
      (Module.finrank k V : k) * (Module.finrank k (IntertwiningMap ρ σ) : k) := by
  rw [trace_asAlgebraHom_centralIdempotent, Fintype.card_eq_nat_card,
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank]

private theorem asAlgebraHom_eq_smul_id_of_finrank_one {k G W : Type*} [Field k] [Group G]
    [AddCommGroup W] [Module k W]
    (σ : Representation k G W)
    (h_end : Module.finrank k (IntertwiningMap σ σ) = 1)
    (z : MonoidAlgebra k G) (hz : z ∈ Subalgebra.center k (MonoidAlgebra k G)) :
    ∃ c : k, σ.asAlgebraHom z = c • LinearMap.id := by
  have hne : (IntertwiningMap.id σ : IntertwiningMap σ σ) ≠ 0 := fun h0 => by
    have : Subsingleton (IntertwiningMap σ σ) :=
      ⟨fun f g => IntertwiningMap.ext (LinearMap.ext fun x => by
        have h := fun y => DFunLike.congr_fun h0 y
        simp only [IntertwiningMap.id_apply, IntertwiningMap.coe_zero, Pi.zero_apply] at h
        rw [h (f.toLinearMap x), h (g.toLinearMap x)])⟩
    exact absurd (Module.finrank_zero_of_subsingleton (R := k) (M := IntertwiningMap σ σ))
      (by omega)
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' (IntertwiningMap.id σ) hne).mp h_end
      (asAlgebraHomIntertwining σ z hz)
  exact ⟨c, (congrArg IntertwiningMap.toLinearMap hc).symm⟩

private theorem asAlgebraHom_centralIdempotent_eq_smul {k G V W : Type*} [Field k] [Group G]
    [Fintype G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [Invertible (Nat.card G : k)]
    (h_end : Module.finrank k (IntertwiningMap σ σ) = 1)
    (hdim : (Module.finrank k W : k) ≠ 0) :
    σ.asAlgebraHom (centralIdempotent ρ) =
      ((Module.finrank k V : k) * (Module.finrank k (IntertwiningMap ρ σ) : k) *
        (Module.finrank k W : k)⁻¹) • LinearMap.id := by
  obtain ⟨c, hc⟩ := asAlgebraHom_eq_smul_id_of_finrank_one σ h_end (centralIdempotent ρ)
    (centralIdempotent_mem_center ρ)
  have htr := trace_asAlgebraHom_centralIdempotent_eq_mul_finrank ρ σ
  rw [hc, LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul] at htr
  rw [hc, eq_mul_inv_iff_mul_eq₀ hdim |>.mpr htr]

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
  rw [asAlgebraHom_centralIdempotent_eq_smul ρ σ h_end hdim, h_hom]
  simp

/-- Action of `centralIdempotent ρ` on `ρ` itself when `finrank (IntertwiningMap ρ ρ) = 1`. -/
theorem asAlgebraHom_centralIdempotent_eq_one_of_finrank {k G V : Type*} [Field k] [Group G]
    [Fintype G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V)
    [Invertible (Nat.card G : k)]
    (h_end : Module.finrank k (IntertwiningMap ρ ρ) = 1)
    (hdim : (Module.finrank k V : k) ≠ 0) :
    ρ.asAlgebraHom (centralIdempotent ρ) = 1 := by
  rw [asAlgebraHom_centralIdempotent_eq_smul ρ ρ h_end hdim, h_end, Nat.cast_one, mul_one,
    mul_inv_cancel₀ hdim, one_smul]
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
  simp only [centralIdempotent_coeff_one, MonoidAlgebra.coeff_zero, zero_apply] at h1
  exact mul_ne_zero (pow_ne_zero 2 hdim) (inv_ne_zero hcard) h1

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
  have h_ann (x : MonoidAlgebra k G) (hx : x * centralIdempotent ρ = x)
      (hmap : ρ.asAlgebraHom x = 0) : x = 0 := by
    rw [← hx]
    ext g
    simp [coeff_mul_centralIdempotent, hmap]
  obtain ⟨ca, hca⟩ := asAlgebraHom_eq_smul_id_of_finrank_one ρ h_end a ha
  have hca_sq : ca * ca = ca := by
    have htr := congrArg (LinearMap.trace k V) (by
      simpa only [map_mul, hca, Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.comp_smul,
        LinearMap.id_comp, smul_smul] using congrArg ρ.asAlgebraHom ha2)
    simp only [LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul] at htr
    exact mul_right_cancel₀ hdim htr
  have hca01 : ca = 0 ∨ ca = 1 := by
    simpa only [sub_eq_zero] using
      mul_eq_zero.mp (show ca * (ca - 1) = 0 by rw [mul_sub, mul_one, hca_sq, sub_self])
  rcases hca01 with rfl | rfl
  · exact Or.inl (h_ann a (by rw [hsum, mul_add, ha2, hab, add_zero]) (by rw [hca, zero_smul]))
  · refine Or.inr (h_ann b ?_ ?_)
    · rw [hsum, mul_add, ← Subalgebra.mem_center_iff.mp hb a, hab, hb2, zero_add]
    · have hsum_act := congrArg ρ.asAlgebraHom hsum
      rw [asAlgebraHom_centralIdempotent_eq_one_of_finrank ρ h_end hdim, map_add, hca, one_smul,
        Module.End.one_eq_id] at hsum_act
      exact add_left_cancel (hsum_act.symm.trans (add_zero _).symm)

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

private theorem coeff_centralIdempotent_mul_centralIdempotent {k G V W : Type*}
    [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (σ : Representation k G W) (z : G) :
    (centralIdempotent ρ * centralIdempotent σ).coeff z =
      (Module.finrank k V : k) * (Fintype.card G : k)⁻¹ *
        ((Module.finrank k W : k) * (Fintype.card G : k)⁻¹ *
          ∑ x : G, ρ.character x⁻¹ * σ.character (z⁻¹ * x)) := by
  rw [coeff_mul_eq_sum]
  simp only [centralIdempotent_coeff, mul_inv_rev, inv_inv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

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
  rw [coeff_centralIdempotent_mul_centralIdempotent, MonoidAlgebra.coeff_zero, zero_apply] at hmul
  have hcard : (Fintype.card G : k) ≠ 0 :=
    Fintype.card_eq_nat_card (α := G) ▸ Invertible.ne_zero (Nat.card G : k)
  have h1 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hdimV (inv_ne_zero hcard))
  rw [mul_assoc] at h1
  exact (mul_eq_zero.mp h1).resolve_left hdimW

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
  rw [coeff_centralIdempotent_mul_centralIdempotent, centralIdempotent_coeff] at hmul
  have hcard : (Fintype.card G : k) ≠ 0 :=
    Fintype.card_eq_nat_card (α := G) ▸ Invertible.ne_zero (Nat.card G : k)
  exact mul_left_cancel₀ (mul_ne_zero hdim (inv_ne_zero hcard)) hmul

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
  have hdiag (g : G) :
      (LinearMap.toMatrix b b (LinearMap.mul k (MonoidAlgebra k G) a)) g g = a.coeff 1 := by
    rw [LinearMap.toMatrix_apply]
    change (a * MonoidAlgebra.single g (1 : k)).coeff g = a.coeff 1
    rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul 1 (fun _ _ => mul_eq_right), mul_one]
  simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem finrank_ne_zero_of_finrank_intertwiningMap_eq_one {k G V : Type*}
    [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (h_end : Module.finrank k (IntertwiningMap ρ ρ) = 1) :
    (Module.finrank k V : k) ≠ 0 := by
  have hV_nt : Nontrivial V := by
    by_contra hnot
    have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnot
    have : Subsingleton (IntertwiningMap ρ ρ) :=
      ⟨fun f g => IntertwiningMap.ext (Subsingleton.elim _ _)⟩
    exact absurd (Module.finrank_zero_of_subsingleton (R := k) (M := IntertwiningMap ρ ρ))
      (by omega)
  exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'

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
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hdim_ne : ∀ i : ι, (Module.finrank k (V i) : k) ≠ 0 :=
    fun i => finrank_ne_zero_of_finrank_intertwiningMap_eq_one (ρ i) (h_end i)
  set s : MonoidAlgebra k G := ∑ i : ι, centralIdempotent (ρ i)
  have hs_sq : IsIdempotentElem s := by
    classical
    simp only [IsIdempotentElem, s, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ =>
      (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji =>
        centralIdempotent_mul_eq_zero_of_finrank (ρ j) (ρ i) (h_end i)
          (h_hom j i hji) (hdim_ne i)).trans
        (centralIdempotent_mul_self_of_finrank (ρ i) (h_end i) (hdim_ne i))
  have hP_idem : IsIdempotentElem (LinearMap.mul k (MonoidAlgebra k G) (1 - s)) :=
    LinearMap.ext fun x => by
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.mul_apply', ← mul_assoc,
        hs_sq.one_sub.eq]
  have hP_tr :
      LinearMap.trace k (MonoidAlgebra k G) (LinearMap.mul k (MonoidAlgebra k G) (1 - s)) = 0 := by
    rw [trace_mul_left_monoidAlgebra]
    have hs1 : s.coeff 1 = 1 := by
      simp only [s, MonoidAlgebra.coeff_sum, sum_apply, centralIdempotent_coeff_one,
        ← Finset.sum_mul, show ∑ i : ι, (Module.finrank k (V i) : k) ^ 2 = (Fintype.card G : k)
          by exact_mod_cast h_sum_sq]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simp [hs1]
  have : FiniteDimensional k (MonoidAlgebra k G) :=
    (MonoidAlgebra.basis G k).finiteDimensional_of_finite
  have hP0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hP_idem hP_tr
  have hy0 : 1 - s = 0 := by
    simpa [LinearMap.mul_apply'] using LinearMap.congr_fun hP0 (1 : MonoidAlgebra k G)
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
  rw [mul_assoc, ← mul_assoc (centralIdempotent ρ), ← centralIdempotent_mul_comm ρ b,
    mul_assoc, centralIdempotent_mul_eq_zero_of_finrank ρ σ h_end h_hom hdim, mul_zero, mul_zero]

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
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hidem : IsIdempotentElem (τ.asAlgebraHom (centralIdempotent ρ)) := by
    rw [IsIdempotentElem, ← map_mul,
      centralIdempotent_mul_self_of_finrank ρ h_end
        (finrank_ne_zero_of_finrank_intertwiningMap_eq_one ρ h_end)]
  have htr := ((LinearMap.IsIdempotentElem.isProj_range _ hidem).trace).symm.trans
    (trace_asAlgebraHom_centralIdempotent_eq_mul_finrank ρ τ)
  exact_mod_cast htr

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
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have htr : (Module.finrank k U : k) =
      ∑ i : ι, (Module.finrank k (V i) : k) *
        (Module.finrank k (IntertwiningMap (ρ i) τ) : k) := by
    rw [← LinearMap.trace_id (R := k) (M := U), ← Module.End.one_eq_id, ← map_one τ.asAlgebraHom,
      ← sum_centralIdempotent_eq_one ρ h_end h_hom h_sum_sq, map_sum, _root_.map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      trace_asAlgebraHom_centralIdempotent_eq_mul_finrank (ρ i) τ
  exact_mod_cast htr

end CompletenessAndIsotypic

end Cslib.GroupTheory
