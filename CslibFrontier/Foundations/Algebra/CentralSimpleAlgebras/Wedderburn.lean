/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Algebra.Central.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.RingTheory.TensorProduct.Finite

import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# Wedderburn Structure, Tensor Products, and Azumaya Equivalence for Central Simple Algebras

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
foundations for finite-dimensional central simple algebras over an arbitrary field `K`:

1. **Wedderburn's (1907) structure and uniqueness theorems:** every finite-dimensional central
   simple `K`-algebra `A` is `K`-algebra isomorphic to `Matrix (Fin n) (Fin n) D` for a unique
   size `n ≥ 1` and a finite-dimensional central division `K`-algebra `D` (in the base universe of
   `K`), unique up to `K`-algebra isomorphism (`wedderburn_csa_structure`,
   `wedderburn_matrix_divAlg_unique`).
2. **Azumaya–Bourbaki tensor product theorems (all characteristics):** tensoring a
   finite-dimensional central simple `K`-algebra `A` with any finite-dimensional simple `K`-algebra
   `B` yields a simple ring (`isSimpleRing_tensorProduct`), and tensoring central algebras preserves
   centrality (`isCentral_tensorProduct`).
3. **Field Azumaya equivalence:** over a field `K`, Mathlib's `IsAzumaya K A` is equivalent to
   `IsSimpleRing A ∧ Algebra.IsCentral K A ∧ FiniteDimensional K A`
   (`isAzumaya_iff_isCentralSimple`).

## Main definitions

* `Cslib.Algebra.BrauerAndCentralSimple.IsDivisionRingProp`: `Prop`-valued structure certifying
  that a ring is nontrivial and every nonzero element is a two-sided unit.

## Main results

* `Cslib.Algebra.BrauerAndCentralSimple.wedderburn_csa_structure`,
  `Cslib.Algebra.BrauerAndCentralSimple.wedderburn_matrix_divAlg_unique`.
* `Cslib.Algebra.BrauerAndCentralSimple.isSimpleRing_tensorProduct`,
  `Cslib.Algebra.BrauerAndCentralSimple.isCentral_tensorProduct`.
* `Cslib.Algebra.BrauerAndCentralSimple.isAzumaya_iff_isCentralSimple`.

## Implementation notes

* `IsDivisionRingProp` is defined as a `Prop`-valued `structure` rather than a raw conjunction so
  callers access `.nontrivial` and `.isUnit_of_ne_zero` directly.
* `transportDivAlg` lowers a finite-dimensional division `K`-algebra from an arbitrary universe `v`
  into the universe `u` of `K` through an instance-free coordinate wrapper `SmallCarrier K d`,
  avoiding typeclass diamonds with `Fin d → K`.
* Matrix column-space simplicity, endomorphism algebra `End_{M_m(D)}(D^m) ≃ₐ[K] Dᵐᵒᵖ`, and
  uniqueness of simple left `M_m(D)`-modules are factored into separate `protected` theorems so
  `DoubleCentralizer.lean` reuses them without duplicating module plumbing.
* `isSimpleRing_tensorProduct` works uniformly in all characteristics by minimizing the tensor
  rank of a nonzero ideal element and reducing its left coefficients into the center of `A`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.BrauerAndCentralSimple

open scoped TensorProduct BigOperators

universe u v w

/-- Pure-`Prop` characterization that a ring `A` is a division ring (nontrivial and every nonzero
element has a two-sided multiplicative inverse). -/
structure IsDivisionRingProp (A : Type v) [Ring A] : Prop where
  /-- The ring has at least two distinct elements. -/
  nontrivial : Nontrivial A
  /-- Every nonzero element is a two-sided unit. -/
  isUnit_of_ne_zero : ∀ a : A, a ≠ 0 → IsUnit a

/-! ### Shared helpers for centrality, matrix dimensions, and universe lowering -/

section SharedHelpers

variable {K : Type u} [Field K]

/-- Elementwise characterization of `Algebra.IsCentral K A`. -/
protected theorem isCentral_iff_forall_comm {A : Type v} [Ring A] [Algebra K A] :
    Algebra.IsCentral K A ↔
      ∀ z : A, (∀ a : A, z * a = a * z) ↔ z ∈ Set.range (algebraMap K A) := by
  constructor
  · refine fun _ z => ⟨fun hz => ?_, fun ⟨c, hc⟩ a => hc ▸ Algebra.commutes c a⟩
    obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff K).mp
      (Subalgebra.mem_center_iff.mpr fun a => (hz a).symm)
    exact ⟨c, hc.symm⟩
  · exact fun h => ⟨fun z hz =>
      Algebra.mem_bot.mpr ((h z).mp fun a => (Subalgebra.mem_center_iff.mp hz a).symm)⟩

/-- Universe-polymorphic transfer of `Algebra.IsCentral` across `AlgEquiv`. -/
private theorem isCentral_of_algEquiv_poly {A : Type v} {B : Type w}
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    [Algebra.IsCentral K A] (e : A ≃ₐ[K] B) : Algebra.IsCentral K B := by
  refine BrauerAndCentralSimple.isCentral_iff_forall_comm.mpr fun z =>
    ⟨fun hz => ?_, fun ⟨c, hc⟩ a => hc ▸ Algebra.commutes c a⟩
  have hcomm : ∀ a : A, e.symm z * a = a * e.symm z := fun a => e.injective <| by
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using hz (e a)
  obtain ⟨c, hc⟩ :=
    (BrauerAndCentralSimple.isCentral_iff_forall_comm.mp ‹Algebra.IsCentral K A› (e.symm z)).mp
      hcomm
  exact ⟨c, by simpa only [AlgEquiv.commutes, AlgEquiv.apply_symm_apply] using congrArg e hc⟩

/-- Dimension of a matrix space `Matrix (Fin m) (Fin n) A` over a field `K`. -/
protected theorem finrank_matrix_eq {A : Type v} [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (m n : ℕ) :
    Module.finrank K (Matrix (Fin m) (Fin n) A) = m * n * Module.finrank K A := by
  let e : Matrix (Fin m) (Fin n) A ≃ₗ[K] (Fin m → Fin n → A) :=
    ⟨⟨⟨fun M i j => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩, Matrix.of, fun _ => rfl, fun _ => rfl⟩
  rw [e.finrank_eq]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- Every nonzero vector in a finite-dimensional `K`-vector space admits a dual functional taking
value `1` at it. -/
private theorem exists_dual_functional {A : Type v} [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (x : A) (hx : x ≠ 0) :
    ∃ α : A →ₗ[K] K, α x = 1 := by
  set bas := Module.finBasis K A
  obtain ⟨i, hi⟩ : ∃ i, bas.repr x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (bas.repr.map_eq_zero_iff.mp (Finsupp.ext hall))
  exact ⟨(bas.repr x i)⁻¹ • bas.coord i, by simp [inv_mul_cancel₀ hi]⟩

/-- Any nonzero element of a simple ring generates `1` as a finite two-sided sum. -/
private theorem exists_twoSided_sum_eq_one {R : Type v} [Ring R] [IsSimpleRing R]
    {x : R} (hx : x ≠ 0) :
    ∃ (m : ℕ) (u v : Fin m → R), ∑ i : Fin m, u i * x * v i = 1 := by
  let I : Ideal R :=
    { carrier := {y : R | ∃ (m : ℕ) (u v : Fin m → R), ∑ i : Fin m, u i * x * v i = y}
      add_mem' := by
        rintro _ _ ⟨m₁, u₁, v₁, rfl⟩ ⟨m₂, u₂, v₂, rfl⟩
        exact ⟨m₁ + m₂, Fin.append u₁ u₂, Fin.append v₁ v₂, by
          simp [Fin.sum_univ_add]⟩
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp⟩
      smul_mem' := fun a y ⟨m, u, v, hy⟩ => ⟨m, fun i => a * u i, v, by
        simp only [smul_eq_mul, ← hy, Finset.mul_sum, mul_assoc]⟩ }
  have hI : I.IsTwoSided :=
    ⟨fun {y} a ⟨m, u, v, hy⟩ => ⟨m, u, fun i => v i * a, by
      simp only [← hy, Finset.sum_mul, mul_assoc]⟩⟩
  have hxI : x ∈ I := ⟨1, fun _ => 1, fun _ => 1, by simp⟩
  rcases (isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing R›).right I hI with hbot | htop
  · rw [hbot, Submodule.mem_bot] at hxI
    exact absurd hxI hx
  · exact show (1 : R) ∈ I from htop ▸ Submodule.mem_top

/-- Instance-free universe-`u` carrier isomorphic to `Fin d → K`, used to transport algebraic
structures into `Type u` without typeclass diamonds. -/
private structure SmallCarrier (K : Type u) (d : ℕ) : Type u where
  coords : Fin d → K

/-- Transfer a finite-dimensional division `K`-algebra across a `K`-linear equivalence into the
universe of `K`. -/
protected theorem transportDivAlg {D₀ : Type v}
    [DivisionRing D₀] [Algebra K D₀] [FiniteDimensional K D₀] :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra K D), Nonempty (D₀ ≃ₐ[K] D) := by
  let d := Module.finrank K D₀
  let e : D₀ ≃ₗ[K] (Fin d → K) := (Module.finBasis K D₀).equivFun
  let D : Type u := SmallCarrier K d
  let eEq : D ≃ D₀ :=
    { toFun := fun x => e.symm x.coords
      invFun := fun y => ⟨e y⟩
      left_inv := fun ⟨_⟩ => by simp
      right_inv := fun _ => by simp }
  let instDiv : DivisionRing D := eEq.divisionRing
  let eRing : D ≃+* D₀ := eEq.ringEquiv
  let instAlg : Algebra K D :=
    { smul := fun c x => eEq.symm (c • eEq x)
      algebraMap := eRing.symm.toRingHom.comp (algebraMap K D₀)
      commutes' := fun c x => eRing.injective <| by
        simp only [map_mul, RingHom.coe_comp, Function.comp_apply, RingEquiv.coe_toRingHom,
          RingEquiv.apply_symm_apply, Algebra.commutes]
      smul_def' := fun c x => eRing.injective <| by
        simp only [map_mul, RingHom.coe_comp, Function.comp_apply, RingEquiv.coe_toRingHom,
          RingEquiv.apply_symm_apply]
        have h : eEq (eEq.symm (c • eEq x)) = algebraMap K D₀ c * eEq x := by
          rw [Equiv.apply_symm_apply, Algebra.smul_def]
        exact h }
  exact ⟨D, instDiv, instAlg, ⟨AlgEquiv.ofCommutes eRing.symm fun _ => rfl⟩⟩

end SharedHelpers

/-! ### Wedderburn structure and uniqueness for central simple algebras -/

section Wedderburn

variable {K : Type u} [Field K]

/-- **Wedderburn's structure theorem for central simple algebras (1907):** every finite-dimensional
central simple `K`-algebra `A` is `K`-algebra isomorphic to `Matrix (Fin n) (Fin n) D` for some
`n ≥ 1` and some universe-`u` finite-dimensional central division `K`-algebra `D`. -/
theorem wedderburn_csa_structure {A : Type v} [Ring A] [Algebra K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra K D) (n : ℕ),
      1 ≤ n ∧ Algebra.IsCentral K D ∧ FiniteDimensional K D ∧
        Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) D) := by
  -- Apply Artin–Wedderburn and lower the resulting division ring into universe `u`.
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨n, hn, D₀, rest⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  obtain ⟨instD₀, instAlg₀, hD₀fd, ⟨e₀⟩⟩ := rest
  let _ : DivisionRing D₀ := instD₀
  let _ : Algebra K D₀ := instAlg₀
  have : FiniteDimensional K D₀ := hD₀fd
  obtain ⟨D, instD, instAlg, ⟨eD⟩⟩ := BrauerAndCentralSimple.transportDivAlg (K := K) (D₀ := D₀)
  let _ : DivisionRing D := instD
  let _ : Algebra K D := instAlg
  have hDfd : FiniteDimensional K D := Module.Finite.equiv eD.toLinearEquiv
  let e : A ≃ₐ[K] Matrix (Fin n) (Fin n) D := e₀.trans eD.mapMatrix
  have hMcent : Algebra.IsCentral K (Matrix (Fin n) (Fin n) D) := isCentral_of_algEquiv_poly e
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn.out
  -- Centrality of `M_n(D)` descends to `D` via scalar matrices.
  have hDcent : Algebra.IsCentral K D := ⟨fun z hz => by
    let i0 : Fin n := ⟨0, hn1⟩
    have hsc : Matrix.scalar (Fin n) z ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) D) := by
      rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
      exact ⟨z, hz, rfl⟩
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hMcent.out hsc)
    refine Algebra.mem_bot.mpr ⟨c, ?_⟩
    simpa only [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      Pi.algebraMap_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) D => M i0 i0) hc⟩
  exact ⟨D, instD, instAlg, n, hn1, hDcent, hDfd, ⟨e⟩⟩

section MatrixColumnAction

attribute [local instance] Matrix.Module.matrixModule

/-- Scalar multiplication by `K` on column vectors agrees with the diagonal `M_m(D)`-action. -/
protected theorem matrixCol_algebraMap_smul {D : Type v} [Ring D] [Algebra K D] {m : ℕ}
    (c : K) (v : Fin m → D) :
    (algebraMap K (Matrix (Fin m) (Fin m) D) c) • v = c • v := by
  ext r
  simp only [Matrix.algebraMap_eq_diagonal, Matrix.Module.smul_apply, Matrix.diagonal_apply,
    Pi.algebraMap_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Pi.smul_apply, Algebra.smul_def]

/-- Left multiplication by `M ∈ M_m(D)` on `Fin m → D` commutes with `K`-scalar multiplication. -/
private theorem matrixCol_smul_comm {D : Type v} [Ring D] [Algebra K D] {m : ℕ}
    (c : K) (M : Matrix (Fin m) (Fin m) D) (v : Fin m → D) :
    c • (M • v) = M • (c • v) := by
  ext r
  simp only [Pi.smul_apply, Matrix.Module.smul_apply, smul_eq_mul]
  simp only [Algebra.smul_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc (algebraMap K D c), Algebra.commutes c (M r k), mul_assoc]

/-- Canonical `K`-algebra structure on the `M_m(D)`-endomorphism ring of the column space
`Fin m → D`. -/
@[expose, implicit_reducible]
protected def matrixColEndAlgebra (K : Type u) (D : Type v) (m : ℕ) [Field K] [Ring D]
    [Algebra K D] :
    Algebra K (Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D)) where
  smul c f :=
    { toFun := fun v => c • f v
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun M x => by
        simpa only [RingHom.id_apply, map_smul] using matrixCol_smul_comm c M (f x) }
  algebraMap :=
    { toFun := fun c =>
        { toFun := fun v => c • v
          map_add' := fun x y => smul_add c x y
          map_smul' := fun M x => by
            simpa only [RingHom.id_apply] using matrixCol_smul_comm c M x }
      map_one' := LinearMap.ext fun v => one_smul K v
      map_mul' := fun c₁ c₂ => LinearMap.ext fun v => mul_smul c₁ c₂ v
      map_zero' := LinearMap.ext fun v => zero_smul K v
      map_add' := fun c₁ c₂ => LinearMap.ext fun v => add_smul c₁ c₂ v }
  commutes' c f := LinearMap.ext fun v => by
    have h : c • f v = f (c • v) := by
      rw [← BrauerAndCentralSimple.matrixCol_algebraMap_smul c v, map_smul,
        BrauerAndCentralSimple.matrixCol_algebraMap_smul c (f v)]
    exact h
  smul_def' _ _ := LinearMap.ext fun _ => rfl

end MatrixColumnAction

section MatrixColumnModule

variable {D : Type v} [DivisionRing D] {m : ℕ}

attribute [local instance] Matrix.Module.matrixModule

/-- The column space `Fin m → D` is a simple left `Matrix (Fin m) (Fin m) D`-module. -/
protected theorem matrixCol_isSimple (L : Submodule (Matrix (Fin m) (Fin m) D) (Fin m → D)) :
    L = ⊥ ∨ L = ⊤ := by
  by_cases h0 : ∀ v ∈ L, v = 0
  · exact Or.inl (eq_bot_iff.mpr h0)
  · right
    push Not at h0
    obtain ⟨v, hvL, hv0⟩ := h0
    obtain ⟨j, hvj⟩ : ∃ j : Fin m, v j ≠ 0 := Function.ne_iff.mp hv0
    refine eq_top_iff.mpr fun w _ => ?_
    let M : Matrix (Fin m) (Fin m) D := Matrix.of fun r c => if c = j then w r * (v j)⁻¹ else 0
    have hMv : M • v = w := by
      ext r
      simp [M, mul_assoc, inv_mul_cancel₀ hvj]
    exact hMv ▸ L.smul_mem M hvL

/-- The `M_m(D)`-endomorphism algebra of the column space `Fin m → D` is isomorphic to `Dᵐᵒᵖ`. -/
protected theorem matrixCol_end_algEquiv_mop [Algebra K D] (hm : 1 ≤ m) :
    haveI : Algebra K (Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D)) :=
      BrauerAndCentralSimple.matrixColEndAlgebra K D m
    Nonempty (Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D) ≃ₐ[K] Dᵐᵒᵖ) := by
  let : Algebra K (Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D)) :=
    BrauerAndCentralSimple.matrixColEndAlgebra K D m
  let i0 : Fin m := ⟨0, by omega⟩
  -- Every `M_m(D)`-endomorphism acts as right multiplication by `f (e_0)_0`.
  have hf_form (f : Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D))
      (v : Fin m → D) (r : Fin m) : f v r = v r * f (Pi.single i0 1) i0 := by
    let M : Matrix (Fin m) (Fin m) D := Matrix.of fun a b => if b = i0 then v a else 0
    have hM : M • (Pi.single i0 (1 : D) : Fin m → D) = v := by
      ext a
      simp [M, Pi.single_apply]
    have hfM := congrFun (hM ▸ map_smul f M (Pi.single i0 (1 : D) : Fin m → D)) r
    simpa [M] using hfM
  let toOp : Module.End (Matrix (Fin m) (Fin m) D) (Fin m → D) →ₐ[K] Dᵐᵒᵖ :=
    { toFun := fun f => MulOpposite.op (f (Pi.single i0 1) i0)
      map_one' := by simp
      map_mul' := fun f g => by
        rw [mul_apply_eq_comp, ← MulOpposite.op_mul, hf_form]
      map_zero' := rfl
      map_add' := fun f g => MulOpposite.op_add _ _
      commutes' := fun c => by
        have h : MulOpposite.op (c • (Pi.single i0 (1 : D) : Fin m → D) i0) =
            MulOpposite.op (algebraMap K D c) := by
          simp [Algebra.smul_def]
        exact h }
  refine ⟨AlgEquiv.ofBijective toOp ⟨fun f g h => ?_, fun d => ?_⟩⟩
  · have h0 : f (Pi.single i0 1) i0 = g (Pi.single i0 1) i0 := MulOpposite.op_injective h
    ext v r
    rw [hf_form f v r, hf_form g v r, h0]
  · refine ⟨{ toFun := fun v r => v r * MulOpposite.unop d
              map_add' := fun x y => funext fun r => add_mul (x r) (y r) _
              map_smul' := fun M x => by
                ext r
                simp only [RingHom.id_apply, Matrix.Module.smul_apply, smul_eq_mul,
                  Finset.sum_mul, mul_assoc] }, ?_⟩
    exact (by simp :
      MulOpposite.op ((Pi.single i0 (1 : D) : Fin m → D) i0 * MulOpposite.unop d) = d)

/-- Every nontrivial simple left `Matrix (Fin m) (Fin m) D`-module is isomorphic to the column
space `Fin m → D`. -/
protected theorem matrixCol_linearEquiv_of_simple {M : Type w} [AddCommGroup M]
    [Module (Matrix (Fin m) (Fin m) D) M] (hMnt : Nontrivial M)
    (hMsimp : ∀ L : Submodule (Matrix (Fin m) (Fin m) D) M, L = ⊥ ∨ L = ⊤) :
    Nonempty ((Fin m → D) ≃ₗ[Matrix (Fin m) (Fin m) D] M) := by
  obtain ⟨x, hx0⟩ := exists_ne (0 : M)
  obtain ⟨j, hj⟩ : ∃ j : Fin m, (Matrix.single j j (1 : D) : Matrix (Fin m) (Fin m) D) • x ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 : (1 : Matrix (Fin m) (Fin m) D) = ∑ j : Fin m, Matrix.single j j (1 : D) := by
      ext a b
      simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.single_apply, ite_and,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hx0 (by
      rw [← one_smul (Matrix (Fin m) (Fin m) D) x, h1, Finset.sum_smul]
      exact Finset.sum_eq_zero fun j _ => hall j)
  let ψ : (Fin m → D) →ₗ[Matrix (Fin m) (Fin m) D] M :=
    { toFun := fun v =>
        (Matrix.of fun r c => if c = j then v r else 0 : Matrix (Fin m) (Fin m) D) • x
      map_add' := fun v w => by
        rw [← add_smul]
        congr 1
        ext r c
        simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun A v => by
        simp only [RingHom.id_apply, ← mul_smul]
        congr 1
        ext r c
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.Module.smul_apply, smul_eq_mul]
        by_cases hcj : c = j <;> simp [hcj] }
  have hψ_ne : ψ ≠ 0 := fun h0 => hj <| by
    have hψj : ψ (Pi.single j 1) = 0 := congrArg (· (Pi.single j 1)) h0
    have heq : (Matrix.of fun r c => if c = j then (Pi.single j (1 : D) : Fin m → D) r else 0) =
        Matrix.single j j (1 : D) := by
      ext r c
      simp only [Matrix.of_apply, Matrix.single_apply, Pi.single_apply]
      by_cases hr : r = j <;> by_cases hc : c = j <;> simp [hr, hc, Ne.symm]
    simpa only [ψ, LinearMap.coe_mk, AddHom.coe_mk, heq] using hψj
  have hker : LinearMap.ker ψ = ⊥ :=
    (BrauerAndCentralSimple.matrixCol_isSimple (LinearMap.ker ψ)).resolve_right fun htop =>
      hψ_ne (LinearMap.ext fun v => LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
  have hran : LinearMap.range ψ = ⊤ :=
    (hMsimp (LinearMap.range ψ)).resolve_left fun hbot => hψ_ne <| LinearMap.ext fun v => by
      have hv : ψ v ∈ (⊥ : Submodule (Matrix (Fin m) (Fin m) D) M) :=
        hbot ▸ LinearMap.mem_range_self ψ v
      rw [Submodule.mem_bot] at hv
      exact hv
  exact ⟨LinearEquiv.ofBijective ψ ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩⟩

end MatrixColumnModule

/-- **Wedderburn uniqueness:** if `M_m(D₁) ≃ₐ[K] M_n(D₂)` for finite-dimensional division
`K`-algebras `D₁, D₂` and `m, n ≥ 1`, then `m = n` and `D₁ ≃ₐ[K] D₂`. -/
theorem wedderburn_matrix_divAlg_unique {D₁ : Type v} {D₂ : Type w}
    [DivisionRing D₁] [Algebra K D₁] [FiniteDimensional K D₁]
    [DivisionRing D₂] [Algebra K D₂] [FiniteDimensional K D₂]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hiso : Nonempty (Matrix (Fin m) (Fin m) D₁ ≃ₐ[K] Matrix (Fin n) (Fin n) D₂)) :
    m = n ∧ Nonempty (D₁ ≃ₐ[K] D₂) := by
  obtain ⟨φ⟩ := hiso
  let R₁ := Matrix (Fin m) (Fin m) D₁
  let R₂ := Matrix (Fin n) (Fin n) D₂
  let V₁ := Fin m → D₁
  let V₂ := Fin n → D₂
  let : Module R₁ V₁ := Matrix.Module.matrixModule
  let : Module R₂ V₂ := Matrix.Module.matrixModule
  let : Algebra K (Module.End R₁ V₁) := BrauerAndCentralSimple.matrixColEndAlgebra K D₁ m
  let : Algebra K (Module.End R₂ V₂) := BrauerAndCentralSimple.matrixColEndAlgebra K D₂ n
  obtain ⟨eEnd1⟩ := BrauerAndCentralSimple.matrixCol_end_algEquiv_mop (K := K) (D := D₁) hm
  obtain ⟨eEnd2⟩ := BrauerAndCentralSimple.matrixCol_end_algEquiv_mop (K := K) (D := D₂) hn
  -- Pull back `V₂` along `φ : R₁ ≃ₐ[K] R₂` to a simple left `R₁`-module.
  let : Module R₁ V₂ := Module.compHom V₂ φ.toRingHom
  have hsmul_symm (r : R₂) (y : V₂) : (φ.symm r) • y = r • y :=
    congrArg (· • y) (φ.apply_symm_apply r)
  have hV2_nt : Nontrivial V₂ :=
    ⟨⟨0, Pi.single ⟨0, by omega⟩ 1, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩).symm⟩⟩
  have hV2_pull_simp (L : Submodule R₁ V₂) : L = ⊥ ∨ L = ⊤ := by
    let L₂ : Submodule R₂ V₂ :=
      { carrier := L.carrier
        add_mem' := L.add_mem'
        zero_mem' := L.zero_mem'
        smul_mem' := fun r x hx => hsmul_symm r x ▸ L.smul_mem (φ.symm r) hx }
    rcases BrauerAndCentralSimple.matrixCol_isSimple L₂ with hbot | htop
    · exact Or.inl (SetLike.ext fun x => SetLike.ext_iff.mp hbot x)
    · exact Or.inr (SetLike.ext fun x => SetLike.ext_iff.mp htop x)
  obtain ⟨eV⟩ := BrauerAndCentralSimple.matrixCol_linearEquiv_of_simple hV2_nt hV2_pull_simp
  -- Transport `K`-linearly: `eV` is automatically `K`-linear since `c • v = algebraMap K R₁ c • v`.
  let eVK : V₁ ≃ₗ[K] V₂ :=
    { toFun := eV
      invFun := eV.symm
      left_inv := eV.left_inv
      right_inv := eV.right_inv
      map_add' := map_add eV
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        rw [← BrauerAndCentralSimple.matrixCol_algebraMap_smul c x, map_smul,
          show (algebraMap K R₁ c) • eV x = (φ (algebraMap K R₁ c)) • eV x from rfl,
          AlgEquiv.commutes, BrauerAndCentralSimple.matrixCol_algebraMap_smul] }
  -- Induce `D₁ᵐᵒᵖ ≃ₐ[K] D₂ᵐᵒᵖ`, hence `D₁ ≃ₐ[K] D₂`, and compare `finrank K`.
  let eEnd12 : Module.End R₁ V₁ ≃ₐ[K] Module.End R₂ V₂ :=
    { toFun := fun f =>
        { toFun := fun y => eV (f (eV.symm y))
          map_add' := fun x y => by simp
          map_smul' := fun r x => by
            simp only [RingHom.id_apply, ← hsmul_symm r, map_smul] }
      invFun := fun g =>
        { toFun := fun x => eV.symm (g (eV x))
          map_add' := fun x y => by simp
          map_smul' := fun r x => by
            simp only [RingHom.id_apply]
            have h1 : eV (r • x) = (φ r) • eV x := map_smul eV r x
            rw [h1, map_smul, show (φ r) • g (eV x) = r • g (eV x) from rfl, map_smul] }
      left_inv := fun _ => LinearMap.ext fun _ => by simp
      right_inv := fun _ => LinearMap.ext fun _ => by simp
      map_mul' := fun _ _ => LinearMap.ext fun _ => by simp
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp
      map_smul' := fun c f => LinearMap.ext fun y => map_smul eVK c (f (eVK.symm y)) }
  let eD : D₁ ≃ₐ[K] D₂ := AlgEquiv.op.symm ((eEnd1.symm.trans eEnd12).trans eEnd2)
  have hfinV := eVK.finrank_eq
  simp only [V₁, V₂, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, eD.toLinearEquiv.finrank_eq] at hfinV
  exact ⟨Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := K) (M := D₂)) hfinV, ⟨eD⟩⟩

end Wedderburn

/-! ### Azumaya–Bourbaki tensor products and field Azumaya equivalence -/

section TensorAndAzumaya

variable {K : Type u} [Field K]

/-- Linear-independence extraction in a tensor product: if `b : ι → B` is `K`-linearly independent
and `∑ i, a i ⊗ₜ b i = 0`, then every left coefficient `a i` vanishes. -/
private theorem tensorProduct_coeff_eq_zero_of_sum_eq_zero {A : Type v} {B : Type w} {ι : Type*}
    [Fintype ι] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B]
    {a : ι → A} {b : ι → B} (hb : LinearIndependent K b)
    (hsum : ∑ i : ι, a i ⊗ₜ[K] b i = 0) (i : ι) : a i = 0 := by
  by_contra hne
  obtain ⟨α, hα⟩ := exists_dual_functional (K := K) (a i) hne
  let ψ : TensorProduct K A B →ₗ[K] B := TensorProduct.lift (LinearMap.lsmul K B |>.comp α)
  have hlin : ∑ j : ι, α (a j) • b j = 0 := by
    simpa only [ψ, map_sum, map_zero, TensorProduct.lift.tmul, LinearMap.comp_apply,
      LinearMap.lsmul_apply] using congrArg ψ hsum
  exact one_ne_zero (hα ▸ Fintype.linearIndependent_iff.mp hb (fun j => α (a j)) hlin i)

/-- **Azumaya–Bourbaki tensor simplicity theorem:** tensoring a finite-dimensional central simple
`K`-algebra `A` with any finite-dimensional simple `K`-algebra `B` yields a simple ring (valid in
all characteristics, proved by minimal-length central-commutator reduction). -/
theorem isSimpleRing_tensorProduct {A : Type v} {B : Type w}
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A]
    [IsSimpleRing B] [FiniteDimensional K B] :
    IsSimpleRing (TensorProduct K A B) := by
  have : Nontrivial (TensorProduct K A B) :=
    Module.nontrivial_of_finrank_pos (R := K) <| by
      rw [Module.finrank_tensorProduct]
      exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, fun I hI => ?_⟩
  by_cases hI0 : ∀ x ∈ I, x = 0
  · exact Or.inl (eq_bot_iff.mpr hI0)
  · right
    push Not at hI0
    -- Choose a nonzero element of `I` of minimal tensor length `k' + 1`.
    classical
    have hex_len : ∃ k' : ℕ, ∃ (a : Fin (k' + 1) → A) (b : Fin (k' + 1) → B),
        LinearIndependent K b ∧ (∑ i, a i ⊗ₜ[K] b i) ≠ 0 ∧ (∑ i, a i ⊗ₜ[K] b i) ∈ I := by
      obtain ⟨x, hxI, hx0⟩ := hI0
      obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := K) (M := B)).ne'
      let bas := (Module.finBasis K B).reindex (finCongr hd')
      obtain ⟨a, ha⟩ := TensorProduct.eq_repr_basis_right bas x
      rw [Finsupp.sum_fintype a (fun i m => m ⊗ₜ[K] bas i)
        (fun _ => TensorProduct.zero_tmul _ _)] at ha
      exact ⟨d', a, bas, bas.linearIndependent, ha ▸ hx0, ha ▸ hxI⟩
    let k' := Nat.find hex_len
    obtain ⟨a, b, hb_ind, hsum_ne, hsum_mem⟩ := Nat.find_spec hex_len
    -- Any ideal element `∑ i, c i ⊗ₜ b i` with `c 0 = 0` must vanish by minimality of `k'`.
    have hdrop_zero (c : Fin (k' + 1) → A) (hc0 : c 0 = 0)
        (hcmem : (∑ i, c i ⊗ₜ[K] b i) ∈ I) : (∑ i, c i ⊗ₜ[K] b i) = 0 := by
      have hshort : ∑ i, c i ⊗ₜ[K] b i = ∑ j : Fin k', c j.succ ⊗ₜ[K] b j.succ := by
        rw [Fin.sum_univ_succ, hc0, TensorProduct.zero_tmul, zero_add]
      by_cases hk'0 : k' = 0
      · rw [hshort]
        exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
      · by_contra hcne
        obtain ⟨k'', hk''⟩ := Nat.exists_eq_succ_of_ne_zero hk'0
        let e : Fin (k'' + 1) ≃ Fin k' := finCongr hk''.symm
        have hshort' : ∑ j : Fin k', c j.succ ⊗ₜ[K] b j.succ =
            ∑ j : Fin (k'' + 1), c (e j).succ ⊗ₜ[K] b (e j).succ :=
          (Equiv.sum_comp e fun j => c j.succ ⊗ₜ[K] b j.succ).symm
        exact Nat.find_min hex_len (by omega : k'' < k')
          ⟨fun j => c (e j).succ, fun j => b (e j).succ,
            hb_ind.comp (Fin.succ ∘ e) ((Fin.succ_injective k').comp e.injective),
            hshort' ▸ hshort ▸ hcne, hshort' ▸ hshort ▸ hcmem⟩
    -- Normalize the leading `A`-coefficient to `1` via simplicity of `A`.
    obtain ⟨m, u, v, huv⟩ :=
      exists_twoSided_sum_eq_one (fun ha0 => hsum_ne (hdrop_zero a ha0 hsum_mem))
    let a' : Fin (k' + 1) → A := fun i => ∑ r : Fin m, u r * a i * v r
    let y : TensorProduct K A B := ∑ i, a' i ⊗ₜ[K] b i
    have hy_mem : y ∈ I := by
      have hy_eq : y = ∑ r : Fin m,
          ((u r ⊗ₜ[K] (1 : B)) * (∑ i, a i ⊗ₜ[K] b i) * (v r ⊗ₜ[K] (1 : B))) := by
        simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by simp only [a', TensorProduct.sum_tmul]
      rw [hy_eq]
      exact I.sum_mem fun r _ => hI.mul_mem_of_left _ (I.mul_mem_left _ hsum_mem)
    -- Commutators with `x ⊗ 1` drop the leading term, so minimality forces every `a' i` central.
    have ha'_cent (i : Fin (k' + 1)) : ∃ c : K, algebraMap K A c = a' i := by
      refine (BrauerAndCentralSimple.isCentral_iff_forall_comm.mp ‹Algebra.IsCentral K A›
        (a' i)).mp fun x => (sub_eq_zero.mp ?_).symm
      have hz_eq : (x ⊗ₜ[K] (1 : B)) * y - y * (x ⊗ₜ[K] (1 : B)) =
          ∑ j, (x * a' j - a' j * x) ⊗ₜ[K] b j := by
        simp only [y, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.sub_tmul]
      have hz0 : ∑ j, (x * a' j - a' j * x) ⊗ₜ[K] b j = 0 :=
        hdrop_zero (fun j => x * a' j - a' j * x) (by rw [show a' 0 = 1 from huv, mul_one, one_mul,
          sub_self]) (hz_eq ▸ I.sub_mem (I.mul_mem_left _ hy_mem) (hI.mul_mem_of_left _ hy_mem))
      exact tensorProduct_coeff_eq_zero_of_sum_eq_zero hb_ind hz0 i
    -- Collapse `y` to a nonzero pure tensor `1 ⊗ b'` and generate `1` via simplicity of `B`.
    choose c hc using ha'_cent
    let b' : B := ∑ i, c i • b i
    have hy_pure : y = (1 : A) ⊗ₜ[K] b' := by
      simp only [y, b', TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← hc i, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    have hc0 : c 0 = 1 :=
      (algebraMap K A).injective (by rw [hc 0, show a' 0 = 1 from huv, map_one])
    have hb'_ne : b' ≠ 0 := fun hb0 =>
      one_ne_zero (hc0 ▸ Fintype.linearIndependent_iff.mp hb_ind c hb0 0)
    obtain ⟨p, uB, vB, huvB⟩ := exists_twoSided_sum_eq_one hb'_ne
    have h1_mem : (1 : TensorProduct K A B) ∈ I := by
      have h1_eq : (1 : TensorProduct K A B) =
          ∑ r : Fin p, ((1 : A) ⊗ₜ[K] uB r) * y * ((1 : A) ⊗ₜ[K] vB r) := by
        simp only [hy_pure, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.tmul_sum,
          huvB, Algebra.TensorProduct.one_def]
      rw [h1_eq]
      exact I.sum_mem fun r _ => hI.mul_mem_of_left _ (I.mul_mem_left _ hy_mem)
    exact Ideal.eq_top_of_isUnit_mem I h1_mem isUnit_one

/-- **Closure of central algebras under `⊗_K`:** the tensor product of a finite-dimensional
nontrivial central `K`-algebra with any finite-dimensional central `K`-algebra is central over
`K`. -/
theorem isCentral_tensorProduct {A : Type v} {B : Type w}
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    [Nontrivial A] [Algebra.IsCentral K A] [FiniteDimensional K A]
    [Algebra.IsCentral K B] [FiniteDimensional K B] :
    Algebra.IsCentral K (TensorProduct K A B) := by
  refine BrauerAndCentralSimple.isCentral_iff_forall_comm.mpr fun z =>
    ⟨fun hz => ?_, fun ⟨c, hc⟩ x => hc ▸ Algebra.commutes c x⟩
  set basB := Module.finBasis K B
  obtain ⟨a, hz_eq⟩ := TensorProduct.eq_repr_basis_right basB z
  rw [Finsupp.sum_fintype a (fun i m => m ⊗ₜ[K] basB i)
    (fun _ => TensorProduct.zero_tmul _ _)] at hz_eq
  -- Commutation with `x ⊗ 1` forces every coefficient `a j` into the center `K` of `A`.
  have ha_cent (j : Fin (Module.finrank K B)) : ∃ c : K, algebraMap K A c = a j := by
    refine (BrauerAndCentralSimple.isCentral_iff_forall_comm.mp ‹Algebra.IsCentral K A› (a j)).mp
      fun x => sub_eq_zero.mp (tensorProduct_coeff_eq_zero_of_sum_eq_zero
        (a := fun i => a i * x - x * a i) basB.linearIndependent ?_ j)
    have h0 := sub_eq_zero.mpr (hz (x ⊗ₜ[K] (1 : B)))
    simpa only [← hz_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.sub_tmul] using h0
  choose c hc using ha_cent
  let b₀ : B := ∑ j, c j • basB j
  have hz_pure : z = (1 : A) ⊗ₜ[K] b₀ := by
    rw [← hz_eq, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← hc j, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  -- Commutation with `1 ⊗ y` then forces `b₀` into the center `K` of `B`.
  have hb₀_cent (y : B) : b₀ * y = y * b₀ := by
    obtain ⟨α, hα⟩ := exists_dual_functional (K := K) (1 : A) one_ne_zero
    let ψ : TensorProduct K A B →ₗ[K] B := TensorProduct.lift (LinearMap.lsmul K B |>.comp α)
    have hcomm := congrArg ψ (hz ((1 : A) ⊗ₜ[K] y))
    simpa only [hz_pure, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ψ,
      TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply, hα, one_smul] using
      hcomm
  obtain ⟨k, hk⟩ :=
    (BrauerAndCentralSimple.isCentral_iff_forall_comm.mp ‹Algebra.IsCentral K B› b₀).mp hb₀_cent
  exact ⟨k, by
    rw [hz_pure, ← hk, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]⟩

/-- **Azumaya–CSA Equivalence over a Field:** a `K`-algebra `A` over a field `K` is an Azumaya
algebra (`IsAzumaya K A`, i.e. finitely generated faithful with canonical enveloping isomorphism
`AlgHom.mulLeftRight K A : A ⊗_K Aᵐᵒᵖ ≃ₐ[K] Module.End K A`) if and only if `A` is a
finite-dimensional central simple `K`-algebra. -/
theorem isAzumaya_iff_isCentralSimple {A : Type v} [Ring A] [Algebra K A] :
    IsAzumaya K A ↔ IsSimpleRing A ∧ Algebra.IsCentral K A ∧ FiniteDimensional K A := by
  constructor
  · intro hAz
    have hfd : FiniteDimensional K A := hAz.toFinite
    have hcent : Algebra.IsCentral K A := Algebra.IsCentral.instIsAzumaya
    have hnt : Nontrivial A := (FaithfulSMul.algebraMap_injective K A).nontrivial
    -- Surjectivity of `mulLeftRight` yields a two-sided combination sending any `x ≠ 0` to `1`.
    refine ⟨isSimpleRing_iff_isTwoSided_imp.mpr ⟨hnt, fun I hI => ?_⟩, hcent, hfd⟩
    by_cases hI0 : ∀ x ∈ I, x = 0
    · exact Or.inl (eq_bot_iff.mpr hI0)
    · right
      push Not at hI0
      obtain ⟨x, hxI, hx0⟩ := hI0
      obtain ⟨α, hα⟩ := exists_dual_functional (K := K) x hx0
      obtain ⟨t, ht⟩ := hAz.bij.right (α.smulRight (1 : A))
      have hmem_act (s : TensorProduct K A Aᵐᵒᵖ) : AlgHom.mulLeftRight K A s x ∈ I := by
        induction s using TensorProduct.inductionOn with
        | tmul a b =>
          rw [AlgHom.mulLeftRight_apply]
          exact hI.mul_mem_of_left _ (I.mul_mem_left _ hxI)
        | add s₁ s₂ h₁ h₂ =>
          rw [map_add, LinearMap.add_apply]
          exact I.add_mem h₁ h₂
      have h1I : (1 : A) ∈ I := by
        simpa only [ht, LinearMap.smulRight_apply, hα, one_smul] using hmem_act t
      exact Ideal.eq_top_of_isUnit_mem I h1I isUnit_one
  · rintro ⟨hsimp, hcent, hfd⟩
    have : IsSimpleRing (TensorProduct K A Aᵐᵒᵖ) := isSimpleRing_tensorProduct
    have : Nontrivial (Module.End K A) :=
      ⟨⟨0, 1, fun h => zero_ne_one (α := A) (congrArg (· (1 : A)) h)⟩⟩
    have hinj : Function.Injective (AlgHom.mulLeftRight K A) :=
      (AlgHom.mulLeftRight K A).toRingHom.injective
    have hdim : Module.finrank K (TensorProduct K A Aᵐᵒᵖ) = Module.finrank K (Module.End K A) := by
      rw [Module.finrank_tensorProduct,
        (MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).finrank_eq.symm, Module.finrank_linearMap]
    exact
      { bij := ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (AlgHom.mulLeftRight K A).toLinearMap) hdim).mp hinj⟩ }

end TensorAndAzumaya

end Cslib.Algebra.BrauerAndCentralSimple
