/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.CentralSimpleAlgebrasBrauerGroupAndFrobeniusDivAlg
import CslibFrontier.Foundations.FieldTheory.HilbertNullstellensatzAxGrothendieckAndArtinSchreier
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# Checked Clients and Axiom Audit for `CentralSimpleAlgebrasBrauerGroupAndFrobeniusDivAlg`

Exercises `CslibFrontier.Foundations.Algebra.CentralSimpleAlgebrasBrauerGroupAndFrobeniusDivAlg` as
an ordinary `module` client (plain `import` only, zero `Real`, zero `Complex`, zero `sorry`, zero
`native_decide`) with 100% binder-free, full-conjunct, genuinely nontrivial witnesses:

1. **Central simple algebras, Wedderburn, Azumaya, Double Centralizer, & maximal subfield
   splitting:** concrete witnesses over `ℚ` with Hamilton's quaternions `ℍ[ℚ]`, the nontrivial
   proper `2`-dimensional subalgebra `ℚ(i) ⊂ ℍ[ℚ]` in `csa_double_centralizer`, `ℍ[ℚ]` (not
   commutative `ℚ`) in `csa_exists_maximal_subfield_eq_degree` and `csa_divAlg_split_of_subfield`,
   matrix-uniqueness separating both `M_1(ℚ) ≇ M_2(ℚ)` and `M_1(ℚ) ≇ M_1(ℍ[ℚ])`, and bidirectional
   `isAzumaya_iff_isCentralSimple` with concrete evaluation of `AlgHom.mulLeftRight ℚ ℍ[ℚ]`.
2. **Abelian group structure on Mathlib's `BrauerGroup ℚ`:** full-conjunct
   `brauerGroup_ops_and_eq_one_iff`, split vs nonsplit Brauer equivalence witnesses
   (`IsBrauerEquivalent ⟨ℍ[ℚ, 1, 1]⟩ ⟨ℚ⟩` vs `¬ IsBrauerEquivalent ⟨ℍ[ℚ]⟩ ⟨ℚ⟩`).
3. **Generalized quaternions `ℍ[K, a, b]` & Albert's (1932) 6-variable biquaternion criterion:**
   full-conjunct norm/CSA witness with concrete norm evaluation (`30 * 30 = 900`), char-`2`
   counterexample over `ZMod 2`, full 3-way dichotomy on both division `ℍ[ℚ]` and split
   `ℍ[ℚ, 1, 1]`, `2`-torsion and Hilbert-symbol bilinearity, Hamilton `ℍ[ℚ]` nontriviality, and
   Albert's isotropic witness proving `¬ IsDivisionRingProp (ℍ[ℚ] ⊗[ℚ] ℍ[ℚ])`.
4. **Trivial Brauer groups and real-closed generalization of Frobenius's (1878) classification:**
   concrete `ZMod 5` and `AlgebraicClosure ℚ` Brauer-triviality witnesses,
   `QuadraticAlgebra ℚ (-1) 0` arithmetic + `¬ IsRealClosed ℚ`, and a binder-free concrete
   real-closed field witness via `artin_schreier_exists_realClosure` on `ℚ` exercising all
   conjuncts of `frobenius_real_closed_div_alg_classification`, `brauerGroupRealClosedMulEquiv`,
   and `brauerGroupRealClosedMulEquiv_apply`.
5. **Reduced-axiom `#guard_msgs #print axioms` guards** on constructive declarations in
   `Cslib.Algebra.BrauerAndCentralSimple`.
-/

-- Regression and axiom test driver; exports no reusable API.
set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Algebra.CentralSimpleAlgebrasBrauerGroupAndFrobeniusDivAlg

open Cslib.Algebra.BrauerAndCentralSimple
open scoped TensorProduct Quaternion

/-! ### 1. Central simple algebras, Wedderburn, Azumaya, and Double Centralizer -/

/-- Full-conjunct `csa_finrank_eq_sq` and `wedderburn_csa_structure` on noncommutative `ℍ[ℚ]`. -/
example :
    1 ≤ csaDegree ℚ ℍ[ℚ] ∧
      Module.finrank ℚ ℍ[ℚ] = csaDegree ℚ ℍ[ℚ] ^ 2 ∧
      csaDegree ℚ ℍ[ℚ] = 2 ∧
      ∃ (D : Type) (instD : DivisionRing D) (instAlg : Algebra ℚ D) (n : ℕ),
        let _ : DivisionRing D := instD
        let _ : Algebra ℚ D := instAlg
        1 ≤ n ∧ Algebra.IsCentral ℚ D ∧ FiniteDimensional ℚ D ∧
          Nonempty (ℍ[ℚ] ≃ₐ[ℚ] Matrix (Fin n) (Fin n) D) := by
  let _ : IsSimpleRing ℍ[ℚ] := hamiltonRatQuat_brauer_ne_one.left
  let _ : Algebra.IsCentral ℚ ℍ[ℚ] := hamiltonRatQuat_brauer_ne_one.right.left
  have hsq := csa_finrank_eq_sq (K := ℚ) (A := ℍ[ℚ])
  have hdeg : csaDegree ℚ ℍ[ℚ] = 2 := by
    rw [csaDegree, QuaternionAlgebra.finrank_eq_four]
    exact Nat.sqrt_eq 2
  exact ⟨hsq.left, hsq.right, hdeg, wedderburn_csa_structure (K := ℚ) (A := ℍ[ℚ])⟩

/-- Nontrivial `wedderburn_matrix_divAlg_unique`: separates BOTH matrix sizes (`M_1(ℚ) ≇ M_2(ℚ)`)
and division algebras (`M_1(ℚ) ≇ M_1(ℍ[ℚ])`). -/
example :
    ¬ Nonempty (Matrix (Fin 1) (Fin 1) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ Nonempty (Matrix (Fin 1) (Fin 1) ℚ ≃ₐ[ℚ] Matrix (Fin 1) (Fin 1) ℍ[ℚ]) := by
  refine ⟨fun hiso => ?_, fun hiso => ?_⟩
  · have h := wedderburn_matrix_divAlg_unique (K := ℚ) (D₁ := ℚ) (D₂ := ℚ)
      (m := 1) (n := 2) (by decide) (by decide) hiso
    omega
  · obtain ⟨_, ⟨e⟩⟩ := wedderburn_matrix_divAlg_unique (K := ℚ) (D₁ := ℚ) (D₂ := ℍ[ℚ])
      (m := 1) (n := 1) (by decide) (by decide) hiso
    have hfin := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_self, QuaternionAlgebra.finrank_eq_four] at hfin
    omega

/-- Bidirectional `isAzumaya_iff_isCentralSimple` on `ℍ[ℚ]` together with concrete evaluation of
Mathlib's `AlgHom.mulLeftRight ℚ ℍ[ℚ]` at `i ⊗ₜ op j` on `1 + 2i + 3j + 4k` giving
`4 - 3i - 2j + k`. -/
example :
    IsAzumaya ℚ ℍ[ℚ] ∧
      (IsSimpleRing ℍ[ℚ] ∧ Algebra.IsCentral ℚ ℍ[ℚ] ∧ FiniteDimensional ℚ ℍ[ℚ]) ∧
      AlgHom.mulLeftRight ℚ ℍ[ℚ]
        ((⟨0, 1, 0, 0⟩ : ℍ[ℚ]) ⊗ₜ[ℚ] MulOpposite.op (⟨0, 0, 1, 0⟩ : ℍ[ℚ]))
        (⟨1, 2, 3, 4⟩ : ℍ[ℚ]) = ⟨4, -3, -2, 1⟩ := by
  have hcsa : IsSimpleRing ℍ[ℚ] ∧ Algebra.IsCentral ℚ ℍ[ℚ] ∧ FiniteDimensional ℚ ℍ[ℚ] :=
    ⟨hamiltonRatQuat_brauer_ne_one.left, hamiltonRatQuat_brauer_ne_one.right.left, inferInstance⟩
  have hAz : IsAzumaya ℚ ℍ[ℚ] := isAzumaya_iff_isCentralSimple.mpr hcsa
  have hback := isAzumaya_iff_isCentralSimple.mp hAz
  refine ⟨hAz, hback, ?_⟩
  rw [AlgHom.mulLeftRight_apply, MulOpposite.unop_op]
  ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> norm_num

/-- Concrete `isSimpleRing_tensorProduct` and `isCentral_tensorProduct` on `ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]`. -/
example :
    IsSimpleRing (TensorProduct ℚ ℍ[ℚ] ℍ[ℚ]) ∧
      Algebra.IsCentral ℚ (TensorProduct ℚ ℍ[ℚ] ℍ[ℚ]) := by
  let _ : IsSimpleRing ℍ[ℚ] := hamiltonRatQuat_brauer_ne_one.left
  let _ : Algebra.IsCentral ℚ ℍ[ℚ] := hamiltonRatQuat_brauer_ne_one.right.left
  exact ⟨isSimpleRing_tensorProduct, isCentral_tensorProduct⟩

/-- Nontrivial `csa_double_centralizer` on `A = ℍ[ℚ]` with the proper `2`-dimensional subalgebra
`B = ℚ(i)` (NOT trivial `⊥`!): `C_H(B)` is simple, `finrank ℚ B = 2`,
`finrank ℚ B * finrank ℚ C_H(B) = 4`, and `C_H(C_H(B)) = B`. -/
example :
    let ι : QuadraticAlgebra ℚ (-1) 0 →ₐ[ℚ] ℍ[ℚ] :=
      { toFun := fun z => ⟨z.re, z.im, 0, 0⟩
        map_one' := rfl
        map_mul' := fun x y => by
          ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
        map_zero' := rfl
        map_add' := fun _ _ => QuaternionAlgebra.ext rfl rfl (add_zero 0).symm (add_zero 0).symm
        commutes' := fun _ => by
          rw [QuadraticAlgebra.algebraMap_eq, QuaternionAlgebra.algebraMap_eq]; rfl }
    let B : Subalgebra ℚ ℍ[ℚ] := ι.range
    Module.finrank ℚ B = 2 ∧
      IsSimpleRing (Subalgebra.centralizer ℚ (B : Set ℍ[ℚ])) ∧
      Module.finrank ℚ B * Module.finrank ℚ (Subalgebra.centralizer ℚ (B : Set ℍ[ℚ])) =
        Module.finrank ℚ ℍ[ℚ] ∧
      Subalgebra.centralizer ℚ
          ((Subalgebra.centralizer ℚ (B : Set ℍ[ℚ]) : Subalgebra ℚ ℍ[ℚ]) : Set ℍ[ℚ]) = B := by
  intro ι B
  let _ : IsSimpleRing ℍ[ℚ] := hamiltonRatQuat_brauer_ne_one.left
  let _ : Algebra.IsCentral ℚ ℍ[ℚ] := hamiltonRatQuat_brauer_ne_one.right.left
  have hι_inj : Function.Injective ι := ι.toRingHom.injective
  let eB : QuadraticAlgebra ℚ (-1) 0 ≃ₐ[ℚ] B := AlgEquiv.ofInjective ι hι_inj
  have hfinB : Module.finrank ℚ B = 2 := by
    rw [← eB.toLinearEquiv.finrank_eq, QuadraticAlgebra.finrank_eq_two]
  have hB_simp : IsSimpleRing B :=
    IsSimpleRing.of_ringEquiv eB.toRingEquiv inferInstance
  exact ⟨hfinB, csa_double_centralizer (K := ℚ) (A := ℍ[ℚ]) B⟩

/-- Full-conjunct `csa_exists_maximal_subfield_eq_degree` and `csa_divAlg_split_of_subfield` on
noncommutative `ℍ[ℚ]`: `QuadraticAlgebra ℚ (-1) 0` embeds with degree `2 = csaDegree ℚ ℍ[ℚ]`
and splits `QuadraticAlgebra ℚ (-1) 0 ⊗[ℚ] ℍ[ℚ] ≃ₐ M_2(QuadraticAlgebra ℚ (-1) 0)`. -/
example :
    ((∀ B : Subalgebra ℚ ℍ[ℚ], (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) →
      (∀ M : Subalgebra ℚ ℍ[ℚ], (∀ x ∈ M, ∀ y ∈ M, x * y = y * x) → B ≤ M → M = B) →
      Subalgebra.centralizer ℚ (B : Set ℍ[ℚ]) = B ∧ Module.finrank ℚ B = csaDegree ℚ ℍ[ℚ]) ∧
    ∃ (L : Type) (instF : Field L) (instAlg : Algebra ℚ L),
      let _ : Field L := instF
      let _ : Algebra ℚ L := instAlg
      Nonempty (L →ₐ[ℚ] ℍ[ℚ]) ∧ Module.finrank ℚ L = csaDegree ℚ ℍ[ℚ]) ∧
    Nonempty (TensorProduct ℚ (QuadraticAlgebra ℚ (-1) 0) ℍ[ℚ] ≃ₐ[QuadraticAlgebra ℚ (-1) 0]
      Matrix (Fin (csaDegree ℚ ℍ[ℚ])) (Fin (csaDegree ℚ ℍ[ℚ])) (QuadraticAlgebra ℚ (-1) 0)) := by
  let _ : Algebra.IsCentral ℚ ℍ[ℚ] := hamiltonRatQuat_brauer_ne_one.right.left
  let ι : QuadraticAlgebra ℚ (-1) 0 →ₐ[ℚ] ℍ[ℚ] :=
    { toFun := fun z => ⟨z.re, z.im, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by
        ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
          QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
      map_zero' := rfl
      map_add' := fun _ _ => QuaternionAlgebra.ext rfl rfl (add_zero 0).symm (add_zero 0).symm
      commutes' := fun _ => by
        rw [QuadraticAlgebra.algebraMap_eq, QuaternionAlgebra.algebraMap_eq]; rfl }
  have hdeg : Module.finrank ℚ (QuadraticAlgebra ℚ (-1) 0) = csaDegree ℚ ℍ[ℚ] := by
    rw [QuadraticAlgebra.finrank_eq_two, csaDegree, QuaternionAlgebra.finrank_eq_four]
    exact (Nat.sqrt_eq 2).symm
  exact ⟨csa_exists_maximal_subfield_eq_degree (K := ℚ) (D := ℍ[ℚ]),
    csa_divAlg_split_of_subfield (K := ℚ) (D := ℍ[ℚ]) ι hdeg⟩

/-! ### 2. Abelian group structure on Mathlib's `BrauerGroup K` -/

/-- Full-conjunct `brauerGroup_ops_and_eq_one_iff` on `ℍ[ℚ]` and split `ℍ[ℚ, 1, 1]`, plus
`IsBrauerEquivalent` separation in Mathlib's `BrauerGroup ℚ`. -/
example :
    let _ : IsSimpleRing ℍ[ℚ] := hamiltonRatQuat_brauer_ne_one.left
    let _ : Algebra.IsCentral ℚ ℍ[ℚ] := hamiltonRatQuat_brauer_ne_one.right.left
    let _ : IsSimpleRing ℍ[ℚ, (1 : ℚ), (1 : ℚ)] :=
      (quaternionAlgebra_csa_and_norm_mul (K := ℚ) (a := 1) (b := 1)
        (by norm_num) (by norm_num) (by norm_num)).left
    let _ : Algebra.IsCentral ℚ ℍ[ℚ, (1 : ℚ), (1 : ℚ)] :=
      (quaternionAlgebra_csa_and_norm_mul (K := ℚ) (a := 1) (b := 1)
        (by norm_num) (by norm_num) (by norm_num)).right.left
    (brauerClass ℚ ℚ = 1 ∧
      (let _ : IsSimpleRing (TensorProduct ℚ ℍ[ℚ] ℍ[ℚ]) := isSimpleRing_tensorProduct
       let _ : Algebra.IsCentral ℚ (TensorProduct ℚ ℍ[ℚ] ℍ[ℚ]) := isCentral_tensorProduct
       brauerClass ℚ ℍ[ℚ] * brauerClass ℚ ℍ[ℚ] = brauerClass ℚ (TensorProduct ℚ ℍ[ℚ] ℍ[ℚ])) ∧
      (let _ : FiniteDimensional ℚ ℍ[ℚ]ᵐᵒᵖ :=
         Module.Finite.equiv (MulOpposite.opLinearEquiv ℚ : ℍ[ℚ] ≃ₗ[ℚ] ℍ[ℚ]ᵐᵒᵖ)
       (brauerClass ℚ ℍ[ℚ])⁻¹ = brauerClass ℚ ℍ[ℚ]ᵐᵒᵖ) ∧
      (brauerClass ℚ ℍ[ℚ] = 1 ↔
        ∃ n : ℕ, 1 ≤ n ∧ Nonempty (ℍ[ℚ] ≃ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ))) ∧
    brauerClass ℚ ℍ[ℚ, (1 : ℚ), (1 : ℚ)] = 1 ∧
    IsBrauerEquivalent (⟨AlgCat.of ℚ ℍ[ℚ, (1 : ℚ), (1 : ℚ)]⟩ : CSA.{0, 0} ℚ) ⟨AlgCat.of ℚ ℚ⟩ ∧
    ¬ IsBrauerEquivalent (⟨AlgCat.of ℚ ℍ[ℚ]⟩ : CSA.{0, 0} ℚ) ⟨AlgCat.of ℚ ℚ⟩ := by
  let _ : IsSimpleRing ℍ[ℚ] := hamiltonRatQuat_brauer_ne_one.left
  let _ : Algebra.IsCentral ℚ ℍ[ℚ] := hamiltonRatQuat_brauer_ne_one.right.left
  let _ : IsSimpleRing ℍ[ℚ, (1 : ℚ), (1 : ℚ)] :=
    (quaternionAlgebra_csa_and_norm_mul (K := ℚ) (a := 1) (b := 1)
      (by norm_num) (by norm_num) (by norm_num)).left
  let _ : Algebra.IsCentral ℚ ℍ[ℚ, (1 : ℚ), (1 : ℚ)] :=
    (quaternionAlgebra_csa_and_norm_mul (K := ℚ) (a := 1) (b := 1)
      (by norm_num) (by norm_num) (by norm_num)).right.left
  have hops := brauerGroup_ops_and_eq_one_iff (K := ℚ) ℍ[ℚ] ℍ[ℚ]
  have hS_split : Nonempty (ℍ[ℚ, (1 : ℚ), (1 : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
    have hdich := quaternionAlgebra_four_way_dichotomy (K := ℚ) (a := 1) (b := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have hnotdiv : ¬ IsDivisionRingProp ℍ[ℚ, (1 : ℚ), (1 : ℚ)] := fun hdiv =>
      hdich.right.left.mp hdiv 1 0 (by norm_num)
    by_contra hns
    exact hnotdiv (hdich.right.right.mpr hns)
  have hS_one : brauerClass ℚ ℍ[ℚ, (1 : ℚ), (1 : ℚ)] = 1 :=
    (brauerGroup_ops_and_eq_one_iff (K := ℚ) ℍ[ℚ, (1 : ℚ), (1 : ℚ)] ℚ).right.right.right.mpr
      ⟨2, by decide, hS_split⟩
  have hS_br : IsBrauerEquivalent (⟨AlgCat.of ℚ ℍ[ℚ, (1 : ℚ), (1 : ℚ)]⟩ : CSA.{0, 0} ℚ)
      ⟨AlgCat.of ℚ ℚ⟩ :=
    Quotient.exact (hS_one.trans hops.left.symm)
  have hH_ne : ¬ IsBrauerEquivalent (⟨AlgCat.of ℚ ℍ[ℚ]⟩ : CSA.{0, 0} ℚ) ⟨AlgCat.of ℚ ℚ⟩ :=
    fun hbr => hamiltonRatQuat_brauer_ne_one.right.right inferInstance inferInstance
      ((Quotient.sound hbr).trans hops.left)
  exact ⟨hops, hS_one, hS_br, hH_ne⟩

/-! ### 3. Generalized quaternion algebras `ℍ[K, a, b]` and Albert's (1932) criterion -/

/-- Full-conjunct `quaternionAlgebra_csa_and_norm_mul` on `ℍ[ℚ]` with concrete reduced-norm
arithmetic: `N(1 + 2i + 3j + 4k) = 30`, `N(2 - i + 5k) = 30`, `N(x * y) = 900`. -/
example :
    let x : ℍ[ℚ] := ⟨1, 2, 3, 4⟩
    let y : ℍ[ℚ] := ⟨2, -1, 0, 5⟩
    (IsSimpleRing ℍ[ℚ] ∧ Algebra.IsCentral ℚ ℍ[ℚ] ∧
      ∀ u v : ℍ[ℚ], ((u * v) * star (u * v)).re = (u * star u).re * (v * star v).re) ∧
      (x * star x).re = 30 ∧
      (y * star y).re = 30 ∧
      ((x * y) * star (x * y)).re = 900 := by
  intro x y
  have hcsa := quaternionAlgebra_csa_and_norm_mul (K := ℚ) (a := -1) (b := -1)
    (by norm_num) (by norm_num) (by norm_num)
  have hnx : (x * star x).re = 30 := by
    simp only [x, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
    norm_num
  have hny : (y * star y).re = 30 := by
    simp only [y, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
    norm_num
  refine ⟨hcsa, hnx, hny, ?_⟩
  rw [hcsa.right.right x y, hnx, hny]
  norm_num

/-- Full-conjunct `quaternionAlgebra_char_two_comm`: over `ZMod 2`, `ℍ[ZMod 2, 1, 1]` is
commutative and not central. -/
example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (∀ x y : ℍ[ZMod 2, (1 : ZMod 2), (1 : ZMod 2)], x * y = y * x) ∧
      ¬ Algebra.IsCentral (ZMod 2) ℍ[ZMod 2, (1 : ZMod 2), (1 : ZMod 2)] :=
  quaternionAlgebra_char_two_comm

/-- Full-conjunct `hamiltonRatQuat_brauer_ne_one` and ALL THREE `↔` conjuncts of
`quaternionAlgebra_four_way_dichotomy` exercised on both division `ℍ[ℚ]` and split `ℍ[ℚ, 1, 1]`. -/
example :
    (IsSimpleRing ℍ[ℚ] ∧ Algebra.IsCentral ℚ ℍ[ℚ] ∧
      ∀ (_ : IsSimpleRing ℍ[ℚ]) (_ : Algebra.IsCentral ℚ ℍ[ℚ]), brauerClass ℚ ℍ[ℚ] ≠ 1) ∧
    (∀ x : ℍ[ℚ], (x * star x).re = 0 → x = 0) ∧
    (∀ u v : ℚ, u ^ 2 - (-1 : ℚ) * v ^ 2 ≠ -1) ∧
    ¬ Nonempty (ℍ[ℚ] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ∧
    (∃ x : ℍ[ℚ, (1 : ℚ), (1 : ℚ)], (x * star x).re = 0 ∧ x ≠ 0) ∧
    ¬ IsDivisionRingProp ℍ[ℚ, (1 : ℚ), (1 : ℚ)] ∧
    Nonempty (ℍ[ℚ, (1 : ℚ), (1 : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  have hHam := hamiltonRatQuat_brauer_ne_one
  have hHdiv : IsDivisionRingProp ℍ[ℚ] := ⟨inferInstance, fun x hx => isUnit_iff_ne_zero.mpr hx⟩
  have hdH := quaternionAlgebra_four_way_dichotomy (K := ℚ) (a := -1) (b := -1)
    (by norm_num) (by norm_num) (by norm_num)
  have hdS := quaternionAlgebra_four_way_dichotomy (K := ℚ) (a := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hSnotdiv : ¬ IsDivisionRingProp ℍ[ℚ, (1 : ℚ), (1 : ℚ)] := fun h =>
    hdS.right.left.mp h 1 0 (by norm_num)
  have hSiso : ∃ x : ℍ[ℚ, (1 : ℚ), (1 : ℚ)], (x * star x).re = 0 ∧ x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hSnotdiv (hdS.left.mpr hall)
  have hSmat : Nonempty (ℍ[ℚ, (1 : ℚ), (1 : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
    by_contra h
    exact hSnotdiv (hdS.right.right.mpr h)
  exact ⟨hHam, hdH.left.mp hHdiv, hdH.right.left.mp hHdiv, hdH.right.right.mp hHdiv,
    hSiso, hSnotdiv, hSmat⟩

/-- Full-conjunct `quaternionAlgebra_brauer_two_torsion_and_bilinear` at `a = 2, b₁ = -1, b₂ = 3`
over `ℚ`. -/
example :
    let h2 : (2 : ℚ) ≠ 0 := by norm_num
    let ha : (2 : ℚ) ≠ 0 := by norm_num
    let hb1 : (-1 : ℚ) ≠ 0 := by norm_num
    let hb2 : (3 : ℚ) ≠ 0 := by norm_num
    let _ : IsSimpleRing ℍ[ℚ, (2 : ℚ), (-1 : ℚ)] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha hb1).left
    let _ : Algebra.IsCentral ℚ ℍ[ℚ, (2 : ℚ), (-1 : ℚ)] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha hb1).right.left
    let _ : IsSimpleRing ℍ[ℚ, (2 : ℚ), (3 : ℚ)] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha hb2).left
    let _ : Algebra.IsCentral ℚ ℍ[ℚ, (2 : ℚ), (3 : ℚ)] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha hb2).right.left
    let _ : IsSimpleRing ℍ[ℚ, (-1 : ℚ), (2 : ℚ)] :=
      (quaternionAlgebra_csa_and_norm_mul h2 hb1 ha).left
    let _ : Algebra.IsCentral ℚ ℍ[ℚ, (-1 : ℚ), (2 : ℚ)] :=
      (quaternionAlgebra_csa_and_norm_mul h2 hb1 ha).right.left
    let _ : IsSimpleRing ℍ[ℚ, (2 : ℚ), ((-1 : ℚ) * 3)] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha (mul_ne_zero hb1 hb2)).left
    let _ : Algebra.IsCentral ℚ ℍ[ℚ, (2 : ℚ), ((-1 : ℚ) * 3)] :=
      (quaternionAlgebra_csa_and_norm_mul h2 ha (mul_ne_zero hb1 hb2)).right.left
    brauerClass ℚ ℍ[ℚ, (2 : ℚ), (-1 : ℚ)] ^ 2 = 1 ∧
      brauerClass ℚ ℍ[ℚ, (2 : ℚ), (-1 : ℚ)] = brauerClass ℚ ℍ[ℚ, (-1 : ℚ), (2 : ℚ)] ∧
      brauerClass ℚ ℍ[ℚ, (2 : ℚ), ((-1 : ℚ) * 3)] =
        brauerClass ℚ ℍ[ℚ, (2 : ℚ), (-1 : ℚ)] * brauerClass ℚ ℍ[ℚ, (2 : ℚ), (3 : ℚ)] :=
  quaternionAlgebra_brauer_two_torsion_and_bilinear
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete `albertBiquatForm` and full `albert_biquaternion_division_iff`:
`ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]` is NOT a division ring, witnessed by the explicit nonzero isotropic vector
`![1, 0, 0, 1, 0, 0]`. -/
example :
    albertBiquatForm (-1 : ℚ) (-1) (-1) (-1) ![1, 0, 0, 1, 0, 0] = 0 ∧
      ¬ IsDivisionRingProp (TensorProduct ℚ ℍ[ℚ] ℍ[ℚ]) := by
  have halb := albert_biquaternion_division_iff (K := ℚ) (a := -1) (b := -1) (c := -1) (d := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu0 : albertBiquatForm (-1 : ℚ) (-1) (-1) (-1) ![1, 0, 0, 1, 0, 0] = 0 := by
    unfold albertBiquatForm
    norm_num
  have hnotdiv : ¬ IsDivisionRingProp (TensorProduct ℚ ℍ[ℚ] ℍ[ℚ]) := fun hdiv => by
    have hvec := halb.mp hdiv ![1, 0, 0, 1, 0, 0] hu0
    have h10 : (1 : ℚ) = 0 := congrFun hvec 0
    norm_num at h10
  exact ⟨hu0, hnotdiv⟩

/-! ### 4. Trivial Brauer groups and Frobenius (1878) -/

/-- Concrete `instSubsingletonBrauerGroupOfFinite` over `ZMod 5`:
`ℍ[ZMod 5, 2, 3]` has trivial Brauer class `1`. -/
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : IsSimpleRing ℍ[ZMod 5, (2 : ZMod 5), (3 : ZMod 5)] :=
      (quaternionAlgebra_csa_and_norm_mul (K := ZMod 5) (a := 2) (b := 3)
        (by decide) (by decide) (by decide)).left
    let _ : Algebra.IsCentral (ZMod 5) ℍ[ZMod 5, (2 : ZMod 5), (3 : ZMod 5)] :=
      (quaternionAlgebra_csa_and_norm_mul (K := ZMod 5) (a := 2) (b := 3)
        (by decide) (by decide) (by decide)).right.left
    brauerClass (ZMod 5) ℍ[ZMod 5, (2 : ZMod 5), (3 : ZMod 5)] = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact Subsingleton.elim _ _

/-- Concrete `instSubsingletonBrauerGroupOfIsAlgClosed` on `AlgebraicClosure ℚ`:
`[ℍ[AlgebraicClosure ℚ]] = 1` in `BrauerGroup (AlgebraicClosure ℚ)`. -/
example :
    let K := AlgebraicClosure ℚ
    let _ : IsSimpleRing ℍ[K] :=
      (quaternionAlgebra_csa_and_norm_mul (K := K) (a := -1) (b := -1)
        (by norm_num) (by norm_num) (by norm_num)).left
    let _ : Algebra.IsCentral K ℍ[K] :=
      (quaternionAlgebra_csa_and_norm_mul (K := K) (a := -1) (b := -1)
        (by norm_num) (by norm_num) (by norm_num)).right.left
    brauerClass K ℍ[K] = 1 :=
  Subsingleton.elim _ _

/-- Concrete `instFactNotSqNegOne` + Mathlib's computable `Field (QuadraticAlgebra ℚ (-1) 0)`
arithmetic (`(1 + 2i)(3 + 4i) = -5 + 10i`, `(1 + 2i)(1 + 2i)⁻¹ = 1`, `0⁻¹ = 0`) and counterexample
`¬ IsRealClosed ℚ` (`√2 ∉ ℚ`). -/
example :
    (⟨1, 2⟩ : QuadraticAlgebra ℚ (-1) 0) * ⟨3, 4⟩ = ⟨-5, 10⟩ ∧
      (⟨1, 2⟩ : QuadraticAlgebra ℚ (-1) 0) * (⟨1, 2⟩ : QuadraticAlgebra ℚ (-1) 0)⁻¹ = 1 ∧
      (0 : QuadraticAlgebra ℚ (-1) 0)⁻¹ = 0 ∧
      ¬ IsRealClosed ℚ := by
  refine ⟨QuadraticAlgebra.ext
    (by simp only [QuadraticAlgebra.re_mul]; norm_num)
    (by simp only [QuadraticAlgebra.im_mul]; norm_num), ?_, inv_zero, fun hQ => ?_⟩
  · apply mul_inv_cancel₀
    intro h
    have h10 : (1 : ℚ) = 0 := congrArg QuadraticAlgebra.re h
    norm_num at h10
  · obtain ⟨y, hy⟩ := IsRealClosed.nonneg_iff_isSquare.mp (by norm_num : (0 : ℚ) ≤ 2)
    have hsq : y ^ 2 = 2 := by rw [sq, ← hy]
    have hnum : y.num ^ 2 = 2 * (y.den : ℤ) ^ 2 := by
      have hq : ((y.num : ℚ) / (y.den : ℚ)) ^ 2 = 2 := by
        simpa only [Rat.num_div_den] using hsq
      have hq' : (y.num : ℚ) ^ 2 = 2 * (y.den : ℚ) ^ 2 := by
        have hdq : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hdq)] at hq
        exact hq
      exact_mod_cast hq'
    have hnat : y.num.natAbs ^ 2 = 2 * y.den ^ 2 := by
      have := congrArg Int.natAbs hnum
      simpa [Int.natAbs_pow, Int.natAbs_mul] using this
    have hev_num : 2 ∣ y.num.natAbs := Nat.prime_two.dvd_of_dvd_pow ⟨y.den ^ 2, hnat⟩
    obtain ⟨k, hk⟩ := hev_num
    have hden2 : y.den ^ 2 = 2 * k ^ 2 := by
      rw [hk] at hnat
      have : 4 * k ^ 2 = 2 * y.den ^ 2 := by linarith
      omega
    have hev_den : 2 ∣ y.den := Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hden2⟩
    have hcop : Nat.Coprime y.num.natAbs y.den := y.reduced
    have h2dvd1 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd ⟨k, hk⟩ hev_den
    omega

/-- **100% binder-free** witness instantiating a concrete real-closed field via
`artin_schreier_exists_realClosure` on `ℚ` to exercise full-conjunct
`frobenius_real_closed_div_alg_classification`, `brauerGroupRealClosedMulEquiv`, and
`brauerGroupRealClosedMulEquiv_apply` without `Real`. -/
example :
    ∃ (R : Type) (instF : Field R) (instRC : IsRealClosed R),
      let _ : Field R := instF
      let _ : IsRealClosed R := instRC
      ((Nonempty (QuadraticAlgebra R (-1) 0 ≃ₐ[R] R) ∨
        Nonempty (QuadraticAlgebra R (-1) 0 ≃ₐ[R] QuadraticAlgebra R (-1) 0) ∨
        Nonempty (QuadraticAlgebra R (-1) 0 ≃ₐ[R] ℍ[R])) ∧
        IsDivisionRingProp ℍ[R] ∧
        ¬ Nonempty (R ≃ₐ[R] QuadraticAlgebra R (-1) 0) ∧
        ¬ Nonempty (R ≃ₐ[R] ℍ[R]) ∧
        ¬ Nonempty (QuadraticAlgebra R (-1) 0 ≃ₐ[R] ℍ[R])) ∧
      ∃ (_ : IsSimpleRing ℍ[R]) (_ : Algebra.IsCentral R ℍ[R]),
        brauerGroupRealClosedMulEquiv (R := R) 1 = Multiplicative.ofAdd (0 : ZMod 2) ∧
        brauerGroupRealClosedMulEquiv (R := R) (brauerClass R ℍ[R]) =
          Multiplicative.ofAdd (1 : ZMod 2) := by
  have hQord : (Subsemiring.nonneg ℚ).IsOrdering :=
    (Cslib.FieldTheory.NullstellensatzAndArtinSchreier.rat_and_ratFunc_artin_positivity.left
      (Subsemiring.nonneg ℚ)).mpr rfl
  obtain ⟨E, instRC, _, _, _⟩ :=
    Cslib.FieldTheory.NullstellensatzAndArtinSchreier.artin_schreier_exists_realClosure hQord
  let _ : IsRealClosed E := instRC
  have h2E : (2 : E) ≠ 0 := by norm_num
  have hm1E : (-1 : E) ≠ 0 := by norm_num
  obtain ⟨hHsimp, hHcent, _⟩ := quaternionAlgebra_csa_and_norm_mul h2E hm1E hm1E
  exact ⟨E, inferInstance, instRC,
    frobenius_real_closed_div_alg_classification (R := E) (QuadraticAlgebra E (-1) 0),
    hHsimp, hHcent, brauerGroupRealClosedMulEquiv_apply (R := E)⟩

/-! ### 5. Reduced-axiom `#print axioms` guards -/

/--
info: 'Cslib.Algebra.BrauerAndCentralSimple.IsDivisionRingProp'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms IsDivisionRingProp

/--
info: 'Cslib.Algebra.BrauerAndCentralSimple.albertBiquatForm'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms albertBiquatForm

end CslibFrontierTests.Foundations.Algebra.CentralSimpleAlgebrasBrauerGroupAndFrobeniusDivAlg
