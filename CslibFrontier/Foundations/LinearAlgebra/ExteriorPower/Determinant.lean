/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.SpecialLinearGroup

import CslibFrontier.Foundations.LinearAlgebra.Matrix.CompoundCore
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Exterior-Power Functorial Equivalences, Determinants, and `SL` Action

General exterior-power linear algebra over arbitrary commutative rings `R` and fields `K`:

1. Top-degree exterior-power basis expansion (`exteriorPower_top_eq_repr_smul_ιMulti`),
   basis-determinant scaling (`ιMulti_eq_det_smul`), and nonzero pure wedges of linearly
   independent tuples (`ιMulti_ne_zero_of_linearIndependent`).
2. Functorial linear equivalences `exteriorPowerEquiv R k e : ⋀[R]^k M ≃ₗ[R] ⋀[R]^k N`.
3. Exterior-power determinant identity `det_exteriorPower_map` over arbitrary `[CommRing R]` for
   finite free modules, proved via universal matrices over `MvPolynomial _ ℤ` and
   `Matrix.compoundMatrix` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.CompoundCore`).
4. Induced group homomorphisms `exteriorPowerSL` (`SL(M) →* SL(⋀^k M)`) and
   `matrixSLToExteriorPower` (`SL(n, R) →* SL(⋀^k (Fin n → R))`).

This module provides `Real`-free and `Complex`-free foundational infrastructure (`assert_not_exists
Real`, `assert_not_exists Complex`) supporting Grassmannian and Plücker-embedding developments
tracked in https://github.com/cslib-community/cslib-frontier/issues/17948 (#17948), where
primary-source attribution (Sylvester–Franke) and `CslibFrontierResults/` registration are deferred.

## Main definitions

* `Cslib.ForMathlib.ExteriorPower.exteriorPowerEquiv`: linear equivalence `⋀[R]^k M ≃ₗ[R] ⋀[R]^k N`
  induced by `e : M ≃ₗ[R] N`.
* `Cslib.ForMathlib.ExteriorPower.exteriorPowerSL`: group homomorphism
  `SpecialLinearGroup R M →* SpecialLinearGroup R (⋀[R]^k M)`.
* `Cslib.ForMathlib.ExteriorPower.matrixSLToExteriorPower`: group homomorphism
  `Matrix.SpecialLinearGroup (Fin n) R →* SpecialLinearGroup R (⋀[R]^k (Fin n → R))`.

## Main results

* `Cslib.ForMathlib.ExteriorPower.exteriorPower_top_eq_repr_smul_ιMulti`: top-degree basis
  representation `x = ((b.exteriorPower k).repr x s₀) • ιMulti R k b`.
* `Cslib.ForMathlib.ExteriorPower.ιMulti_eq_det_smul`: basis-determinant scaling
  `ιMulti R k w = b.det w • ιMulti R k b`.
* `Cslib.ForMathlib.ExteriorPower.ιMulti_ne_zero_of_linearIndependent`: pure wedges of linearly
  independent tuples over a field are nonzero.
* `Cslib.ForMathlib.ExteriorPower.det_exteriorPower_map`: exterior-power determinant formula over
  arbitrary `[CommRing R]`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

noncomputable section

open scoped BigOperators Matrix

namespace Cslib.ForMathlib.ExteriorPower

universe u v

section BasisAndEquiv

variable {R : Type u} [CommRing R]

private theorem orderEmbOfFin_univ_eq_refl (k : ℕ) :
    Finset.orderEmbOfFin (Finset.univ : Finset (Fin k)) (Finset.card_fin k) =
      RelEmbedding.refl (· ≤ ·) :=
  (Finset.orderEmbOfFin_unique' (Finset.card_fin k) (fun i => Finset.mem_univ i)).symm

/-- Every element `x : ⋀[R]^k W` of the top exterior power of a module with basis
`b : Module.Basis (Fin k) R W` is a scalar multiple of `exteriorPower.ιMulti R k b`. -/
theorem exteriorPower_top_eq_repr_smul_ιMulti {W : Type v} [AddCommGroup W] [Module R W] {k : ℕ}
    (b : Module.Basis (Fin k) R W) (x : ⋀[R]^k W) :
    x = ((b.exteriorPower k).repr x ⟨Finset.univ, by simp⟩) • exteriorPower.ιMulti R k b := by
  let s₀ : Set.powersetCard (Fin k) k := ⟨Finset.univ, by simp⟩
  have huniq : ∀ s : Set.powersetCard (Fin k) k, s = s₀ := fun s =>
    Subtype.ext (Finset.eq_univ_of_card s.val (by rw [s.property, Fintype.card_fin]))
  conv_lhs => rw [← (b.exteriorPower k).sum_repr x]
  rw [Finset.sum_eq_single s₀ (fun s _ hs => absurd (huniq s) hs)
    (fun hnot => absurd (Finset.mem_univ s₀) hnot), exteriorPower.basis_apply,
    exteriorPower.ιMulti_family,
    show Set.powersetCard.ofFinEmbEquiv.symm s₀ = RelEmbedding.refl (· ≤ ·) from
      orderEmbOfFin_univ_eq_refl k]
  rfl

/-- Changing a `k`-tuple `w : Fin k → W` relative to a basis `b : Module.Basis (Fin k) R W`
scales `exteriorPower.ιMulti R k b` by `b.det w`. -/
theorem ιMulti_eq_det_smul {W : Type v} [AddCommGroup W] [Module R W] {k : ℕ}
    (b : Module.Basis (Fin k) R W) (w : Fin k → W) :
    exteriorPower.ιMulti R k w = b.det w • exteriorPower.ιMulti R k b := by
  let s₀ : Set.powersetCard (Fin k) k := ⟨Finset.univ, by simp⟩
  conv_lhs => rw [exteriorPower_top_eq_repr_smul_ιMulti b (exteriorPower.ιMulti R k w)]
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    show Set.powersetCard.ofFinEmbEquiv.symm s₀ = RelEmbedding.refl (· ≤ ·) from
      orderEmbOfFin_univ_eq_refl k]
  congr 1; rw [Module.Basis.det_apply, ← Matrix.det_transpose]; rfl

/-- Over a field `K`, the `k`-fold pure exterior product `ιMulti K k v` of a linearly independent
`k`-tuple `v` is nonzero. -/
theorem ιMulti_ne_zero_of_linearIndependent {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] {k : ℕ} {v : Fin k → V} (hli : LinearIndependent K v) :
    exteriorPower.ιMulti K k v ≠ 0 := by
  have hnz := (exteriorPower.ιMulti_family_linearIndependent_field k hli).ne_zero
    (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin k) k)
  rw [exteriorPower.ιMulti_family] at hnz
  rwa [show Set.powersetCard.ofFinEmbEquiv.symm
      (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin k) k) = RelEmbedding.refl (· ≤ ·) from
    orderEmbOfFin_univ_eq_refl k] at hnz

/-- A linear equivalence `M ≃ₗ[R] N` induces a linear equivalence `⋀[R]^k M ≃ₗ[R] ⋀[R]^k N`. -/
def exteriorPowerEquiv (R : Type u) {M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (k : ℕ) (e : M ≃ₗ[R] N) :
    ⋀[R]^k M ≃ₗ[R] ⋀[R]^k N :=
  LinearEquiv.ofLinearMap (exteriorPower.map k e.toLinearMap)
    (exteriorPower.map k e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp)
    (by rw [← exteriorPower.map_comp]; simp)

/-- Coercing `exteriorPowerEquiv R k e` to a linear map recovers `exteriorPower.map k e`. -/
@[simp]
theorem exteriorPowerEquiv_toLinearMap {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (k : ℕ) (e : M ≃ₗ[R] N) :
    (exteriorPowerEquiv R k e : ⋀[R]^k M →ₗ[R] ⋀[R]^k N) =
      exteriorPower.map k (e : M →ₗ[R] N) := by
  unfold exteriorPowerEquiv; rfl

/-- Evaluation of `exteriorPowerEquiv R k e` on a pure wedge `ιMulti R k v`. -/
@[simp]
theorem exteriorPowerEquiv_apply_ιMulti {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (k : ℕ) (e : M ≃ₗ[R] N) (v : Fin k → M) :
    exteriorPowerEquiv R k e (exteriorPower.ιMulti R k v) =
      exteriorPower.ιMulti R k (e ∘ v) :=
  exteriorPower.map_apply_ιMulti _ _

/-- `exteriorPowerEquiv` sends the identity equivalence to the identity equivalence. -/
@[simp]
theorem exteriorPowerEquiv_refl {M : Type*} [AddCommGroup M] [Module R M] (k : ℕ) :
    exteriorPowerEquiv R k (LinearEquiv.refl R M) = LinearEquiv.refl R (⋀[R]^k M) :=
  LinearEquiv.toLinearMap_injective (by simp)

end BasisAndEquiv

section ExteriorDeterminantAndSL

variable {R : Type u} [CommRing R]

private theorem toMatrix_exteriorPower_map {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    (b : Module.Basis (Fin n) R M) (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    LinearMap.toMatrix (b.exteriorPower k) (b.exteriorPower k)
        (exteriorPower.map k (Matrix.toLin b b A)) =
      Matrix.compoundMatrix k A := by
  ext s' s
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.ιMulti_family, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, Matrix.compoundMatrix, ← Matrix.det_transpose]
  congr 1; ext a c; simp [Matrix.toLin_self, Finsupp.single_apply]

private theorem compoundMatrix_diagonal_det {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (D : Fin n → R) :
    (Matrix.compoundMatrix k (Matrix.diagonal D)).det =
      (Matrix.diagonal D).det ^ (n - 1).choose (k - 1) := by
  rw [Matrix.compoundMatrix_diagonal, Matrix.det_diagonal, Matrix.det_diagonal]
  have hprod (s : Set.powersetCard (Fin n) k) :
      ∏ j : Fin k, D (Set.powersetCard.ofFinEmbEquiv.symm s j) =
        ∏ i : Fin n, if i ∈ s.val then D i else 1 :=
    (Finset.prod_map _
      (s.val.orderEmbOfFin (Set.powersetCard.card_eq s)).toEmbedding D).symm.trans <| by
      rw [Finset.map_orderEmbOfFin_univ, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
  simp_rw [hprod]
  rw [Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter, Finset.prod_const,
    Finset.card_bij (t := (Finset.univ.powersetCard k).filter ({i} ⊆ ·)) (fun s _ => s.val)
      (fun s hs => by simpa [Finset.mem_powersetCard, Finset.singleton_subset_iff] using hs)
      (fun _ _ _ _ => Subtype.ext)
      (fun t ht => ⟨⟨t, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2⟩,
        by simpa [Finset.singleton_subset_iff] using (Finset.mem_filter.mp ht).2⟩),
    Finset.card_filter_powersetCard_subset {i} Finset.univ k
      (Finset.subset_univ _) (by simpa using hk), Finset.card_singleton, Finset.card_fin]

private theorem compoundMatrix_transvection_det {n : ℕ} (k : ℕ)
    (t : Matrix.TransvectionStruct (Fin n) R) :
    (Matrix.compoundMatrix k t.toMatrix).det = 1 := by
  classical
  let M := Matrix.compoundMatrix k t.toMatrix
  let p : Set.powersetCard (Fin n) k → Prop := fun s => t.i ∉ s.val
  have hoff {s' s : Set.powersetCard (Fin n) k} (h : t.i ∉ s'.val ∨ t.j ∉ s.val) :
      M s' s = (1 : Matrix _ _ R) s' s := by
    rw [← Matrix.compoundMatrix_one (R := R) (ι := Fin n) k]
    refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    simp only [Matrix.submatrix_apply, Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
      Matrix.add_apply, Matrix.single_apply, add_eq_left, ite_eq_right_iff, and_imp]
    exact fun h1 h2 => (h.elim (· (h1 ▸ Finset.orderEmbOfFin_mem s'.val s'.prop a))
      (· (h2 ▸ Finset.orderEmbOfFin_mem s.val s.prop b))).elim
  have hsub_not_p (s' s : Set.powersetCard (Fin n) k) (hs : ¬ p s) :
      M s' s = (1 : Matrix _ _ R) s' s := by
    have hi : t.i ∈ s.val := by simpa [p] using hs
    let e' := Set.powersetCard.ofFinEmbEquiv.symm s'
    let e := Set.powersetCard.ofFinEmbEquiv.symm s
    by_cases hj : t.j ∈ s.val
    · obtain ⟨ri, hri⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s t.i).mpr hi
      obtain ⟨rj, hrj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s t.j).mpr hj
      have hrij : rj ≠ ri := fun h => t.hij (by rw [← hrj, h, hri])
      have hmat : t.toMatrix.submatrix e' e =
          ((1 : Matrix (Fin n) (Fin n) R).submatrix e' e).updateCol rj
            (fun a => (1 : Matrix (Fin n) (Fin n) R).submatrix e' e a rj +
              t.c • (1 : Matrix (Fin n) (Fin n) R).submatrix e' e a ri) := by
        ext a b
        by_cases hb : b = rj
        · subst hb
          simp only [Matrix.submatrix_apply, Matrix.TransvectionStruct.toMatrix,
            Matrix.transvection, Matrix.add_apply, Matrix.single_apply, Matrix.updateCol_self,
            Matrix.one_apply, smul_eq_mul]
          rw [hrj, hri]
          by_cases hai : e' a = t.i <;> simp [hai, Ne.symm, t.hij]
        · have hbj : e b ≠ t.j := fun h => hb (e.injective (h.trans hrj.symm))
          simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.updateCol_ne hb,
            hbj.symm]
      rw [← Matrix.compoundMatrix_one (R := R) (ι := Fin n) k]
      dsimp only [M, Matrix.compoundMatrix]
      rw [hmat, Matrix.det_updateCol_add_smul_self _ hrij t.c]
    · exact hoff (.inr hj)
  have hblk (q : Set.powersetCard (Fin n) k → Prop)
      (hq : ∀ s' s, q s' → q s → M s' s = (1 : Matrix _ _ R) s' s) : M.toBlock q q = 1 :=
    Matrix.ext fun s' s => by simp [hq _ _ s'.prop s.prop, Matrix.one_apply, Subtype.ext_iff]
  rw [Matrix.twoBlockTriangular_det' M p fun s' hs' s hs => by
      rw [hsub_not_p s' s hs, Matrix.one_apply_ne fun (h : s' = s) => hs (h ▸ hs')],
    hblk p fun _ _ hs' _ => hoff (.inl hs'), hblk (¬ p ·) fun _ _ _ hs => hsub_not_p _ _ hs,
    Matrix.det_one, Matrix.det_one, mul_one]

private theorem compoundMatrix_det_universal {n : ℕ} (k : ℕ) (hk : 1 ≤ k) :
    let U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) :=
      Matrix.of fun i j => MvPolynomial.X (i, j)
    (Matrix.compoundMatrix k U).det = U.det ^ (n - 1).choose (k - 1) := by
  intro U
  let F := FractionRing (MvPolynomial (Fin n × Fin n) ℤ)
  let φ : MvPolynomial (Fin n × Fin n) ℤ →+* F := algebraMap _ F
  have hF := Matrix.diagonal_transvection_induction (fun (A : Matrix (Fin n) (Fin n) F) =>
      (Matrix.compoundMatrix k A).det = A.det ^ (n - 1).choose (k - 1)) (U.map φ)
    (fun D _ => compoundMatrix_diagonal_det k hk D)
    (fun t => by rw [compoundMatrix_transvection_det, t.det, one_pow])
    (fun _ _ hA hB => by simp only [Matrix.compoundMatrix_mul, Matrix.det_mul, hA, hB, mul_pow])
  rw [Cslib.ForMathlib.Matrix.compoundMatrix_map, ← RingHom.mapMatrix_apply φ,
    ← RingHom.mapMatrix_apply φ U, ← RingHom.map_det, ← RingHom.map_det, ← map_pow] at hF
  exact IsFractionRing.injective (MvPolynomial (Fin n × Fin n) ℤ) F hF

/-- Unregistered foundational step toward
https://github.com/cslib-community/cslib-frontier/issues/17948 (#17948), where primary-source
attribution (Sylvester–Franke) and `CslibFrontierResults/` registration are deferred.

Exterior-power determinant identity: for any finite free `R`-module `M` over an arbitrary
commutative ring `R`, `f : M →ₗ[R] M`, and `k : ℕ`,
`LinearMap.det (exteriorPower.map k f)` equals `1` when `k = 0` and
`f.det ^ (Module.finrank R M - 1).choose (k - 1)` when `k ≥ 1`.

Note at boundary `Module.finrank R M = 0, k = 1`: truncated `ℕ` subtraction gives
`(0 - 1).choose 0 = 1`, which still matches `f.det ^ 1 = 1 ^ 1 = 1` since `Subsingleton M` forces
`f.det = 1`. -/
theorem det_exteriorPower_map {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] (k : ℕ) (f : M →ₗ[R] M) :
    LinearMap.det (exteriorPower.map k f) =
      if k = 0 then 1 else f.det ^ (Module.finrank R M - 1).choose (k - 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, LinearMap.det_id, show exteriorPower.map 0 f = LinearMap.id from
      LinearMap.ext fun x => (exteriorPower.zeroEquiv R M).injective
        (congrArg (· x) (exteriorPower.zeroEquiv_naturality f))]
  · simp only [hk, ↓reduceIte]
    nontriviality R
    let b := Module.finBasis R M
    let A := LinearMap.toMatrix b b f
    let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) (Function.uncurry A)
    let U := Matrix.of fun i j : Fin (Module.finrank R M) => MvPolynomial.X (R := ℤ) (i, j)
    have hU : U.map φ = A := Matrix.ext fun i j => by simp [U, φ, Function.uncurry]
    rw [← LinearMap.det_toMatrix (b.exteriorPower k), ← Matrix.toLin_toMatrix b b f,
      toMatrix_exteriorPower_map b k A, LinearMap.det_toLin, ← hU,
      Cslib.ForMathlib.Matrix.compoundMatrix_map, ← RingHom.mapMatrix_apply φ _,
      ← RingHom.map_det, compoundMatrix_det_universal k (Nat.pos_of_ne_zero hk), map_pow,
      RingHom.map_det, RingHom.mapMatrix_apply, hU]

/-- The group homomorphism `SL(M) →* SL(⋀^k M)` induced by the `k`-th exterior power on a finite
free module `M` over any commutative ring `R`. -/
def exteriorPowerSL (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] (k : ℕ) :
    SpecialLinearGroup R M →* SpecialLinearGroup R (⋀[R]^k M) where
  toFun g := ⟨exteriorPowerEquiv R k g.toLinearEquiv, Units.ext (by
    rw [LinearEquiv.coe_det, exteriorPowerEquiv_toLinearMap,
      SpecialLinearGroup.toLinearEquiv_to_linearMap, det_exteriorPower_map]
    split_ifs <;> simp [SpecialLinearGroup.det_eq_one])⟩
  map_one' := Subtype.ext (by
    change exteriorPowerEquiv R k (SpecialLinearGroup.toLinearEquiv 1) = 1
    rw [map_one]; exact exteriorPowerEquiv_refl k)
  map_mul' g₁ g₂ := Subtype.ext (LinearEquiv.toLinearMap_injective (by
    change exteriorPower.map k ((SpecialLinearGroup.toLinearEquiv (g₁ * g₂) : M ≃ₗ[R] M) : _) =
      (exteriorPower.map k (g₁.toLinearEquiv : M →ₗ[R] M)).comp
        (exteriorPower.map k (g₂.toLinearEquiv : M →ₗ[R] M))
    rw [map_mul, ← exteriorPower.map_comp]; rfl))

/-- Underlying `LinearEquiv` of `exteriorPowerSL R M k g`. -/
theorem exteriorPowerSL_toLinearEquiv {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] (k : ℕ) (g : SpecialLinearGroup R M) :
    (exteriorPowerSL R M k g).toLinearEquiv = exteriorPowerEquiv R k g.toLinearEquiv :=
  LinearEquiv.ext fun _ => rfl

/-- Action of `exteriorPowerSL R M k g` on pure wedges `ιMulti R k v`. -/
theorem exteriorPowerSL_apply_ιMulti {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] (k : ℕ) (g : SpecialLinearGroup R M) (v : Fin k → M) :
    exteriorPowerSL R M k g (exteriorPower.ιMulti R k v) = exteriorPower.ιMulti R k (g ∘ v) :=
  exteriorPowerEquiv_apply_ιMulti k g.toLinearEquiv v

/-- The group homomorphism `SL(n, R) →* SL(⋀^k (Fin n → R))` over any commutative ring `R`. -/
def matrixSLToExteriorPower (R : Type u) [CommRing R] (n k : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) R →* SpecialLinearGroup R (⋀[R]^k (Fin n → R)) :=
  (exteriorPowerSL R (Fin n → R) k).comp Matrix.SpecialLinearGroup.toLin'_equiv.toMonoidHom

/-- Unfolding `matrixSLToExteriorPower R n k g` as `exteriorPowerSL` applied to
`Matrix.SpecialLinearGroup.toLin'_equiv g`. -/
theorem matrixSLToExteriorPower_eq (n k : ℕ) (g : Matrix.SpecialLinearGroup (Fin n) R) :
    matrixSLToExteriorPower R n k g =
      exteriorPowerSL R (Fin n → R) k (Matrix.SpecialLinearGroup.toLin'_equiv g) := by
  unfold matrixSLToExteriorPower; rfl

/-- Action of `matrixSLToExteriorPower R n k g` on pure wedges `ιMulti R k v`. -/
theorem matrixSLToExteriorPower_apply_ιMulti (n k : ℕ) (g : Matrix.SpecialLinearGroup (Fin n) R)
    (v : Fin k → Fin n → R) :
    matrixSLToExteriorPower R n k g (exteriorPower.ιMulti R k v) =
      exteriorPower.ιMulti R k (fun i => Matrix.mulVec g.val (v i)) := by
  change exteriorPowerSL R (Fin n → R) k (Matrix.SpecialLinearGroup.toLin'_equiv g)
      (exteriorPower.ιMulti R k v) = _
  rw [exteriorPowerSL_apply_ιMulti]; rfl

end ExteriorDeterminantAndSL

end Cslib.ForMathlib.ExteriorPower
