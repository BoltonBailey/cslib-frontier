/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exterior Left Multiplication and Interior-Product Contraction

Coordinate-free left exterior multiplication `wedgeLeft` and vector-valued exterior contraction
`contractVec : ⋀[R]^r (Module.Dual R M) →ₗ[R] ⋀[R]^(r + 1) M →ₗ[R] M` over arbitrary commutative
rings `R` (built via `AlternatingMap.alternatizeUncurryFinLM`), together with the duality bridge
`dual_contractVec_eq_pairingDual`, cofactor expansion `pairingDual_ιMulti_wedgeLeft`, and Laplace
expansion `pairingDual_wedge_two_two` on `⋀[R]^2 M ∧ ⋀[R]^2 M`.

All proofs are `Real`-free and `Complex`-free (`assert_not_exists Real`,
`assert_not_exists Complex`), supporting Grassmannian Plücker relations tracked in
https://github.com/cslib-community/cslib-frontier/issues/17948 (#17948).

## Main definitions

* `Cslib.ForMathlib.ExteriorPower.wedgeLeft`: left exterior multiplication `v ↦ (x ↦ v ∧ x)`.
* `Cslib.ForMathlib.ExteriorPower.contractVec`: vector-valued exterior contraction
  `⋀[R]^r (Module.Dual R M) →ₗ[R] ⋀[R]^(r + 1) M →ₗ[R] M`.

## Main results

* `Cslib.ForMathlib.ExteriorPower.wedgeLeft_ιMulti_eq_zero_of_mem_span`: any vector in
  `Submodule.span R (Set.range v)` annihilates `ιMulti R k v` under `wedgeLeft`.
* `Cslib.ForMathlib.ExteriorPower.dual_contractVec_eq_pairingDual`: adjointness `g (α ⌟ ω) =
  pairingDual (α ∧ g) ω`.
* `Cslib.ForMathlib.ExteriorPower.pairingDual_ιMulti_wedgeLeft`: cofactor expansion of
  `pairingDual` against `wedgeLeft`.
* `Cslib.ForMathlib.ExteriorPower.pairingDual_wedge_two_two`: Laplace expansion for `pairingDual`
  on `⋀[R]^2 M ∧ ⋀[R]^2 M`.

## Computation rules

* `Cslib.ForMathlib.ExteriorPower.wedgeLeft_coe`, `wedgeLeft_apply_ιMulti`,
  `wedgeLeft_self_wedgeLeft`: `@[simp]` computation rules for left wedge multiplication.
* `Cslib.ForMathlib.ExteriorPower.wedge_ιMulti_oneEquiv_symm`: right-wedge rule appending a vector
  via `Fin.snoc`.
* `Cslib.ForMathlib.ExteriorPower.contractVec_ιMulti_ιMulti`: cofactor formula for `contractVec` on
  pure wedges.
-/

assert_not_exists Real
assert_not_exists Complex

public section

noncomputable section

namespace Cslib.ForMathlib.ExteriorPower

open scoped BigOperators

universe u v

section WedgeLeft

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Left exterior multiplication `v ↦ (x ↦ v ∧ x)` from `M` into `⋀[R]^k M →ₗ[R] ⋀[R]^(k + 1) M`. -/
def wedgeLeft (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ) :
    M →ₗ[R] ⋀[R]^k M →ₗ[R] ⋀[R]^(k + 1) M :=
  let e : ⋀[R]^(1 + k) M ≃ₗ[R] ⋀[R]^(k + 1) M :=
    LinearEquiv.ofEq _ _ (congrArg (fun d => ⋀[R]^d M) (Nat.add_comm 1 k))
  LinearMap.llcomp R (⋀[R]^k M) _ _ e.toLinearMap ∘ₗ
    (exteriorPower.wedge R M 1 k).comp (exteriorPower.oneEquiv R M).symm.toLinearMap

private theorem oneEquiv_symm_coe (v : M) :
    (((exteriorPower.oneEquiv R M).symm v : ⋀[R]^1 M) : ExteriorAlgebra R M) =
      ExteriorAlgebra.ι R v := by
  rw [exteriorPower.oneEquiv_symm_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

/-- Coercion of `wedgeLeft R M k v ω` to `ExteriorAlgebra R M` is `ExteriorAlgebra.ι R v * ω`. -/
@[simp]
theorem wedgeLeft_coe (k : ℕ) (v : M) (ω : ⋀[R]^k M) :
    (wedgeLeft R M k v ω : ExteriorAlgebra R M) =
      ExteriorAlgebra.ι R v * (ω : ExteriorAlgebra R M) := by
  change (exteriorPower.wedge R M 1 k ((exteriorPower.oneEquiv R M).symm v) ω :
    ExteriorAlgebra R M) = _
  rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, oneEquiv_symm_coe]

/-- Left wedging `v` onto a pure wedge `ιMulti R k w` prepends `v` via `Fin.cons`. -/
@[simp]
theorem wedgeLeft_apply_ιMulti (k : ℕ) (v : M) (w : Fin k → M) :
    wedgeLeft R M k v (exteriorPower.ιMulti R k w) =
      exteriorPower.ιMulti R (k + 1) (Fin.cons v w) := by
  apply Subtype.ext
  rw [wedgeLeft_coe]
  simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero]
  rfl

/-- Applying `wedgeLeft` twice with the same vector `v` yields `0`. -/
@[simp]
theorem wedgeLeft_self_wedgeLeft (k : ℕ) (v : M) (ω : ⋀[R]^k M) :
    wedgeLeft R M (k + 1) v (wedgeLeft R M k v ω) = 0 := by
  apply Subtype.ext
  rw [wedgeLeft_coe, wedgeLeft_coe, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  rfl

/-- Any vector `u` in `Submodule.span R (Set.range v)` annihilates `ιMulti R k v` under
`wedgeLeft`. -/
theorem wedgeLeft_ιMulti_eq_zero_of_mem_span {k : ℕ} {v : Fin k → M} {u : M}
    (hu : u ∈ Submodule.span R (Set.range v)) :
    wedgeLeft R M k u (exteriorPower.ιMulti R k v) = 0 := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [map_add, ha, hb])
    (fun c a _ ha => by simp [map_smul, ha]) hu
  rintro _ ⟨i, rfl⟩
  rw [wedgeLeft_apply_ιMulti]
  exact (exteriorPower.ιMulti R (k + 1)).map_eq_zero_of_eq _
    (by simp : Fin.cons (α := fun _ => M) (v i) v 0 = Fin.cons (α := fun _ => M) (v i) v i.succ)
    (Fin.succ_ne_zero i).symm

/-- Wedging `ιMulti R r f` on the right with `(exteriorPower.oneEquiv R M).symm g` appends `g`
via `Fin.snoc`. -/
theorem wedge_ιMulti_oneEquiv_symm {r : ℕ} (f : Fin r → M) (g : M) :
    exteriorPower.wedge R M r 1 (exteriorPower.ιMulti R r f)
        ((exteriorPower.oneEquiv R M).symm g) =
      exteriorPower.ιMulti R (r + 1) (Fin.snoc f g) := by
  apply Subtype.ext
  rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.oneEquiv_symm_apply,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_mul_ιMulti, Fin.append_right_eq_snoc]
  rfl

end WedgeLeft

section Contraction

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private def smulRightLM (r : ℕ) :
    (M [⋀^Fin r]→ₗ[R] R) →ₗ[R] M →ₗ[R] (M [⋀^Fin r]→ₗ[R] M) where
  toFun g :=
    { toFun := g.smulRight
      map_add' := fun x y => AlternatingMap.ext fun v => smul_add (g v) x y
      map_smul' := fun c x => AlternatingMap.ext fun v => by simp [smul_comm c] }
  map_add' g₁ g₂ := LinearMap.ext fun m => AlternatingMap.ext fun v => add_smul (g₁ v) (g₂ v) m
  map_smul' c g := LinearMap.ext fun m => AlternatingMap.ext fun v => by simp [smul_smul]

/-- Vector-valued exterior contraction `α ⌟ ω ∈ M` for `α : ⋀[R]^r (Module.Dual R M)` and
`ω : ⋀[R]^(r + 1) M`. -/
def contractVec (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    (r : ℕ) : ⋀[R]^r (Module.Dual R M) →ₗ[R] ⋀[R]^(r + 1) M →ₗ[R] M :=
  ((-1 : R) ^ r • (exteriorPower.alternatingMapLinearEquiv :
      (M [⋀^Fin (r + 1)]→ₗ[R] M) ≃ₗ[R] (⋀[R]^(r + 1) M →ₗ[R] M)).toLinearMap) ∘ₗ
    AlternatingMap.alternatizeUncurryFinLM ∘ₗ
    smulRightLM r ∘ₗ
    (exteriorPower.alternatingMapLinearEquiv
      (R := R) (M := M) (n := r) (N := R)).symm.toLinearMap ∘ₗ
    exteriorPower.pairingDual R M r

/-- Cofactor formula for `contractVec` on pure wedges `ιMulti R r f` and `ιMulti R (r + 1) v`. -/
@[simp]
theorem contractVec_ιMulti_ιMulti {r : ℕ} (f : Fin r → Module.Dual R M) (v : Fin (r + 1) → M) :
    contractVec R M r (exteriorPower.ιMulti R r f) (exteriorPower.ιMulti R (r + 1) v) =
      ∑ t : Fin (r + 1), ((-1 : R) ^ (r + t.val) *
        (Matrix.of fun i j : Fin r => f j (v (t.succAbove i))).det) • v t := by
  dsimp only [contractVec]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFinLM_apply, AlternatingMap.alternatizeUncurryFin_apply,
    smulRightLM, LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.smulRight_apply,
    exteriorPower.alternatingMapLinearEquiv_symm_apply, LinearMap.compAlternatingMap_apply,
    exteriorPower.pairingDual_ιMulti_ιMulti, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ (t : ℕ)), smul_smul, smul_smul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, pow_add]
  rfl

/-- Pairing `contractVec α ω` with `g : Module.Dual R M` equals `exteriorPower.pairingDual` of
`α ∧ g` with `ω`. -/
theorem dual_contractVec_eq_pairingDual {r : ℕ} (g : Module.Dual R M)
    (α : ⋀[R]^r (Module.Dual R M)) (ω : ⋀[R]^(r + 1) M) :
    g (contractVec R M r α ω) =
      exteriorPower.pairingDual R M (r + 1)
        (exteriorPower.wedge R (Module.Dual R M) r 1 α
          ((exteriorPower.oneEquiv R (Module.Dual R M)).symm g)) ω := by
  let L₁ := LinearMap.llcomp R (⋀[R]^(r + 1) M) M R g ∘ₗ contractVec R M r
  let L₂ := (exteriorPower.pairingDual R M (r + 1)).comp
    ((exteriorPower.wedge R (Module.Dual R M) r 1).flip
      ((exteriorPower.oneEquiv R (Module.Dual R M)).symm g))
  change L₁ α ω = L₂ α ω
  refine congrArg (fun φ : ⋀[R]^r (Module.Dual R M) →ₗ[R] ⋀[R]^(r + 1) M →ₗ[R] R => φ α ω) ?_
  ext f v
  dsimp [L₁, L₂]
  rw [contractVec_ιMulti_ιMulti, map_sum, wedge_ιMulti_oneEquiv_symm,
    exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_succ_column
      (Matrix.of fun i j => (Fin.snoc (α := fun _ => Module.Dual R M) f g j) (v i)) (Fin.last r)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show (Matrix.of fun i j => (Fin.snoc (α := fun _ => Module.Dual R M) f g j) (v i)).submatrix
      t.succAbove (Fin.last r).succAbove = Matrix.of fun i j => f j (v (t.succAbove i)) from by
    ext i j; simp [Fin.succAbove_last, Fin.snoc_castSucc]]
  simp only [map_smul, smul_eq_mul, Matrix.of_apply, Fin.snoc_last, Fin.val_last]; ring

/-- Cofactor expansion of `pairingDual` against `wedgeLeft R M k v ω`. -/
theorem pairingDual_ιMulti_wedgeLeft {k : ℕ} (g : Fin (k + 1) → Module.Dual R M) (v : M)
    (ω : ⋀[R]^k M) :
    exteriorPower.pairingDual R M (k + 1) (exteriorPower.ιMulti R (k + 1) g)
        (wedgeLeft R M k v ω) =
      ∑ t : Fin (k + 1), (-1 : R) ^ t.val * g t v *
        exteriorPower.pairingDual R M k (exteriorPower.ιMulti R k (g ∘ t.succAbove)) ω := by
  let L₁ := (exteriorPower.pairingDual R M (k + 1) (exteriorPower.ιMulti R (k + 1) g)).comp
    (wedgeLeft R M k v)
  let L₂ : ⋀[R]^k M →ₗ[R] R := ∑ t : Fin (k + 1), ((-1 : R) ^ t.val * g t v) •
    exteriorPower.pairingDual R M k (exteriorPower.ιMulti R k (g ∘ t.succAbove))
  change L₁ ω = _
  have hL₂ : L₂ ω = ∑ t : Fin (k + 1), (-1 : R) ^ t.val * g t v *
      exteriorPower.pairingDual R M k (exteriorPower.ιMulti R k (g ∘ t.succAbove)) ω := by
    simp [L₂, LinearMap.sum_apply, mul_assoc]
  rw [← hL₂]
  refine congrArg (fun φ : ⋀[R]^k M →ₗ[R] R => φ ω) ?_
  ext w
  dsimp [L₁, L₂]
  rw [wedgeLeft_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti,
    Matrix.det_succ_row_zero, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun t _ => by
    simp only [LinearMap.smul_apply, smul_eq_mul, Matrix.of_apply,
      Fin.cons_zero, exteriorPower.pairingDual_ιMulti_ιMulti]; rfl

/-- Laplace expansion along the first two rows for `pairingDual` on `⋀[R]^2 M ∧ ⋀[R]^2 M` over
any commutative ring `R`. -/
theorem pairingDual_wedge_two_two (g : Fin 4 → Module.Dual R M) (ω₁ ω₂ : ⋀[R]^2 M) :
    let P : Fin 4 → Fin 4 → ⋀[R]^2 M → R := fun a b ω =>
      exteriorPower.pairingDual R M 2 (exteriorPower.ιMulti R 2 ![g a, g b]) ω
    exteriorPower.pairingDual R M 4 (exteriorPower.ιMulti R 4 g)
        (exteriorPower.wedge R M 2 2 ω₁ ω₂) =
      P 0 1 ω₁ * P 2 3 ω₂ - P 0 2 ω₁ * P 1 3 ω₂ + P 0 3 ω₁ * P 1 2 ω₂ +
        P 1 2 ω₁ * P 0 3 ω₂ - P 1 3 ω₁ * P 0 2 ω₂ + P 2 3 ω₁ * P 0 1 ω₂ := by
  intro P
  let L₁ := LinearMap.llcomp R (⋀[R]^2 M) (⋀[R]^4 M) R
    (exteriorPower.pairingDual R M 4 (exteriorPower.ιMulti R 4 g)) ∘ₗ exteriorPower.wedge R M 2 2
  let Pm (a b : Fin 4) := exteriorPower.pairingDual R M 2 (exteriorPower.ιMulti R 2 ![g a, g b])
  let L₂ := (Pm 0 1).smulRight (Pm 2 3) - (Pm 0 2).smulRight (Pm 1 3) +
    (Pm 0 3).smulRight (Pm 1 2) + (Pm 1 2).smulRight (Pm 0 3) -
    (Pm 1 3).smulRight (Pm 0 2) + (Pm 2 3).smulRight (Pm 0 1)
  change L₁ ω₁ ω₂ = L₂ ω₁ ω₂
  refine congrArg (fun φ : ⋀[R]^2 M →ₗ[R] ⋀[R]^2 M →ₗ[R] R => φ ω₁ ω₂)
    (exteriorPower.linearMap_ext <| AlternatingMap.ext fun u =>
      exteriorPower.linearMap_ext <| AlternatingMap.ext fun w => ?_)
  dsimp only [LinearMap.compAlternatingMap_apply, L₁, L₂, Pm, LinearMap.llcomp_apply,
    LinearMap.coe_comp, Function.comp_apply]
  have hw : exteriorPower.wedge R M 2 2 (exteriorPower.ιMulti R 2 u)
      (exteriorPower.ιMulti R 2 w) = exteriorPower.ιMulti R 4 ![u 0, u 1, w 0, w 1] := by
    apply Subtype.ext
    rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti,
      exteriorPower.ιMulti_apply_coe]
    congr 1; ext i; fin_cases i <;> rfl
  rw [hw, exteriorPower.pairingDual_ιMulti_ιMulti]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_eq_mul, exteriorPower.pairingDual_ιMulti_ιMulti,
    Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove]; ring

end Contraction

end Cslib.ForMathlib.ExteriorPower
