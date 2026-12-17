/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.PBWGrassmann.GrassmannPlucker
public import CslibFrontier.Foundations.LinearAlgebra.ExteriorPower.Contraction
public import CslibFrontier.Foundations.LinearAlgebra.ExteriorPower.Determinant
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.SpecialLinearGroup

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Plücker Embedding, Grassmannian Actions, and Decomposability Relations

Foundational infrastructure for the subspace Grassmannian `Grassmannian K V k`, its projective
Plücker embedding `pluckerEmbed : Grassmannian K V k → ℙ K (⋀[K]^k V)` ([Harris1992],
[Fulton1997], [KleimanLaksov1972]), linear group equivariance, and coordinate-free /
Plücker-coordinate characterizations of decomposable multivectors over fields `K` and
commutative rings `R`:

1. `Grassmannian K V k` (parametrized by `k`-dimensional subspaces of `V` over a division ring `K`),
   with `Grassmannian.equivProjectivization` and the group action `Grassmannian.instMulAction`.
   Notice this follows the subspace convention, in contrast to Mathlib's `Module.Grassmannian`
   (`Mathlib.RingTheory.Grassmannian`), which parametrizes rank-`k` locally free quotients of a
   module over a commutative ring.
2. `pluckerCoords` (`⋀[R]^k V ≃ₗ[R] (PlueckerIdx n k → R)`), `pluckerEmbed`, and injectivity of
   `pluckerEmbed` via the wedge-annihilator submodule `annihilatorSubmodule`.
3. Equivariance of `pluckerEmbed` under `DistribMulAction` (in particular `V ≃ₗ[K] V`), `SL(V)`,
   and `SL_n(K)` using `exteriorPowerEquiv`, `exteriorPowerSL`, and `matrixSLToExteriorPower` from
   `CslibFrontier.Foundations.LinearAlgebra.ExteriorPower.Determinant`.
4. Decomposability criteria using `wedgeLeft` and `contractVec` from
   `CslibFrontier.Foundations.LinearAlgebra.ExteriorPower.Contraction`: the annihilator-dimension
   criterion `isDecomposable_iff_finrank_annihilatorSubmodule`, the contraction and
   Sylvester–Plücker equivalences `isDecomposable_iff_contractVec_wedge` and
   `isDecomposable_iff_sylvesterPluecker`, the characteristic `≠ 2` exterior-square criterion
   `isDecomposable_two_iff_wedge_self_eq_zero`, and the characteristic-free `G(2, 4)` Klein
   quadric characterization `isDecomposable_two_iff_kleinQuadric`.

Note on scope: this module works in the projective linear-algebraic setting `ℙ K (⋀[K]^k V)`
(`Projectivization`) rather than scheme-theoretic projective varieties or Zariski-closed
subschemes; all proofs are `Real`-free and `Complex`-free (`assert_not_exists Real`,
`assert_not_exists Complex`). This module is an unregistered foundational step toward
https://github.com/cslib-community/cslib-frontier/issues/17948 (#17948); primary-source
verification and `CslibFrontierResults/` registration are deferred to #17948.

## Main definitions

* `Cslib.ForMathlib.AlgebraicGeometry.PluckerEmbedding.Grassmannian`: `k`-dimensional subspaces of
  `V` over a division ring `K`, with `Grassmannian.equivProjectivization` and
  `Grassmannian.instMulAction`.
* `Cslib.ForMathlib.AlgebraicGeometry.PluckerEmbedding.pluckerIdxEquivPowersetCard`: equivalence
  between `PlueckerIdx n k` and `Set.powersetCard (Fin n) k`.
* `Cslib.ForMathlib.AlgebraicGeometry.PluckerEmbedding.pluckerCoords`: `R`-linear equivalence
  `⋀[R]^k V ≃ₗ[R] (PlueckerIdx n k → R)` relative to `b : Module.Basis (Fin n) R V`.
* `Cslib.ForMathlib.AlgebraicGeometry.PluckerEmbedding.pluckerEmbed`: projective Plücker embedding
  `Grassmannian K V k → ℙ K (⋀[K]^k V)`.
* `Cslib.ForMathlib.AlgebraicGeometry.PluckerEmbedding.annihilatorSubmodule`: wedge-annihilator
  submodule `{v : M | wedgeLeft R M k v ω = 0}` over a commutative ring `R`.
* `Cslib.ForMathlib.AlgebraicGeometry.PluckerEmbedding.IsDecomposable`: decomposability predicate
  `∃ c v, ω = c • exteriorPower.ιMulti R k v`.

## Main results

* `pluckerCoords_ιMulti`, `pairingDual_coord_eq_plueckerAltEval`,
  `pairingDual_wedgeLeft_contractVec`
* `pluckerEmbed_eq_mk_basis`, `pluckerEmbed_eq_mk_span`, `submodule_pluckerEmbed`,
  `mem_submodule_iff_wedgeLeft_eq_zero`, `annihilatorSubmodule_rep_pluckerEmbed`,
  `pluckerEmbed_injective`, `pluckerEmbed_basis_coords`
* `pluckerEmbed_smul`, `pluckerEmbed_smul_SL`, `pluckerEmbed_smul_matrixSL`
* `finrank_annihilatorSubmodule_le`, `wedgeLeft_contractVec_eq_zero_of_isDecomposable`,
  `contractVec_wedge_eq_zero_iff_sylvesterPluecker`,
  `isDecomposable_iff_mem_range_pluckerEmbed`, `isDecomposable_iff_isPlueckerDecomposable`,
  `isDecomposable_iff_finrank_annihilatorSubmodule`, `isDecomposable_iff_contractVec_wedge`,
  `isDecomposable_iff_sylvesterPluecker`
* `wedge_self_eq_zero_of_isDecomposable`, `pairingDual_wedge_self_two`,
  `kleinQuadric_pluckerCoords_wedge_two`, `isDecomposable_two_iff_wedge_self_eq_zero`,
  `isDecomposable_two_iff_kleinQuadric`

## References

Topic-level references (primary-source verification is deferred to #17948):

* [Fulton1997] W. Fulton, *Young Tableaux*, Cambridge University Press, 1997.
* [Harris1992] J. Harris, *Algebraic Geometry: A First Course*, Springer GTM 133, 1992.
* [KleimanLaksov1972] S. L. Kleiman and D. Laksov, "Schubert Calculus", *AMM* 79(10), 1972.
-/

assert_not_exists Real
assert_not_exists Complex

public section

noncomputable section

open scoped BigOperators LinearAlgebra.Projectivization Matrix

namespace Cslib.ForMathlib.AlgebraicGeometry.PluckerEmbedding

open Cslib.Algebra.PBWAndGrassmannPlucker
open Cslib.ForMathlib.ExteriorPower

universe u v

/-! ### 1. The Grassmannian `G_k(V)` and its linear group actions -/

section Grassmannian

/-- The Grassmannian `Grassmannian K V k` of `k`-dimensional linear subspaces of a vector space `V`
over a division ring `K`.

Unlike Mathlib's `Module.Grassmannian` (`Mathlib.RingTheory.Grassmannian`), which represents
Grothendieck's convention of locally free rank-`k` **quotients** of a module over a commutative
ring `R` (as a type and `CommAlgCat R ⥤ Type` functor), `Grassmannian K V k` directly records
finite-dimensional `k`-dimensional **subspaces** of `V`. When `dim V = n` and `k ≤ n`,
`k`-dimensional subspaces correspond canonically to `(n - k)`-dimensional quotients of `V` (and,
when `K` is commutative, to `k`-dimensional quotients of `V*`). -/
structure Grassmannian (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V]
    [Module K V] (k : ℕ) where
  /-- The underlying `K`-linear subspace of `V`. -/
  submodule : Submodule K V
  /-- Finite-dimensionality of `submodule`. -/
  finite : Module.Finite K submodule
  /-- Dimension `Module.finrank K submodule = k`. -/
  finrank_eq : Module.finrank K submodule = k

attribute [instance] Grassmannian.finite

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Extensionality for `Grassmannian K V k`: equality reduces to equality of underlying
submodules. -/
@[ext]
theorem Grassmannian.ext {k : ℕ} {W₁ W₂ : Grassmannian K V k}
    (h : W₁.submodule = W₂.submodule) : W₁ = W₂ := by
  cases W₁; cases W₂; subst h; rfl

/-- `Grassmannian K V 0` has a unique element, the zero subspace `⊥`. -/
instance Grassmannian.instUniqueZero : Unique (Grassmannian K V 0) where
  default := ⟨⊥, inferInstance, finrank_bot K V⟩
  uniq W := Grassmannian.ext (Submodule.finrank_eq_zero.mp W.finrank_eq)

/-- Canonical equivalence between `Grassmannian K V 1` and the projective space `ℙ K V`. -/
def Grassmannian.equivProjectivization (K : Type u) (V : Type v) [DivisionRing K]
    [AddCommGroup V] [Module K V] : Grassmannian K V 1 ≃ ℙ K V where
  toFun W := Projectivization.mk'' W.submodule W.finrank_eq
  invFun P := ⟨P.submodule, inferInstance, Projectivization.finrank_submodule P⟩
  left_inv W := Grassmannian.ext (Projectivization.submodule_mk'' W.submodule W.finrank_eq)
  right_inv P := Projectivization.mk''_submodule P

/-- The underlying submodule of `Grassmannian.equivProjectivization K V W` equals
`W.submodule`. -/
@[simp]
theorem Grassmannian.submodule_equivProjectivization (W : Grassmannian K V 1) :
    (Grassmannian.equivProjectivization K V W).submodule = W.submodule :=
  Projectivization.submodule_mk'' W.submodule W.finrank_eq

/-- Any group `G` acting `K`-linearly on `V` acts on `Grassmannian K V k` by pushing subspaces
forward along the induced `K`-linear automorphisms. -/
instance Grassmannian.instMulAction {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G K V] {k : ℕ} : MulAction G (Grassmannian K V k) where
  smul g W :=
    ⟨W.submodule.map (DistribMulAction.toLinearEquiv K V g : V →ₗ[K] V),
      Module.Finite.map W.submodule (DistribMulAction.toLinearEquiv K V g : V →ₗ[K] V),
      (LinearEquiv.finrank_map_eq (DistribMulAction.toLinearEquiv K V g) W.submodule).trans
        W.finrank_eq⟩
  one_smul W := Grassmannian.ext (SetLike.ext fun v => by
    change v ∈ W.submodule.map (DistribMulAction.toLinearEquiv K V (1 : G) : V →ₗ[K] V) ↔
      v ∈ W.submodule
    rw [Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ => by
        rw [show (DistribMulAction.toLinearEquiv K V (1 : G) : V →ₗ[K] V) y = (1 : G) • y from rfl,
          one_smul] at hyx
        exact hyx ▸ hy,
      fun hv => ⟨v, hv, one_smul G v⟩⟩)
  mul_smul g₁ g₂ W := Grassmannian.ext (SetLike.ext fun v => by
    change v ∈ W.submodule.map (DistribMulAction.toLinearEquiv K V (g₁ * g₂) : V →ₗ[K] V) ↔
      v ∈ (W.submodule.map (DistribMulAction.toLinearEquiv K V g₂ : V →ₗ[K] V)).map
        (DistribMulAction.toLinearEquiv K V g₁ : V →ₗ[K] V)
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      refine ⟨g₂ • y, ⟨y, hy, rfl⟩, ?_⟩
      simpa [mul_smul] using hyx
    · rintro ⟨z, ⟨y, hy, rfl⟩, hzx⟩
      refine ⟨y, hy, ?_⟩
      simpa [mul_smul] using hzx)

/-- The underlying submodule of `g • W` is `W.submodule` mapped by the `K`-linear automorphism
corresponding to `g`. -/
@[simp]
theorem Grassmannian.submodule_smul {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G K V] {k : ℕ} (g : G) (W : Grassmannian K V k) :
    (g • W).submodule = W.submodule.map (DistribMulAction.toLinearEquiv K V g : V →ₗ[K] V) := by
  change (Grassmannian.instMulAction.toSMul.smul g W).submodule = _
  unfold Grassmannian.instMulAction; rfl

end Grassmannian

/-! ### 2. Plücker coordinates over a commutative ring -/

section PluckerCoords

variable {R : Type u} [CommRing R]

/-- Bijection between `PlueckerIdx n k` (strictly monotone `k`-tuples in `Fin n`) and
`Set.powersetCard (Fin n) k` (`k`-element subsets of `Fin n`). -/
def pluckerIdxEquivPowersetCard (n k : ℕ) :
    PlueckerIdx n k ≃ Set.powersetCard (Fin n) k where
  toFun I := Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono I.val I.property)
  invFun s :=
    let e := Set.powersetCard.ofFinEmbEquiv.symm s
    ⟨e, fun _ _ h => e.strictMono h⟩
  left_inv I := Subtype.ext (funext fun i => by
    dsimp only; rw [Set.powersetCard.ofFinEmbEquiv.symm_apply_apply]; rfl)
  right_inv s := Set.powersetCard.ofFinEmbEquiv.symm.injective (by
    dsimp only
    rw [show OrderEmbedding.ofStrictMono (⇑(Set.powersetCard.ofFinEmbEquiv.symm s))
        (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono =
      Set.powersetCard.ofFinEmbEquiv.symm s from DFunLike.ext _ _ fun _ => rfl,
      Set.powersetCard.ofFinEmbEquiv.symm_apply_apply])

/-- Evaluating the underlying order embedding of `pluckerIdxEquivPowersetCard n k I` recovers
`I.val`. -/
@[simp]
theorem ofFinEmbEquiv_symm_pluckerIdxEquivPowersetCard {n k : ℕ} (I : PlueckerIdx n k) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm (pluckerIdxEquivPowersetCard n k I)) = I.val :=
  funext fun i => congrArg (fun (g : Fin k ↪o Fin n) => g i)
    (Set.powersetCard.ofFinEmbEquiv.symm_apply_apply
      (OrderEmbedding.ofStrictMono I.val I.property))

/-- Plücker coordinate isomorphism `⋀[R]^k V ≃ₗ[R] (PlueckerIdx n k → R)` relative to an ordered
basis `b : Module.Basis (Fin n) R V`. -/
def pluckerCoords {V : Type v} [AddCommGroup V] [Module R V] {n : ℕ}
    (b : Module.Basis (Fin n) R V) (k : ℕ) :
    ⋀[R]^k V ≃ₗ[R] (PlueckerIdx n k → R) :=
  (b.exteriorPower k).repr.trans
    ((Finsupp.linearEquivFunOnFinite R R (Set.powersetCard (Fin n) k)).trans
      (LinearEquiv.funCongrLeft R R (pluckerIdxEquivPowersetCard n k)))

/-- Component formula for `pluckerCoords b k ω` at a Plücker multi-index `I`. -/
theorem pluckerCoords_apply {V : Type v} [AddCommGroup V] [Module R V] {n : ℕ}
    (b : Module.Basis (Fin n) R V) (k : ℕ) (ω : ⋀[R]^k V) (I : PlueckerIdx n k) :
    pluckerCoords b k ω I = (b.exteriorPower k).repr ω (pluckerIdxEquivPowersetCard n k I) := by
  unfold pluckerCoords; rfl

/-- `pluckerCoords b k` evaluates the `b.exteriorPower k` basis element indexed by `I` to the
Kronecker delta at `I`. -/
theorem pluckerCoords_basis {V : Type v} [AddCommGroup V] [Module R V] {n : ℕ}
    (b : Module.Basis (Fin n) R V) (k : ℕ) (I J : PlueckerIdx n k) :
    pluckerCoords b k (b.exteriorPower k (pluckerIdxEquivPowersetCard n k I)) J =
      if I = J then 1 else 0 := by
  simp only [pluckerCoords_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Equiv.apply_eq_iff_eq, eq_comm]

/-- The `pluckerCoords` of a pure wedge `ιMulti R k v` equal `plueckerMinorVec` of the coordinate
matrix `M i j = b.repr (v i) j`. -/
theorem pluckerCoords_ιMulti {V : Type v} [AddCommGroup V] [Module R V] {n k : ℕ}
    (b : Module.Basis (Fin n) R V) (v : Fin k → V) :
    pluckerCoords b k (exteriorPower.ιMulti R k v) =
      plueckerMinorVec (fun i j => b.repr (v i) j) := by
  funext I
  dsimp only [plueckerMinorVec]
  rw [pluckerCoords_apply, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    ofFinEmbEquiv_symm_pluckerIdxEquivPowersetCard]
  rfl

/-- Pairing a pure wedge of basis coordinate functionals `b.coord ∘ f` against `ω : ⋀[R]^k V`
yields `plueckerAltEval (pluckerCoords b k ω) f`. -/
theorem pairingDual_coord_eq_plueckerAltEval {V : Type v} [AddCommGroup V] [Module R V]
    {n k : ℕ} (b : Module.Basis (Fin n) R V) (ω : ⋀[R]^k V) (f : Fin k → Fin n) :
    exteriorPower.pairingDual R V k (exteriorPower.ιMulti R k (b.coord ∘ f)) ω =
      plueckerAltEval (pluckerCoords b k ω) f := by
  classical
  by_cases hf : Function.Injective f
  · let σ := Tuple.sort f
    let I : PlueckerIdx n k :=
      ⟨f ∘ σ, (Tuple.monotone_sort f).strictMono_of_injective (hf.comp σ.injective)⟩
    have hI : I.val = f ∘ σ := rfl
    have hcomp : b.coord ∘ f = (b.coord ∘ I.val) ∘ σ.symm := funext fun i => by
      dsimp only [Function.comp_apply, I]; simp
    rw [hcomp, (exteriorPower.ιMulti R k).map_perm _ σ.symm, Units.smul_def, map_zsmul,
      LinearMap.smul_apply, ← ofFinEmbEquiv_symm_pluckerIdxEquivPowersetCard I,
      ← exteriorPower.ιMulti_family, ← exteriorPower.ιMultiDual,
      ← exteriorPower.basis_repr_apply, ← pluckerCoords_apply b k ω I,
      ← plueckerAltEval_sorted (pluckerCoords b k ω) I, hI, plueckerAltEval_comp_perm,
      zsmul_eq_mul, ← mul_assoc, ← Equiv.Perm.inv_def, Equiv.Perm.sign_inv,
      ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
  · obtain ⟨a, c, hac, hne⟩ := Function.not_injective_iff.mp hf
    rw [plueckerAltEval_of_not_injective _ hf,
      (exteriorPower.ιMulti R k).map_eq_zero_of_eq (b.coord ∘ f) (congrArg b.coord hac) hne,
      map_zero, LinearMap.zero_apply]

/-- Contraction Plücker pairing identity relative to a basis `b : Module.Basis (Fin n) R V`. -/
theorem pairingDual_wedgeLeft_contractVec {V : Type v} [AddCommGroup V] [Module R V] {n r : ℕ}
    (b : Module.Basis (Fin n) R V) (α : Fin r → Fin n) (β : Fin (r + 2) → Fin n)
    (ω : ⋀[R]^(r + 1) V) :
    exteriorPower.pairingDual R V (r + 2) (exteriorPower.ιMulti R (r + 2) (b.coord ∘ β))
        (wedgeLeft R V (r + 1)
          (contractVec R V r (exteriorPower.ιMulti R r (b.coord ∘ α)) ω) ω) =
      ∑ t : Fin (r + 2), (-1 : R) ^ t.val *
        plueckerAltEval (pluckerCoords b (r + 1) ω) (Fin.snoc α (β t)) *
        plueckerAltEval (pluckerCoords b (r + 1) ω) (β ∘ t.succAbove) := by
  rw [pairingDual_ιMulti_wedgeLeft]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [dual_contractVec_eq_pairingDual, wedge_ιMulti_oneEquiv_symm,
    show Fin.snoc (b.coord ∘ α) ((b.coord ∘ β) t) = b.coord ∘ Fin.snoc α (β t) from
      (Fin.comp_snoc b.coord α (β t)).symm,
    Function.comp_assoc b.coord β t.succAbove,
    pairingDual_coord_eq_plueckerAltEval, pairingDual_coord_eq_plueckerAltEval]

/-- Over an arbitrary commutative ring `R`, `(α ⌟ ω) ∧ ω = 0` holds for all `α : ⋀[R]^r V*`
if and only if `pluckerCoords b (r + 1) ω` satisfies `SatisfiesSylvesterPluecker`. -/
theorem contractVec_wedge_eq_zero_iff_sylvesterPluecker {V : Type v} [AddCommGroup V] [Module R V]
    {n r : ℕ} (b : Module.Basis (Fin n) R V) (ω : ⋀[R]^(r + 1) V) :
    (∀ α : ⋀[R]^r (Module.Dual R V), wedgeLeft R V (r + 1) (contractVec R V r α ω) ω = 0) ↔
      SatisfiesSylvesterPluecker (pluckerCoords b (r + 1) ω) := by
  refine ⟨fun h r' hk α β => ?_, fun h α => ?_⟩
  · obtain rfl : r = r' := Nat.succ.inj hk
    dsimp only [SatisfiesSylvesterPluecker]
    rw [← pairingDual_wedgeLeft_contractVec b α β ω,
      h (exteriorPower.ιMulti R r (b.coord ∘ α)), map_zero]
  have hbas (s : Set.powersetCard (Fin n) r) :
      wedgeLeft R V (r + 1) (contractVec R V r ((b.dualBasis.exteriorPower r) s) ω) ω = 0 := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Module.Basis.coe_dualBasis]
    refine (pluckerCoords b (r + 2)).injective (funext fun J => ?_)
    rw [map_zero, Pi.zero_apply, pluckerCoords_apply, exteriorPower.basis_repr_apply,
      exteriorPower.ιMultiDual, exteriorPower.ιMulti_family,
      ofFinEmbEquiv_symm_pluckerIdxEquivPowersetCard J, pairingDual_wedgeLeft_contractVec]
    exact h r rfl (Set.powersetCard.ofFinEmbEquiv.symm s) J.val
  rw [← (b.dualBasis.exteriorPower r).sum_repr α, map_sum, LinearMap.sum_apply, map_sum,
    LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun s _ => by
    rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hbas s, smul_zero]

end PluckerCoords

/-! ### 3. The projective Plücker embedding and its annihilator submodule -/

section PluckerEmbedding

variable {R : Type u} [CommRing R]

/-- The wedge-annihilator submodule `{v : M | wedgeLeft R M k v ω = 0}` of a `k`-vector `ω` over
any commutative ring `R`. -/
def annihilatorSubmodule (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (ω : ⋀[R]^k M) : Submodule R M :=
  LinearMap.ker ((wedgeLeft R M k).flip ω)

/-- Membership in `annihilatorSubmodule R M k ω` means `wedgeLeft R M k v ω = 0`. -/
theorem mem_annihilatorSubmodule_iff {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}
    (ω : ⋀[R]^k M) (v : M) :
    v ∈ annihilatorSubmodule R M k ω ↔ wedgeLeft R M k v ω = 0 :=
  LinearMap.mem_ker

/-- Scaling a `k`-vector `ω` by a unit `c : R` preserves `annihilatorSubmodule R M k ω`. -/
@[simp]
theorem annihilatorSubmodule_smul {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}
    {c : R} (hc : IsUnit c) (ω : ⋀[R]^k M) :
    annihilatorSubmodule R M k (c • ω) = annihilatorSubmodule R M k ω := by
  ext v
  simp only [mem_annihilatorSubmodule_iff, map_smul, hc.smul_eq_zero]

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

private theorem ιMulti_subtype_basis_ne_zero {k : ℕ} (W : Grassmannian K V k)
    (b : Module.Basis (Fin k) K W.submodule) :
    exteriorPower.ιMulti K k (W.submodule.subtype ∘ b) ≠ 0 :=
  ιMulti_ne_zero_of_linearIndependent
    (b.linearIndependent.map' W.submodule.subtype W.submodule.ker_subtype)

private def spanGrassmannian {k : ℕ} {v : Fin k → V}
    (hli : LinearIndependent K v) : Grassmannian K V k :=
  ⟨Submodule.span K (Set.range v), Module.Finite.span_of_finite K (Set.finite_range v),
    (finrank_span_eq_card hli).trans (Fintype.card_fin k)⟩

/-- The projective Plücker embedding `Grassmannian K V k → ℙ K (⋀[K]^k V)`, mapping a
`k`-dimensional subspace `W` to `[b₁ ∧ ⋯ ∧ bₖ]` for any basis `b` of `W`. -/
def pluckerEmbed (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (k : ℕ) (W : Grassmannian K V k) : ℙ K (⋀[K]^k V) :=
  let b : Module.Basis (Fin k) K W.submodule :=
    Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  Projectivization.mk K (exteriorPower.ιMulti K k (W.submodule.subtype ∘ b))
    (ιMulti_subtype_basis_ne_zero W b)

/-- `pluckerEmbed K V k W` equals the projective class of `ιMulti K k (W.submodule.subtype ∘ b')`
for every basis `b'` of `W.submodule`. -/
theorem pluckerEmbed_eq_mk_basis {k : ℕ} (W : Grassmannian K V k)
    (b' : Module.Basis (Fin k) K W.submodule) :
    pluckerEmbed K V k W =
      Projectivization.mk K (exteriorPower.ιMulti K k (W.submodule.subtype ∘ b'))
        (ιMulti_ne_zero_of_linearIndependent
          (b'.linearIndependent.map' W.submodule.subtype W.submodule.ker_subtype)) := by
  let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  change Projectivization.mk K (exteriorPower.ιMulti K k (W.submodule.subtype ∘ b)) _ = _
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨b'.det b, ?_⟩
  rw [← exteriorPower.map_apply_ιMulti W.submodule.subtype b',
    ← exteriorPower.map_apply_ιMulti W.submodule.subtype b, ← map_smul, ιMulti_eq_det_smul b' b]

/-- `pluckerEmbed K V k W` equals the projective class of `ιMulti K k v` for any `k`-tuple `v`
spanning `W.submodule`. -/
theorem pluckerEmbed_eq_mk_span {k : ℕ} (W : Grassmannian K V k) {v : Fin k → V}
    (hspan : W.submodule = Submodule.span K (Set.range v)) :
    pluckerEmbed K V k W =
      Projectivization.mk K (exteriorPower.ιMulti K k v)
        (ιMulti_ne_zero_of_linearIndependent
          (linearIndependent_iff_card_eq_finrank_span.mpr
            ((Fintype.card_fin k).trans (W.finrank_eq.symm.trans
              (congrArg (fun S : Submodule K V => Module.finrank K S) hspan))))) := by
  have hli : LinearIndependent K v :=
    linearIndependent_iff_card_eq_finrank_span.mpr
      ((Fintype.card_fin k).trans (W.finrank_eq.symm.trans
        (congrArg (fun S : Submodule K V => Module.finrank K S) hspan)))
  let b' : Module.Basis (Fin k) K W.submodule :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan.symm)
  have hcomp : W.submodule.subtype ∘ b' = v := by ext i; simp [b', Module.Basis.span_apply]
  rw [pluckerEmbed_eq_mk_basis W b', Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul]; exact congrArg (exteriorPower.ιMulti K k) hcomp.symm⟩

/-- The `1`-dimensional line `(pluckerEmbed K V k W).submodule` in `⋀[K]^k V` is the image of
`⋀[K]^k W.submodule` under `exteriorPower.map k W.submodule.subtype`. -/
theorem submodule_pluckerEmbed {k : ℕ} (W : Grassmannian K V k) :
    (pluckerEmbed K V k W).submodule =
      LinearMap.range (exteriorPower.map k W.submodule.subtype) := by
  let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  rw [pluckerEmbed_eq_mk_basis W b, Projectivization.submodule_mk]
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_range]
    exact ⟨exteriorPower.ιMulti K k b, exteriorPower.map_apply_ιMulti _ _⟩
  · rintro _ ⟨x, rfl⟩
    rw [exteriorPower_top_eq_repr_smul_ιMulti b x, map_smul, exteriorPower.map_apply_ιMulti]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- On `0`-dimensional subspaces, `pluckerEmbed` maps the unique element to `[1]`. -/
theorem pluckerEmbed_zero (W : Grassmannian K V 0) :
    pluckerEmbed K V 0 W = Projectivization.mk K
      ((exteriorPower.zeroEquiv K V).symm 1) (by simp) := by
  let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  rw [pluckerEmbed_eq_mk_basis W b]
  congr 1; apply (exteriorPower.zeroEquiv K V).injective; simp [exteriorPower.zeroEquiv_ιMulti]

/-- On `1`-dimensional subspaces, `pluckerEmbed` agrees with `Grassmannian.equivProjectivization`
composed with `(exteriorPower.oneEquiv K V).symm`. -/
theorem pluckerEmbed_one (W : Grassmannian K V 1) :
    pluckerEmbed K V 1 W =
      Projectivization.map (exteriorPower.oneEquiv K V).symm.toLinearMap
        (exteriorPower.oneEquiv K V).symm.injective
        (Grassmannian.equivProjectivization K V W) := by
  let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  have hb0 : (b 0 : V) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
  have hsub : Grassmannian.equivProjectivization K V W = Projectivization.mk K (b 0 : V) hb0 :=
    Projectivization.submodule_injective (by
      rw [Grassmannian.submodule_equivProjectivization, Projectivization.submodule_mk]
      exact le_antisymm (fun v hv => Submodule.mem_span_singleton.mpr ⟨b.repr ⟨v, hv⟩ 0,
        congrArg Subtype.val (by simpa [Fin.sum_univ_one] using b.sum_repr ⟨v, hv⟩)⟩)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (b 0).property)))
  rw [pluckerEmbed_eq_mk_basis W b, hsub, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by
    rw [one_smul]; apply (exteriorPower.oneEquiv K V).injective
    simp [exteriorPower.oneEquiv_ιMulti]⟩

/-- A vector `v : V` lies in a `k`-dimensional subspace `W` if and only if `v ∧ ω_W = 0` in
`⋀[K]^(k + 1) V`. -/
theorem mem_submodule_iff_wedgeLeft_eq_zero {k : ℕ} (W : Grassmannian K V k)
    (b : Module.Basis (Fin k) K W.submodule) (v : V) :
    v ∈ W.submodule ↔
      wedgeLeft K V k v (exteriorPower.ιMulti K k (W.submodule.subtype ∘ b)) = 0 := by
  constructor
  · intro hv
    refine wedgeLeft_ιMulti_eq_zero_of_mem_span ?_
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    exact hv
  · intro hwedge
    by_contra hv_not
    have hv_span : v ∉ Submodule.span K (Set.range (W.submodule.subtype ∘ b)) := by
      rwa [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
        Submodule.range_subtype]
    have hli : LinearIndependent K (Fin.cons v (W.submodule.subtype ∘ b)) :=
      (b.linearIndependent.map' W.submodule.subtype W.submodule.ker_subtype).finCons hv_span
    rw [wedgeLeft_apply_ιMulti] at hwedge
    exact ιMulti_ne_zero_of_linearIndependent hli hwedge

/-- The wedge-annihilator of `(pluckerEmbed K V k W).rep` recovers `W.submodule`. -/
theorem annihilatorSubmodule_rep_pluckerEmbed {k : ℕ} (W : Grassmannian K V k) :
    annihilatorSubmodule K V k (pluckerEmbed K V k W).rep = W.submodule := by
  let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  rw [pluckerEmbed_eq_mk_basis W b]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K
    (exteriorPower.ιMulti K k (W.submodule.subtype ∘ b)) (ιMulti_subtype_basis_ne_zero W b)
  rw [← ha, Units.smul_def, annihilatorSubmodule_smul a.isUnit]
  ext v; exact (mem_submodule_iff_wedgeLeft_eq_zero W b v).symm

/-- Injectivity of the Plücker embedding `Grassmannian K V k → ℙ K (⋀[K]^k V)` over any field
`K` and arbitrary `K`-vector space `V`. -/
theorem pluckerEmbed_injective (k : ℕ) : Function.Injective (pluckerEmbed K V k) := fun W₁ W₂ h =>
  Grassmannian.ext (by
    rw [← annihilatorSubmodule_rep_pluckerEmbed W₁, ← annihilatorSubmodule_rep_pluckerEmbed W₂, h])

/-- In an ordered basis `e : Module.Basis (Fin n) K V`, the `k`-fold exterior product of the rows
of a full-row-rank `k × n` matrix `M` has `pluckerCoords` equal to `plueckerMinorVec M` and
represents the Plücker image of the row span of `M`. -/
theorem pluckerEmbed_basis_coords {n k : ℕ} (e : Module.Basis (Fin n) K V)
    (M : Matrix (Fin k) (Fin n) K) (hM : Function.Injective M.vecMul) :
    let v : Fin k → V := fun i => ∑ j : Fin n, M i j • e j
    ∃ (hli : LinearIndependent K v) (hne : exteriorPower.ιMulti K k v ≠ 0),
      pluckerCoords e k (exteriorPower.ιMulti K k v) = plueckerMinorVec M ∧
      pluckerEmbed K V k ⟨Submodule.span K (Set.range v),
          Module.Finite.span_of_finite K (Set.finite_range v),
          (finrank_span_eq_card hli).trans (Fintype.card_fin k)⟩ =
        Projectivization.mk K (exteriorPower.ιMulti K k v) hne := by
  intro v
  have hcoord_v (i : Fin k) (j : Fin n) : e.repr (v i) j = M i j := by
    simp [v, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
  have hli : LinearIndependent K v := Fintype.linearIndependent_iff.mpr fun c hc => by
    have hc' : M.vecMul c = 0 := funext fun j => by
      simpa [map_sum, map_smul, hcoord_v, Matrix.vecMul, dotProduct, mul_comm] using
        congrArg (fun x => e.repr x j) hc
    exact congrFun (hM (hc'.trans (Matrix.zero_vecMul M).symm))
  exact ⟨hli, ιMulti_ne_zero_of_linearIndependent hli,
    by rw [pluckerCoords_ιMulti]; congr 1; exact funext fun i => funext (hcoord_v i),
    pluckerEmbed_eq_mk_span _ rfl⟩

end PluckerEmbedding

/-! ### 4. Group equivariance of the Plücker embedding -/

section Equivariance

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Equivariance of the Plücker embedding under any group `G` acting `K`-linearly on `V`. -/
theorem pluckerEmbed_smul {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G K V]
    {k : ℕ} (g : G) (W : Grassmannian K V k) :
    pluckerEmbed K V k (g • W) =
      Projectivization.map
        (exteriorPowerEquiv K k (DistribMulAction.toLinearEquiv K V g)).toLinearMap
        (exteriorPowerEquiv K k (DistribMulAction.toLinearEquiv K V g)).injective
        (pluckerEmbed K V k W) := by
  let e : V ≃ₗ[K] V := DistribMulAction.toLinearEquiv K V g
  let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  let bg := b.map ((e.submoduleMap W.submodule).trans
    (LinearEquiv.ofEq _ _ (Grassmannian.submodule_smul g W).symm))
  rw [pluckerEmbed_eq_mk_basis W b, pluckerEmbed_eq_mk_basis (g • W) bg, Projectivization.map_mk]
  congr 1
  rw [show (g • W).submodule.subtype ∘ bg = e ∘ (W.submodule.subtype ∘ b) from rfl,
    exteriorPowerEquiv_toLinearMap, exteriorPower.map_apply_ιMulti]; rfl

/-- `SL(V)`-equivariance of the Plücker embedding
`pluckerEmbed K V k (g • W) = exteriorPowerSL K V k g • pluckerEmbed K V k W`. -/
theorem pluckerEmbed_smul_SL [Module.Finite K V] {k : ℕ} (g : SpecialLinearGroup K V)
    (W : Grassmannian K V k) :
    pluckerEmbed K V k (g • W) = exteriorPowerSL K V k g • pluckerEmbed K V k W := by
  rw [Projectivization.specialLinearGroup_smul_def]
  change pluckerEmbed K V k (g • W) =
    Projectivization.map (exteriorPowerSL K V k g).toLinearEquiv.toLinearMap
      (exteriorPowerSL K V k g).toLinearEquiv.injective (pluckerEmbed K V k W)
  simp only [exteriorPowerSL_toLinearEquiv]
  exact pluckerEmbed_smul g W

/-- `SL_n(K)`-equivariance of the Plücker embedding on `Fin n → K`. -/
theorem pluckerEmbed_smul_matrixSL {n k : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) K)
    (W : Grassmannian K (Fin n → K) k) :
    pluckerEmbed K (Fin n → K) k (g • W) =
      matrixSLToExteriorPower K n k g • pluckerEmbed K (Fin n → K) k W := by
  have hg : (g • W) = g.toLin'_equiv • W := Grassmannian.ext (by
    simp only [Grassmannian.submodule_smul]
    rfl)
  rw [hg, matrixSLToExteriorPower_eq, pluckerEmbed_smul_SL]

end Equivariance

/-! ### 5. Decomposability criteria, exterior squares, and the Klein quadric -/

section DecomposabilityAndKlein

/-- Decomposability predicate on `⋀[R]^k M`: `ω` is decomposable if it is a scalar multiple of a
pure wedge `exteriorPower.ιMulti R k v`. -/
def IsDecomposable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (ω : ⋀[R]^k M) : Prop :=
  ∃ (c : R) (v : Fin k → M), ω = c • exteriorPower.ιMulti R k v

section GeneralDecomposable

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- Unfolding equivalence for `IsDecomposable`. -/
theorem isDecomposable_iff (k : ℕ) (ω : ⋀[R]^k M) :
    IsDecomposable R M k ω ↔ ∃ (c : R) (v : Fin k → M), ω = c • exteriorPower.ιMulti R k v := by
  unfold IsDecomposable; rfl

/-- The zero `k`-vector is decomposable. -/
@[simp]
theorem isDecomposable_zero_vec (k : ℕ) : IsDecomposable R M k (0 : ⋀[R]^k M) :=
  ⟨0, fun _ => 0, (zero_smul R _).symm⟩

/-- Every pure wedge `exteriorPower.ιMulti R k v` is decomposable. -/
@[simp]
theorem isDecomposable_ιMulti (k : ℕ) (v : Fin k → M) :
    IsDecomposable R M k (exteriorPower.ιMulti R k v) :=
  ⟨1, v, (one_smul R _).symm⟩

/-- Decomposability is preserved under scalar multiplication. -/
theorem isDecomposable_smul {k : ℕ} (a : R) {ω : ⋀[R]^k M} (h : IsDecomposable R M k ω) :
    IsDecomposable R M k (a • ω) := by
  obtain ⟨c, v, rfl⟩ := h; exact ⟨a * c, v, smul_smul a c _⟩

/-- In positive degree `0 < k`, a `k`-vector `ω` is decomposable if and only if it is a pure
wedge `exteriorPower.ιMulti R k v` (the scalar factor can be absorbed into `v 0`). -/
theorem isDecomposable_iff_exists_ιMulti_of_pos {k : ℕ} (hk : 0 < k) (ω : ⋀[R]^k M) :
    IsDecomposable R M k ω ↔ ∃ v : Fin k → M, ω = exteriorPower.ιMulti R k v := by
  refine ⟨fun ⟨c, v, hv⟩ => ⟨Function.update v ⟨0, hk⟩ (c • v ⟨0, hk⟩), ?_⟩,
      fun ⟨v, hv⟩ => ⟨1, v, by rw [one_smul, hv]⟩⟩
  rw [hv, (exteriorPower.ιMulti R k).map_update_smul, Function.update_eq_self]

/-- Every degree-`0` exterior vector is decomposable. -/
@[simp]
theorem isDecomposable_zero_deg (ω : ⋀[R]^0 M) : IsDecomposable R M 0 ω :=
  ⟨exteriorPower.zeroEquiv R M ω, Fin.elim0, by
    apply (exteriorPower.zeroEquiv R M).injective
    simp [exteriorPower.zeroEquiv_ιMulti]⟩

/-- Every degree-`1` exterior vector is decomposable. -/
@[simp]
theorem isDecomposable_one_deg (ω : ⋀[R]^1 M) : IsDecomposable R M 1 ω :=
  ⟨1, ![exteriorPower.oneEquiv R M ω], by
    rw [one_smul]; apply (exteriorPower.oneEquiv R M).injective
    simp [exteriorPower.oneEquiv_ιMulti]⟩

private theorem contractVec_ιMulti_mem_span (r : ℕ) (f : Fin r → Module.Dual R M)
    (v : Fin (r + 1) → M) :
    contractVec R M r (exteriorPower.ιMulti R r f) (exteriorPower.ιMulti R (r + 1) v) ∈
      Submodule.span R (Set.range v) := by
  rw [contractVec_ιMulti_ιMulti]
  exact Submodule.sum_mem _ fun t _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- Every decomposable `(r + 1)`-vector `ω` satisfies `(α ⌟ ω) ∧ ω = 0` for all
`α : ⋀[R]^r (Module.Dual R M)`. -/
theorem wedgeLeft_contractVec_eq_zero_of_isDecomposable {r : ℕ} {ω : ⋀[R]^(r + 1) M}
    (hω : IsDecomposable R M (r + 1) ω) (α : ⋀[R]^r (Module.Dual R M)) :
    wedgeLeft R M (r + 1) (contractVec R M r α ω) ω = 0 := by
  obtain ⟨c, v, rfl⟩ := hω
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  suffices h : wedgeLeft R M (r + 1)
      (contractVec R M r α (exteriorPower.ιMulti R (r + 1) v))
      (exteriorPower.ιMulti R (r + 1) v) = 0 by
    rw [h, smul_zero]
  let L : ⋀[R]^r (Module.Dual R M) →ₗ[R] ⋀[R]^(r + 2) M :=
    (wedgeLeft R M (r + 1)).flip (exteriorPower.ιMulti R (r + 1) v) ∘ₗ
      (contractVec R M r).flip (exteriorPower.ιMulti R (r + 1) v)
  have hL : L = 0 := exteriorPower.linearMap_ext <| AlternatingMap.ext fun f =>
    wedgeLeft_ιMulti_eq_zero_of_mem_span (contractVec_ιMulti_mem_span r f v)
  exact LinearMap.congr_fun hL α

end GeneralDecomposable

section FieldDecomposable

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

private theorem annihilatorSubmodule_iotaMulti_eq_span {k : ℕ} {v : Fin k → V}
    (hne : exteriorPower.ιMulti K k v ≠ 0) :
    annihilatorSubmodule K V k (exteriorPower.ιMulti K k v) = Submodule.span K (Set.range v) ∧
      Module.finrank K (annihilatorSubmodule K V k (exteriorPower.ιMulti K k v)) = k := by
  have hli : LinearIndependent K v :=
    not_not.mp (mt ((exteriorPower.ιMulti K k).map_linearDependent v) hne)
  let W := spanGrassmannian hli
  let b : Module.Basis (Fin k) K W.submodule := Module.Basis.span hli
  have hcomp : W.submodule.subtype ∘ b = v :=
    funext fun i => congrArg Subtype.val (Module.Basis.span_apply hli i)
  have heq : annihilatorSubmodule K V k (exteriorPower.ιMulti K k v) = W.submodule := by
    ext x
    rw [mem_annihilatorSubmodule_iff, ← hcomp, ← mem_submodule_iff_wedgeLeft_eq_zero W b x]
  exact ⟨heq, by rw [heq, W.finrank_eq]⟩

/-- A nonzero `k`-vector `ω : ⋀[K]^k V` is decomposable if and only if `[ω]` lies in the range
of `pluckerEmbed K V k`. -/
theorem isDecomposable_iff_mem_range_pluckerEmbed {k : ℕ} {ω : ⋀[K]^k V} (hω : ω ≠ 0) :
    IsDecomposable K V k ω ↔ Projectivization.mk K ω hω ∈ Set.range (pluckerEmbed K V k) := by
  constructor
  · rintro ⟨c, v, rfl⟩
    have hc : c ≠ 0 := fun h => hω (by simp [h])
    have hne : exteriorPower.ιMulti K k v ≠ 0 := fun h => hω (by simp [h])
    have hli : LinearIndependent K v :=
      not_not.mp (mt ((exteriorPower.ιMulti K k).map_linearDependent v) hne)
    refine ⟨spanGrassmannian hli, ?_⟩
    rw [pluckerEmbed_eq_mk_span _ rfl, Projectivization.mk_eq_mk_iff']
    exact ⟨(Units.mk0 c hc)⁻¹, by simp [smul_smul, inv_mul_cancel₀ hc]⟩
  · rintro ⟨W, hW⟩
    let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
    rw [pluckerEmbed_eq_mk_basis W b, Projectivization.mk_eq_mk_iff] at hW
    obtain ⟨a, ha⟩ := hW
    exact ⟨((a⁻¹ : Kˣ) : K), W.submodule.subtype ∘ b, by
      rw [← ha, Units.smul_def, smul_smul, Units.val_inv_eq_inv_val,
        inv_mul_cancel₀ a.ne_zero, one_smul]⟩

/-- For `ω ≠ 0` and an ordered basis `b : Module.Basis (Fin n) K V`, decomposability of `ω` is
equivalent to `IsPlueckerDecomposable (pluckerCoords b k ω)`. -/
theorem isDecomposable_iff_isPlueckerDecomposable {n k : ℕ} (b : Module.Basis (Fin n) K V)
    {ω : ⋀[K]^k V} (hω : ω ≠ 0) :
    IsDecomposable K V k ω ↔ IsPlueckerDecomposable (pluckerCoords b k ω) := by
  constructor
  · rintro ⟨c, v, rfl⟩
    have hc : c ≠ 0 := fun h => hω (by simp [h])
    have hne : exteriorPower.ιMulti K k v ≠ 0 := fun h => hω (by simp [h])
    have hli : LinearIndependent K v :=
      not_not.mp (mt ((exteriorPower.ιMulti K k).map_linearDependent v) hne)
    let M : Matrix (Fin k) (Fin n) K := fun i j => b.repr (v i) j
    refine ⟨c, M, hc, fun a₁ a₂ hab => ?_, by rw [map_smul, pluckerCoords_ιMulti]⟩
    have hva : ∑ i : Fin k, (a₁ - a₂) i • v i = 0 := by
      apply b.repr.injective; ext j
      simpa [M, map_sum, map_smul, Matrix.vecMul, dotProduct, sub_mul,
        Finset.sum_sub_distrib, mul_comm, sub_eq_zero] using congrFun hab j
    exact sub_eq_zero.mp (funext fun i => (Fintype.linearIndependent_iff.mp hli (a₁ - a₂) hva) i)
  · rintro ⟨c, M, hreal⟩
    let v : Fin k → V := fun i => ∑ j : Fin n, M i j • b j
    refine ⟨c, v, (pluckerCoords b k).injective ?_⟩
    rw [map_smul, pluckerCoords_ιMulti, hreal.eq_smul_minorVec,
      show (fun i j => b.repr (v i) j) = M from funext fun i => funext fun j => by
        simp [v, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]]

private theorem sumExtend_inl {m : ℕ} {u : Fin m → V} (hli : LinearIndependent K u)
    (i : Fin m) : Module.Basis.sumExtend hli (Sum.inl i) = u i := by
  simp only [Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
  rfl

private theorem basis_exteriorPower_repr_eq_zero_of_wedgeLeft {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι K V) {k : ℕ} (ω : ⋀[K]^k V) (S : Set.powersetCard ι k)
    {i : ι} (hi : i ∉ S.val) (hzero : wedgeLeft K V k (b i) ω = 0) :
    (b.exteriorPower k).repr ω S = 0 := by
  classical
  let T : Set.powersetCard ι (k + 1) :=
    ⟨insert i S.val,
      Set.powersetCard.mem_iff.mpr (by rw [Finset.card_insert_of_notMem hi, S.property])⟩
  let eT := Set.powersetCard.ofFinEmbEquiv.symm T
  obtain ⟨t₀, ht₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T i).mpr
    (Finset.mem_insert_self i S.val)
  have hcoord (t : Fin (k + 1)) : b.coord (eT t) (b i) = if t = t₀ then 1 else 0 := by
    rw [b.coord_apply, b.repr_self, Finsupp.single_apply, ← ht₀]
    exact if_congr eT.injective.eq_iff rfl rfl
  have hsum : (∑ t : Fin (k + 1), (-1 : K) ^ t.val * b.coord (eT t) (b i) *
      exteriorPower.pairingDual K V k (exteriorPower.ιMulti K k (b.coord ∘ eT ∘ t.succAbove)) ω) =
      0 := by
    have h0 := congrArg
      (exteriorPower.pairingDual K V (k + 1) (exteriorPower.ιMulti K (k + 1) (b.coord ∘ eT)))
      hzero
    rw [map_zero, pairingDual_ιMulti_wedgeLeft (b.coord ∘ eT) (b i) ω] at h0
    exact h0
  rw [Finset.sum_eq_single t₀ (fun t _ ht => by simp [hcoord t, ht])
    (fun hnot => absurd (Finset.mem_univ t₀) hnot)] at hsum
  simp only [hcoord t₀, ↓reduceIte, mul_one] at hsum
  have hsub : ⇑eT ∘ t₀.succAbove = ⇑(Set.powersetCard.ofFinEmbEquiv.symm S) := by
    have hcard := S.property
    have hmono : StrictMono (eT ∘ t₀.succAbove) := eT.strictMono.comp (Fin.strictMono_succAbove t₀)
    have hmem (a : Fin k) : eT (t₀.succAbove a) ∈ S.val := by
      have hxT : eT (t₀.succAbove a) ∈ T.val :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).mp ⟨t₀.succAbove a, rfl⟩
      rcases Finset.mem_insert.mp hxT with hx | hx
      · exact absurd (eT.injective (hx.trans ht₀.symm)) (t₀.succAbove_ne a)
      · exact hx
    have heq := Finset.orderEmbOfFin_unique hcard hmem hmono
    funext a
    exact (congrFun heq a).trans
      (congrArg (fun (g : Fin k ↪o ι) => g a) (Set.powersetCard.ofFinEmbEquiv_symm_apply S).symm)
  rw [hsub, ← exteriorPower.ιMulti_family, ← exteriorPower.ιMultiDual,
    ← exteriorPower.basis_repr_apply] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

private theorem eq_zero_of_linearIndependent_mem_annihilator {k m : ℕ} (ω : ⋀[K]^k V)
    (hkm : k < m) {u : Fin m → V} (hli : LinearIndependent K u)
    (hu : ∀ j : Fin m, wedgeLeft K V k (u j) ω = 0) : ω = 0 := by
  classical
  let b := Module.Basis.sumExtend hli
  let _sumLin : LinearOrder (Fin m ⊕ Module.Basis.sumExtendIndex hli) :=
    IsWellOrder.linearOrder WellOrderingRel
  refine (b.exteriorPower k).repr.injective (Finsupp.ext fun S => ?_)
  have hlt : S.val.card <
      (Finset.univ.image (Sum.inl : Fin m → Fin m ⊕ Module.Basis.sumExtendIndex hli)).card := by
    rw [S.property, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
    exact hkm
  obtain ⟨x, hx_img, hxS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx_img
  have hzj : wedgeLeft K V k (b (Sum.inl j)) ω = 0 := by
    rw [show b (Sum.inl j) = u j from sumExtend_inl hli j]; exact hu j
  rw [map_zero]
  exact basis_exteriorPower_repr_eq_zero_of_wedgeLeft b ω S hxS hzj

/-- If `ω : ⋀[K]^k V` is nonzero, its wedge-annihilator submodule is finite-dimensional of
dimension at most `k`. -/
theorem finrank_annihilatorSubmodule_le {k : ℕ} {ω : ⋀[K]^k V} (hω : ω ≠ 0) :
    Module.Finite K (annihilatorSubmodule K V k ω) ∧
      Module.finrank K (annihilatorSubmodule K V k ω) ≤ k := by
  classical
  let W := annihilatorSubmodule K V k ω
  let bW := Module.Basis.ofVectorSpace K W
  have hnot : ∀ f : Fin (k + 1) ↪ Module.Basis.ofVectorSpaceIndex K W, False := fun f => by
    let u : Fin (k + 1) → V := fun j => (bW (f j) : V)
    have hli : LinearIndependent K u :=
      (bW.linearIndependent.comp f f.injective).map' W.subtype W.ker_subtype
    exact hω (eq_zero_of_linearIndependent_mem_annihilator ω (Nat.lt_succ_self k) hli fun j =>
      (mem_annihilatorSubmodule_iff ω _).mp (bW (f j)).property)
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex K W) := by
    by_contra hinf
    have : Infinite (Module.Basis.ofVectorSpaceIndex K W) := not_finite_iff_infinite.mp hinf
    exact hnot ((Fin.valEmbedding.trans (Infinite.natEmbedding _)))
  let := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex K W)
  have hfinW : Module.Finite K W := Module.Finite.of_basis bW
  refine ⟨hfinW, ?_⟩
  by_contra hgt
  have hlt : k + 1 ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex K W) := by
    rw [← Module.finrank_eq_card_basis bW]
    exact Nat.lt_of_not_ge hgt
  exact hnot ((Fin.castLEEmb hlt).trans (Fintype.equivFin _).symm.toEmbedding)

/-- A nonzero `k`-vector `ω : ⋀[K]^k V` is decomposable if and only if its wedge-annihilator
submodule has dimension `k`. -/
theorem isDecomposable_iff_finrank_annihilatorSubmodule {k : ℕ} {ω : ⋀[K]^k V} (hω : ω ≠ 0) :
    IsDecomposable K V k ω ↔ Module.finrank K (annihilatorSubmodule K V k ω) = k := by
  classical
  constructor
  · rintro ⟨c, v, rfl⟩
    have hc : c ≠ 0 := fun h => hω (by rw [h, zero_smul])
    obtain ⟨_, hfin⟩ := annihilatorSubmodule_iotaMulti_eq_span (k := k) (v := v)
      (fun h => hω (by rw [h, smul_zero]))
    rw [annihilatorSubmodule_smul hc.isUnit, hfin]
  · intro hdim
    let W := annihilatorSubmodule K V k ω
    have : Module.Finite K W := (finrank_annihilatorSubmodule_le hω).left
    let bW := Module.finBasisOfFinrankEq K W hdim
    let hli := bW.linearIndependent.map' W.subtype W.ker_subtype
    let b := Module.Basis.sumExtend hli
    let _sumLin : LinearOrder (Fin k ⊕ Module.Basis.sumExtendIndex hli) :=
      IsWellOrder.linearOrder WellOrderingRel
    let S₀ : Set.powersetCard (Fin k ⊕ Module.Basis.sumExtendIndex hli) k :=
      ⟨Finset.univ.image Sum.inl, by
        change (Finset.univ.image Sum.inl :
          Finset (Fin k ⊕ Module.Basis.sumExtendIndex hli)).card = k
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]⟩
    have hrep (S : Set.powersetCard (Fin k ⊕ Module.Basis.sumExtendIndex hli) k) (hne : S ≠ S₀) :
        (b.exteriorPower k).repr ω S = 0 := by
      obtain ⟨x, hx0, hxS⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne S₀ S).mp hne.symm
      obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hx0
      exact basis_exteriorPower_repr_eq_zero_of_wedgeLeft b ω S hxS
        (by
          rw [sumExtend_inl hli i₀]
          exact (mem_annihilatorSubmodule_iff ω _).mp (bW i₀).property)
    have hω_eq : ω = ((b.exteriorPower k).repr ω S₀) • b.exteriorPower k S₀ := by
      conv_lhs => rw [← (b.exteriorPower k).linearCombination_repr ω,
        Finsupp.linearCombination_apply, Finsupp.sum]
      rw [Finset.sum_eq_single S₀ (fun S _ hne => by rw [hrep S hne, zero_smul])
        (fun hnot => by rw [Finsupp.notMem_support_iff.mp hnot, zero_smul])]
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family] at hω_eq
    exact ⟨(b.exteriorPower k).repr ω S₀, b ∘ Set.powersetCard.ofFinEmbEquiv.symm S₀, hω_eq⟩

/-- Coordinate-free contraction criterion: `ω : ⋀[K]^(r + 1) V` is decomposable if and only if
`(α ⌟ ω) ∧ ω = 0` for all `α : ⋀[K]^r V*`. -/
theorem isDecomposable_iff_contractVec_wedge {r : ℕ} (ω : ⋀[K]^(r + 1) V) :
    IsDecomposable K V (r + 1) ω ↔
      ∀ α : ⋀[K]^r (Module.Dual K V), wedgeLeft K V (r + 1) (contractVec K V r α ω) ω = 0 := by
  refine ⟨wedgeLeft_contractVec_eq_zero_of_isDecomposable, fun h => ?_⟩
  by_cases hω : ω = 0
  · subst hω; exact isDecomposable_zero_vec (r + 1)
  · classical
    let : LinearOrder (Module.Basis.ofVectorSpaceIndex K V) :=
      IsWellOrder.linearOrder WellOrderingRel
    let b := Module.Basis.ofVectorSpace K V
    obtain ⟨S, hS⟩ : ∃ S, (b.exteriorPower (r + 1)).repr ω S ≠ 0 := by_contra fun hnone =>
      hω ((b.exteriorPower (r + 1)).repr.injective (Finsupp.ext fun S =>
        by_contra fun hne => hnone ⟨S, fun h0 => hne (by simp [h0])⟩))
    let eS := Set.powersetCard.ofFinEmbEquiv.symm S
    let αf (i : Fin (r + 1)) := exteriorPower.ιMulti K r (b.coord ∘ eS ∘ i.succAbove)
    let u (i : Fin (r + 1)) := contractVec K V r (αf i) ω
    have hdiag (i j : Fin (r + 1)) (hij : i ≠ j) : b.coord (eS j) (u i) = 0 := by
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      rw [dual_contractVec_eq_pairingDual, wedge_ιMulti_oneEquiv_symm,
        (exteriorPower.ιMulti K (r + 1)).map_eq_zero_of_eq _
          (by simp [Fin.snoc_castSucc, Fin.snoc_last, ha]) (Fin.castSucc_ne_last a),
        map_zero, LinearMap.zero_apply]
    have hnz (i : Fin (r + 1)) : b.coord (eS i) (u i) ≠ 0 := by
      rw [dual_contractVec_eq_pairingDual, wedge_ιMulti_oneEquiv_symm,
        show Fin.snoc (b.coord ∘ eS ∘ i.succAbove) (b.coord (eS i)) =
            (b.coord ∘ eS) ∘ Fin.cycleIcc i (Fin.last r) from funext fun x =>
          Fin.lastCases (by simp [Fin.cycleIcc_of_last i.le_last])
            (fun k => by
              rw [Fin.snoc_castSucc]
              change (b.coord ∘ eS) (i.succAbove k) =
                (b.coord ∘ eS) (Fin.cycleIcc i (Fin.last r) k.castSucc)
              rw [← Fin.succAbove_last]
              exact congrArg (b.coord ∘ eS)
                (congrFun (Fin.cycleIcc_comp_succAbove i (Fin.last r) i.le_last) k).symm) x,
        (exteriorPower.ιMulti K (r + 1)).map_perm, Units.smul_def, map_zsmul,
        LinearMap.smul_apply, ← exteriorPower.ιMulti_family, ← exteriorPower.ιMultiDual,
        ← exteriorPower.basis_repr_apply, zsmul_eq_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.cycleIcc i (Fin.last r))) with
          hsig | hsig <;>
        simp [hsig, hS]
    have hli : LinearIndependent K u := Fintype.linearIndependent_iff.mpr fun c hc j => by
      have hc' := congrArg (b.coord (eS j)) hc
      rw [map_zero, map_sum, Finset.sum_eq_single j
        (fun i _ hij => by simp [map_smul, hdiag i j hij])
        (fun hnot => absurd (Finset.mem_univ j) hnot)] at hc'
      exact (mul_eq_zero.mp (by simpa [map_smul, smul_eq_mul] using hc')).resolve_right (hnz j)
    have huW : LinearIndependent K (fun i =>
        (⟨u i, (mem_annihilatorSubmodule_iff ω _).mpr (h (αf i))⟩ :
          annihilatorSubmodule K V (r + 1) ω)) :=
      ((annihilatorSubmodule K V (r + 1) ω).subtype.linearIndependent_iff
        (annihilatorSubmodule K V (r + 1) ω).ker_subtype).mp hli
    have : Module.Finite K (annihilatorSubmodule K V (r + 1) ω) :=
      (finrank_annihilatorSubmodule_le hω).left
    exact (isDecomposable_iff_finrank_annihilatorSubmodule hω).mpr
      (le_antisymm (finrank_annihilatorSubmodule_le hω).right
        (by simpa [Fintype.card_fin] using huW.fintype_card_le_finrank))

/-- Quadratic Plücker characterization: relative to `b : Module.Basis (Fin n) K V` over an
arbitrary field `K`, any `ω : ⋀[K]^k V` is decomposable if and only if
`SatisfiesSylvesterPluecker` holds on `pluckerCoords b k ω`. -/
theorem isDecomposable_iff_sylvesterPluecker {n k : ℕ} (b : Module.Basis (Fin n) K V)
    (ω : ⋀[K]^k V) :
    IsDecomposable K V k ω ↔ SatisfiesSylvesterPluecker (pluckerCoords b k ω) := by
  cases k with
  | zero =>
    exact ⟨fun _ _ hk => False.elim (Nat.noConfusion hk), fun _ => isDecomposable_zero_deg ω⟩
  | succ r =>
    exact (isDecomposable_iff_contractVec_wedge ω).trans
      (contractVec_wedge_eq_zero_iff_sylvesterPluecker b ω)

end FieldDecomposable

section ExteriorSquareAndKlein

section GeneralTwo

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every decomposable `k`-vector of degree `k ≥ 1` satisfies `ω ∧ ω = 0` over any commutative
ring `R`. -/
theorem wedge_self_eq_zero_of_isDecomposable {k : ℕ} (hk : 1 ≤ k) {ω : ⋀[R]^k M}
    (hω : IsDecomposable R M k ω) : exteriorPower.wedge R M k k ω ω = 0 := by
  obtain ⟨c, v, rfl⟩ := hω
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
  suffices h : exteriorPower.wedge R M k k (exteriorPower.ιMulti R k v)
      (exteriorPower.ιMulti R k v) = 0 by rw [h, smul_zero]
  apply Subtype.ext
  rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_mul_ιMulti]
  let i₀ : Fin k := ⟨0, hk⟩
  exact (ExteriorAlgebra.ιMulti R (k + k)).map_eq_zero_of_eq (Fin.append v v)
    ((Fin.append_left v v i₀).trans (Fin.append_right v v i₀).symm)
    (fun h => Nat.ne_of_lt hk (by simpa [i₀] using congrArg Fin.val h))

/-- Pairing `ω ∧ ω` against four basis coordinate functionals equals twice the Plücker
quadratic expression in `plueckerAltEval (pluckerCoords b 2 ω)`. -/
theorem pairingDual_wedge_self_two {V : Type v} [AddCommGroup V] [Module R V] {n : ℕ}
    (b : Module.Basis (Fin n) R V) (ω : ⋀[R]^2 V) (f : Fin 4 → Fin n) :
    let q := fun i j => plueckerAltEval (pluckerCoords b 2 ω) ![i, j]
    exteriorPower.pairingDual R V 4 (exteriorPower.ιMulti R 4 (b.coord ∘ f))
        (exteriorPower.wedge R V 2 2 ω ω) =
      2 * (q (f 0) (f 1) * q (f 2) (f 3) - q (f 0) (f 2) * q (f 1) (f 3) +
        q (f 0) (f 3) * q (f 1) (f 2)) := by
  intro q
  rw [pairingDual_wedge_two_two (b.coord ∘ f) ω ω]
  have hp (a c : Fin 4) : exteriorPower.pairingDual R V 2
      (exteriorPower.ιMulti R 2 ![b.coord (f a), b.coord (f c)]) ω = q (f a) (f c) := by
    rw [show ![b.coord (f a), b.coord (f c)] = b.coord ∘ ![f a, f c] from by
      ext i; fin_cases i <;> rfl, pairingDual_coord_eq_plueckerAltEval]
  simp only [Function.comp_apply, hp]
  ring

/-- For `b : Module.Basis (Fin 4) R V` over any commutative ring `R`, the top coordinate of
`ω ∧ ω` equals `2 * kleinQuadric (pluckerCoords b 2 ω)`. -/
theorem kleinQuadric_pluckerCoords_wedge_two {V : Type v} [AddCommGroup V] [Module R V]
    (b : Module.Basis (Fin 4) R V) (ω : ⋀[R]^2 V) :
    pluckerCoords b 4 (exteriorPower.wedge R V 2 2 ω ω) ⟨id, strictMono_id⟩ =
      2 * kleinQuadric (pluckerCoords b 2 ω) := by
  let I₀ : PlueckerIdx 4 4 := ⟨id, strictMono_id⟩
  change pluckerCoords b 4 (exteriorPower.wedge R V 2 2 ω ω) I₀ =
    2 * kleinQuadric (pluckerCoords b 2 ω)
  rw [pluckerCoords_apply b 4 (exteriorPower.wedge R V 2 2 ω ω) I₀,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual, exteriorPower.ιMulti_family,
    ofFinEmbEquiv_symm_pluckerIdxEquivPowersetCard, pairingDual_wedge_self_two b ω id,
    kleinQuadric_eq_altEval]
  rfl

private theorem two_mul_pairingDual_wedgeLeft_contractVec (g : Module.Dual R M)
    (f : Fin 3 → Module.Dual R M) (ω : ⋀[R]^2 M) :
    2 * exteriorPower.pairingDual R M 3 (exteriorPower.ιMulti R 3 f)
        (wedgeLeft R M 2 (contractVec R M 1
          ((exteriorPower.oneEquiv R (Module.Dual R M)).symm g) ω) ω) =
      exteriorPower.pairingDual R M 4 (exteriorPower.ιMulti R 4 (Fin.cons g f))
        (exteriorPower.wedge R M 2 2 ω ω) := by
  rw [pairingDual_wedge_two_two (Fin.cons g f) ω ω, pairingDual_ιMulti_wedgeLeft,
    Fin.sum_univ_three]
  have h1 (t : Fin 3) :
      f t (contractVec R M 1 ((exteriorPower.oneEquiv R (Module.Dual R M)).symm g) ω) =
        exteriorPower.pairingDual R M 2 (exteriorPower.ιMulti R 2 ![g, f t]) ω := by
    rw [dual_contractVec_eq_pairingDual,
      show (exteriorPower.oneEquiv R (Module.Dual R M)).symm g =
        exteriorPower.ιMulti R 1 ![g] from by
          apply (exteriorPower.oneEquiv R _).injective
          simp [exteriorPower.oneEquiv_ιMulti],
      wedge_ιMulti_oneEquiv_symm]
    refine congrArg (fun u => exteriorPower.pairingDual R M 2 (exteriorPower.ιMulti R 2 u) ω)
      (funext fun i => ?_)
    fin_cases i <;> rfl
  simp only [h1]
  have hs0 : (f ∘ Fin.succAbove (0 : Fin 3)) = ![f 1, f 2] := by ext i; fin_cases i <;> rfl
  have hs1 : (f ∘ Fin.succAbove (1 : Fin 3)) = ![f 0, f 2] := by ext i; fin_cases i <;> rfl
  have hs2 : (f ∘ Fin.succAbove (2 : Fin 3)) = ![f 0, f 1] := by ext i; fin_cases i <;> rfl
  have hc2 : Fin.cons (α := fun _ => Module.Dual R M) g f (2 : Fin 4) = f 1 := rfl
  have hc3 : Fin.cons (α := fun _ => Module.Dual R M) g f (3 : Fin 4) = f 2 := rfl
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    show (2 : Fin 3).val = 2 from rfl, neg_one_sq, hs0, hs1, hs2,
    Fin.cons_zero, Fin.cons_one, hc2, hc3]
  ring

end GeneralTwo

section FieldTwo

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- When `2 ≠ 0` in `K`, a bivector `ω : ⋀[K]^2 V` is decomposable if and only if
`ω ∧ ω = 0`. -/
theorem isDecomposable_two_iff_wedge_self_eq_zero (h2 : (2 : K) ≠ 0) (ω : ⋀[K]^2 V) :
    IsDecomposable K V 2 ω ↔ exteriorPower.wedge K V 2 2 ω ω = 0 := by
  refine ⟨wedge_self_eq_zero_of_isDecomposable (Nat.one_le_of_lt Nat.zero_lt_two), fun hw => ?_⟩
  refine (isDecomposable_iff_contractVec_wedge ω).mpr fun α => ?_
  classical
  have : LinearOrder (Module.Basis.ofVectorSpaceIndex K V) :=
    IsWellOrder.linearOrder WellOrderingRel
  let b := Module.Basis.ofVectorSpace K V
  let g := exteriorPower.oneEquiv K (Module.Dual K V) α
  have hα : α = (exteriorPower.oneEquiv K (Module.Dual K V)).symm g :=
    ((exteriorPower.oneEquiv K (Module.Dual K V)).symm_apply_apply α).symm
  refine (b.exteriorPower 3).repr.injective (Finsupp.ext fun s => ?_)
  rw [map_zero, FunLike.coe_zero, Pi.zero_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual, exteriorPower.ιMulti_family, hα]
  refine (mul_eq_zero.mp ?_).resolve_left h2
  change 2 * exteriorPower.pairingDual K V 3 (exteriorPower.ιMulti K 3 _)
      (wedgeLeft K V 2 (contractVec K V 1 ((exteriorPower.oneEquiv K (Module.Dual K V)).symm g) ω)
        ω) = 0
  rw [two_mul_pairingDual_wedgeLeft_contractVec, hw, map_zero]

/-- In `G(2, 4)` over an arbitrary field `K` (including characteristic `2`), `ω : ⋀[K]^2 V` is
decomposable if and only if its Plücker coordinates satisfy the Klein quadric equation. -/
theorem isDecomposable_two_iff_kleinQuadric (b : Module.Basis (Fin 4) K V) (ω : ⋀[K]^2 V) :
    IsDecomposable K V 2 ω ↔ kleinQuadric (pluckerCoords b 2 ω) = 0 := by
  by_cases hω : ω = 0
  · subst hω
    simp [kleinQuadric, map_zero]
  · exact (isDecomposable_iff_isPlueckerDecomposable b hω).trans
      (klein_quadric_g24_decomposable_iff fun h =>
        hω ((pluckerCoords b 2).injective (h.trans (map_zero _).symm)))

/-- Characteristic-2 counterexample verifying that `(isDecomposable_two_iff_wedge_self_eq_zero)`
genuinely needs `(2 : K) ≠ 0`: in characteristic `2`, `e₀ ∧ e₁ + e₂ ∧ e₃` is nonzero and
satisfies `ω ∧ ω = 0`, yet violates the Klein quadric equation and is non-decomposable. -/
private example {K₀ : Type*} [Field K₀] (h2 : (2 : K₀) = 0) :
    let b := Pi.basisFun K₀ (Fin 4)
    let ω : ⋀[K₀]^2 (Fin 4 → K₀) :=
      exteriorPower.ιMulti K₀ 2 ![b 0, b 1] + exteriorPower.ιMulti K₀ 2 ![b 2, b 3]
    ω ≠ 0 ∧ exteriorPower.wedge K₀ (Fin 4 → K₀) 2 2 ω ω = 0 ∧
      kleinQuadric (pluckerCoords b 2 ω) ≠ 0 ∧ ¬ IsDecomposable K₀ (Fin 4 → K₀) 2 ω := by
  intro b ω
  let I₀₁ := plueckerPair4 0 1 (by decide); let I₂₃ := plueckerPair4 2 3 (by decide)
  have hval (J : PlueckerIdx 4 2) : pluckerCoords b 2 ω J =
      (if I₀₁ = J then 1 else 0) + (if I₂₃ = J then 1 else 0) := by
    have hbas {i j : Fin 4} (hij : i < j) : exteriorPower.ιMulti K₀ 2 ![b i, b j] =
        b.exteriorPower 2 (pluckerIdxEquivPowersetCard 4 2 (plueckerPair4 i j hij)) := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
        ofFinEmbEquiv_symm_pluckerIdxEquivPowersetCard]
      congr 1; ext t; fin_cases t <;> rfl
    change pluckerCoords b 2 (exteriorPower.ιMulti K₀ 2 ![b 0, b 1] +
      exteriorPower.ιMulti K₀ 2 ![b 2, b 3]) J = _
    rw [map_add, Pi.add_apply, hbas (by decide : (0 : Fin 4) < 1),
      hbas (by decide : (2 : Fin 4) < 3), pluckerCoords_basis, pluckerCoords_basis]
  have hne_idx : I₀₁ ≠ I₂₃ := fun h => by
    have : (0 : Fin 4) = 2 := congrArg (fun I => I.val 0) h; contradiction
  have hω : ω ≠ 0 := fun h0 => by
    have h0' := congrFun (congrArg (pluckerCoords b 2) h0) I₀₁
    simp only [hval I₀₁, ↓reduceIte, hne_idx.symm, add_zero, map_zero, Pi.zero_apply] at h0'
    exact one_ne_zero h0'
  have hw2 : exteriorPower.wedge K₀ (Fin 4 → K₀) 2 2 ω ω = 0 := by
    apply (pluckerCoords b 4).injective; ext J
    have hJ : J = ⟨id, strictMono_id⟩ := Subtype.ext (funext fun x =>
      congrArg (fun (g : Fin 4 ↪o Fin 4) => g x)
        ((Finset.orderEmbOfFin_unique' (Finset.card_fin 4)
          (f := OrderEmbedding.ofStrictMono J.val J.property)
          (fun _ => Finset.mem_univ _)).trans
          (Finset.orderEmbOfFin_unique' (Finset.card_fin 4)
            (f := OrderEmbedding.ofStrictMono id strictMono_id)
            (fun _ => Finset.mem_univ _)).symm))
    subst hJ
    rw [kleinQuadric_pluckerCoords_wedge_two, h2, zero_mul, map_zero]; rfl
  have hk : kleinQuadric (pluckerCoords b 2 ω) ≠ 0 := by
    have hpair (a₀ b₀ a₁ b₁ : Fin 4) (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
        (plueckerPair4 a₀ b₀ h₀ = plueckerPair4 a₁ b₁ h₁) ↔ a₁ = a₀ ∧ b₁ = b₀ :=
      ⟨fun h => ⟨(congrArg (fun I => I.val 0) h).symm, (congrArg (fun I => I.val 1) h).symm⟩,
        fun ⟨ha, hb⟩ => Subtype.ext (funext fun i => by
          fin_cases i <;> simp [plueckerPair4, ha, hb])⟩
    have hp (a b' : Fin 4) (hab : a < b') : pluckerCoords b 2 ω (plueckerPair4 a b' hab) =
        (if a = 0 ∧ b' = 1 then 1 else 0) + (if a = 2 ∧ b' = 3 then 1 else 0) := by
      rw [hval]
      simp only [I₀₁, I₂₃, hpair]
    dsimp only [kleinQuadric]
    simp [hp]
  exact ⟨hω, hw2, hk, fun hd => hk ((isDecomposable_two_iff_kleinQuadric b ω).mp hd)⟩

end FieldTwo

end ExteriorSquareAndKlein

end DecomposabilityAndKlein

end Cslib.ForMathlib.AlgebraicGeometry.PluckerEmbedding
