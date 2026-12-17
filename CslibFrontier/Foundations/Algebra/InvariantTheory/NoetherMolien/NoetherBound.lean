/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import CslibFrontier.Foundations.Algebra.BooleanCubePolarization
import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution

/-!
# Polynomial Group Actions, the Reynolds Operator, and Emmy Noether's Degree Bound

Defines the left linear action `polyAct` of a matrix representation
`ρ : G →* Matrix.GeneralLinearGroup (Fin n) K` on `MvPolynomial (Fin n) K`, its invariant
subalgebra `invariantSubalgebra ρ`, its degree-`d` homogeneous invariant submodule
`homogInvariants ρ d`, the Reynolds averaging operator `reynoldsOp ρ`, and proves Emmy Noether's
(1915/1916) degree bound and finite-generation theorem in the polarization regime
`∀ m ∈ [1, |G|], (m : K) ≠ 0`.

## Main results

- `Cslib.Algebra.InvariantTheory.polyAct_mul` and
  `Cslib.Algebra.InvariantTheory.mem_invariantSubalgebra_iff`: basic action laws and membership
  characterization for `invariantSubalgebra ρ`.
- `Cslib.Algebra.InvariantTheory.reynoldsOp_isReynoldsProjection`: when `(|G| : K) ≠ 0`,
  `reynoldsOp ρ` satisfies the three Reynolds projection axioms packaged in `IsReynoldsProjection`.
- `Cslib.Algebra.InvariantTheory.invariantSubalgebra_eq_adjoin_totalDegree_le_card`: Emmy
  Noether's / Benson's `≤ |G|` degree bound whenever `∀ m ∈ [1, |G|], (m : K) ≠ 0`, with
  specializations `invariantSubalgebra_eq_adjoin_of_charZero` and
  `invariantSubalgebra_eq_adjoin_of_card_lt_ringChar`.
- `Cslib.Algebra.InvariantTheory.exists_finset_adjoin_eq_invariantSubalgebra`: finite generation
  of `invariantSubalgebra ρ` by invariants of total degree at most `|G|`.

## Implementation notes

The proof of Noether's bound avoids the infinite-field Zariski-density shortcut by combining
`Cslib.Algebra.boolean_cube_polarization` with the orbit elementary symmetric polynomials
`∏_{g ∈ G} (ℓ - polyAct ρ g ℓ) = 0`, so it applies uniformly to finite and infinite fields alike.
Shared homogeneity and monomial-factorization lemmas (`exists_fin_prod_X_eq_monomial`,
`reynoldsOp_isHomogeneous`, `homogInvariants`) are exported for the sibling Molien and classical
representation modules.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.InvariantTheory

open scoped BigOperators
open Cslib.ForMathlib.MvPolynomial (linearSubst linearSubst_one)

universe u v

section PolynomialAction

variable {G : Type u} {K : Type v} [Group G] [CommRing K] {n : ℕ}

/-- Left linear action of `g : G` on `MvPolynomial (Fin n) K` induced by a matrix representation
`ρ : G →* Matrix.GeneralLinearGroup (Fin n) K`. -/
@[expose] noncomputable def polyAct (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) (g : G) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i => ∑ j : Fin n, MvPolynomial.C ((ρ g).val j i) * MvPolynomial.X j

private theorem polyAct_one (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (f : MvPolynomial (Fin n) K) :
    polyAct ρ 1 f = f := by
  change linearSubst (ρ 1).val.transpose f = f
  rw [map_one, Units.val_one, Matrix.transpose_one, linearSubst_one]

/-- Multiplicativity of the left polynomial action `polyAct`. -/
theorem polyAct_mul (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) (g h : G)
    (f : MvPolynomial (Fin n) K) :
    polyAct ρ (g * h) f = polyAct ρ g (polyAct ρ h f) := by
  change linearSubst (ρ (g * h)).val.transpose f =
    linearSubst (ρ g).val.transpose (linearSubst (ρ h).val.transpose f)
  rw [map_mul, Units.val_mul, Matrix.transpose_mul, MvPolynomial.linearSubst_linearSubst]

private theorem polyAct_isHomogeneous {d : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (g : G) {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    (polyAct ρ g f).IsHomogeneous d := by
  simpa only [polyAct, one_mul] using hf.aeval _ fun i =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      MvPolynomial.isHomogeneous_C_mul_X ((ρ g).val j i) j

/-- The invariant subalgebra `K[X]^G` of polynomials fixed by `polyAct ρ g` for all `g : G`. -/
@[expose] noncomputable def invariantSubalgebra (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) :
    Subalgebra K (MvPolynomial (Fin n) K) where
  carrier := {f | ∀ g : G, polyAct ρ g f = f}
  mul_mem' hf hg g := by rw [map_mul, hf g, hg g]
  one_mem' g := map_one (polyAct ρ g)
  add_mem' hf hg g := by rw [map_add, hf g, hg g]
  zero_mem' g := map_zero (polyAct ρ g)
  algebraMap_mem' r g := AlgHom.commutes (polyAct ρ g) r

/-- Membership characterization for `invariantSubalgebra ρ`. -/
@[simp]
theorem mem_invariantSubalgebra_iff (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (f : MvPolynomial (Fin n) K) :
    f ∈ invariantSubalgebra ρ ↔ ∀ g : G, polyAct ρ g f = f :=
  Iff.rfl

private theorem polyAct_homogeneousComponent {d : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) (g : G) (f : MvPolynomial (Fin n) K) :
    polyAct ρ g (MvPolynomial.homogeneousComponent d f) =
      MvPolynomial.homogeneousComponent d (polyAct ρ g f) := by
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent f]
  rw [map_sum, map_sum]
  by_cases hd : d ∈ Finset.range (f.totalDegree + 1)
  · rw [Finset.sum_eq_single d]
    · exact (MvPolynomial.homogeneousComponent_eq_self
        (polyAct_isHomogeneous ρ g (MvPolynomial.homogeneousComponent_isHomogeneous d f))).symm
    · intro k _ hne
      rw [MvPolynomial.homogeneousComponent_of_mem
        (polyAct_isHomogeneous ρ g (MvPolynomial.homogeneousComponent_isHomogeneous k f))]
      exact ite_eq_right hne.symm
    · intro hnot
      exact absurd hd hnot
  · have hlt : f.totalDegree < d := by
      rw [Finset.mem_range] at hd
      omega
    rw [MvPolynomial.homogeneousComponent_eq_zero d f hlt, map_zero]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hne : k ≠ d := fun h => hd (h ▸ hk)
    rw [MvPolynomial.homogeneousComponent_of_mem
      (polyAct_isHomogeneous ρ g (MvPolynomial.homogeneousComponent_isHomogeneous k f))]
    exact ite_eq_right hne.symm

private theorem homogeneousComponent_mem_invariantSubalgebra {d : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) {f : MvPolynomial (Fin n) K}
    (hf : f ∈ invariantSubalgebra ρ) :
    MvPolynomial.homogeneousComponent d f ∈ invariantSubalgebra ρ := by
  intro g
  rw [polyAct_homogeneousComponent, (mem_invariantSubalgebra_iff ρ f).mp hf g]

private theorem exists_finsupp_single_add_of_sum_eq_succ {k : ℕ} (α : Fin n →₀ ℕ)
    (hα : ∑ i : Fin n, α i = k + 1) :
    ∃ (i₀ : Fin n) (α' : Fin n →₀ ℕ),
      Finsupp.single i₀ 1 + α' = α ∧ ∑ i : Fin n, α' i = k := by
  have hex : ∃ i₀ : Fin n, 0 < α i₀ := by
    by_contra h
    push Not at h
    have h0 : ∑ i : Fin n, α i = 0 :=
      Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (h i)
    omega
  rcases hex with ⟨i₀, hi₀⟩
  let α' : Fin n →₀ ℕ := α - Finsupp.single i₀ 1
  have hadd : Finsupp.single i₀ 1 + α' = α := by
    ext i
    simp only [α', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    split_ifs with h
    · subst h
      omega
    · omega
  have hsum' : ∑ i : Fin n, α' i = k := by
    have hsum_add : ∑ i : Fin n, (Finsupp.single i₀ (1 : ℕ) + α') i =
        (∑ i : Fin n, Finsupp.single i₀ (1 : ℕ) i) + ∑ i : Fin n, α' i := by
      simp only [FunLike.coe_add, Pi.add_apply, Finset.sum_add_distrib]
    have hs : ∑ i : Fin n, Finsupp.single i₀ (1 : ℕ) i = 1 := by
      simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hadd, hα, hs] at hsum_add
    omega
  exact ⟨i₀, α', hadd, hsum'⟩

/-- Every degree-`k` unit monomial `monomial α 1` factors as a product of `k` coordinate
indeterminates `∏ r : Fin k, X (v r)`. -/
theorem exists_fin_prod_X_eq_monomial {k : ℕ} (α : Fin n →₀ ℕ) (hα : ∑ i : Fin n, α i = k) :
    ∃ v : Fin k → Fin n,
      (∏ r : Fin k, (MvPolynomial.X (v r) : MvPolynomial (Fin n) K)) =
        MvPolynomial.monomial α (1 : K) := by
  induction k generalizing α with
  | zero =>
    have h0 : α = 0 := by
      ext i
      simp only [FunLike.coe_zero, Pi.zero_apply]
      have hle : α i ≤ ∑ j : Fin n, α j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    refine ⟨Fin.elim0, ?_⟩
    rw [h0, Finset.univ_eq_empty, Finset.prod_empty, MvPolynomial.monomial_zero', map_one]
  | succ k ih =>
    rcases exists_finsupp_single_add_of_sum_eq_succ α hα with ⟨i₀, α', hadd, hsum'⟩
    rcases ih α' hsum' with ⟨v', hv'⟩
    refine ⟨Fin.cons i₀ v', ?_⟩
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [hv', MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hadd]

end PolynomialAction

section GradedSubmodules

/-- The degree-`d` homogeneous component of `invariantSubalgebra ρ`. -/
@[expose] noncomputable def homogInvariants {G : Type u} {K : Type v} [Group G] [Field K] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) (d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) :=
  MvPolynomial.homogeneousSubmodule (Fin n) K d ⊓ (invariantSubalgebra ρ).toSubmodule

/-- Every graded piece `homogInvariants ρ d` is finite-dimensional over `K`. -/
instance instFiniteDimensionalHomogInvariants {G : Type u} {K : Type v} [Group G] [Field K]
    {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) (d : ℕ) :
    FiniteDimensional K (homogInvariants ρ d) :=
  haveI : FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin n) K d) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin n) K d)
  Submodule.finiteDimensional_inf_left
    (MvPolynomial.homogeneousSubmodule (Fin n) K d) (invariantSubalgebra ρ).toSubmodule

end GradedSubmodules

section NoetherBound

variable {G : Type u} {K : Type v} [Group G] [Fintype G] [Field K] {n : ℕ}

/-- The Reynolds averaging operator `|G|⁻¹ • ∑ g : G, polyAct ρ g`. -/
@[expose] noncomputable def reynoldsOp (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) :
    MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K :=
  (Fintype.card G : K)⁻¹ • ∑ g : G, (polyAct ρ g).toLinearMap

/-- The three defining Reynolds-operator axioms for `reynoldsOp ρ`: it lands in
`invariantSubalgebra ρ`, fixes every invariant, and is left `invariantSubalgebra ρ`-linear. -/
structure IsReynoldsProjection (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) : Prop where
  /-- Every averaged polynomial is `G`-invariant. -/
  mem_invariant (f : MvPolynomial (Fin n) K) : reynoldsOp ρ f ∈ invariantSubalgebra ρ
  /-- Averaging fixes every `G`-invariant polynomial. -/
  apply_eq_self {f : MvPolynomial (Fin n) K} :
    f ∈ invariantSubalgebra ρ → reynoldsOp ρ f = f
  /-- Averaging pulls left `G`-invariant factors out of products. -/
  mul_left {f : MvPolynomial (Fin n) K} (h : MvPolynomial (Fin n) K) :
    f ∈ invariantSubalgebra ρ → reynoldsOp ρ (f * h) = f * reynoldsOp ρ h

/-- When `(|G| : K) ≠ 0`, `reynoldsOp ρ` projects onto `invariantSubalgebra ρ` and is
`invariantSubalgebra ρ`-linear. -/
theorem reynoldsOp_isReynoldsProjection (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (hG : (Fintype.card G : K) ≠ 0) : IsReynoldsProjection ρ where
  mem_invariant f g₀ := by
    simp only [reynoldsOp, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
      map_smul, map_sum]
    congr 1
    simp_rw [← polyAct_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g₀) (fun g => polyAct ρ g f)
  apply_eq_self {f} hf := by
    have hinv := (mem_invariantSubalgebra_iff ρ f).mp hf
    simp only [reynoldsOp, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply]
    have hsum : ∑ g : G, polyAct ρ g f = (Fintype.card G : K) • f := by
      simp_rw [hinv]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K]
    rw [hsum, smul_smul, inv_mul_cancel₀ hG, one_smul]
  mul_left {f} h hf := by
    have hinv := (mem_invariantSubalgebra_iff ρ f).mp hf
    simp only [reynoldsOp, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
      map_mul]
    simp_rw [hinv]
    rw [← Finset.mul_sum, ← mul_smul_comm]

/-- `reynoldsOp ρ` preserves homogeneity of degree `d`. -/
theorem reynoldsOp_isHomogeneous {d : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    (reynoldsOp ρ f).IsHomogeneous d := by
  simp only [reynoldsOp, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply]
  exact (MvPolynomial.homogeneousSubmodule (Fin n) K d).smul_mem _
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun g _ => polyAct_isHomogeneous ρ g hf)

/-- The `k`-th elementary symmetric sum over the `G`-orbit of a linear form `ℓ` is `G`-invariant
and homogeneous of degree `k`. -/
private theorem orbitEsymm_mem_invariantSubalgebra_and_isHomogeneous
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) {ℓ : MvPolynomial (Fin n) K}
    (hℓ : ℓ.IsHomogeneous 1) (k : ℕ) :
    (∑ S ∈ (Finset.univ : Finset G).powersetCard k, ∏ g ∈ S, polyAct ρ g ℓ) ∈
        invariantSubalgebra ρ ∧
      (∑ S ∈ (Finset.univ : Finset G).powersetCard k, ∏ g ∈ S, polyAct ρ g ℓ).IsHomogeneous k := by
  classical
  constructor
  · intro g₀
    rw [map_sum]
    refine Finset.sum_bij
      (fun S _ => S.map ⟨(g₀ * ·), mul_right_injective g₀⟩) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.right]⟩
    · intro S₁ _ S₂ _ heq
      ext x
      have hmem := congrArg (fun T => g₀ * x ∈ T) heq
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mul_right_inj,
        exists_eq_right] at hmem
      exact iff_of_eq hmem
    · intro T hT
      refine ⟨T.map ⟨(g₀⁻¹ * ·), mul_right_injective g₀⁻¹⟩, ?_, ?_⟩
      · rw [Finset.mem_powersetCard] at hT ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.right]⟩
      · ext x
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          simpa only [mul_inv_cancel_left] using hy
        · intro hx
          exact ⟨g₀⁻¹ * x, ⟨x, hx, rfl⟩, mul_inv_cancel_left g₀ x⟩
    · intro S _
      rw [map_prod, Finset.prod_map]
      refine Finset.prod_congr rfl fun g _ => (polyAct_mul ρ g₀ g ℓ).symm
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun S hS => ?_
    have hc : S.card = k := (Finset.mem_powersetCard.mp hS).right
    have h1 : k = ∑ _g ∈ S, 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, hc]
    rw [h1]
    exact MvPolynomial.IsHomogeneous.prod S _ (fun _ => 1) fun g _ =>
      polyAct_isHomogeneous ρ g hℓ

/-- The Hilbert ideal generated by homogeneous invariants of positive degree at most `|G|`. -/
private noncomputable def hilbertIdeal (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {q : MvPolynomial (Fin n) K |
    q ∈ invariantSubalgebra ρ ∧ ∃ k ∈ Finset.Icc 1 (Fintype.card G), q.IsHomogeneous k}

private theorem linear_pow_card_mem_hilbertIdeal (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    {ℓ : MvPolynomial (Fin n) K} (hℓ : ℓ.IsHomogeneous 1) :
    ℓ ^ Fintype.card G ∈ hilbertIdeal ρ := by
  classical
  let N := Fintype.card G
  -- Expand the vanishing orbit polynomial `∏_{g ∈ G} (ℓ - g · ℓ) = 0`.
  have hprod0 : ∏ g : G, (-(polyAct ρ g ℓ) + ℓ) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : G)) ?_
    rw [polyAct_one, neg_add_cancel]
  have hexp : ∏ g : G, (-(polyAct ρ g ℓ) + ℓ) =
      ∑ S : Finset G,
        (-1 : MvPolynomial (Fin n) K) ^ S.card * (∏ g ∈ S, polyAct ρ g ℓ) *
          ℓ ^ (N - S.card) := by
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset G).powerset = Finset.univ := by
      ext S
      simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_univ]
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hneg : ∏ g ∈ S, -(polyAct ρ g ℓ) =
        (-1 : MvPolynomial (Fin n) K) ^ S.card * ∏ g ∈ S, polyAct ρ g ℓ := by
      simp_rw [fun g => neg_eq_neg_one_mul (polyAct ρ g ℓ)]
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hrest : ∏ _g ∈ Finset.univ \ S, ℓ = ℓ ^ (N - S.card) := by
      rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ]
    rw [hneg, hrest]
  -- Group terms by subset cardinality `k = S.card`, isolating the `k = 0` term `ℓ ^ N`.
  have hgroup : (∑ S : Finset G,
        (-1 : MvPolynomial (Fin n) K) ^ S.card * (∏ g ∈ S, polyAct ρ g ℓ) *
          ℓ ^ (N - S.card)) =
      ℓ ^ N + ∑ k ∈ Finset.Icc 1 N,
        (-1 : MvPolynomial (Fin n) K) ^ k *
          (∑ S ∈ (Finset.univ : Finset G).powersetCard k, ∏ g ∈ S, polyAct ρ g ℓ) *
          ℓ ^ (N - k) := by
    have hfib : (∑ S : Finset G,
          (-1 : MvPolynomial (Fin n) K) ^ S.card * (∏ g ∈ S, polyAct ρ g ℓ) *
            ℓ ^ (N - S.card)) =
        ∑ k ∈ Finset.range (N + 1),
          ∑ S ∈ (Finset.univ : Finset (Finset G)).filter (fun S => S.card = k),
            (-1 : MvPolynomial (Fin n) K) ^ S.card * (∏ g ∈ S, polyAct ρ g ℓ) *
              ℓ ^ (N - S.card) :=
      (Finset.sum_fiberwise_of_maps_to
        (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))) _).symm
    rw [hfib, Finset.sum_range_succ']
    have h0 : (∑ S ∈ (Finset.univ : Finset (Finset G)).filter (fun S => S.card = 0),
        (-1 : MvPolynomial (Fin n) K) ^ S.card * (∏ g ∈ S, polyAct ρ g ℓ) *
          ℓ ^ (N - S.card)) = ℓ ^ N := by
      have hf0 : (Finset.univ : Finset (Finset G)).filter (fun S => S.card = 0) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
          Finset.mem_singleton]
      rw [hf0, Finset.sum_singleton, Finset.card_empty, pow_zero, Finset.prod_empty,
        mul_one, one_mul, Nat.sub_zero]
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_bij (fun k _ => k + 1) ?_ (fun _ _ _ _ h => by omega) ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc]
      have hlt := Finset.mem_range.mp hk
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      have hpc : (Finset.univ : Finset (Finset G)).filter (fun S => S.card = k + 1) =
          (Finset.univ : Finset G).powersetCard (k + 1) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
      rw [hpc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.mp hS).right]
  -- Every `k ≥ 1` coefficient is a homogeneous invariant of degree `k ≤ N`, hence in
  -- `hilbertIdeal ρ`.
  have hsumJ : (∑ k ∈ Finset.Icc 1 N,
      (-1 : MvPolynomial (Fin n) K) ^ k *
        (∑ S ∈ (Finset.univ : Finset G).powersetCard k, ∏ g ∈ S, polyAct ρ g ℓ) *
        ℓ ^ (N - k)) ∈ hilbertIdeal ρ := by
    refine Ideal.sum_mem _ fun k hk => ?_
    have hck := orbitEsymm_mem_invariantSubalgebra_and_isHomogeneous ρ hℓ k
    have hck_mem :
        (∑ S ∈ (Finset.univ : Finset G).powersetCard k, ∏ g ∈ S, polyAct ρ g ℓ) ∈
          hilbertIdeal ρ :=
      Ideal.subset_span ⟨hck.left, k, hk, hck.right⟩
    rw [mul_assoc, mul_comm ((-1 : MvPolynomial (Fin n) K) ^ k)]
    simpa only [mul_assoc] using
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_right (ℓ ^ (N - k)) _ hck_mem)
  have hneg : ℓ ^ N = -(∑ k ∈ Finset.Icc 1 N,
      (-1 : MvPolynomial (Fin n) K) ^ k *
        (∑ S ∈ (Finset.univ : Finset G).powersetCard k, ∏ g ∈ S, polyAct ρ g ℓ) *
        ℓ ^ (N - k)) :=
    eq_neg_of_add_eq_zero_left (by rw [← hgroup, ← hexp, hprod0])
  rw [hneg]
  exact (hilbertIdeal ρ).neg_mem hsumJ

private theorem prod_X_mem_hilbertIdeal (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card G → (m : K) ≠ 0)
    (v : Fin (Fintype.card G) → Fin n) :
    (∏ r : Fin (Fintype.card G), (MvPolynomial.X (v r) : MvPolynomial (Fin n) K)) ∈
      hilbertIdeal ρ := by
  classical
  let N := Fintype.card G
  let x : Fin N → MvPolynomial (Fin n) K := fun r => MvPolynomial.X (v r)
  -- Polarize the `N`-fold product via Boolean-cube inclusion-exclusion and invert `N!`.
  have hpol : (∑ S : Finset (Fin N), (-1 : MvPolynomial (Fin n) K) ^ (N - S.card) *
      (∑ i ∈ S, x i) ^ N) =
      (N.factorial : MvPolynomial (Fin n) K) * ∏ i : Fin N, x i :=
    Cslib.Algebra.boolean_cube_polarization N x
  have hsumJ : (∑ S : Finset (Fin N), (-1 : MvPolynomial (Fin n) K) ^ (N - S.card) *
      (∑ i ∈ S, x i) ^ N) ∈ hilbertIdeal ρ := by
    refine Ideal.sum_mem _ fun S _ => ?_
    have hlin : (∑ i ∈ S, x i).IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum S x 1 fun i _ => MvPolynomial.isHomogeneous_X K (v i)
    exact Ideal.mul_mem_left _ _ (linear_pow_card_mem_hilbertIdeal ρ hlin)
  rw [hpol] at hsumJ
  have hfac_ne : (N.factorial : K) ≠ 0 := by
    have haux : ∀ k ≤ N, (k.factorial : K) ≠ 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Nat.factorial_succ, Nat.cast_mul]
        exact mul_ne_zero (hchar (m + 1) (by omega) hk) (ih (by omega))
    exact haux N le_rfl
  have hmulJ := Ideal.mul_mem_left (hilbertIdeal ρ) (MvPolynomial.C (N.factorial : K)⁻¹) hsumJ
  have hcast : MvPolynomial.C (N.factorial : K)⁻¹ *
      ((N.factorial : MvPolynomial (Fin n) K) * ∏ i : Fin N, x i) = ∏ i : Fin N, x i := by
    rw [← mul_assoc, ← MvPolynomial.C_eq_natCast, ← map_mul, inv_mul_cancel₀ hfac_ne,
      map_one, one_mul]
  rwa [hcast] at hmulJ

private theorem homogeneous_mem_hilbertIdeal_of_ge {d : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card G → (m : K) ≠ 0)
    (hd : Fintype.card G ≤ d) {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    f ∈ hilbertIdeal ρ := by
  -- First show every unit monomial of degree `k ≥ |G|` lies in `hilbertIdeal ρ` by induction.
  have hmon : ∀ k : ℕ, Fintype.card G ≤ k → ∀ α : Fin n →₀ ℕ, ∑ i : Fin n, α i = k →
      MvPolynomial.monomial α (1 : K) ∈ hilbertIdeal ρ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro α hα
      rcases exists_fin_prod_X_eq_monomial (K := K) α hα with ⟨v, hv⟩
      rw [← hv]
      exact prod_X_mem_hilbertIdeal ρ hchar v
    | succ k hk ih =>
      intro α hα
      rcases exists_finsupp_single_add_of_sum_eq_succ α hα with ⟨i₀, α', hadd, hsum'⟩
      have hmul : MvPolynomial.monomial α (1 : K) =
          MvPolynomial.X i₀ * MvPolynomial.monomial α' (1 : K) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hadd]
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (ih α' hsum')
  -- Sum over the monomial support of `f`.
  rw [f.as_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hdeg : ∑ i : Fin n, m i = d := by
    have hw := hf (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at hw
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hw
    exact hw
  have hsmul : MvPolynomial.monomial m (f.coeff m) =
      MvPolynomial.C (f.coeff m) * MvPolynomial.monomial m (1 : K) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hsmul]
  exact Ideal.mul_mem_left _ _ (hmon d hd m hdeg)

/-- **Emmy Noether's (1915) / Benson (1993) degree bound:** whenever `(|G|! : K) ≠ 0`, the
invariant subalgebra is generated by invariants of total degree at most `|G|`. -/
theorem invariantSubalgebra_eq_adjoin_totalDegree_le_card
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card G → (m : K) ≠ 0) :
    invariantSubalgebra ρ =
      Algebra.adjoin K {f : MvPolynomial (Fin n) K |
        f ∈ invariantSubalgebra ρ ∧ f.totalDegree ≤ Fintype.card G} := by
  let N := Fintype.card G
  let B := Algebra.adjoin K {f : MvPolynomial (Fin n) K |
    f ∈ invariantSubalgebra ρ ∧ f.totalDegree ≤ N}
  have hG : (N : K) ≠ 0 := hchar N Fintype.card_pos le_rfl
  have hRey := reynoldsOp_isReynoldsProjection ρ hG
  refine le_antisymm ?_ (Algebra.adjoin_le fun f hf => hf.left)
  -- Strong induction on the degree `d` of homogeneous invariants.
  have hhom : ∀ d : ℕ, ∀ f : MvPolynomial (Fin n) K,
      f ∈ invariantSubalgebra ρ → f.IsHomogeneous d → f ∈ B := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro f hf hfd
      by_cases hle : d ≤ N
      · exact Algebra.subset_adjoin ⟨hf, le_trans hfd.totalDegree_le hle⟩
      · -- Express `f` in the Hilbert ideal, project homogeneous parts, and apply `reynoldsOp`.
        have hfJ := homogeneous_mem_hilbertIdeal_of_ge ρ hchar (by omega) hfd
        rw [hilbertIdeal, Ideal.span, Submodule.mem_span_set] at hfJ
        rcases hfJ with ⟨c, hc_supp, hcsum⟩
        have hcomp : f = ∑ h ∈ c.support,
            MvPolynomial.homogeneousComponent d (c h * h) := by
          rw [Finsupp.sum] at hcsum
          simp only [smul_eq_mul] at hcsum
          rw [← map_sum, hcsum]
          exact (MvPolynomial.homogeneousComponent_eq_self hfd).symm
        rw [← hRey.apply_eq_self hf, hcomp, map_sum]
        refine Subalgebra.sum_mem B fun h hh => ?_
        rcases hc_supp hh with ⟨hinv, k, hk, hhk⟩
        rw [Finset.mem_Icc] at hk
        have hmul : MvPolynomial.homogeneousComponent d (c h * h) =
            MvPolynomial.homogeneousComponent (d - k) (c h) * h :=
          MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
            hhk (by omega)
        rw [hmul, mul_comm, hRey.mul_left _ hinv]
        refine Subalgebra.mul_mem B ?_ ?_
        · exact Algebra.subset_adjoin ⟨hinv, le_trans hhk.totalDegree_le hk.right⟩
        · exact ih (d - k) (by omega) _
            (hRey.mem_invariant _)
            (reynoldsOp_isHomogeneous ρ (MvPolynomial.homogeneousComponent_isHomogeneous _ _))
  -- Reduce arbitrary invariants to their homogeneous components.
  intro f hf
  rw [← MvPolynomial.sum_homogeneousComponent f]
  exact Subalgebra.sum_mem B fun d _ =>
    hhom d _ (homogeneousComponent_mem_invariantSubalgebra ρ hf)
      (MvPolynomial.homogeneousComponent_isHomogeneous d f)

/-- Characteristic-zero specialization of Noether's `≤ |G|` degree bound. -/
theorem invariantSubalgebra_eq_adjoin_of_charZero [CharZero K]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) :
    invariantSubalgebra ρ =
      Algebra.adjoin K {f : MvPolynomial (Fin n) K |
        f ∈ invariantSubalgebra ρ ∧ f.totalDegree ≤ Fintype.card G} :=
  invariantSubalgebra_eq_adjoin_totalDegree_le_card ρ
    fun m hm1 _ => Nat.cast_ne_zero.mpr (by omega)

/-- Large-characteristic specialization (`Fintype.card G < ringChar K`) of Noether's bound, valid
over finite and infinite fields alike. -/
theorem invariantSubalgebra_eq_adjoin_of_card_lt_ringChar
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) (hchar : Fintype.card G < ringChar K) :
    invariantSubalgebra ρ =
      Algebra.adjoin K {f : MvPolynomial (Fin n) K |
        f ∈ invariantSubalgebra ρ ∧ f.totalDegree ≤ Fintype.card G} :=
  invariantSubalgebra_eq_adjoin_totalDegree_le_card ρ fun m hm1 hm =>
    (CharP.cast_eq_zero_iff K (ringChar K) m).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hm hchar))

/-- Finite generation of `invariantSubalgebra ρ` in degree at most `|G|` when `(|G|! : K) ≠ 0`. -/
theorem exists_finset_adjoin_eq_invariantSubalgebra
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card G → (m : K) ≠ 0) :
    ∃ S : Finset (MvPolynomial (Fin n) K),
      (∀ f ∈ S, f ∈ invariantSubalgebra ρ ∧ f.totalDegree ≤ Fintype.card G) ∧
        Algebra.adjoin K (S : Set (MvPolynomial (Fin n) K)) = invariantSubalgebra ρ := by
  let N := Fintype.card G
  let M : Submodule K (MvPolynomial (Fin n) K) :=
    (Finset.range (N + 1)).sup (homogInvariants ρ)
  -- The finite supremum of `homogInvariants ρ k` for `k ≤ N` is finitely generated.
  have hMfg : M.FG := Submodule.fg_finset_sup _ _ fun k _ =>
    Module.Finite.iff_fg.mp (instFiniteDimensionalHomogInvariants ρ k)
  -- Every element of `M` is an invariant of total degree at most `N`.
  have hMle : ∀ f ∈ M, f ∈ invariantSubalgebra ρ ∧ f.totalDegree ≤ N := by
    have haux : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ N) →
        ∀ f ∈ s.sup (homogInvariants ρ), f ∈ invariantSubalgebra ρ ∧ f.totalDegree ≤ N := by
      intro s hs
      induction s using Finset.induction_on with
      | empty =>
        intro f hf
        rw [Finset.sup_empty, Submodule.mem_bot] at hf
        subst hf
        exact ⟨Subalgebra.zero_mem _, by simp⟩
      | @insert k s _ ih =>
        intro f hf
        rw [Finset.sup_insert, Submodule.mem_sup] at hf
        rcases hf with ⟨a, ha, b, hb, rfl⟩
        have hle_k : k ≤ N := hs k (Finset.mem_insert_self k s)
        have ha_hom : a.IsHomogeneous k := (MvPolynomial.mem_homogeneousSubmodule k a).mp ha.left
        have hb_prop := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)) b hb
        refine ⟨Subalgebra.add_mem _ ha.right hb_prop.left, ?_⟩
        exact le_trans (MvPolynomial.totalDegree_add a b)
          (max_le (le_trans ha_hom.totalDegree_le hle_k) hb_prop.right)
    exact haux (Finset.range (N + 1)) (fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  -- A finite spanning set `S` of `M` generates `invariantSubalgebra ρ` by Noether's bound.
  rcases hMfg with ⟨S, hS⟩
  refine ⟨S, fun f hf => hMle f (hS ▸ Submodule.subset_span hf), ?_⟩
  refine le_antisymm
    (Algebra.adjoin_le fun f hf => (hMle f (hS ▸ Submodule.subset_span hf)).left) ?_
  rw [invariantSubalgebra_eq_adjoin_totalDegree_le_card ρ hchar]
  refine Algebra.adjoin_le fun f hf => ?_
  have hfM : f ∈ M := by
    rw [← MvPolynomial.sum_homogeneousComponent f]
    refine Submodule.sum_mem M fun k hk => ?_
    have hftd : f.totalDegree ≤ N := hf.right
    have hk' : k ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range] at hk ⊢
      omega
    exact Finset.le_sup (f := homogInvariants ρ) hk'
      ⟨MvPolynomial.homogeneousComponent_isHomogeneous k f,
        homogeneousComponent_mem_invariantSubalgebra ρ hf.left⟩
  rw [← hS] at hfM
  have hle_span : Submodule.span K (S : Set (MvPolynomial (Fin n) K)) ≤
      (Algebra.adjoin K (S : Set (MvPolynomial (Fin n) K))).toSubmodule :=
    Submodule.span_le.mpr fun g hg => Algebra.subset_adjoin hg
  exact hle_span hfM

end NoetherBound

end Cslib.Algebra.InvariantTheory
