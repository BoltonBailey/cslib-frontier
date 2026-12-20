/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.BitString.Support.Equiv

/-!
# Multilinear monomial sparsity, restriction, and AND-matrix rank

Every function `g : (ι → Bool) → R` on the Boolean cube over a commutative ring `R` has a unique
multilinear polynomial representation `g(x) = ∑_{S ⊆ ι} α_S x_S`, where the coefficient
`α_S = monomialCoeff g S` is the subset Möbius transform `subsetMobius` of `T ↦ g(1_T)`
(`CslibFrontier.Foundations.BooleanAnalysis.Mobius`).

This module develops the monomial-basis invariants used in Sam McGuire's dimension-free log-rank
and lifting theorems for AND-functions [McGuire2026] (see also [KnopLovettMcGuireYuan2021a],
[KnopLovettMcGuireYuan2021b]):

* **Monomial support and sparsity**: `nonemptyMonomialSupport g` is the family
  `𝓜(g) = {S ⊆ ι : S ≠ ∅, α_S ≠ 0}` of non-constant nonzero monomial supports, and
  `monomialSparsity g = |𝓜(g)|` is the sparsity `spar(g)`. The real `ℓ₁`-norm
  `monomialL1Norm g = ∑_S |α_S|` sums the magnitudes of all monomial coefficients.
* **Induced-subfamily evaluation** ([McGuire2026], Claim 1): for `𝓜[X] = {S ∈ 𝓜 : S ⊆ X}`,
  `g(1_X) = g(0) + ∑_{S ∈ 𝓜(g)[X]} α_S` (`apply_indicator_eq_const_add_sum_induced`), so
  `𝓜(g)[X] = 𝓜(g)[Y]` implies `g(1_X) = g(1_Y)` (`eq_of_inducedFamily_nonemptyMonomialSupport_eq`).
* **One-restriction** (`restrictOnes Z g`): setting coordinates in `Z` to `1` sends each monomial
  `x_S` to `x_{S \ Z}`, so `𝓜(g_Z) ⊆ {S \ Z : S ∈ 𝓜(g)}`, every support in `𝓜(g_Z)` is disjoint
  from `Z`, and neither sparsity nor the monomial `ℓ₁`-norm increases
  (`monomialSparsity_restrictOnes_le`, `monomialL1Norm_restrictOnes_le`).
* **Exact AND-matrix rank identity** ([KnopLovettMcGuireYuan2021b]; [McGuire2026], Section 1):
  factoring `M_{x, y} = g(x ∧ y)` through the invertible subset-zeta / Möbius matrices yields
  `rank(M) = |{S : α_S ≠ 0}| = spar(g) + 1[g(0) ≠ 0]` over any field (`rank_andMatrix_eq`).

## Main definitions

* `Cslib.BitString.monomialCoeff`: the multilinear monomial coefficient `α_S`.
* `Cslib.BitString.monomialSupport`: `{S : α_S ≠ 0}`.
* `Cslib.BitString.nonemptyMonomialSupport`: `𝓜(g) = {S ≠ ∅ : α_S ≠ 0}`.
* `Cslib.BitString.monomialSparsity`: `spar(g) = |𝓜(g)|`.
* `Cslib.BitString.monomialL1Norm`: `‖g‖₁ = ∑_S |α_S|`.
* `Cslib.BitString.inducedFamily`: `𝓜[X] = {S ∈ 𝓜 : S ⊆ X}`.
* `Cslib.BitString.restrictOnes`: setting coordinates in `Z` to `true`, `g_Z(x) = g(x ∨ 1_Z)`.

## Main results

* `Cslib.BitString.eq_sum_monomialCoeff_mul_monomial`, `Cslib.BitString.monomialCoeff_eq_of_eq_sum`:
  existence and uniqueness of the multilinear monomial expansion.
* `Cslib.BitString.apply_indicator_eq_const_add_sum_induced`,
  `Cslib.BitString.eq_of_inducedFamily_nonemptyMonomialSupport_eq`: [McGuire2026], Claim 1.
* `Cslib.BitString.monomialSparsity_eq_zero_iff`: `spar(g) = 0` iff `g` is constant.
* `Cslib.BitString.card_monomialSupport_eq`: `|{S : α_S ≠ 0}| = spar(g) + 1[g(0) ≠ 0]`.
* `Cslib.BitString.card_monomialSupport_le_sum_choose_of_mem_lowDegree`,
  `Cslib.BitString.monomialSparsity_le_pow_of_mem_lowDegree`: degree upper bounds on sparsity.
* `Cslib.BitString.card_monomialSupport_mul_monomial_le`,
  `Cslib.BitString.monomialL1Norm_mul_monomial_le`: multiplying by a monomial does not increase
  support size or `ℓ₁`-norm.
* `Cslib.BitString.monomialCoeff_restrictOnes`,
  `Cslib.BitString.nonemptyMonomialSupport_restrictOnes_subset_image`,
  `Cslib.BitString.monomialSparsity_restrictOnes_le`,
  `Cslib.BitString.monomialL1Norm_restrictOnes_le`: monomial behavior under `restrictOnes`.
* `Cslib.BitString.rank_andMatrix_eq`: over any field, the rank of the AND-lifted matrix
  `(x, y) ↦ g(x ∧ y)` equals `|{S : α_S ≠ 0}|`.

## References

* [S. McGuire, *Dimension-free log-rank and lifting for AND-functions*][McGuire2026]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Guest column: Models of computation between decision
  trees and communication*][KnopLovettMcGuireYuan2021a]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Log-rank and lifting for
  AND-functions*][KnopLovettMcGuireYuan2021b]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators Matrix

section Definitions

variable {ι M α : Type*}

/-- The multilinear monomial coefficient `α_S` of `g : (ι → Bool) → M` at `S : Finset ι`, defined
as the subset Möbius transform of `T ↦ g(1_T)`. -/
@[expose] def monomialCoeff [AddCommGroup M] [DecidableEq ι] (g : (ι → Bool) → M)
    (S : Finset ι) : M :=
  subsetMobius (fun T => g fun i => decide (i ∈ T)) S

/-- All monomial supports `S : Finset ι` with nonzero multilinear coefficient `α_S ≠ 0`. -/
@[expose] noncomputable def monomialSupport [AddCommGroup M] [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → M) : Finset (Finset ι) :=
  open Classical in Finset.univ.filter fun S => monomialCoeff g S ≠ 0

/-- The family `𝓜(g) = {S ⊆ ι : S ≠ ∅, α_S ≠ 0}` of nonempty supports of nonzero monomials of
`g` ([McGuire2026], Section 2.1). -/
@[expose] noncomputable def nonemptyMonomialSupport [AddCommGroup M] [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → M) : Finset (Finset ι) :=
  open Classical in Finset.univ.filter fun S => S.Nonempty ∧ monomialCoeff g S ≠ 0

/-- The monomial sparsity `spar(g) = |{S ⊆ ι : S ≠ ∅, α_S ≠ 0}|` of `g` ([McGuire2026],
Section 1). Constant functions have sparsity `0`. -/
@[expose] noncomputable def monomialSparsity [AddCommGroup M] [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → M) : ℕ :=
  #(nonemptyMonomialSupport g)

/-- The monomial `ℓ₁`-norm `‖g‖₁ = ∑_{S ⊆ ι} |α_S|` of a real function `g` on the cube
([McGuire2026], Section 1). -/
@[expose] noncomputable def monomialL1Norm [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) : ℝ :=
  ∑ S : Finset ι, |monomialCoeff g S|

/-- The subfamily `𝓜[X] = {S ∈ 𝓜 : S ⊆ X}` of sets in `𝓜` contained in `X` ([McGuire2026],
Section 3). -/
@[expose] def inducedFamily [DecidableEq ι] (𝓜 : Finset (Finset ι)) (X : Finset ι) :
    Finset (Finset ι) :=
  𝓜.filter (· ⊆ X)

/-- Restrict `g` by fixing all coordinates in `Z` to `true`: `restrictOnes Z g x = g(x ∨ 1_Z)`.
On set indicators this corresponds to `X ↦ g(X ∪ Z)` ([McGuire2026], Section 2.1). -/
@[expose] def restrictOnes [DecidableEq ι] (Z : Finset ι) (g : (ι → Bool) → α)
    (x : ι → Bool) : α :=
  g fun i => x i || decide (i ∈ Z)

end Definitions

section BasicProperties

variable {ι M R : Type*} [DecidableEq ι]

@[simp]
theorem mem_inducedFamily {𝓜 : Finset (Finset ι)} {X S : Finset ι} :
    S ∈ inducedFamily 𝓜 X ↔ S ∈ 𝓜 ∧ S ⊆ X := by
  simp [inducedFamily]

theorem inducedFamily_mono {𝓜 : Finset (Finset ι)} {X Y : Finset ι} (hXY : X ⊆ Y) :
    inducedFamily 𝓜 X ⊆ inducedFamily 𝓜 Y :=
  fun _ hS => mem_inducedFamily.2 ⟨(mem_inducedFamily.1 hS).1, (mem_inducedFamily.1 hS).2.trans hXY⟩

@[simp]
theorem restrictOnes_empty {α : Type*} (g : (ι → Bool) → α) :
    restrictOnes (∅ : Finset ι) g = g := by
  funext x
  simp [restrictOnes]

theorem restrictOnes_restrictOnes {α : Type*} (Z₁ Z₂ : Finset ι) (g : (ι → Bool) → α) :
    restrictOnes Z₂ (restrictOnes Z₁ g) = restrictOnes (Z₁ ∪ Z₂) g := by
  funext x
  simp only [restrictOnes]
  exact congrArg g <| funext fun i => by grind

section AddCommGroup

variable [AddCommGroup M]

@[simp]
theorem monomialCoeff_empty (g : (ι → Bool) → M) :
    monomialCoeff g ∅ = g (fun _ => false) := by
  simp [monomialCoeff, subsetMobius]

theorem monomialCoeff_add (g h : (ι → Bool) → M) (S : Finset ι) :
    monomialCoeff (fun x => g x + h x) S = monomialCoeff g S + monomialCoeff h S :=
  subsetMobius_add _ _ S

theorem monomialCoeff_sub (g h : (ι → Bool) → M) (S : Finset ι) :
    monomialCoeff (fun x => g x - h x) S = monomialCoeff g S - monomialCoeff h S :=
  subsetMobius_sub _ _ S

theorem monomialCoeff_sum {κ : Type*} (s : Finset κ) (g : κ → (ι → Bool) → M) (S : Finset ι) :
    monomialCoeff (fun x => ∑ k ∈ s, g k x) S = ∑ k ∈ s, monomialCoeff (g k) S :=
  subsetMobius_sum s _ S

theorem monomialCoeff_const (c : M) (S : Finset ι) :
    monomialCoeff (fun _ : ι → Bool => c) S = if S = ∅ then c else 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · rw [ite_eq_right (ne_empty_of_mem hx), monomialCoeff, ← insert_erase hx,
      subsetMobius_insert _ (notMem_erase x S)]
    simp [subsetMobius]

theorem monomialCoeff_const_sub (c : M) (g : (ι → Bool) → M) {S : Finset ι} (hS : S.Nonempty) :
    monomialCoeff (fun x => c - g x) S = -monomialCoeff g S := by
  rw [monomialCoeff_sub, monomialCoeff_const, ite_eq_right hS.ne_empty, zero_sub]

/-- Renaming coordinates along an equivalence `e : ι ≃ κ` maps monomial coefficients via
`Finset.map e.toEmbedding`. -/
theorem monomialCoeff_comp_equiv {κ : Type*} [DecidableEq κ] (e : ι ≃ κ)
    (g : (κ → Bool) → M) (S : Finset ι) :
    monomialCoeff (fun x => g (x ∘ e.symm)) S = monomialCoeff g (S.map e.toEmbedding) := by
  refine Finset.sum_nbij' (·.map e.toEmbedding) (·.map e.symm.toEmbedding)
    (fun _ h => mem_powerset.2 (map_subset_map.2 (mem_powerset.1 h)))
    (fun _ h => mem_powerset.2 fun i hi => by
      simpa [mem_map_equiv] using mem_powerset.1 h (mem_map_equiv.1 hi))
    (fun _ _ => by simp [Finset.map_map])
    (fun _ _ => by simp [Finset.map_map])
    fun T _ => ?_
  simp only [card_map]
  congr 2
  exact funext fun j => by simp [mem_map_equiv]

variable [Fintype ι]

@[simp]
theorem mem_monomialSupport {g : (ι → Bool) → M} {S : Finset ι} :
    S ∈ monomialSupport g ↔ monomialCoeff g S ≠ 0 := by
  classical
  simp [monomialSupport]

@[simp]
theorem mem_nonemptyMonomialSupport {g : (ι → Bool) → M} {S : Finset ι} :
    S ∈ nonemptyMonomialSupport g ↔ S.Nonempty ∧ monomialCoeff g S ≠ 0 := by
  classical
  simp [nonemptyMonomialSupport]

theorem nonemptyMonomialSupport_eq_erase_empty (g : (ι → Bool) → M) :
    nonemptyMonomialSupport g = (monomialSupport g).erase ∅ := by
  ext S
  simp [ne_empty_iff_nonempty]

theorem card_monomialSupport_eq (g : (ι → Bool) → M) [Decidable (g (fun _ => false) ≠ 0)] :
    #(monomialSupport g) =
      monomialSparsity g + if g (fun _ => false) ≠ 0 then 1 else 0 := by
  rw [monomialSparsity, nonemptyMonomialSupport_eq_erase_empty]
  by_cases h0 : g (fun _ => false) ≠ 0
  · rw [ite_eq_left h0, card_erase_add_one (by simpa using h0)]
  · rw [ite_eq_right h0, add_zero, erase_eq_of_notMem (by simpa using h0)]

theorem monomialSparsity_le_card_monomialSupport (g : (ι → Bool) → M) :
    monomialSparsity g ≤ #(monomialSupport g) := by
  rw [monomialSparsity, nonemptyMonomialSupport_eq_erase_empty]
  exact card_le_card (erase_subset _ _)

/-- **[McGuire2026], Claim 1**: evaluating `g` at the indicator `1_X` adds to `g(0)` the sum of
the nonzero non-constant monomial coefficients supported inside `X`. -/
theorem apply_indicator_eq_const_add_sum_induced (g : (ι → Bool) → M) (X : Finset ι) :
    g (fun i => decide (i ∈ X)) =
      g (fun _ => false) +
        ∑ S ∈ inducedFamily (nonemptyMonomialSupport g) X, monomialCoeff g S := by
  classical
  have hinv : g (fun i => decide (i ∈ X)) = ∑ S ∈ X.powerset, monomialCoeff g S :=
    (sum_powerset_subsetMobius (fun T => g fun i => decide (i ∈ T)) X).symm
  rw [hinv, ← add_sum_erase _ _ (empty_mem_powerset X), monomialCoeff_empty]
  congr 1
  rw [← sum_filter_ne_zero]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp [ne_empty_iff_nonempty, and_comm, and_left_comm, and_assoc]

/-- **[McGuire2026], Claim 1 (equality consequence)**: if `X` and `Y` induce the same subfamily of
non-constant monomial supports of `g`, then `g(1_X) = g(1_Y)`. -/
theorem eq_of_inducedFamily_nonemptyMonomialSupport_eq {g : (ι → Bool) → M} {X Y : Finset ι}
    (h : inducedFamily (nonemptyMonomialSupport g) X =
      inducedFamily (nonemptyMonomialSupport g) Y) :
    g (fun i => decide (i ∈ X)) = g (fun i => decide (i ∈ Y)) := by
  rw [apply_indicator_eq_const_add_sum_induced g X,
    apply_indicator_eq_const_add_sum_induced g Y, h]

theorem nonemptyMonomialSupport_eq_empty_iff (g : (ι → Bool) → M) :
    nonemptyMonomialSupport g = ∅ ↔ ∀ x y : ι → Bool, g x = g y := by
  constructor
  · intro hempty x y
    have hval (z : ι → Bool) : g z = g (fun _ => false) := by
      simpa [hempty, inducedFamily, supportEquiv.left_inv z] using
        apply_indicator_eq_const_add_sum_induced g (supportEquiv z)
    exact (hval x).trans (hval y).symm
  · intro hconst
    rw [show g = fun _ => g (fun _ => false) from funext fun x => hconst x _]
    ext S
    simp only [mem_nonemptyMonomialSupport, notMem_empty, iff_false, not_and]
    exact fun hS => by simp [monomialCoeff_const, hS.ne_empty]

/-- `spar(g) = 0` if and only if `g` is constant. -/
theorem monomialSparsity_eq_zero_iff (g : (ι → Bool) → M) :
    monomialSparsity g = 0 ↔ ∀ x y : ι → Bool, g x = g y := by
  rw [monomialSparsity, card_eq_zero, nonemptyMonomialSupport_eq_empty_iff]

theorem nonemptyMonomialSupport_const_sub (c : M) (g : (ι → Bool) → M) :
    nonemptyMonomialSupport (fun x => c - g x) = nonemptyMonomialSupport g := by
  ext S
  simp only [mem_nonemptyMonomialSupport]
  exact and_congr_right fun hS => by rw [monomialCoeff_const_sub c g hS, neg_ne_zero]

theorem monomialSparsity_const_sub (c : M) (g : (ι → Bool) → M) :
    monomialSparsity (fun x => c - g x) = monomialSparsity g := by
  rw [monomialSparsity, nonemptyMonomialSupport_const_sub, monomialSparsity]

theorem card_monomialSupport_add_le (g h : (ι → Bool) → M) :
    #(monomialSupport fun x => g x + h x) ≤ #(monomialSupport g) + #(monomialSupport h) := by
  refine (card_le_card fun S hS => ?_).trans (card_union_le _ _)
  simp only [mem_monomialSupport, mem_union, monomialCoeff_add] at hS ⊢
  exact not_and_or.1 fun ⟨h1, h2⟩ => hS (by rw [h1, h2, add_zero])

theorem card_monomialSupport_sub_le (g h : (ι → Bool) → M) :
    #(monomialSupport fun x => g x - h x) ≤ #(monomialSupport g) + #(monomialSupport h) := by
  refine (card_le_card fun S hS => ?_).trans (card_union_le _ _)
  simp only [mem_monomialSupport, mem_union, monomialCoeff_sub] at hS ⊢
  exact not_and_or.1 fun ⟨h1, h2⟩ => hS (by rw [h1, h2, sub_zero])

theorem card_monomialSupport_const_le (c : M) :
    #(monomialSupport fun _ : ι → Bool => c) ≤ 1 := by
  refine (card_le_card fun S hS => ?_).trans_eq (card_singleton ∅)
  simp only [mem_monomialSupport, monomialCoeff_const, mem_singleton] at hS ⊢
  exact of_not_not fun h => hS (ite_eq_right h)

theorem monomialSparsity_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (g : (κ → Bool) → M) :
    monomialSparsity (fun x => g (x ∘ e.symm)) = monomialSparsity g := by
  refine Finset.card_nbij' (·.map e.toEmbedding) (·.map e.symm.toEmbedding)
    (fun S hS => ?_) (fun T hT => ?_)
    (fun _ _ => by simp [Finset.map_map]) (fun _ _ => by simp [Finset.map_map])
  · have ⟨h1, h2⟩ := mem_nonemptyMonomialSupport.1 hS
    exact mem_nonemptyMonomialSupport.2 ⟨h1.map, by rwa [← monomialCoeff_comp_equiv]⟩
  · have ⟨h1, h2⟩ := mem_nonemptyMonomialSupport.1 hT
    refine mem_nonemptyMonomialSupport.2 ⟨h1.map, ?_⟩
    rw [monomialCoeff_comp_equiv, Finset.map_map]
    simpa using h2

end AddCommGroup

section CommRing

variable [CommRing R]

theorem monomialCoeff_const_mul (c : R) (g : (ι → Bool) → R) (S : Finset ι) :
    monomialCoeff (fun x => c * g x) S = c * monomialCoeff g S :=
  subsetMobius_const_mul c _ S

theorem monomialCoeff_monomial (U S : Finset ι) :
    monomialCoeff (monomial R U) S = if U = S then 1 else 0 :=
  subsetMobius_monomial U S

/-- Evaluating `monomial R S` after setting coordinates in `Z` to `1` yields
`monomial R (S \ Z)`. -/
theorem monomial_restrictOnes (Z S : Finset ι) (x : ι → Bool) :
    restrictOnes Z (monomial R S) x = monomial R (S \ Z) x := by
  simp only [restrictOnes, monomial_apply, Bool.or_eq_true, decide_eq_true_eq]
  exact if_congr ⟨fun h i hi => (h i (mem_sdiff.1 hi).1).resolve_right (mem_sdiff.1 hi).2,
    fun h i hi => or_iff_not_imp_right.2 fun hiZ => h i (mem_sdiff.2 ⟨hi, hiZ⟩)⟩ rfl rfl

variable [Fintype ι]

/-- Multilinear monomial expansion: `g x = ∑ S, monomialCoeff g S * monomial R S x`. -/
theorem eq_sum_monomialCoeff_mul_monomial (g : (ι → Bool) → R) (x : ι → Bool) :
    g x = ∑ S : Finset ι, monomialCoeff g S * monomial R S x := by
  simpa [monomialCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    congrFun (eq_sum_subsetMobius_smul_monomial g) x

private theorem eq_sum_monomialSupport (g : (ι → Bool) → R) (x : ι → Bool) :
    g x = ∑ S ∈ monomialSupport g, monomialCoeff g S * monomial R S x := by
  rw [eq_sum_monomialCoeff_mul_monomial g x]
  exact (sum_subset (subset_univ _) fun S _ hS => by
    simp [not_not.1 (mt mem_monomialSupport.2 hS)]).symm

/-- Uniqueness of multilinear monomial coefficients: any expansion `g x = ∑ S, c S * x_S`
satisfies `c S = monomialCoeff g S`. -/
theorem monomialCoeff_eq_of_eq_sum {g : (ι → Bool) → R} {c : Finset ι → R}
    (h : ∀ x, g x = ∑ S : Finset ι, c S * monomial R S x) (T : Finset ι) :
    monomialCoeff g T = c T := by
  rw [show g = _ from funext h, monomialCoeff_sum]
  simp [monomialCoeff_const_mul, monomialCoeff_monomial]

private theorem monomialSupport_sum_mul_monomial_subset {κ : Type*} (s : Finset κ)
    (c : κ → R) (f : κ → Finset ι) :
    monomialSupport (fun x => ∑ p ∈ s, c p * monomial R (f p) x) ⊆ s.image f := by
  intro U hU
  rw [mem_monomialSupport, monomialCoeff_sum] at hU
  obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero hU
  rw [monomialCoeff_const_mul, monomialCoeff_monomial] at hne
  exact mem_image.2 ⟨p, hp, of_not_not fun h => hne (by rw [ite_eq_right h, mul_zero])⟩

theorem monomialSparsity_bitVal_not (f : (ι → Bool) → Bool) :
    monomialSparsity (fun x => bitVal R (!f x)) = monomialSparsity (fun x => bitVal R (f x)) :=
  (congrArg monomialSparsity <| funext fun x => bitVal_not (R := R) (f x)).trans
    (monomialSparsity_const_sub 1 _)

/-- A function of degree at most `D` has at most `∑_{k ≤ D} C(|ι|, k)` nonzero monomials. -/
theorem card_monomialSupport_le_sum_choose_of_mem_lowDegree {D : ℕ} {g : (ι → Bool) → R}
    (hg : g ∈ lowDegree R ι D) :
    #(monomialSupport g) ≤ ∑ k ∈ range (D + 1), (Fintype.card ι).choose k :=
  (card_le_card fun S hS => mem_filter.2 ⟨mem_univ S, not_lt.1 fun hlt =>
    mem_monomialSupport.1 hS (subsetMobius_eq_zero_of_mem_lowDegree hg hlt)⟩).trans_eq
    (Finset.card_filter_card_le_eq_sum_choose D)

/-- A function of degree at most `D` has monomial sparsity at most `(|ι| + 1) ^ D`. -/
theorem monomialSparsity_le_pow_of_mem_lowDegree {D : ℕ} {g : (ι → Bool) → R}
    (hg : g ∈ lowDegree R ι D) :
    monomialSparsity g ≤ (Fintype.card ι + 1) ^ D :=
  (monomialSparsity_le_card_monomialSupport g).trans <|
    (card_monomialSupport_le_sum_choose_of_mem_lowDegree hg).trans <|
      (Finset.card_filter_card_le_eq_sum_choose D).symm.trans_le (card_filter_card_le_le_pow D)

/-- Multiplying `g` by the monomial `x_U` shifts each coefficient `α_S` onto `S ∪ U`. -/
theorem monomialCoeff_mul_monomial (U : Finset ι) (g : (ι → Bool) → R) (T : Finset ι) :
    monomialCoeff (fun x => monomial R U x * g x) T =
      ∑ S ∈ univ.filter (fun S : Finset ι => S ∪ U = T), monomialCoeff g S := by
  refine monomialCoeff_eq_of_eq_sum
    (c := fun T => ∑ S ∈ univ.filter (fun S : Finset ι => S ∪ U = T), monomialCoeff g S)
    (fun x => ?_) T
  calc monomial R U x * g x
      = ∑ S : Finset ι, monomialCoeff g S * monomial R (S ∪ U) x := by
        rw [eq_sum_monomialCoeff_mul_monomial g x, mul_sum]
        refine sum_congr rfl fun S _ => ?_
        have hmul := congrFun (monomial_mul (R := R) S U) x
        simp only [Pi.mul_apply] at hmul
        rw [← hmul]
        ring
    _ = _ := by
        simp_rw [sum_mul]
        rw [← sum_fiberwise_of_maps_to (g := (· ∪ U)) (fun _ _ => mem_univ _)]
        exact sum_congr rfl fun T _ => sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2]

theorem card_monomialSupport_mul_monomial_le (U : Finset ι) (g : (ι → Bool) → R) :
    #(monomialSupport fun x => monomial R U x * g x) ≤ #(monomialSupport g) := by
  refine (card_le_card fun T hT => ?_).trans (card_image_le (f := (· ∪ U)))
  rw [mem_monomialSupport, monomialCoeff_mul_monomial] at hT
  obtain ⟨S, hS, hne⟩ := exists_ne_zero_of_sum_ne_zero hT
  exact mem_image.2 ⟨S, mem_monomialSupport.2 hne, (mem_filter.1 hS).2⟩

/-- Multiplying two functions multiplies their monomial support sizes at most: every nonzero
monomial of `g * h` is `S ∪ T` for nonzero monomials `S` of `g` and `T` of `h`. -/
theorem card_monomialSupport_mul_le (g h : (ι → Bool) → R) :
    #(monomialSupport fun x => g x * h x) ≤ #(monomialSupport g) * #(monomialSupport h) := by
  have hexp : (fun x => g x * h x) = fun x =>
      ∑ p ∈ monomialSupport g ×ˢ monomialSupport h,
        (monomialCoeff g p.1 * monomialCoeff h p.2) * monomial R (p.1 ∪ p.2) x := by
    funext x
    rw [eq_sum_monomialSupport g x, eq_sum_monomialSupport h x, sum_mul_sum, Finset.sum_product]
    refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
    have hmul := congrFun (monomial_mul (R := R) S T) x
    simp only [Pi.mul_apply] at hmul
    rw [← hmul]
    ring
  rw [hexp]
  exact (card_le_card (monomialSupport_sum_mul_monomial_subset _ _ _)).trans
    (card_image_le.trans_eq (card_product _ _))

/-- A finite product of functions has monomial support size at most the product of their support
sizes. -/
theorem card_monomialSupport_prod_le {κ : Type*} (s : Finset κ)
    (g : κ → (ι → Bool) → R) :
    #(monomialSupport fun x => ∏ j ∈ s, g j x) ≤ ∏ j ∈ s, #(monomialSupport (g j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [prod_empty] using card_monomialSupport_const_le (ι := ι) (1 : R)
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (card_monomialSupport_mul_le (g a) (fun x => ∏ j ∈ s, g j x)).trans
      (Nat.mul_le_mul_left _ ih)

/-- Composition bound for monomial support size: composing `f : (κ → Bool) → R` with Boolean
functions `g : κ → (ι → Bool) → Bool` yields support size at most
`∑ T ∈ monomialSupport f, ∏ j ∈ T, #(monomialSupport (bitVal R ∘ g j))`. -/
theorem card_monomialSupport_comp_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : (κ → Bool) → R) (g : κ → (ι → Bool) → Bool) :
    #(monomialSupport fun x => f (fun j => g j x)) ≤
      ∑ T ∈ monomialSupport f, ∏ j ∈ T, #(monomialSupport fun x => bitVal R (g j x)) := by
  rw [show (fun x => f (fun j => g j x)) = fun x =>
      ∑ T ∈ monomialSupport f, monomialCoeff f T * ∏ j ∈ T, bitVal R (g j x) from
        funext fun x => eq_sum_monomialSupport f _]
  induction (monomialSupport f) using Finset.induction_on with
  | empty => simp [monomialSupport, monomialCoeff_const]
  | @insert T s hT ih =>
    simp only [sum_insert hT]
    refine (card_monomialSupport_add_le _ _).trans (Nat.add_le_add ?_ ih)
    refine (card_le_card fun S hS => ?_).trans
      (card_monomialSupport_prod_le T fun j x => bitVal R (g j x))
    rw [mem_monomialSupport, monomialCoeff_const_mul] at hS
    exact mem_monomialSupport.2 (right_ne_zero_of_mul hS)

/-- Pulling a function back along an embedding `e : κ ↪ ι` maps its monomial support into the
image under `Finset.map e`. -/
theorem monomialSupport_comp_embedding_subset {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ↪ ι) (g : (κ → Bool) → R) :
    monomialSupport (fun x : ι → Bool => g (x ∘ e)) ⊆
      (monomialSupport g).image (fun S => S.map e) := by
  have hexp : (fun x : ι → Bool => g (x ∘ e)) =
      fun x => ∑ S ∈ monomialSupport g, monomialCoeff g S * monomial R (S.map e) x := by
    funext x
    rw [eq_sum_monomialSupport g (x ∘ e)]
    exact sum_congr rfl fun S _ => by simp [monomial, Finset.prod_map]
  rw [hexp]
  exact monomialSupport_sum_mul_monomial_subset _ _ _

/-- Pulling a function back along an embedding `e : κ ↪ ι` does not increase its monomial support
size. -/
theorem card_monomialSupport_comp_embedding_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ↪ ι) (g : (κ → Bool) → R) :
    #(monomialSupport fun x : ι → Bool => g (x ∘ e)) ≤ #(monomialSupport g) :=
  (card_le_card (monomialSupport_comp_embedding_subset e g)).trans card_image_le

/-- Setting coordinates in `Z` to `1` sends each monomial `x_S` to `x_{S \ Z}`: the coefficient
of `T` in `g_Z` is `∑_{S : S \ Z = T} α_S` when `T` is disjoint from `Z`, and `0` otherwise. -/
theorem monomialCoeff_restrictOnes (Z : Finset ι) (g : (ι → Bool) → R) (T : Finset ι) :
    monomialCoeff (restrictOnes Z g) T =
      if Disjoint T Z then
        ∑ S ∈ univ.filter (fun S : Finset ι => S \ Z = T), monomialCoeff g S
      else 0 := by
  refine monomialCoeff_eq_of_eq_sum
    (c := fun T => if Disjoint T Z then
      ∑ S ∈ univ.filter (fun S : Finset ι => S \ Z = T), monomialCoeff g S else 0)
    (fun x => ?_) T
  calc restrictOnes Z g x
      = ∑ S : Finset ι, monomialCoeff g S * monomial R (S \ Z) x := by
        rw [restrictOnes, eq_sum_monomialCoeff_mul_monomial g]
        exact sum_congr rfl fun S _ => by rw [← monomial_restrictOnes Z S x, restrictOnes]
    _ = _ := by
        rw [← sum_fiberwise_of_maps_to (g := (· \ Z)) (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun T _ => ?_
        split_ifs with hT
        · rw [sum_mul]
          exact sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2]
        · rw [zero_mul]
          exact sum_eq_zero fun S hS => absurd ((mem_filter.1 hS).2 ▸ sdiff_disjoint) hT

/-- Every monomial support of `restrictOnes Z g` is disjoint from `Z`. -/
theorem disjoint_of_mem_nonemptyMonomialSupport_restrictOnes {Z : Finset ι} {g : (ι → Bool) → R}
    {T : Finset ι} (hT : T ∈ nonemptyMonomialSupport (restrictOnes Z g)) :
    Disjoint T Z :=
  of_not_not fun h => (mem_nonemptyMonomialSupport.1 hT).2
    ((monomialCoeff_restrictOnes Z g T).trans (ite_eq_right h))

/-- Every non-constant monomial support of `restrictOnes Z g` arises as `S \ Z` for some
non-constant monomial support `S` of `g` ([McGuire2026], Section 4). -/
theorem nonemptyMonomialSupport_restrictOnes_subset_image (Z : Finset ι) (g : (ι → Bool) → R) :
    nonemptyMonomialSupport (restrictOnes Z g) ⊆
      (nonemptyMonomialSupport g).image (· \ Z) := by
  intro T hT
  have hdisj := disjoint_of_mem_nonemptyMonomialSupport_restrictOnes hT
  rw [mem_nonemptyMonomialSupport, monomialCoeff_restrictOnes, ite_eq_left hdisj] at hT
  obtain ⟨S, hS, hne⟩ := exists_ne_zero_of_sum_ne_zero hT.2
  have hST := (mem_filter.1 hS).2
  exact mem_image.2 ⟨S, mem_nonemptyMonomialSupport.2 ⟨hT.1.mono (hST ▸ sdiff_subset), hne⟩, hST⟩

/-- Restricting coordinates to `1` does not increase monomial sparsity
([McGuire2026], Section 4). -/
theorem monomialSparsity_restrictOnes_le (Z : Finset ι) (g : (ι → Bool) → R) :
    monomialSparsity (restrictOnes Z g) ≤ monomialSparsity g :=
  (card_le_card (nonemptyMonomialSupport_restrictOnes_subset_image Z g)).trans card_image_le

end CommRing

section L1Norm

variable [Fintype ι]

theorem monomialL1Norm_const (c : ℝ) : monomialL1Norm (fun _ : ι → Bool => c) = |c| := by
  simp [monomialL1Norm, monomialCoeff_const, apply_ite abs]

theorem monomialL1Norm_add_le (g h : (ι → Bool) → ℝ) :
    monomialL1Norm (fun x => g x + h x) ≤ monomialL1Norm g + monomialL1Norm h := by
  simp only [monomialL1Norm, monomialCoeff_add, ← sum_add_distrib]
  exact sum_le_sum fun S _ => abs_add_le _ _

theorem monomialL1Norm_sub_le (g h : (ι → Bool) → ℝ) :
    monomialL1Norm (fun x => g x - h x) ≤ monomialL1Norm g + monomialL1Norm h := by
  simp only [monomialL1Norm, monomialCoeff_sub, ← sum_add_distrib]
  exact sum_le_sum fun S _ => abs_sub _ _

theorem monomialL1Norm_mul_monomial_le (U : Finset ι) (g : (ι → Bool) → ℝ) :
    monomialL1Norm (fun x => monomial ℝ U x * g x) ≤ monomialL1Norm g :=
  (sum_le_sum fun _ _ => (monomialCoeff_mul_monomial U g _).symm ▸ abs_sum_le_sum_abs _ _).trans_eq
    (sum_fiberwise_of_maps_to (g := (· ∪ U)) (fun _ _ => mem_univ _) _)

theorem monomialL1Norm_restrictOnes_le (Z : Finset ι) (g : (ι → Bool) → ℝ) :
    monomialL1Norm (restrictOnes Z g) ≤ monomialL1Norm g := by
  refine (sum_le_sum fun T _ => ?_).trans_eq
    (sum_fiberwise_of_maps_to (g := (· \ Z)) (fun _ _ => mem_univ _) _)
  simp only [monomialCoeff_restrictOnes]
  split_ifs
  · exact abs_sum_le_sum_abs _ _
  · simpa using sum_nonneg fun _ _ => abs_nonneg _

end L1Norm

section AndRank

variable {F : Type*} [Field F] [Fintype ι]

/-- **Exact AND-matrix rank identity** ([KnopLovettMcGuireYuan2021b]; [McGuire2026], Section 1):
over any field `F`, the matrix `M_{x, y} = g (x ∧ y)` factors as `Z * diag(α) * Zᵀ`, where the
subset-zeta matrix `Z_{x, S} = x_S` is inverted by the subset-Möbius matrix. Hence
`rank M = |{S : α_S ≠ 0}|`. -/
theorem rank_andMatrix_eq (g : (ι → Bool) → F) :
    (Matrix.of fun x y : ι → Bool => g (fun i => x i && y i)).rank = #(monomialSupport g) := by
  classical
  let Z : Matrix (ι → Bool) (Finset ι) F := Matrix.of fun x S => monomial F S x
  let D : Matrix (Finset ι) (Finset ι) F := Matrix.diagonal (monomialCoeff g)
  let M : Matrix (Finset ι) (ι → Bool) F := Matrix.of fun S x =>
    if supportEquiv x ⊆ S then ((-1 : ℤ) ^ (#S - #(supportEquiv x)) : F) else 0
  have hMZ : M * Z = 1 := by
    ext S T
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, M, Z]
    rw [Fintype.sum_equiv supportEquiv _ (fun U : Finset ι =>
        if U ⊆ S then (-1 : ℤ) ^ (#S - #U) • monomial F T (fun i => decide (i ∈ U)) else 0)
      fun x => by
        split_ifs <;> simp [zsmul_eq_mul]]
    rw [← sum_filter, show univ.filter (· ⊆ S) = S.powerset from Finset.ext fun _ => by simp]
    exact (subsetMobius_monomial T S).trans (if_congr eq_comm rfl rfl)
  have hmat : Matrix.of (fun x y : ι → Bool => g (fun i => x i && y i)) = Z * D * Zᵀ := by
    ext x y
    rw [Matrix.of_apply, eq_sum_monomialCoeff_mul_monomial g, Matrix.mul_apply]
    refine sum_congr rfl fun S _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, Z, D, monomial]
    rw [show ∏ i ∈ S, bitVal F (x i && y i) = (∏ i ∈ S, bitVal F (x i)) * ∏ i ∈ S, bitVal F (y i)
      from (prod_congr rfl fun i _ => by cases x i <;> cases y i <;> simp [bitVal]).trans
        prod_mul_distrib]
    ring
  have hD : M * (Z * D * Zᵀ) * Mᵀ = D := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc (Z * D), ← Matrix.transpose_mul, hMZ,
      Matrix.transpose_one, Matrix.mul_one, ← Matrix.mul_assoc, hMZ, Matrix.one_mul]
  have hle₁ : (Z * D * Zᵀ).rank ≤ D.rank :=
    (Matrix.rank_mul_le_left (Z * D) Zᵀ).trans (Matrix.rank_mul_le_right Z D)
  have hle₂ : D.rank ≤ (Z * D * Zᵀ).rank :=
    (congrArg Matrix.rank hD.symm).trans_le <|
      (Matrix.rank_mul_le_left (M * (Z * D * Zᵀ)) Mᵀ).trans
        (Matrix.rank_mul_le_right M (Z * D * Zᵀ))
  rw [hmat, le_antisymm hle₁ hle₂, Matrix.rank_diagonal, monomialSupport, Fintype.card_subtype]

end AndRank

end BasicProperties

end Cslib.BitString
