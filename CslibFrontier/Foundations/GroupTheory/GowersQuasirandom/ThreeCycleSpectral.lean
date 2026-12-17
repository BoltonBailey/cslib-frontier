/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Three-Cycle Permutations and Order-3 Spectral Decomposition

This supporting module provides the explicit 3-cycle API inside `alternatingGroup (Fin n)`,
faithfulness for representations of `Aₙ`, primitive cube roots of
unity (`IsPrimitiveCubeRoot`), and the eigenspace decomposition `OrderThreeEigenspaceDecomp` of a
linear operator `T` with `T ^ 3 = 1` over a characteristic-zero field.

It is consumed by `CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.AlternatingBase` and
`CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.Alternating`.

## Main definitions

* `Cslib.GroupTheory.threeCycleAlt`: explicit 3-cycle `(a b c)` in `alternatingGroup (Fin n)`.
* `Cslib.GroupTheory.IsPrimitiveCubeRoot`: `Prop`-valued structure bundling a primitive cube root
  of unity `ω` (`ω ^ 3 = 1`, `1 + ω + ω ^ 2 = 0`, `ω ≠ 1`, `ω ≠ 0`).
* `Cslib.GroupTheory.OrderThreeEigenspaceDecomp`: `Prop`-valued structure recording the
  decomposition `V = E₁ ⊕ E_ω ⊕ E_{ω²}` and `range (T - id) = E_ω ⊕ E_{ω²}` for an operator `T`
  with `T ^ 3 = 1`.

## Main results

* `Cslib.GroupTheory.injective_of_nontrivial_rep_alternatingGroup`: every nontrivial representation
  of `Aₙ` (`n ≥ 5`) is faithful.
* `Cslib.GroupTheory.exists_isPrimitiveCubeRoot`: every algebraically closed characteristic-zero
  field contains a primitive cube root of unity.
* `Cslib.GroupTheory.orderThreeEigenspaceDecomp`: constructs `OrderThreeEigenspaceDecomp T ω` for
  any finite-dimensional endomorphism `T` with `T ^ 3 = 1`.
* `Cslib.GroupTheory.finrank_threeCycle_eigenspace_eq`: every 3-cycle in `Aₙ` (`n ≥ 5`) has equal
  `ω`- and `ω²`-eigenspace dimensions.

## Implementation notes

The three order-3 spectral projectors onto `E₁`, `E_ω`, and `E_{ω²}` are unified into a single
parametric operator `orderThreeProj T μ = 3⁻¹ • (id + μ² • T + μ • T²)` for `μ ^ 3 = 1`, avoiding
triplicated case analysis across eigenvalues.
-/

public section

namespace Cslib.GroupTheory

open Finset
open scoped BigOperators

/-! ### Explicit 3-Cycles in `alternatingGroup (Fin n)` -/

/-- Explicit 3-cycle `(a b c)` inside `alternatingGroup (Fin n)`. -/
@[expose] def threeCycleAlt {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) :
    alternatingGroup (Fin n) :=
  ⟨Equiv.swap a b * Equiv.swap b c,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, b, hab, rfl⟩ ⟨b, c, hbc, rfl⟩⟩

theorem threeCycleAlt_apply_a {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (threeCycleAlt a b c hab hbc).val a = b := by
  simp only [threeCycleAlt, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]

theorem threeCycleAlt_apply_b {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (threeCycleAlt a b c hab hbc).val b = c := by
  simp only [threeCycleAlt, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

theorem threeCycleAlt_apply_c {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) :
    (threeCycleAlt a b c hab hbc).val c = a := by
  simp only [threeCycleAlt, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]

theorem threeCycleAlt_apply_other {n : ℕ} {a b c x : Fin n} (hab : a ≠ b) (hbc : b ≠ c)
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    (threeCycleAlt a b c hab hbc).val x = x := by
  simp only [threeCycleAlt, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne hb hc, Equiv.swap_apply_of_ne_of_ne ha hb]

theorem threeCycleAlt_pow_three {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : threeCycleAlt a b c hab hbc ^ 3 = 1 := by
  apply Subtype.ext
  ext x
  have hpow : (threeCycleAlt a b c hab hbc ^ 3).val x =
      (threeCycleAlt a b c hab hbc).val
        ((threeCycleAlt a b c hab hbc).val ((threeCycleAlt a b c hab hbc).val x)) := by
    simp [pow_succ]
  rw [hpow, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq]
  by_cases hxa : x = a
  · subst hxa
    rw [threeCycleAlt_apply_a hab hac hbc, threeCycleAlt_apply_b hab hac hbc,
      threeCycleAlt_apply_c hab hbc]
  · by_cases hxb : x = b
    · subst hxb
      rw [threeCycleAlt_apply_b hab hac hbc, threeCycleAlt_apply_c hab hbc,
        threeCycleAlt_apply_a hab hac hbc]
    · by_cases hxc : x = c
      · subst hxc
        rw [threeCycleAlt_apply_c hab hbc, threeCycleAlt_apply_a hab hac hbc,
          threeCycleAlt_apply_b hab hac hbc]
      · rw [threeCycleAlt_apply_other hab hbc hxa hxb hxc,
          threeCycleAlt_apply_other hab hbc hxa hxb hxc,
          threeCycleAlt_apply_other hab hbc hxa hxb hxc]

theorem threeCycleAlt_ne_one {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : threeCycleAlt a b c hab hbc ≠ 1 := by
  intro h1
  have h := congrArg (fun g : alternatingGroup (Fin n) => g.val a) h1
  rw [threeCycleAlt_apply_a hab hac hbc] at h
  exact hab.symm h

theorem threeCycleAlt_support {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (threeCycleAlt a b c hab hbc).val.supportFinset = {a, b, c} := by
  ext x
  simp only [Equiv.Perm.mem_supportFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    exact hne (threeCycleAlt_apply_other hab hbc hnot.left hnot.right.left hnot.right.right)
  · rintro (rfl | rfl | rfl)
    · rw [threeCycleAlt_apply_a hab hac hbc]
      exact hab.symm
    · rw [threeCycleAlt_apply_b hab hac hbc]
      exact hbc.symm
    · rw [threeCycleAlt_apply_c hab hbc]
      exact hac

theorem threeCycleAlt_isThreeCycle {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (threeCycleAlt a b c hab hbc).val.IsThreeCycle := by
  change (Equiv.swap a b * Equiv.swap b c).IsThreeCycle
  rw [Equiv.swap_comm a b]
  exact Equiv.Perm.isThreeCycle_swap_mul_swap_same hab.symm hbc hac

theorem threeCycleAlt_conj {n : ℕ} (g : alternatingGroup (Fin n)) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    g * threeCycleAlt a b c hab hbc * g⁻¹ =
      threeCycleAlt (g.val a) (g.val b) (g.val c)
        (g.val.injective.ne hab) (g.val.injective.ne hbc) := by
  apply Subtype.ext
  ext x
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.coe_mul, Function.comp_apply]
  have hab' := g.val.injective.ne hab
  have hac' := g.val.injective.ne hac
  have hbc' := g.val.injective.ne hbc
  have hinv_l : ∀ y : Fin n, g.val⁻¹ (g.val y) = y := fun y => g.val.symm_apply_apply y
  have hinv_r : ∀ y : Fin n, g.val (g.val⁻¹ y) = y := fun y => g.val.apply_symm_apply y
  by_cases hxa : x = g.val a
  · subst hxa
    rw [hinv_l, threeCycleAlt_apply_a hab hac hbc, threeCycleAlt_apply_a hab' hac' hbc']
  · by_cases hxb : x = g.val b
    · subst hxb
      rw [hinv_l, threeCycleAlt_apply_b hab hac hbc, threeCycleAlt_apply_b hab' hac' hbc']
    · by_cases hxc : x = g.val c
      · subst hxc
        rw [hinv_l, threeCycleAlt_apply_c hab hbc, threeCycleAlt_apply_c hab' hbc']
      · have h1 : g.val⁻¹ x ≠ a := fun h => hxa (by rw [← h, hinv_r])
        have h2 : g.val⁻¹ x ≠ b := fun h => hxb (by rw [← h, hinv_r])
        have h3 : g.val⁻¹ x ≠ c := fun h => hxc (by rw [← h, hinv_r])
        rw [threeCycleAlt_apply_other hab hbc h1 h2 h3, hinv_r,
          threeCycleAlt_apply_other hab' hbc' hxa hxb hxc]

/-- Every nontrivial representation of `Aₙ` (`n ≥ 5`) is faithful. -/
theorem injective_of_nontrivial_rep_alternatingGroup {n : ℕ} (hn : 5 ≤ n)
    {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : alternatingGroup (Fin n) →* (V →ₗ[K] V))
    (hnt : ∃ g : alternatingGroup (Fin n), ρ g ≠ LinearMap.id) :
    Function.Injective ρ := by
  have hcard : 5 ≤ Nat.card (Fin n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hn
  have hsimple : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup hcard
  rw [← MonoidHom.ker_eq_bot_iff]
  refine (hsimple.eq_bot_or_eq_top_of_normal ρ.ker).resolve_right fun htop => ?_
  obtain ⟨g, hg⟩ := hnt
  exact hg (MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g))

/-! ### Primitive Cube Roots and Order-3 Spectral Decomposition -/

/-- A primitive cube root of unity `ω` in a commutative ring `K`. -/
structure IsPrimitiveCubeRoot {K : Type*} [CommRing K] (ω : K) : Prop where
  /-- `ω³ = 1`. -/
  pow_three : ω ^ 3 = 1
  /-- `1 + ω + ω² = 0`. -/
  sum_eq_zero : 1 + ω + ω ^ 2 = 0
  /-- `ω ≠ 1`. -/
  ne_one : ω ≠ 1
  /-- `ω ≠ 0`. -/
  ne_zero : ω ≠ 0

theorem IsPrimitiveCubeRoot.sq_ne_one {K : Type*} [Field K] [CharZero K] {ω : K}
    (hω : IsPrimitiveCubeRoot ω) : ω ^ 2 ≠ 1 := by
  intro h1
  have hω_eq : ω = -2 := by linear_combination hω.sum_eq_zero - h1
  have hpow : (-2 : K) ^ 2 = 1 := by
    rw [← hω_eq]
    exact h1
  exact (by norm_num : (3 : K) ≠ 0) (by linear_combination hpow)

theorem IsPrimitiveCubeRoot.ne_sq {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveCubeRoot ω) : ω ≠ ω ^ 2 := by
  intro hEq
  have hmul : ω * (ω - 1) = 0 := by linear_combination -hEq
  exact hω.ne_one (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hω.ne_zero))

theorem IsPrimitiveCubeRoot.eq_one_or_self_or_sq {K : Type*} [Field K] {ω μ : K}
    (hω : IsPrimitiveCubeRoot ω) (hμ3 : μ ^ 3 = 1) :
    μ = 1 ∨ μ = ω ∨ μ = ω ^ 2 := by
  have hprod : (μ - 1) * (μ - ω) * (μ - ω ^ 2) = 0 := by
    linear_combination hμ3 - μ ^ 2 * hω.sum_eq_zero + μ * ω * hω.sum_eq_zero - hω.pow_three
  rcases mul_eq_zero.mp hprod with h12 | h3'
  · rcases mul_eq_zero.mp h12 with h1' | h2'
    · exact Or.inl (sub_eq_zero.mp h1')
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))

/-- Every algebraically closed field of characteristic zero contains a primitive cube root of
unity. -/
theorem exists_isPrimitiveCubeRoot (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    ∃ ω : K, IsPrimitiveCubeRoot ω := by
  have : NeZero (3 : K) := ⟨by norm_num⟩
  have : IsSepClosed K := IsSepClosed.of_isAlgClosed K
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 3
  refine ⟨ω, hω.pow_eq_one, ?_, hω.ne_one (by omega), hω.ne_zero (by omega)⟩
  simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one] using hω.geom_sum_eq_zero (by omega)

/-- Spectral decomposition of a linear operator `T` satisfying `T ^ 3 = 1` with respect to a
primitive cube root of unity `ω`. -/
structure OrderThreeEigenspaceDecomp {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) (ω : K) : Prop where
  /-- `dim V = dim E₁ + dim E_ω + dim E_{ω²}`. -/
  finrank_eq :
    Module.finrank K V =
      Module.finrank K (LinearMap.ker (T - LinearMap.id)) +
      Module.finrank K (LinearMap.ker (T - ω • LinearMap.id)) +
      Module.finrank K (LinearMap.ker (T - ω ^ 2 • LinearMap.id))
  /-- `range (T - id) = E_ω ⊔ E_{ω²}`. -/
  range_sub_id_eq :
    LinearMap.range (T - LinearMap.id) =
      LinearMap.ker (T - ω • LinearMap.id) ⊔ LinearMap.ker (T - ω ^ 2 • LinearMap.id)
  /-- `E_ω ⊓ E_{ω²} = ⊥`. -/
  inf_omega_eq_bot :
    LinearMap.ker (T - ω • LinearMap.id) ⊓ LinearMap.ker (T - ω ^ 2 • LinearMap.id) = ⊥
  /-- `E₁ ⊓ range (T - id) = ⊥`. -/
  ker_inf_range_eq_bot :
    LinearMap.ker (T - LinearMap.id) ⊓ LinearMap.range (T - LinearMap.id) = ⊥
  /-- `dim range (T - id) = dim E_ω + dim E_{ω²}`. -/
  finrank_range_sub_id :
    Module.finrank K (LinearMap.range (T - LinearMap.id)) =
      Module.finrank K (LinearMap.ker (T - ω • LinearMap.id)) +
      Module.finrank K (LinearMap.ker (T - ω ^ 2 • LinearMap.id))

theorem OrderThreeEigenspaceDecomp.ker_sup_range_eq_top {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {T : V →ₗ[K] V} {ω : K} (h : OrderThreeEigenspaceDecomp T ω) :
    LinearMap.ker (T - LinearMap.id) ⊔ LinearMap.range (T - LinearMap.id) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (T - LinearMap.id)) (LinearMap.range (T - LinearMap.id))
  rw [h.ker_inf_range_eq_bot, finrank_bot, add_zero, h.finrank_range_sub_id] at h1
  have h2 := h.finrank_eq
  omega

section OrderThreeProjectors

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Spectral projector `3⁻¹ • (id + μ² • T + μ • T²)` onto the `μ`-eigenspace of an order-3
operator `T` (for any cube root of unity `μ` with `μ ^ 3 = 1`). -/
private def orderThreeProj (T : V →ₗ[K] V) (μ : K) : V →ₗ[K] V :=
  (3 : K)⁻¹ • (LinearMap.id + μ ^ 2 • T + μ • T ^ 2)

private theorem orderThreeProj_mem_ker {T : V →ₗ[K] V} (hT3 : T ^ 3 = 1)
    {μ : K} (hμ3 : μ ^ 3 = 1) (v : V) :
    orderThreeProj T μ v ∈ LinearMap.ker (T - μ • LinearMap.id) := by
  have hT3_apply : T (T (T v)) = v := by
    have h := congrArg (fun L : V →ₗ[K] V => L v) hT3
    simpa only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, one_apply_eq_self] using h
  have hT2_apply : (T ^ 2) v = T (T v) := by
    simp only [sq, mul_apply_eq_comp]
  rw [LinearMap.mem_ker]
  change T (orderThreeProj T μ v) - μ • orderThreeProj T μ v = 0
  rw [sub_eq_zero]
  dsimp only [orderThreeProj]
  rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_add, map_add, map_smul, map_smul,
    hT2_apply, hT3_apply, smul_comm μ (3 : K)⁻¹]
  congr 1
  have hμ_sq : μ * μ ^ 2 = 1 := by linear_combination hμ3
  calc
    T v + μ ^ 2 • T (T v) + μ • v
      = μ • v + (μ * μ ^ 2) • T v + (μ * μ) • T (T v) := by
        rw [hμ_sq, one_smul, ← sq]
        abel
    _ = μ • (v + μ ^ 2 • T v + μ • T (T v)) := by module

private theorem orderThreeProj_sum [CharZero K] (T : V →ₗ[K] V) {ω : K}
    (hω : IsPrimitiveCubeRoot ω) (v : V) :
    orderThreeProj T 1 v + orderThreeProj T ω v + orderThreeProj T (ω ^ 2) v = v := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hω4 : (ω ^ 2) ^ 2 = ω := by linear_combination ω * hω.pow_three
  have hcoef1 : (1 : K) + ω ^ 2 + ω = 0 := by linear_combination hω.sum_eq_zero
  dsimp only [orderThreeProj]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, one_pow, one_smul, hω4]
  rw [← smul_add, ← smul_add]
  have hinner : (v + T v + (T ^ 2) v) + (v + ω ^ 2 • T v + ω • (T ^ 2) v) +
      (v + ω • T v + ω ^ 2 • (T ^ 2) v) = (3 : K) • v := by
    calc
      (v + T v + (T ^ 2) v) + (v + ω ^ 2 • T v + ω • (T ^ 2) v) +
          (v + ω • T v + ω ^ 2 • (T ^ 2) v)
        = ((1 : K) + 1 + 1) • v + (1 + ω ^ 2 + ω) • T v + (1 + ω + ω ^ 2) • (T ^ 2) v := by
          module
      _ = (3 : K) • v := by
          rw [hcoef1, hω.sum_eq_zero, zero_smul, zero_smul, add_zero, add_zero]
          norm_num
  rw [hinner, smul_smul, inv_mul_cancel₀ h3, one_smul]

private theorem orderThreeProj_apply_self [CharZero K] {T : V →ₗ[K] V}
    {μ : K} (hμ3 : μ ^ 3 = 1) {v : V} (hv : T v = μ • v) :
    orderThreeProj T μ v = v := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hT2v : (T ^ 2) v = μ ^ 2 • v := by
    rw [sq, mul_apply_eq_comp, hv, map_smul, hv, smul_smul, sq]
  have heval : orderThreeProj T μ v = ((3 : K)⁻¹ * (1 + μ ^ 2 * μ + μ * μ ^ 2)) • v := by
    simp only [orderThreeProj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      hv, hT2v]
    module
  have hsum : (1 : K) + μ ^ 2 * μ + μ * μ ^ 2 = 3 := by linear_combination 2 * hμ3
  rw [heval, hsum, inv_mul_cancel₀ h3, one_smul]

private theorem orderThreeProj_apply_of_ne {T : V →ₗ[K] V}
    {μ ν : K} (hμ3 : μ ^ 3 = 1) (hν3 : ν ^ 3 = 1) (hne : ν ≠ μ) {v : V} (hv : T v = ν • v) :
    orderThreeProj T μ v = 0 := by
  have hT2v : (T ^ 2) v = ν ^ 2 • v := by
    rw [sq, mul_apply_eq_comp, hv, map_smul, hv, smul_smul, sq]
  have heval : orderThreeProj T μ v = ((3 : K)⁻¹ * (1 + μ ^ 2 * ν + μ * ν ^ 2)) • v := by
    simp only [orderThreeProj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      hv, hT2v]
    module
  -- Set `r = μ² * ν`: then `r³ = 1` and `r ≠ 1`, so `1 + r + r² = 0`
  have hr_ne1 : μ ^ 2 * ν ≠ 1 := fun h1 => hne (by linear_combination μ * h1 - ν * hμ3)
  have hprod : (μ ^ 2 * ν - 1) * (1 + μ ^ 2 * ν + μ * ν ^ 2) = 0 := by
    linear_combination μ ^ 3 * hν3 + (1 + μ * ν ^ 2) * hμ3
  have hsum0 : (1 : K) + μ ^ 2 * ν + μ * ν ^ 2 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hr_ne1)
  rw [heval, hsum0, mul_zero, zero_smul]

end OrderThreeProjectors

/-- Eigenspace decomposition of a linear operator `T` with `T ^ 3 = 1` over a characteristic-zero
field `K` containing a primitive cube root of unity `ω`. -/
theorem orderThreeEigenspaceDecomp {K : Type*} [Field K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {T : V →ₗ[K] V} (hT3 : T ^ 3 = 1) {ω : K} (hω : IsPrimitiveCubeRoot ω) :
    OrderThreeEigenspaceDecomp T ω := by
  classical
  have hω2_pow : (ω ^ 2) ^ 3 = 1 := by linear_combination (ω ^ 3 + 1) * hω.pow_three
  have h1_pow : (1 : K) ^ 3 = 1 := one_pow 3
  let E1 := LinearMap.ker (T - LinearMap.id)
  let Eω := LinearMap.ker (T - ω • LinearMap.id)
  let Eω2 := LinearMap.ker (T - ω ^ 2 • LinearMap.id)
  let P1 := orderThreeProj T 1
  let Pω := orderThreeProj T ω
  let Pω2 := orderThreeProj T (ω ^ 2)
  have hP1_mem : ∀ v : V, P1 v ∈ E1 := fun v => by
    simpa only [E1, one_smul] using orderThreeProj_mem_ker hT3 h1_pow v
  have hPω_mem : ∀ v : V, Pω v ∈ Eω := orderThreeProj_mem_ker hT3 hω.pow_three
  have hPω2_mem : ∀ v : V, Pω2 v ∈ Eω2 := orderThreeProj_mem_ker hT3 hω2_pow
  -- Assemble the direct-sum isomorphism `V ≃ₗ[K] E₁ × (E_ω × E_{ω²})`
  let eV : V ≃ₗ[K] (E1 × (Eω × Eω2)) :=
    { toFun := fun v => (⟨P1 v, hP1_mem v⟩, (⟨Pω v, hPω_mem v⟩, ⟨Pω2 v, hPω2_mem v⟩))
      map_add' := fun v₁ v₂ =>
        Prod.ext (Subtype.ext (map_add P1 v₁ v₂))
          (Prod.ext (Subtype.ext (map_add Pω v₁ v₂)) (Subtype.ext (map_add Pω2 v₁ v₂)))
      map_smul' := fun c v =>
        Prod.ext (Subtype.ext (map_smul P1 c v))
          (Prod.ext (Subtype.ext (map_smul Pω c v)) (Subtype.ext (map_smul Pω2 c v)))
      invFun := fun x => x.fst.val + x.snd.fst.val + x.snd.snd.val
      left_inv := orderThreeProj_sum T hω
      right_inv := fun ⟨v1, vω, vω2⟩ => by
        have h1 : T v1.val = (1 : K) • v1.val := by
          rw [one_smul]
          exact sub_eq_zero.mp (LinearMap.mem_ker.mp v1.property)
        have hvω : T vω.val = ω • vω.val := sub_eq_zero.mp (LinearMap.mem_ker.mp vω.property)
        have hvω2 : T vω2.val = ω ^ 2 • vω2.val :=
          sub_eq_zero.mp (LinearMap.mem_ker.mp vω2.property)
        refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · dsimp only
          rw [map_add, map_add, orderThreeProj_apply_self h1_pow h1,
            orderThreeProj_apply_of_ne h1_pow hω.pow_three hω.ne_one hvω,
            orderThreeProj_apply_of_ne h1_pow hω2_pow hω.sq_ne_one hvω2, add_zero, add_zero]
        · dsimp only
          rw [map_add, map_add, orderThreeProj_apply_of_ne hω.pow_three h1_pow hω.ne_one.symm h1,
            orderThreeProj_apply_self hω.pow_three hvω,
            orderThreeProj_apply_of_ne hω.pow_three hω2_pow hω.ne_sq.symm hvω2, zero_add, add_zero]
        · dsimp only
          rw [map_add, map_add,
            orderThreeProj_apply_of_ne hω2_pow h1_pow hω.sq_ne_one.symm h1,
            orderThreeProj_apply_of_ne hω2_pow hω.pow_three hω.ne_sq hvω,
            orderThreeProj_apply_self hω2_pow hvω2, zero_add, zero_add] }
  have hdimV : Module.finrank K V =
      Module.finrank K E1 + Module.finrank K Eω + Module.finrank K Eω2 := by
    rw [LinearEquiv.finrank_eq eV, Module.finrank_prod, Module.finrank_prod, add_assoc]
  -- Identify `range (T - id) = E_ω ⊔ E_{ω²}` and establish pairwise disjointness
  have hrange : LinearMap.range (T - LinearMap.id) = Eω ⊔ Eω2 := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have h1 : T (P1 v) = P1 v := sub_eq_zero.mp (LinearMap.mem_ker.mp (hP1_mem v))
      have h2 : T (Pω v) = ω • Pω v := sub_eq_zero.mp (LinearMap.mem_ker.mp (hPω_mem v))
      have h3 : T (Pω2 v) = ω ^ 2 • Pω2 v := sub_eq_zero.mp (LinearMap.mem_ker.mp (hPω2_mem v))
      have hdecomp : T v - v = (ω - 1) • Pω v + (ω ^ 2 - 1) • Pω2 v := by
        conv_lhs => rw [← orderThreeProj_sum T hω v]
        rw [map_add, map_add, h1, h2, h3]
        module
      change T v - v ∈ Eω ⊔ Eω2
      rw [hdecomp]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (hPω_mem v))
        (Submodule.smul_mem _ _ (hPω2_mem v))
    · have hker_le (μ : K) (hμ : μ ≠ 1) :
          LinearMap.ker (T - μ • LinearMap.id) ≤ LinearMap.range (T - LinearMap.id) := by
        intro v hv
        have hTv : T v = μ • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
        refine ⟨(μ - 1)⁻¹ • v, ?_⟩
        rw [LinearMap.sub_apply, LinearMap.id_apply, map_smul, hTv]
        have hmul : (μ - 1)⁻¹ * (μ - 1) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hμ)
        calc
          (μ - 1)⁻¹ • μ • v - (μ - 1)⁻¹ • v = ((μ - 1)⁻¹ * (μ - 1)) • v := by module
          _ = v := by rw [hmul, one_smul]
      exact sup_le (hker_le ω hω.ne_one) (hker_le (ω ^ 2) hω.sq_ne_one)
  have hinf_ω : Eω ⊓ Eω2 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    have h1 : T v = ω • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv1)
    have h2 : T v = ω ^ 2 • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv2)
    have hsub : (ω - ω ^ 2) • v = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω.ne_sq)
  have hinf_1 : E1 ⊓ LinearMap.range (T - LinearMap.id) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hv1, hvr⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (hrange ▸ hvr)
    have hTv : T (u + w) = (1 : K) • (u + w) :=
      (one_smul K (u + w)).symm ▸ sub_eq_zero.mp (LinearMap.mem_ker.mp hv1)
    have h1 : P1 (u + w) = u + w := orderThreeProj_apply_self h1_pow hTv
    rw [map_add,
      orderThreeProj_apply_of_ne h1_pow hω.pow_three hω.ne_one
        (sub_eq_zero.mp (LinearMap.mem_ker.mp hu)),
      orderThreeProj_apply_of_ne h1_pow hω2_pow hω.sq_ne_one
        (sub_eq_zero.mp (LinearMap.mem_ker.mp hw)), add_zero] at h1
    exact h1.symm
  have hdim_range : Module.finrank K (LinearMap.range (T - LinearMap.id)) =
      Module.finrank K Eω + Module.finrank K Eω2 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Eω Eω2
    rwa [← hrange, hinf_ω, finrank_bot, add_zero] at h1
  exact ⟨hdimV, hrange, hinf_ω, hinf_1, hdim_range⟩

/-- Conjugate elements in a group representation have equal eigenspace dimensions. -/
theorem finrank_eigenspace_conj_eq {G : Type*} [Group G] {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) {g h s : G} (hconj : s * g * s⁻¹ = h) (μ : K) :
    Module.finrank K (LinearMap.ker (ρ g - μ • LinearMap.id)) =
      Module.finrank K (LinearMap.ker (ρ h - μ • LinearMap.id)) := by
  have hmap : ∀ v ∈ LinearMap.ker (ρ g - μ • LinearMap.id),
      ρ s v ∈ LinearMap.ker (ρ h - μ • LinearMap.id) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hgv : ρ g v = μ • v := sub_eq_zero.mp hv
    change ρ h (ρ s v) - μ • ρ s v = 0
    rw [sub_eq_zero, ← hconj]
    calc
      ρ (s * g * s⁻¹) (ρ s v) = ρ (s * g) v := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
      _ = ρ s (ρ g v) := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ s (μ • v) := by rw [hgv]
      _ = μ • ρ s v := map_smul _ _ _
  have hmap_inv : ∀ v ∈ LinearMap.ker (ρ h - μ • LinearMap.id),
      ρ s⁻¹ v ∈ LinearMap.ker (ρ g - μ • LinearMap.id) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hhv : ρ h v = μ • v := sub_eq_zero.mp hv
    change ρ g (ρ s⁻¹ v) - μ • ρ s⁻¹ v = 0
    rw [sub_eq_zero]
    have hconj' : s⁻¹ * h * s = g := by
      rw [← hconj]
      group
    calc
      ρ g (ρ s⁻¹ v) = ρ (s⁻¹ * h * s) (ρ s⁻¹ v) := by rw [hconj']
      _ = ρ (s⁻¹ * h) v := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
      _ = ρ s⁻¹ (ρ h v) := by rw [map_mul, mul_apply_eq_comp]
      _ = μ • ρ s⁻¹ v := by rw [hhv, map_smul]
  let e : LinearMap.ker (ρ g - μ • LinearMap.id) ≃ₗ[K] LinearMap.ker (ρ h - μ • LinearMap.id) :=
    { toFun := fun v => ⟨ρ s v.val, hmap v.val v.property⟩
      map_add' := fun v₁ v₂ => Subtype.ext (map_add (ρ s) v₁.val v₂.val)
      map_smul' := fun c v => Subtype.ext (map_smul (ρ s) c v.val)
      invFun := fun v => ⟨ρ s⁻¹ v.val, hmap_inv v.val v.property⟩
      left_inv := fun v => Subtype.ext <| by
        change ρ s⁻¹ (ρ s v.val) = v.val
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      right_inv := fun v => Subtype.ext <| by
        change ρ s (ρ s⁻¹ v.val) = v.val
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] }
  exact LinearEquiv.finrank_eq e

private theorem eigenspace_inv_eq {G : Type*} [Group G] {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) (g : G) {μ : K} (hμ : μ ≠ 0) :
    LinearMap.ker (ρ g⁻¹ - μ⁻¹ • LinearMap.id) = LinearMap.ker (ρ g - μ • LinearMap.id) := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero]
  constructor
  · intro h
    have h1 := congrArg (ρ g) h
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, map_smul] at h1
    have h2 := congrArg (fun x => μ • x) h1
    rw [smul_smul, mul_inv_cancel₀ hμ, one_smul] at h2
    exact h2.symm
  · intro h
    have h1 := congrArg (ρ g⁻¹) h
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_smul] at h1
    have h2 := congrArg (fun x => μ⁻¹ • x) h1
    rw [smul_smul, inv_mul_cancel₀ hμ, one_smul] at h2
    exact h2.symm

/-- Every 3-cycle in `Aₙ` (`n ≥ 5`) is conjugate to its inverse, so its `ω`- and `ω²`-eigenspaces
have equal dimension. -/
theorem finrank_threeCycle_eigenspace_eq {n : ℕ} (hn : 5 ≤ n) {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : alternatingGroup (Fin n) →* (V →ₗ[K] V)) {c : alternatingGroup (Fin n)}
    (hc : c.val.IsThreeCycle) {ω : K} (hω : IsPrimitiveCubeRoot ω) :
    Module.finrank K (LinearMap.ker (ρ c - ω • LinearMap.id)) =
      Module.finrank K (LinearMap.ker (ρ c - ω ^ 2 • LinearMap.id)) := by
  have hcard : 5 ≤ Nat.card (Fin n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hconj : IsConj c c⁻¹ := alternatingGroup.isThreeCycle_isConj hcard hc hc.inv
  obtain ⟨sc, hsc⟩ := hconj
  have hsc_eq : (sc : alternatingGroup (Fin n)) * c *
      (sc : alternatingGroup (Fin n))⁻¹ = c⁻¹ := by
    rw [hsc.eq, mul_inv_cancel_right]
  have h1 := finrank_eigenspace_conj_eq ρ hsc_eq ω
  have h2 : LinearMap.ker (ρ c⁻¹ - ω • LinearMap.id) =
      LinearMap.ker (ρ c - ω ^ 2 • LinearMap.id) := by
    have hinv := eigenspace_inv_eq ρ c (pow_ne_zero 2 hω.ne_zero)
    have hinv2 : (ω ^ 2)⁻¹ = ω := inv_eq_of_mul_eq_one_right (by linear_combination hω.pow_three)
    rwa [hinv2] at hinv
  rw [h1, h2]

end Cslib.GroupTheory
