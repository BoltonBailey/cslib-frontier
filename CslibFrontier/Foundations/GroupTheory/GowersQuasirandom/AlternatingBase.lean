/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.ThreeCycleSpectral
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Base Cases `A₅`, `A₆`, `A₇` and Three-Cycle Generation of `A₅`

This supporting module proves the three representation-dimension base cases `d(A₅) ≥ 3`,
`d(A₆) ≥ 4`, and `d(A₇) ≥ 5` together with three-cycle generation of `A₅`, launching the strong
induction for `Aₙ` (`n ≥ 5`) in
`CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.Alternating`.

## Main results

* `Cslib.GroupTheory.three_le_finrank_of_nontrivial_rep_A5`: every nontrivial representation of `A₅`
  over a characteristic-zero field has dimension at least `3` (Klein-four projector orbit).
* `Cslib.GroupTheory.four_le_finrank_of_nontrivial_rep_A6`: every nontrivial representation of `A₆`
  over an algebraically closed characteristic-zero field has dimension at least `4` (commuting
  disjoint 3-cycles).
* `Cslib.GroupTheory.five_le_finrank_of_nontrivial_rep_A7`: every nontrivial representation of `A₇`
  over an algebraically closed characteristic-zero field has dimension at least `5` (determinant
  parity of a commutator involution on eigenspaces of dimension at most `2`).
* `Cslib.GroupTheory.closure_three_3cycles_eq_top_A5`: the three 3-cycles `(0 1 2)`, `(0 1 3)`,
  and `(0 1 4)` generate `A₅`.

## Implementation notes

The Klein-four spectral decomposition (`exists_kleinFour_nontrivial_eigenvector`) and the
determinant-parity obstruction (`involution_neg_eigenspace_finrank_ne_one`) are factored as
standalone private linear-algebra lemmas, keeping each base-case proof focused on the group-
theoretic contradiction.
-/

public section

namespace Cslib.GroupTheory

open Finset
open scoped BigOperators

/-! ### Base Case `n = 5` (`A₅`) -/

section BaseCases

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Double transposition `(a b)(c d)` inside `alternatingGroup (Fin n)`, factored as the product
`(a b c)(b c d)` of two 3-cycles. -/
private def doubleSwapAlt {n : ℕ} (a b c d : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) :
    alternatingGroup (Fin n) :=
  threeCycleAlt a b c hab hbc * threeCycleAlt b c d hbc hcd

/-- Restricting a faithful representation of `A_{k+1}` (`k ≥ 5`) with `dim V < d + 1` to the
point-stabilizer `A_k` (assumed to have minimal nontrivial dimension `≥ d`) forces `dim V = d` and
provides a primitive cube root of unity. -/
private theorem finrank_eq_of_lt_succ_of_prev [IsAlgClosed K]
    {k d : ℕ} (hk : 5 ≤ k)
    (hprev : ∀ (ρ' : alternatingGroup (Fin k) →* (V →ₗ[K] V)),
      (∃ g, ρ' g ≠ LinearMap.id) → d ≤ Module.finrank K V)
    {ρ : alternatingGroup (Fin (k + 1)) →* (V →ₗ[K] V)}
    (hnt : ∃ g, ρ g ≠ LinearMap.id) (hlt : ¬ d + 1 ≤ Module.finrank K V) :
    Function.Injective ρ ∧ Module.finrank K V = d ∧ ∃ ω : K, IsPrimitiveCubeRoot ω := by
  have hinj := injective_of_nontrivial_rep_alternatingGroup (by omega : 5 ≤ k + 1) ρ hnt
  let T : Finset (Fin (k + 1)) := Finset.univ.erase (Fin.last k)
  have hT_fintype : Fintype.card T = k := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  let e : Fin k ≃ T := (Fintype.equivFinOfCardEq hT_fintype).symm
  let emb : alternatingGroup (Fin k) →* alternatingGroup (Fin (k + 1)) :=
    (alternatingGroup.ofSubtype T).comp (Equiv.altCongrHom e).toMonoidHom
  have hemb_inj : Function.Injective emb :=
    alternatingGroup.ofSubtype_injective.comp (Equiv.altCongrHom e).injective
  let c := threeCycleAlt (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ ⟨2, by omega⟩
    (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
  have hnt' : ∃ g : alternatingGroup (Fin k), (ρ.comp emb) g ≠ LinearMap.id :=
    ⟨c, fun h1 => threeCycleAlt_ne_one (a := (⟨0, by omega⟩ : Fin k)) (b := ⟨1, by omega⟩)
      (c := ⟨2, by omega⟩) (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
      (mt Fin.mk.inj (by omega)) (hemb_inj <| by
        rw [map_one]
        exact hinj (h1.trans (map_one ρ).symm))⟩
  have hd_le : d ≤ Module.finrank K V := hprev (ρ.comp emb) hnt'
  exact ⟨hinj, by omega, exists_isPrimitiveCubeRoot K⟩

/-- For a faithful finite-dimensional representation of `Aₙ` (`n ≥ 5`), every 3-cycle decomposes
`V` into `E₁ ⊕ E_ω ⊕ E_{ω²}` with `dim E_ω = dim E_{ω²}` and `dim E₁ < dim V`. -/
private theorem threeCycle_eigenspace_decomp_of_faithful [Module.Finite K V]
    {n : ℕ} (hn : 5 ≤ n) {ρ : alternatingGroup (Fin n) →* (V →ₗ[K] V)}
    (hinj : Function.Injective ρ) {ω : K} (hω : IsPrimitiveCubeRoot ω)
    {g : alternatingGroup (Fin n)} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hg : g = threeCycleAlt a b c hab hbc) :
    OrderThreeEigenspaceDecomp (ρ g) ω ∧
      Module.finrank K (LinearMap.ker (ρ g - ω • LinearMap.id)) =
        Module.finrank K (LinearMap.ker (ρ g - ω ^ 2 • LinearMap.id)) ∧
      Module.finrank K (LinearMap.ker (ρ g - LinearMap.id)) < Module.finrank K V := by
  subst hg
  have hρg3 : (ρ (threeCycleAlt a b c hab hbc)) ^ 3 = 1 := by
    rw [← map_pow, threeCycleAlt_pow_three hab hac hbc, map_one]
  refine ⟨orderThreeEigenspaceDecomp hρg3 hω,
    finrank_threeCycle_eigenspace_eq hn ρ (threeCycleAlt_isThreeCycle hab hac hbc) hω, ?_⟩
  by_contra hge
  have heq : Module.finrank K (LinearMap.ker (ρ (threeCycleAlt a b c hab hbc) - LinearMap.id)) =
      Module.finrank K V := by
    have hle :=
      Submodule.finrank_le (LinearMap.ker (ρ (threeCycleAlt a b c hab hbc) - LinearMap.id))
    omega
  have htop := Submodule.eq_top_of_finrank_eq heq
  have hρg1 : ρ (threeCycleAlt a b c hab hbc) = LinearMap.id := by
    ext v
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
  exact threeCycleAlt_ne_one hab hac hbc (hinj (hρg1.trans (map_one ρ).symm))

/-- Given two commuting involutions `T₁, T₂` over a characteristic-zero field with `T₁ ≠ id`,
there exists a nonzero joint eigenvector with sign pair `(s₁, s₂) ∈ {±1}² \ {(1, 1)}`. -/
private theorem exists_kleinFour_nontrivial_eigenvector
    {T₁ T₂ : V →ₗ[K] V} (hT1_sq : ∀ x : V, T₁ (T₁ x) = x) (hT2_sq : ∀ x : V, T₂ (T₂ x) = x)
    (hcomm : ∀ x : V, T₂ (T₁ x) = T₁ (T₂ x)) (hT1_ne : T₁ ≠ LinearMap.id) :
    ∃ (s₁ s₂ : K) (w : V), (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      ¬ (s₁ = 1 ∧ s₂ = 1) ∧ w ≠ 0 ∧ T₁ w = s₁ • w ∧ T₂ w = s₂ • w := by
  let Q : K → K → (V →ₗ[K] V) := fun s₁ s₂ =>
    (4 : K)⁻¹ • ((LinearMap.id + s₁ • T₁).comp (LinearMap.id + s₂ • T₂))
  have hQ_apply : ∀ (s₁ s₂ : K) (v : V),
      Q s₁ s₂ v = (4 : K)⁻¹ • (v + s₁ • T₁ v + s₂ • (T₂ v + s₁ • T₁ (T₂ v))) := fun s₁ s₂ v => by
    simp only [Q, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_add, map_smul]
  have h4 : (4 : K) ≠ 0 := by norm_num
  have hQ_sum : ∀ v : V, Q 1 1 v + Q 1 (-1) v + Q (-1) 1 v + Q (-1) (-1) v = v := by
    intro v
    rw [hQ_apply, hQ_apply, hQ_apply, hQ_apply, ← smul_add, ← smul_add, ← smul_add]
    have h4eq : (4 : K) = 1 + 1 + 1 + 1 := by norm_num
    trans (4 : K)⁻¹ • ((4 : K) • v)
    · congr 1
      rw [h4eq]
      module
    · rw [smul_smul, inv_mul_cancel₀ h4, one_smul]
  have hQ_eig : ∀ (s₁ s₂ : K), s₁ ^ 2 = 1 → s₂ ^ 2 = 1 → ∀ v : V,
      T₁ (Q s₁ s₂ v) = s₁ • Q s₁ s₂ v ∧ T₂ (Q s₁ s₂ v) = s₂ • Q s₁ s₂ v := by
    intro s₁ s₂ hs₁ hs₂ v
    constructor
    · rw [hQ_apply, map_smul, map_add, map_add, map_smul, map_smul, map_add, map_smul,
        hT1_sq, hT1_sq, smul_comm s₁ (4 : K)⁻¹]
      congr 1
      have h1 : s₁ * s₁ = 1 := by rw [← sq, hs₁]
      calc
        T₁ v + s₁ • v + s₂ • (T₁ (T₂ v) + s₁ • T₂ v)
          = (s₁ * s₁) • T₁ v + s₁ • v + s₂ • ((s₁ * s₁) • T₁ (T₂ v) + s₁ • T₂ v) := by
            rw [h1, one_smul, one_smul]
        _ = s₁ • (v + s₁ • T₁ v + s₂ • (T₂ v + s₁ • T₁ (T₂ v))) := by module
    · rw [hQ_apply, map_smul, map_add, map_add, map_smul, map_smul, map_add, map_smul,
        hcomm, hcomm, hT2_sq, smul_comm s₂ (4 : K)⁻¹]
      congr 1
      have h2 : s₂ * s₂ = 1 := by rw [← sq, hs₂]
      calc
        T₂ v + s₁ • T₁ (T₂ v) + s₂ • (v + s₁ • T₁ v)
          = (s₂ * s₂) • T₂ v + s₁ • ((s₂ * s₂) • T₁ (T₂ v)) + s₂ • (v + s₁ • T₁ v) := by
            rw [h2, one_smul, one_smul]
        _ = s₂ • (v + s₁ • T₁ v + s₂ • (T₂ v + s₁ • T₁ (T₂ v))) := by module
  by_contra hall
  push Not at hall
  have hq_zero (s₁ s₂ : K) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
      (hnot : ¬ (s₁ = 1 ∧ s₂ = 1)) (v : V) : Q s₁ s₂ v = 0 := by
    by_contra hne
    have hsq1 : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> ring
    have hsq2 : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> ring
    obtain ⟨h1, h2⟩ := hQ_eig s₁ s₂ hsq1 hsq2 v
    exact hall s₁ s₂ (Q s₁ s₂ v) hs₁ hs₂ (fun h1 h2 => hnot ⟨h1, h2⟩) hne h1 h2
  apply hT1_ne
  ext v
  have hqv : Q 1 1 v = v := by
    have hs := hQ_sum v
    rw [hq_zero 1 (-1) (Or.inl rfl) (Or.inr rfl) (by norm_num) v,
      hq_zero (-1) 1 (Or.inr rfl) (Or.inl rfl) (by norm_num) v,
      hq_zero (-1) (-1) (Or.inr rfl) (Or.inr rfl) (by norm_num) v,
      add_zero, add_zero, add_zero] at hs
    exact hs
  have h1 := (hQ_eig 1 1 (by ring) (by ring) v).left
  rw [hqv, one_smul] at h1
  exact h1

/-- Base case `n = 5`: every nontrivial representation of `A₅` has dimension at least `3`. -/
theorem three_le_finrank_of_nontrivial_rep_A5 [Module.Finite K V]
    (ρ : alternatingGroup (Fin 5) →* (V →ₗ[K] V))
    (hnt : ∃ g : alternatingGroup (Fin 5), ρ g ≠ LinearMap.id) :
    3 ≤ Module.finrank K V := by
  have hinj := injective_of_nontrivial_rep_alternatingGroup (le_refl 5) ρ hnt
  let v1 := doubleSwapAlt (0 : Fin 5) 1 2 3 (by decide) (by decide) (by decide)
  let v2 := doubleSwapAlt (0 : Fin 5) 2 1 3 (by decide) (by decide) (by decide)
  let v3 := doubleSwapAlt (0 : Fin 5) 3 1 2 (by decide) (by decide) (by decide)
  let c : alternatingGroup (Fin 5) := threeCycleAlt (0 : Fin 5) 1 2 (by decide) (by decide)
  have hv1_sq : v1 * v1 = 1 := Subtype.ext (by decide)
  have hv2_sq : v2 * v2 = 1 := Subtype.ext (by decide)
  have hv12_comm : v1 * v2 = v2 * v1 := Subtype.ext (by decide)
  have hv12_eq : v1 * v2 = v3 := Subtype.ext (by decide)
  have hc_v1 : c * v1 * c⁻¹ = v3 := Subtype.ext (by decide)
  have hc_v3 : c * v3 * c⁻¹ = v2 := Subtype.ext (by decide)
  have hc_v2 : c * v2 * c⁻¹ = v1 := Subtype.ext (by decide)
  have hv1_ne1 : v1 ≠ 1 := fun h =>
    (by decide : (1 : Fin 5) ≠ 0) (congrArg (fun g : alternatingGroup (Fin 5) => g.val 0) h)
  -- Extract a nontrivial joint eigenvector `w` for the Klein-four subgroup `{1, v1, v2, v3}`
  have hρ1_sq : ∀ x : V, ρ v1 (ρ v1 x) = x := fun x => by
    rw [← mul_apply_eq_comp, ← map_mul, hv1_sq, map_one, one_apply_eq_self]
  have hρ2_sq : ∀ x : V, ρ v2 (ρ v2 x) = x := fun x => by
    rw [← mul_apply_eq_comp, ← map_mul, hv2_sq, map_one, one_apply_eq_self]
  have hρ12 : ∀ x : V, ρ v2 (ρ v1 x) = ρ v1 (ρ v2 x) := fun x => by
    rw [← mul_apply_eq_comp, ← map_mul, ← hv12_comm, map_mul, mul_apply_eq_comp]
  have hρ1_ne : ρ v1 ≠ LinearMap.id := fun h => hv1_ne1 (hinj (h.trans (map_one ρ).symm))
  obtain ⟨s1, s2, w, hs1, hs2, hnot11, hw_ne, hw1, hw2⟩ :=
    exists_kleinFour_nontrivial_eigenvector hρ1_sq hρ2_sq hρ12 hρ1_ne
  let s3 : K := s1 * s2
  have hw3 : ρ v3 w = s3 • w := by
    rw [← hv12_eq, map_mul, mul_apply_eq_comp, hw2, map_smul, hw1, smul_smul, mul_comm]
  -- Conjugate `w` by the 3-cycle `c` permuting `v1 → v3 → v2 → v1`
  let T : Fin 3 → (V →ₗ[K] V) := ![ρ v1, ρ v2, ρ v3]
  let vec : Fin 3 → V := ![w, ρ c w, ρ (c ^ 2) w]
  let χ : Fin 3 → Fin 3 → K := ![![s1, s2, s3], ![s2, s3, s1], ![s3, s1, s2]]
  have hvec_ne : ∀ i : Fin 3, vec i ≠ 0 := by
    intro i h0
    apply hw_ne
    match i with
    | 0 => exact h0
    | 1 =>
      change ρ c w = 0 at h0
      have h1 := congrArg (ρ c⁻¹) h0
      rw [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
        one_apply_eq_self] at h1
      exact h1
    | 2 =>
      change ρ (c ^ 2) w = 0 at h0
      have h1 := congrArg (ρ (c ^ 2)⁻¹) h0
      rw [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
        one_apply_eq_self] at h1
      exact h1
  have hconj_step : ∀ (g g' : alternatingGroup (Fin 5)) (μ : K) (x : V),
      c * g' * c⁻¹ = g → ρ g' x = μ • x → ρ g (ρ c x) = μ • ρ c x := by
    intro g g' μ x hcg hx
    rw [← hcg, ← mul_apply_eq_comp, ← map_mul, mul_assoc, inv_mul_cancel, mul_one,
      map_mul, mul_apply_eq_comp, hx, map_smul]
  have hvec_eig : ∀ i j : Fin 3, T j (vec i) = χ i j • vec i := by
    have h1_v1 : ρ v1 (ρ c w) = s2 • ρ c w := hconj_step v1 v2 s2 w hc_v2 hw2
    have h1_v2 : ρ v2 (ρ c w) = s3 • ρ c w := hconj_step v2 v3 s3 w hc_v3 hw3
    have h1_v3 : ρ v3 (ρ c w) = s1 • ρ c w := hconj_step v3 v1 s1 w hc_v1 hw1
    have h2_v1 : ρ v1 (ρ (c ^ 2) w) = s3 • ρ (c ^ 2) w := by
      rw [sq, map_mul, mul_apply_eq_comp]
      exact hconj_step v1 v2 s3 (ρ c w) hc_v2 h1_v2
    have h2_v2 : ρ v2 (ρ (c ^ 2) w) = s1 • ρ (c ^ 2) w := by
      rw [sq, map_mul, mul_apply_eq_comp]
      exact hconj_step v2 v3 s1 (ρ c w) hc_v3 h1_v3
    have h2_v3 : ρ v3 (ρ (c ^ 2) w) = s2 • ρ (c ^ 2) w := by
      rw [sq, map_mul, mul_apply_eq_comp]
      exact hconj_step v3 v1 s2 (ρ c w) hc_v1 h1_v1
    intro i j
    match i, j with
    | 0, 0 => exact hw1
    | 0, 1 => exact hw2
    | 0, 2 => exact hw3
    | 1, 0 => exact h1_v1
    | 1, 1 => exact h1_v2
    | 1, 2 => exact h1_v3
    | 2, 0 => exact h2_v1
    | 2, 1 => exact h2_v2
    | 2, 2 => exact h2_v3
  have hχ_inj : Function.Injective χ := by
    have hne : s1 ≠ s2 ∨ s2 ≠ s3 := by
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
      · exact absurd ⟨rfl, rfl⟩ hnot11
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr <| by
          dsimp only [s3]
          norm_num
    intro i j hEq
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      rcases hne with h | h
      · exact h (congrFun hEq 0)
      · exact h (congrFun hEq 1)
    · exfalso
      rcases hne with h | h
      · exact h (congrFun hEq 1).symm
      · exact h (congrFun hEq 2).symm
    · exfalso
      rcases hne with h | h
      · exact h (congrFun hEq 0).symm
      · exact h (congrFun hEq 1).symm
    · rfl
    · exfalso
      rcases hne with h | h
      · exact h (congrFun hEq 2)
      · exact h (congrFun hEq 0)
    · exfalso
      rcases hne with h | h
      · exact h (congrFun hEq 1)
      · exact h (congrFun hEq 2)
    · exfalso
      rcases hne with h | h
      · exact h (congrFun hEq 2).symm
      · exact h (congrFun hEq 0).symm
    · rfl
  have hli := linearIndependent_of_joint_eigenvectors T χ vec hvec_ne hvec_eig hχ_inj
  simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

/-! ### Base Case `n = 6` (`A₆`) -/

omit [CharZero K] in
/-- Exhausting the 6 permutations of `{1, ω, ω²}` for the simultaneous eigenvalues `(c0, c1, c2)`
of `u = (3 4 5)` on the `r = (0 1 2)`-eigenbasis `{e0, e1, e2}` rules out any faithful 3-dimensional
representation of `A₆`. -/
private theorem commuting_threeCycles_no_3d_faithful_rep
    {ρ : alternatingGroup (Fin 6) →* (V →ₗ[K] V)} (hinj : Function.Injective ρ)
    {r u : alternatingGroup (Fin 6)}
    (hr : r = threeCycleAlt (0 : Fin 6) 1 2 (by decide) (by decide))
    (hu : u = threeCycleAlt (3 : Fin 6) 4 5 (by decide) (by decide))
    {ω c0 c1 c2 : K} (hω : IsPrimitiveCubeRoot ω) {e0 e1 e2 : V}
    (hspan : Submodule.span K (Set.range (![e0, e1, e2] : Fin 3 → V)) = ⊤)
    (he0_r : ρ r e0 = e0) (he1_r : ρ r e1 = ω • e1) (he2_r : ρ r e2 = ω ^ 2 • e2)
    (hc0 : ρ u e0 = c0 • e0) (hc1 : ρ u e1 = c1 • e1) (hc2 : ρ u e2 = c2 • e2)
    (hc0_m : c0 = 1 ∨ c0 = ω ∨ c0 = ω ^ 2)
    (hc1_m : c1 = 1 ∨ c1 = ω ∨ c1 = ω ^ 2)
    (hc2_m : c2 = 1 ∨ c2 = ω ∨ c2 = ω ^ 2)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) : False := by
  let htest : alternatingGroup (Fin 6) := threeCycleAlt (0 : Fin 6) 1 3 (by decide) (by decide)
  have hlin_ext (A B : V →ₗ[K] V) (h0 : A e0 = B e0) (h1 : A e1 = B e1) (h2 : A e2 = B e2) :
      A = B := by
    apply LinearMap.ext_on hspan
    rintro _ ⟨i, rfl⟩
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  have hnot_scalar (g : alternatingGroup (Fin 6)) (c : K) (hgc : ρ g = c • LinearMap.id)
      (h : alternatingGroup (Fin 6)) : g * h = h * g := by
    apply hinj
    rw [map_mul, map_mul, hgc]
    ext v
    simp
  let r0 : alternatingGroup (Fin 6) := threeCycleAlt (0 : Fin 6) 1 2 (by decide) (by decide)
  let u0 : alternatingGroup (Fin 6) := threeCycleAlt (3 : Fin 6) 4 5 (by decide) (by decide)
  have hru_nc : r * u * htest ≠ htest * (r * u) := by
    rw [hr, hu]
    exact fun h => (by decide : (r0 * u0 * htest).val ≠ (htest * (r0 * u0)).val)
      (congrArg Subtype.val h)
  have hrinvu_nc : r⁻¹ * u * htest ≠ htest * (r⁻¹ * u) := by
    rw [hr, hu]
    exact fun h => (by decide : (r0⁻¹ * u0 * htest).val ≠ (htest * (r0⁻¹ * u0)).val)
      (congrArg Subtype.val h)
  have hr_ne_u : r ≠ u := by
    rw [hr, hu]
    exact fun h => (by decide : r0.val ≠ u0.val) (congrArg Subtype.val h)
  have hr2_ne_u : r ^ 2 ≠ u := by
    rw [hr, hu]
    exact fun h => (by decide : (r0 ^ 2).val ≠ u0.val) (congrArg Subtype.val h)
  have hω_mul_sq : ω * ω ^ 2 = 1 := by linear_combination hω.pow_three
  have hω_sq_mul : ω ^ 2 * ω = 1 := by linear_combination hω.pow_three
  have hω_pow4 : ω ^ 2 * ω ^ 2 = ω := by linear_combination ω * hω.pow_three
  have hinv_eig {v : V} {a b : K} (hv : ρ r v = a • v) (hab : b * a = 1) : ρ r⁻¹ v = b • v := by
    have h := congrArg (fun x => b • ρ r⁻¹ x) hv
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_smul,
      smul_smul, hab, one_smul] at h
    exact h.symm
  have he0_rinv : ρ r⁻¹ e0 = e0 := by
    simpa only [one_smul] using hinv_eig (by simpa only [one_smul] using he0_r) (mul_one 1)
  have he1_rinv : ρ r⁻¹ e1 = ω ^ 2 • e1 := hinv_eig he1_r hω_sq_mul
  have he2_rinv : ρ r⁻¹ e2 = ω • e2 := hinv_eig he2_r hω_mul_sq
  have hmul_scalar (g : alternatingGroup (Fin 6)) (a0 a1 a2 μ : K)
      (hnc : g * u * htest ≠ htest * (g * u))
      (hg0 : ρ g e0 = a0 • e0) (hg1 : ρ g e1 = a1 • e1) (hg2 : ρ g e2 = a2 • e2)
      (he0 : c0 * a0 = μ) (he1 : c1 * a1 = μ) (he2 : c2 * a2 = μ) : False := by
    have hstep {v : V} {a c : K} (huv : ρ u v = c • v) (hgv : ρ g v = a • v) (heq : c * a = μ) :
        ρ (g * u) v = (μ • (LinearMap.id : V →ₗ[K] V)) v := by
      rw [map_mul, mul_apply_eq_comp, huv, map_smul, hgv, smul_smul, heq]
      rfl
    exact hnc (hnot_scalar (g * u) μ
      (hlin_ext _ _ (hstep hc0 hg0 he0) (hstep hc1 hg1 he1) (hstep hc2 hg2 he2)) htest)
  have he0_r' : ρ r e0 = (1 : K) • e0 := by rwa [one_smul]
  have he0_rinv' : ρ r⁻¹ e0 = (1 : K) • e0 := by rwa [one_smul]
  rcases hc0_m with hc0e | hc0e | hc0e <;> subst c0 <;>
    rcases hc1_m with hc1e | hc1e | hc1e <;> subst c1 <;>
    rcases hc2_m with hc2e | hc2e | hc2e <;> subst c2
  all_goals try exact h01 rfl
  all_goals try exact h02 rfl
  all_goals try exact h12 rfl
  · exact hr_ne_u (hinj (hlin_ext (ρ r) (ρ u) (by rw [he0_r, hc0, one_smul])
      (by rw [he1_r, hc1]) (by rw [he2_r, hc2])))
  · exact hr2_ne_u (hinj (hlin_ext (ρ (r ^ 2)) (ρ u)
      (by rw [sq, map_mul, mul_apply_eq_comp, he0_r, he0_r, hc0, one_smul])
      (by rw [sq, map_mul, mul_apply_eq_comp, he1_r, map_smul, he1_r, smul_smul, ← sq, hc1])
      (by rw [sq, map_mul, mul_apply_eq_comp, he2_r, map_smul, he2_r, smul_smul, hc2, hω_pow4])))
  · exact hmul_scalar r 1 ω (ω ^ 2) ω hru_nc he0_r' he1_r he2_r (mul_one _) (one_mul _) hω_pow4
  · exact hmul_scalar r⁻¹ 1 (ω ^ 2) ω ω hrinvu_nc he0_rinv' he1_rinv he2_rinv
      (mul_one _) hω_pow4 (one_mul _)
  · exact hmul_scalar r⁻¹ 1 (ω ^ 2) ω (ω ^ 2) hrinvu_nc he0_rinv' he1_rinv he2_rinv
      (mul_one _) (one_mul _) (sq ω).symm
  · exact hmul_scalar r 1 ω (ω ^ 2) (ω ^ 2) hru_nc he0_r' he1_r he2_r
      (mul_one _) (sq ω).symm (one_mul _)

/-- Base case `n = 6`: every nontrivial representation of `A₆` has dimension at least `4`. -/
theorem four_le_finrank_of_nontrivial_rep_A6 [IsAlgClosed K] [Module.Finite K V]
    (ρ : alternatingGroup (Fin 6) →* (V →ₗ[K] V))
    (hnt : ∃ g : alternatingGroup (Fin 6), ρ g ≠ LinearMap.id) :
    4 ≤ Module.finrank K V := by
  by_contra hlt
  obtain ⟨hinj, hdim3, ω, hω⟩ :=
    finrank_eq_of_lt_succ_of_prev (le_refl 5) three_le_finrank_of_nontrivial_rep_A5 hnt hlt
  -- Decompose `V` into three 1-dimensional eigenspaces of `r = (0 1 2)`
  let r : alternatingGroup (Fin 6) := threeCycleAlt (0 : Fin 6) 1 2 (by decide) (by decide)
  let u : alternatingGroup (Fin 6) := threeCycleAlt (3 : Fin 6) 4 5 (by decide) (by decide)
  have hu3 : u ^ 3 = 1 := threeCycleAlt_pow_three (by decide) (by decide) (by decide)
  have hru_comm : r * u = u * r := Subtype.ext (by decide)
  have hρu3 : (ρ u) ^ 3 = 1 := by rw [← map_pow, hu3, map_one]
  obtain ⟨hdecomp, hdim_ω_eq, hdim_E1_lt3⟩ :=
    threeCycle_eigenspace_decomp_of_faithful (by omega) hinj hω (g := r)
      (by decide) (by decide) (by decide) rfl
  have hcard6 : 5 ≤ Nat.card (Fin 6) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hconj_ru : IsConj r u := alternatingGroup.isThreeCycle_isConj hcard6
    (threeCycleAlt_isThreeCycle (by decide) (by decide) (by decide))
    (threeCycleAlt_isThreeCycle (by decide) (by decide) (by decide))
  have hdim_r := hdecomp.finrank_eq
  have hdim_1 : Module.finrank K (LinearMap.ker (ρ r - LinearMap.id)) = 1 := by omega
  have hdim_ω : Module.finrank K (LinearMap.ker (ρ r - ω • LinearMap.id)) = 1 := by omega
  have hdim_ω2 : Module.finrank K (LinearMap.ker (ρ r - ω ^ 2 • LinearMap.id)) = 1 := by omega
  obtain ⟨e0, he0_mem, he0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker (ρ r - LinearMap.id) ≠ ⊥ by
      intro hb
      rw [hb, finrank_bot] at hdim_1
      omega)
  obtain ⟨e1, he1_mem, he1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker (ρ r - ω • LinearMap.id) ≠ ⊥ by
      intro hb
      rw [hb, finrank_bot] at hdim_ω
      omega)
  obtain ⟨e2, he2_mem, he2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker (ρ r - ω ^ 2 • LinearMap.id) ≠ ⊥ by
      intro hb
      rw [hb, finrank_bot] at hdim_ω2
      omega)
  have he0_r : ρ r e0 = e0 := sub_eq_zero.mp (LinearMap.mem_ker.mp he0_mem)
  have he1_r : ρ r e1 = ω • e1 := sub_eq_zero.mp (LinearMap.mem_ker.mp he1_mem)
  have he2_r : ρ r e2 = ω ^ 2 • e2 := sub_eq_zero.mp (LinearMap.mem_ker.mp he2_mem)
  -- `u = (3 4 5)` commutes with `r`, so it acts diagonally on `{e0, e1, e2}`
  have hscale_1d : ∀ (W : Submodule K V) (v : V), Module.finrank K W = 1 → v ∈ W → v ≠ 0 →
      ∀ w ∈ W, ∃ c : K, w = c • v := by
    intro W v hW1 hv_mem hv_ne w hw_mem
    have hspan_le : Submodule.span K {v} ≤ W :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
    have hspan_eq : Submodule.span K {v} = W :=
      Submodule.eq_of_le_of_finrank_le hspan_le (by rw [finrank_span_singleton hv_ne, hW1])
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_eq.symm ▸ hw_mem)
    exact ⟨c, hc.symm⟩
  have hρu_pres : ∀ (μ : K) (v : V), ρ r v = μ • v → ρ r (ρ u v) = μ • ρ u v := by
    intro μ v hv
    rw [← mul_apply_eq_comp, ← map_mul, hru_comm, map_mul, mul_apply_eq_comp, hv, map_smul]
  have he0_u_mem : ρ u e0 ∈ LinearMap.ker (ρ r - LinearMap.id) := by
    have h1 := hρu_pres 1 e0 (by simpa only [one_smul] using he0_r)
    rw [one_smul] at h1
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr h1)
  obtain ⟨c0, hc0⟩ := hscale_1d _ e0 hdim_1 he0_mem he0_ne (ρ u e0) he0_u_mem
  obtain ⟨c1, hc1⟩ := hscale_1d _ e1 hdim_ω he1_mem he1_ne (ρ u e1)
    (LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hρu_pres ω e1 he1_r)))
  obtain ⟨c2, hc2⟩ := hscale_1d _ e2 hdim_ω2 he2_mem he2_ne (ρ u e2)
    (LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hρu_pres (ω ^ 2) e2 he2_r)))
  have hc_mem : ∀ (μ : K) (v : V), v ≠ 0 → ρ u v = μ • v → μ = 1 ∨ μ = ω ∨ μ = ω ^ 2 := by
    intro μ v hv hμ
    have h3v : μ ^ 3 • v = v := by
      have h1 := congrArg (fun L : V →ₗ[K] V => L v) hρu3
      have hpow : (ρ u ^ 3) v = μ ^ 3 • v := by
        calc
          (ρ u ^ 3) v = ρ u (ρ u (ρ u v)) := by simp [pow_succ]
          _ = μ ^ 3 • v := by
            rw [hμ, map_smul, map_smul, hμ, map_smul, hμ, smul_smul, smul_smul]
            congr 1
            ring
      rw [hpow, one_apply_eq_self] at h1
      exact h1
    have hμ3 : μ ^ 3 = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp
        (by rw [sub_smul, one_smul, h3v, sub_self])).resolve_right hv)
    exact hω.eq_one_or_self_or_sq hμ3
  let vec : Fin 3 → V := ![e0, e1, e2]
  have hli : LinearIndependent K vec := by
    refine linearIndependent_of_joint_eigenvectors (fun _ : Unit => ρ r)
      (fun i _ => ![1, ω, ω ^ 2] i) vec ?_ ?_ ?_
    · intro i
      match i with
      | 0 => exact he0_ne
      | 1 => exact he1_ne
      | 2 => exact he2_ne
    · intro i _
      match i with
      | 0 => simpa only [vec, Matrix.cons_val_zero, one_smul] using he0_r
      | 1 => exact he1_r
      | 2 => exact he2_r
    · intro i j hEq
      have h := congrFun hEq ()
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd h.symm hω.ne_one
      · exact absurd h.symm hω.sq_ne_one
      · exact absurd h hω.ne_one
      · rfl
      · exact absurd h hω.ne_sq
      · exact absurd h hω.sq_ne_one
      · exact absurd h.symm hω.ne_sq
      · rfl
  have hspan : Submodule.span K (Set.range vec) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hdim3])
  obtain ⟨su, hsu⟩ := hconj_ru
  have hdim_u_eq1 : ∀ μ : K, μ = 1 ∨ μ = ω ∨ μ = ω ^ 2 →
      Module.finrank K (LinearMap.ker (ρ u - μ • LinearMap.id)) = 1 := by
    intro μ hμ
    have hsu_eq : (su : alternatingGroup (Fin 6)) * r * (su : alternatingGroup (Fin 6))⁻¹ = u := by
      rw [hsu.eq, mul_inv_cancel_right]
    rw [← finrank_eigenspace_conj_eq ρ hsu_eq μ]
    rcases hμ with rfl | rfl | rfl
    · rw [one_smul]
      exact hdim_1
    · exact hdim_ω
    · exact hdim_ω2
  have hpair_ne (i j : Fin 3) (μ : K) (hij : i ≠ j) (hμ : μ = 1 ∨ μ = ω ∨ μ = ω ^ 2)
      (hi : ρ u (vec i) = μ • vec i) (hj : ρ u (vec j) = μ • vec j) : False := by
    let idx : Fin 2 → Fin 3 := ![i, j]
    have hinj2 : Function.Injective idx := by
      intro a b hEq
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hEq hij | exact absurd hEq.symm hij
    have hW2_le : Submodule.span K (Set.range (vec ∘ idx)) ≤
        LinearMap.ker (ρ u - μ • LinearMap.id) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      fin_cases a
      · exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hi)
      · exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hj)
    have hle := Submodule.finrank_mono hW2_le
    rw [finrank_span_eq_card (hli.comp idx hinj2), Fintype.card_fin, hdim_u_eq1 μ hμ] at hle
    omega
  have hc0_m := hc_mem c0 e0 he0_ne hc0
  have hc1_m := hc_mem c1 e1 he1_ne hc1
  have hc2_m := hc_mem c2 e2 he2_ne hc2
  exact commuting_threeCycles_no_3d_faithful_rep hinj rfl rfl hω hspan he0_r he1_r he2_r hc0 hc1 hc2
    hc0_m hc1_m hc2_m
    (fun h => hpair_ne 0 1 c0 (by decide) hc0_m hc0 (h ▸ hc1))
    (fun h => hpair_ne 0 2 c0 (by decide) hc0_m hc0 (h ▸ hc2))
    (fun h => hpair_ne 1 2 c1 (by decide) hc1_m hc1 (h ▸ hc2))

/-! ### Base Case `n = 7` (`A₇`) and Three-Cycle Generation of `A₅` -/

/-- Every involution `A` over a characteristic-zero field splits the space into complementary
`(+1)`- and `(-1)`-eigenspaces, and if `A = B * A₃ * B⁻¹ * A₃` with `A₃² = 1`, then the `(-1)`-
eigenspace cannot be 1-dimensional (its determinant is `(-1) ^ dim E₋ = 1`). -/
private theorem involution_neg_eigenspace_finrank_ne_one
    {U : Type*} [AddCommGroup U] [Module K U] [Module.Finite K U]
    {A A₃ B Bi : U →ₗ[K] U} (hA_sq : ∀ x : U, A (A x) = x)
    (hA_comm : A = B * A₃ * Bi * A₃) (hBBi : B * Bi = 1) (hA3_sq : A₃ * A₃ = 1) :
    Module.finrank K (LinearMap.ker (A - LinearMap.id)) +
        Module.finrank K (LinearMap.ker (A + LinearMap.id)) = Module.finrank K U ∧
      Module.finrank K (LinearMap.ker (A + LinearMap.id)) ≠ 1 := by
  classical
  let Ep := LinearMap.ker (A - LinearMap.id)
  let Em := LinearMap.ker (A + LinearMap.id)
  have hcompl : IsCompl Ep Em := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [Submodule.eq_bot_iff]
      rintro x ⟨hxp, hxm⟩
      have hp : A x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hxp)
      have hm : A x = -x := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hxm)
      have h2x : (2 : K) • x = 0 := by
        rw [two_smul]
        calc
          x + x = x + (-x) := by rw [← hm, hp]
          _ = 0 := add_neg_cancel _
      exact (smul_eq_zero.mp h2x).resolve_left two_ne_zero
    · rw [eq_top_iff]
      intro x _
      have h2x : (x + A x) + (x - A x) = (2 : K) • x := by
        rw [two_smul]
        abel
      have hsum : (2 : K)⁻¹ • (x + A x) + (2 : K)⁻¹ • (x - A x) = x := by
        rw [← smul_add, h2x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [← hsum]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker]
        change A ((2 : K)⁻¹ • (x + A x)) - (2 : K)⁻¹ • (x + A x) = 0
        rw [map_smul, map_add, hA_sq, add_comm (A x) x, sub_self]
      · rw [LinearMap.mem_ker]
        change A ((2 : K)⁻¹ • (x - A x)) + (2 : K)⁻¹ • (x - A x) = 0
        rw [map_smul, map_sub, hA_sq, ← smul_add, sub_add_sub_cancel', sub_self, smul_zero]
  have hdim_sum : Module.finrank K Ep + Module.finrank K Em = Module.finrank K U := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Ep Em
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    exact h1.symm
  -- Compute `det A` both as `1` (commutator of involutions) and as `(-1) ^ dim Em` (diagonal basis)
  let bp := Module.finBasis K Ep
  let bm := Module.finBasis K Em
  let eU := Submodule.prodEquivOfIsCompl Ep Em hcompl
  let b := (bp.prod bm).map eU
  have hdet1 : (LinearMap.toMatrix b b A).det = 1 := by
    have hBdet : (LinearMap.toMatrix b b B).det * (LinearMap.toMatrix b b Bi).det = 1 := by
      rw [← Matrix.det_mul, ← LinearMap.toMatrix_mul, hBBi, LinearMap.toMatrix_one, Matrix.det_one]
    have hA3det : (LinearMap.toMatrix b b A₃).det * (LinearMap.toMatrix b b A₃).det = 1 := by
      rw [← Matrix.det_mul, ← LinearMap.toMatrix_mul, hA3_sq, LinearMap.toMatrix_one,
        Matrix.det_one]
    rw [hA_comm, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    calc
      (LinearMap.toMatrix b b B).det * (LinearMap.toMatrix b b A₃).det *
          (LinearMap.toMatrix b b Bi).det * (LinearMap.toMatrix b b A₃).det
        = ((LinearMap.toMatrix b b B).det * (LinearMap.toMatrix b b Bi).det) *
          ((LinearMap.toMatrix b b A₃).det * (LinearMap.toMatrix b b A₃).det) := by ring
      _ = 1 := by rw [hBdet, hA3det, mul_one]
  have hmat_diag : LinearMap.toMatrix b b A =
      Matrix.diagonal (Sum.elim (fun _ => (1 : K)) (fun _ => (-1 : K))) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hbj : A (b j) = Sum.elim (fun _ => (1 : K)) (fun _ => (-1 : K)) j • b j := by
      cases j with
      | inl j1 =>
        have hj : A (bp j1).val = (bp j1).val :=
          sub_eq_zero.mp (LinearMap.mem_ker.mp (bp j1).property)
        have hb_eq : b (Sum.inl j1) = (bp j1).val := by
          simp [b, eU]
        rw [hb_eq, Sum.elim_inl, one_smul]
        exact hj
      | inr j2 =>
        have hj : A (bm j2).val = -(bm j2).val :=
          eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp (bm j2).property)
        have hb_eq : b (Sum.inr j2) = (bm j2).val := by
          simp [b, eU]
        rw [hb_eq, Sum.elim_inr, neg_smul, one_smul]
        exact hj
    rw [hbj, map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    by_cases hij : j = i
    · subst hij
      simp
    · simp [Ne.symm hij]
  have hdet_pow : (LinearMap.toMatrix b b A).det = (-1 : K) ^ Module.finrank K Em := by
    rw [hmat_diag, Matrix.det_diagonal, Fintype.prod_sum_type]
    simp
  refine ⟨hdim_sum, fun h1 => ?_⟩
  have hneg1 : (-1 : K) = 1 := by
    calc
      (-1 : K) = (-1 : K) ^ 1 := (pow_one _).symm
      _ = (-1 : K) ^ Module.finrank K Em := by rw [h1]
      _ = (LinearMap.toMatrix b b A).det := hdet_pow.symm
      _ = 1 := hdet1
  exact (by norm_num : (2 : K) ≠ 0) (by linear_combination -hneg1)

/-- Base case `n = 7`: every nontrivial representation of `A₇` has dimension at least `5`. -/
theorem five_le_finrank_of_nontrivial_rep_A7 [IsAlgClosed K] [Module.Finite K V]
    (ρ : alternatingGroup (Fin 7) →* (V →ₗ[K] V))
    (hnt : ∃ g : alternatingGroup (Fin 7), ρ g ≠ LinearMap.id) :
    5 ≤ Module.finrank K V := by
  by_contra hlt
  obtain ⟨hinj, hdim4, ω, hω⟩ :=
    finrank_eq_of_lt_succ_of_prev (by omega : 5 ≤ 6) four_le_finrank_of_nontrivial_rep_A6 hnt hlt
  -- Decompose `V` along `c = (0 1 2)`: every eigenspace has dimension at most `2`
  let c : alternatingGroup (Fin 7) := threeCycleAlt (0 : Fin 7) 1 2 (by decide) (by decide)
  obtain ⟨hdecomp, hdim_ω_eq, hdim_E1_lt4⟩ :=
    threeCycle_eigenspace_decomp_of_faithful (by omega) hinj hω (g := c)
      (by decide) (by decide) (by decide) rfl
  have hdim_c := hdecomp.finrank_eq
  have hdim_E1_le2 : Module.finrank K (LinearMap.ker (ρ c - LinearMap.id)) ≤ 2 := by omega
  have hdim_Eω_le2 : Module.finrank K (LinearMap.ker (ρ c - ω • LinearMap.id)) ≤ 2 := by omega
  have hdim_Eω2_le2 : Module.finrank K (LinearMap.ker (ρ c - ω ^ 2 • LinearMap.id)) ≤ 2 := by omega
  -- Consider the disjoint subgroup `A₄` on `{3, 4, 5, 6}` commuting with `c`
  let v1 := doubleSwapAlt (3 : Fin 7) 4 5 6 (by decide) (by decide) (by decide)
  let v2 := doubleSwapAlt (3 : Fin 7) 5 4 6 (by decide) (by decide) (by decide)
  let v3 := doubleSwapAlt (3 : Fin 7) 6 4 5 (by decide) (by decide) (by decide)
  let τ : alternatingGroup (Fin 7) := threeCycleAlt (3 : Fin 7) 4 5 (by decide) (by decide)
  have hv1_comm : v1 * c = c * v1 := Subtype.ext (by decide)
  have hv2_comm : v2 * c = c * v2 := Subtype.ext (by decide)
  have hv3_comm : v3 * c = c * v3 := Subtype.ext (by decide)
  have hτ_comm : τ * c = c * τ := Subtype.ext (by decide)
  have hv1_sq : v1 * v1 = 1 := Subtype.ext (by decide)
  have hv3_sq : v3 * v3 = 1 := Subtype.ext (by decide)
  have hv12_eq : v1 * v2 = v3 := Subtype.ext (by decide)
  have hτ_v1 : τ * v1 * τ⁻¹ = v3 := Subtype.ext (by decide)
  have hτ_v3 : τ * v3 * τ⁻¹ = v2 := Subtype.ext (by decide)
  have hv1_is_comm : v1 = τ * v3 * τ⁻¹ * v3 := Subtype.ext (by decide)
  have hv1_ne1 : v1 ≠ 1 := fun h =>
    (by decide : (4 : Fin 7) ≠ 3) (congrArg (fun g : alternatingGroup (Fin 7) => g.val 3) h)
  -- Show `ρ v1` acts trivially on every `A₄`-invariant subspace of dimension `≤ 2`
  have hv1_triv_on : ∀ (U : Submodule K V), Module.finrank K U ≤ 2 →
      (∀ u ∈ U, ρ v1 u ∈ U) → (∀ u ∈ U, ρ v2 u ∈ U) →
      (∀ u ∈ U, ρ v3 u ∈ U) → (∀ u ∈ U, ρ τ u ∈ U) → (∀ u ∈ U, ρ τ⁻¹ u ∈ U) →
      ∀ u ∈ U, ρ v1 u = u := by
    intro U hU_dim hU1 hU2 hU3 hUτ hUτi
    let A1 : U →ₗ[K] U := (ρ v1).restrict hU1
    let A3 : U →ₗ[K] U := (ρ v3).restrict hU3
    let B : U →ₗ[K] U := (ρ τ).restrict hUτ
    let Bi : U →ₗ[K] U := (ρ τ⁻¹).restrict hUτi
    have hA1_sq : ∀ x : U, A1 (A1 x) = x := fun x => Subtype.ext <| by
      change ρ v1 (ρ v1 x.val) = x.val
      rw [← mul_apply_eq_comp, ← map_mul, hv1_sq, map_one, one_apply_eq_self]
    have hA1_comm : A1 = B * A3 * Bi * A3 := by
      ext x
      change ρ v1 x.val = ρ τ (ρ v3 (ρ τ⁻¹ (ρ v3 x.val)))
      rw [hv1_is_comm]
      simp [map_mul]
    have hBBi : B * Bi = 1 := by
      ext x
      change ρ τ (ρ τ⁻¹ x.val) = x.val
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    have hA3_sq : A3 * A3 = 1 := by
      ext x
      change ρ v3 (ρ v3 x.val) = x.val
      rw [← mul_apply_eq_comp, ← map_mul, hv3_sq, map_one, one_apply_eq_self]
    obtain ⟨hdim_sum, hEm_ne1⟩ :=
      involution_neg_eigenspace_finrank_ne_one hA1_sq hA1_comm hBBi hA3_sq
    have hEm_0_or_Ep_0 :
        Module.finrank K (LinearMap.ker (A1 + LinearMap.id)) = 0 ∨
        Module.finrank K (LinearMap.ker (A1 - LinearMap.id)) = 0 := by omega
    rcases hEm_0_or_Ep_0 with hEm0 | hEp0
    · have hEp_top : LinearMap.ker (A1 - LinearMap.id) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by omega)
      intro u hu
      have hmem : (⟨u, hu⟩ : U) ∈ LinearMap.ker (A1 - LinearMap.id) := hEp_top ▸ Submodule.mem_top
      exact congrArg Subtype.val (sub_eq_zero.mp (LinearMap.mem_ker.mp hmem))
    · have hEm_top : LinearMap.ker (A1 + LinearMap.id) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by omega)
      have hA1_neg : ∀ x : U, A1 x = -x := fun x =>
        eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp (hEm_top ▸ Submodule.mem_top))
      have hconj_neg : ∀ {g h : alternatingGroup (Fin 7)}, τ * g * τ⁻¹ = h →
          (∀ u ∈ U, ρ g u = -u) → ∀ u ∈ U, ρ h u = -u := by
        intro g h hgh hg u hu
        have h1 : ρ h u = ρ τ (ρ g (ρ τ⁻¹ u)) := by
          rw [← hgh, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
        rw [h1, hg _ (hUτi u hu), map_neg, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
          map_one, one_apply_eq_self]
      have hv1_neg : ∀ u ∈ U, ρ v1 u = -u := fun u hu => congrArg Subtype.val (hA1_neg ⟨u, hu⟩)
      have hv3_neg : ∀ u ∈ U, ρ v3 u = -u := hconj_neg hτ_v1 hv1_neg
      have hv2_neg : ∀ u ∈ U, ρ v2 u = -u := hconj_neg hτ_v3 hv3_neg
      intro u hu
      have h3eq : ρ v3 u = u := by
        rw [← hv12_eq, map_mul, mul_apply_eq_comp, hv2_neg u hu, map_neg, hv1_neg u hu, neg_neg]
      have h3neg : ρ v3 u = -u := hv3_neg u hu
      have hu0 : u = 0 := by
        have h2u : (2 : K) • u = 0 := by
          rw [two_smul]
          calc
            u + u = u + (-u) := by rw [← h3neg, h3eq]
            _ = 0 := add_neg_cancel _
        exact (smul_eq_zero.mp h2u).resolve_left two_ne_zero
      rw [hu0, map_zero]
  have hpres : ∀ (g : alternatingGroup (Fin 7)) (μ : K), g * c = c * g →
      ∀ v ∈ LinearMap.ker (ρ c - μ • LinearMap.id),
      ρ g v ∈ LinearMap.ker (ρ c - μ • LinearMap.id) := by
    intro g μ hgc v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hcv : ρ c v = μ • v := sub_eq_zero.mp hv
    change ρ c (ρ g v) - μ • ρ g v = 0
    rw [sub_eq_zero, ← mul_apply_eq_comp, ← map_mul, ← hgc, map_mul, mul_apply_eq_comp, hcv,
      map_smul]
  have hτi_comm : τ⁻¹ * c = c * τ⁻¹ := by
    have h := congrArg (fun x => τ⁻¹ * x * τ⁻¹) hτ_comm
    simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using h.symm
  have hv1_E1 : ∀ v ∈ LinearMap.ker (ρ c - LinearMap.id), ρ v1 v = v := by
    have h1 : LinearMap.ker (ρ c - LinearMap.id) =
        LinearMap.ker (ρ c - (1 : K) • LinearMap.id) := by simp
    rw [h1]
    exact hv1_triv_on _ (by rwa [← h1]) (hpres v1 1 hv1_comm) (hpres v2 1 hv2_comm)
      (hpres v3 1 hv3_comm) (hpres τ 1 hτ_comm) (hpres τ⁻¹ 1 hτi_comm)
  have hv1_Eω : ∀ v ∈ LinearMap.ker (ρ c - ω • LinearMap.id), ρ v1 v = v :=
    hv1_triv_on _ hdim_Eω_le2 (hpres v1 ω hv1_comm) (hpres v2 ω hv2_comm)
      (hpres v3 ω hv3_comm) (hpres τ ω hτ_comm) (hpres τ⁻¹ ω hτi_comm)
  have hv1_Eω2 : ∀ v ∈ LinearMap.ker (ρ c - ω ^ 2 • LinearMap.id), ρ v1 v = v :=
    hv1_triv_on _ hdim_Eω2_le2 (hpres v1 (ω ^ 2) hv1_comm) (hpres v2 (ω ^ 2) hv2_comm)
      (hpres v3 (ω ^ 2) hv3_comm) (hpres τ (ω ^ 2) hτ_comm) (hpres τ⁻¹ (ω ^ 2) hτi_comm)
  -- Since `V = E₁ ⊕ E_ω ⊕ E_{ω²}`, `ρ v1 = id`, contradicting faithfulness
  have hv1_id : ρ v1 = LinearMap.id := by
    ext v
    have hv_mem : v ∈ LinearMap.ker (ρ c - LinearMap.id) ⊔ LinearMap.range (ρ c - LinearMap.id) :=
      hdecomp.ker_sup_range_eq_top ▸ Submodule.mem_top
    obtain ⟨v_1, hv_1, v_r, hv_r, rfl⟩ := Submodule.mem_sup.mp hv_mem
    rw [hdecomp.range_sub_id_eq] at hv_r
    obtain ⟨v_ω, hv_ω, v_ω2, hv_ω2, rfl⟩ := Submodule.mem_sup.mp hv_r
    simp [hv1_E1 v_1 hv_1, hv1_Eω v_ω hv_ω, hv1_Eω2 v_ω2 hv_ω2]
  exact hv1_ne1 (hinj (hv1_id.trans (map_one ρ).symm))

end BaseCases

/-- In `alternatingGroup (Fin 5)`, the three 3-cycles `(0 1 2)`, `(0 1 3)`, `(0 1 4)` generate
the entire group `A₅`. -/
theorem closure_three_3cycles_eq_top_A5 :
    Subgroup.closure
      ({threeCycleAlt (0 : Fin 5) 1 2 (by decide) (by decide),
        threeCycleAlt (0 : Fin 5) 1 3 (by decide) (by decide),
        threeCycleAlt (0 : Fin 5) 1 4 (by decide) (by decide)} :
        Set (alternatingGroup (Fin 5))) = ⊤ := by
  let r2 := threeCycleAlt (0 : Fin 5) 1 2 (by decide) (by decide)
  let r3 := threeCycleAlt (0 : Fin 5) 1 3 (by decide) (by decide)
  let r4 := threeCycleAlt (0 : Fin 5) 1 4 (by decide) (by decide)
  let K0 := Subgroup.closure ({r2, r3, r4} : Set (alternatingGroup (Fin 5)))
  have hr2 : r2 ∈ K0 := Subgroup.subset_closure (by simp)
  have hr3 : r3 ∈ K0 := Subgroup.subset_closure (by simp)
  have hr4 : r4 ∈ K0 := Subgroup.subset_closure (by simp)
  -- Express every 3-cycle of `A₅` in terms of `r2`, `r3`, `r4` via conjugation
  have htc_mem : ∀ g : alternatingGroup (Fin 5), g.val.IsThreeCycle → g ∈ K0 := by
    intro g hg
    have hcard_pos : 0 < #g.val.supportFinset := by
      rw [hg.card_supportFinset]
      omega
    obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp hcard_pos
    let b := g.val a
    let c := g.val b
    have hsupp : g.val.supportFinset = {a, b, c} :=
      hg.supportFinset_eq_iff_mem_supportFinset.mpr ha_mem
    have hnodup : [a, b, c].Nodup := hg.nodup_iff_mem_supportFinset.mpr ha_mem
    have hab : a ≠ b := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
      exact hnodup.left.left
    have hac : a ≠ c := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
      exact hnodup.left.right
    have hbc : b ≠ c := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
      exact hnodup.right.left
    have hgc : g.val c = a := by
      have hord3 : g.val ^ 3 = 1 := by rw [← hg.orderOf, pow_orderOf_eq_one]
      have h1 := congrArg (fun p : Equiv.Perm (Fin 5) => p a) hord3
      simpa [pow_succ, b, c] using h1
    have hg_eq : g = threeCycleAlt a b c hab hbc := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      by_cases hxa : x = a
      · subst hxa
        exact (threeCycleAlt_apply_a hab hac hbc).symm
      · by_cases hxb : x = b
        · subst hxb
          exact (threeCycleAlt_apply_b hab hac hbc).symm
        · by_cases hxc : x = c
          · subst hxc
            rw [hgc, threeCycleAlt_apply_c hab hbc]
          · have hxnot : x ∉ g.val.supportFinset := by
              rw [hsupp]
              simp [hxa, hxb, hxc]
            rw [Equiv.Perm.notMem_supportFinset_iff.mp hxnot,
              threeCycleAlt_apply_other hab hbc hxa hxb hxc]
    rw [hg_eq]
    have hr : ∀ (x : Fin 5) (_ : x ≠ 0) (hx1 : x ≠ 1),
        threeCycleAlt 0 1 x (by decide) hx1.symm ∈ K0 := by
      intro x hx0 hx1
      fin_cases x
      · exact absurd rfl hx0
      · exact absurd rfl hx1
      · exact hr2
      · exact hr3
      · exact hr4
    have h0jk : ∀ (j k : Fin 5) (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
        (hjk : j ≠ k), threeCycleAlt 0 j k hj0.symm hjk ∈ K0 := by
      intro j k hj0 hj1 hk0 hk1 hjk
      have hconj : (threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹ *
          threeCycleAlt 0 1 j (by decide) hj1.symm *
          threeCycleAlt 0 1 k (by decide) hk1.symm =
          threeCycleAlt 0 j k hj0.symm hjk := by
        have h1 : (threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹ *
            threeCycleAlt 0 1 j (by decide) hj1.symm *
            ((threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹)⁻¹ =
            threeCycleAlt 0 j k hj0.symm hjk := by
          rw [threeCycleAlt_conj _ (by decide) hj0.symm hj1.symm]
          have h0 : ((threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹).val 0 = k :=
            Equiv.Perm.inv_eq_iff_eq.mpr (threeCycleAlt_apply_c (by decide) hk1.symm).symm
          have h1' : ((threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹).val 1 = 0 :=
            Equiv.Perm.inv_eq_iff_eq.mpr (threeCycleAlt_apply_a (by decide) hk0.symm hk1.symm).symm
          have hj' : ((threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹).val j = j :=
            Equiv.Perm.inv_eq_iff_eq.mpr
              (threeCycleAlt_apply_other (by decide) hk1.symm hj0 hj1 hjk).symm
          apply Subtype.ext
          apply Equiv.ext
          intro x
          let gkinv := (threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹
          have hkeq : (threeCycleAlt (gkinv.val 0) (gkinv.val 1) (gkinv.val j)
              (gkinv.val.injective.ne (by decide)) (gkinv.val.injective.ne hj1.symm)).val =
              (threeCycleAlt k 0 j hk0 hj0.symm).val := by
            change Equiv.swap (gkinv.val 0) (gkinv.val 1) * Equiv.swap (gkinv.val 1) (gkinv.val j) =
              Equiv.swap k 0 * Equiv.swap 0 j
            rw [h0, h1', hj']
          change (threeCycleAlt (gkinv.val 0) (gkinv.val 1) (gkinv.val j)
            (gkinv.val.injective.ne (by decide)) (gkinv.val.injective.ne hj1.symm)).val x = _
          rw [hkeq]
          by_cases hxa : x = 0
          · subst hxa
            rw [threeCycleAlt_apply_b hk0 hjk.symm hj0.symm,
              threeCycleAlt_apply_a hj0.symm hk0.symm hjk]
          · by_cases hxj : x = j
            · subst hxj
              rw [threeCycleAlt_apply_c hk0 hj0.symm,
                threeCycleAlt_apply_b hj0.symm hk0.symm hjk]
            · by_cases hxk : x = k
              · subst hxk
                rw [threeCycleAlt_apply_a hk0 hjk.symm hj0.symm,
                  threeCycleAlt_apply_c hj0.symm hjk]
              · rw [threeCycleAlt_apply_other hk0 hj0.symm hxk hxa hxj,
                  threeCycleAlt_apply_other hj0.symm hjk hxa hxj hxk]
        simpa only [inv_inv] using h1
      rw [← hconj]
      exact K0.mul_mem (K0.mul_mem (K0.inv_mem (hr k hk0 hk1)) (hr j hj0 hj1)) (hr k hk0 hk1)
    have h1kj : ∀ (j k : Fin 5) (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
        (hjk : j ≠ k), threeCycleAlt 1 k j hk1.symm hjk.symm ∈ K0 := by
      intro j k hj0 hj1 hk0 hk1 hjk
      have hconj : threeCycleAlt 0 1 k (by decide) hk1.symm *
          threeCycleAlt 0 1 j (by decide) hj1.symm *
          (threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹ =
          threeCycleAlt 1 k j hk1.symm hjk.symm := by
        rw [threeCycleAlt_conj _ (by decide) hj0.symm hj1.symm]
        have h0 : (threeCycleAlt 0 1 k (by decide) hk1.symm).val 0 = 1 :=
          threeCycleAlt_apply_a (by decide) hk0.symm hk1.symm
        have h1' : (threeCycleAlt 0 1 k (by decide) hk1.symm).val 1 = k :=
          threeCycleAlt_apply_b (by decide) hk0.symm hk1.symm
        have hj' : (threeCycleAlt 0 1 k (by decide) hk1.symm).val j = j :=
          threeCycleAlt_apply_other (by decide) hk1.symm hj0 hj1 hjk
        apply Subtype.ext
        change Equiv.swap _ _ * Equiv.swap _ _ = Equiv.swap 1 k * Equiv.swap k j
        rw [h0, h1', hj']
      rw [← hconj]
      exact K0.mul_mem (K0.mul_mem (hr k hk0 hk1) (hr j hj0 hj1)) (K0.inv_mem (hr k hk0 hk1))
    have h234 : threeCycleAlt (2 : Fin 5) 3 4 (by decide) (by decide) ∈ K0 := by
      have h034 : threeCycleAlt (0 : Fin 5) 3 4 (by decide) (by decide) ∈ K0 :=
        h0jk 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hconj : r2⁻¹ * threeCycleAlt (0 : Fin 5) 3 4 (by decide) (by decide) * r2 =
          threeCycleAlt (2 : Fin 5) 3 4 (by decide) (by decide) := Subtype.ext (by decide)
      rw [← hconj]
      exact K0.mul_mem (K0.mul_mem (K0.inv_mem hr2) h034) hr2
    have h243 : threeCycleAlt (2 : Fin 5) 4 3 (by decide) (by decide) ∈ K0 := by
      have hinv : (threeCycleAlt (2 : Fin 5) 3 4 (by decide) (by decide))⁻¹ =
          threeCycleAlt (2 : Fin 5) 4 3 (by decide) (by decide) := Subtype.ext (by decide)
      rw [← hinv]
      exact K0.inv_mem h234
    have hmem_eq : ∀ {a' b' c' : Fin 5} {hab' : a' ≠ b'} {hbc' : b' ≠ c'}
        {y : alternatingGroup (Fin 5)},
        y ∈ K0 → Equiv.swap a' b' * Equiv.swap b' c' = y.val →
        threeCycleAlt a' b' c' hab' hbc' ∈ K0 := by
      intro a' b' c' hab' hbc' y hy h
      have heq : threeCycleAlt a' b' c' hab' hbc' = y := Subtype.ext h
      rwa [heq]
    have htriple : ∀ (a' b' c' : Fin 5) (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c'),
        threeCycleAlt a' b' c' hab' hbc' ∈ K0 := by
      intro a' b' c' hab' hac' hbc'
      fin_cases a' <;> fin_cases b' <;> fin_cases c'
      all_goals first
        | exact absurd rfl hab'
        | exact absurd rfl hac'
        | exact absurd rfl hbc'
        | exact hmem_eq hr2 (by decide)
        | exact hmem_eq hr3 (by decide)
        | exact hmem_eq hr4 (by decide)
        | exact hmem_eq (K0.inv_mem hr2) (by decide)
        | exact hmem_eq (K0.inv_mem hr3) (by decide)
        | exact hmem_eq (K0.inv_mem hr4) (by decide)
        | exact hmem_eq (h0jk 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h0jk 3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h0jk 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h0jk 4 2 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h0jk 3 4 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h0jk 4 3 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h1kj 3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h1kj 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h1kj 4 2 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h1kj 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h1kj 4 3 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h1kj 3 4 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq h234 (by decide)
        | exact hmem_eq h243 (by decide)
    exact htriple a b c hab hac hbc
  rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  intro g hg
  exact htc_mem g hg

end Cslib.GroupTheory
