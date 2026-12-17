/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Basic
public import CslibFrontier.Init
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ALOV Local-to-Global Theorem and Log-Concavity of Lorentzian Polynomials

Proves that every Lorentzian polynomial has a Hessian with at most one positive eigenvalue
throughout the positive orthant `posOrthant σ` and, when nonzero, is log-concave on
`posOrthant σ` (Anari–Liu–Oveis Gharan–Vinzant 2024; Brändén–Huh 2020).

## Main results

* `Cslib.Lorentzian.IsLorentzian.concaveOn_log_and_hessian`: log-concavity (for nonzero
  polynomials) and unconditional positive-orthant Lorentzian Hessian of every Lorentzian
  polynomial.

## Implementation notes

The positive-orthant Hessian bound proceeds by induction on degree using the weighted Markov
operator `M` induced by `MvPolynomial.hessian w P` on the active coordinate set
`S = {i | pderiv i P ≠ 0}`. The finite-dimensional Rayleigh-quotient maximization on `{1}⊥` is
factored into `exists_rayleigh_eigenvector_on_orth`, isolating compactness and first-order
optimality from the M-convex connectivity cut (`mconvex_graph_connected`).
-/

public section

namespace Cslib.Lorentzian

open Finset Matrix MvPolynomial
open scoped BigOperators

section LogConcavity

variable {σ : Type*}

private lemma hessian_eq_zero_eval_of_deg_two [Finite σ] {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous 2) (x : σ → ℝ) :
    MvPolynomial.hessian x P = MvPolynomial.hessian 0 P := by
  ext i j
  simp only [MvPolynomial.hessian]
  exact eval_eq_eval_zero_of_isHomogeneous_zero
    (isHomogeneous_pderiv (isHomogeneous_pderiv hP j) i) x

/-- Connectivity of the second-derivative graph of a degree-`(d + 3)` polynomial with M-convex
support: no nontrivial cut `(A, S \ A)` of active variables can have all cross-partials zero. -/
private lemma mconvex_graph_connected [Fintype σ] [DecidableEq σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous (d + 3))
    (hmc : IsMConvexSupport P.support) {S A : Finset σ}
    (hS : S = Finset.univ.filter (fun i => MvPolynomial.pderiv i P ≠ 0))
    (hAS : A ⊆ S) (hA_ne : A.Nonempty) (hB_ne : (S \ A).Nonempty)
    (hcut : ∀ i ∈ A, ∀ j ∈ S \ A, MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = 0) :
    False := by
  -- Any coordinate positive in a support monomial has a nonzero partial derivative.
  have hmem_pderiv : ∀ k : σ, ∀ γ ∈ P.support, 0 < γ k → MvPolynomial.pderiv k P ≠ 0 := by
    intro k γ hγ hk h0
    have hcoeff := congrArg (fun Q : MvPolynomial σ ℝ => Q.coeff (γ - Finsupp.single k (1 : ℕ))) h0
    rw [MvPolynomial.coeff_pderiv] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff
    rw [tsub_add_cancel_of_le (finsupp_single_le_of_pos hk)] at hcoeff
    have hpos : ((γ - Finsupp.single k (1 : ℕ)) k : ℝ) + 1 ≠ 0 := by positivity
    exact (MvPolynomial.mem_support_iff.mp hγ) ((mul_eq_zero.mp hcoeff).resolve_right hpos)
  -- Zero cross-partials prevent any support monomial from hitting both `A` and `S \ A`.
  have hno_cross : ∀ γ ∈ P.support, ∀ i ∈ A, ∀ j ∈ S \ A, γ i = 0 ∨ γ j = 0 := by
    intro γ hγ i hi j hj
    by_contra hboth
    push Not at hboth
    have hne : i ≠ j := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    let γ' : σ →₀ ℕ := γ - Finsupp.single i (1 : ℕ) - Finsupp.single j (1 : ℕ)
    have hcoeff := congrArg (fun Q : MvPolynomial σ ℝ => Q.coeff γ') (hcut i hi j hj)
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff
    have hrew : γ' + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) = γ := by
      ext m
      simp only [γ', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases hmi : m = i
      · subst hmi
        simp only [↓reduceIte, hne]
        omega
      · by_cases hmj : m = j
        · subst hmj
          simp only [hmi, ↓reduceIte]
          omega
        · simp only [hmi, hmj, ↓reduceIte, Nat.sub_zero, add_zero]
    rw [hrew] at hcoeff
    have hp1 : ((γ' i : ℝ) + 1) ≠ 0 := by positivity
    have hp2 : (((γ' + Finsupp.single i (1 : ℕ)) j : ℝ) + 1) ≠ 0 := by positivity
    have hc0 : P.coeff γ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right hp1)).resolve_right hp2
    exact (MvPolynomial.mem_support_iff.mp hγ) hc0
  -- Pick monomials `α, β ∈ P.support` supported inside `A` and `S \ A` respectively.
  obtain ⟨i₀, hi₀⟩ := hA_ne
  obtain ⟨j₀, hj₀⟩ := hB_ne
  have hi₀_ne : MvPolynomial.pderiv i₀ P ≠ 0 := by
    have hmem := hAS hi₀
    rw [hS, Finset.mem_filter] at hmem
    exact hmem.2
  have hj₀_ne : MvPolynomial.pderiv j₀ P ≠ 0 := by
    have hmem := (Finset.mem_sdiff.mp hj₀).1
    rw [hS, Finset.mem_filter] at hmem
    exact hmem.2
  obtain ⟨α', hα'⟩ := MvPolynomial.support_nonempty.mpr hi₀_ne
  obtain ⟨β', hβ'⟩ := MvPolynomial.support_nonempty.mpr hj₀_ne
  set α := α' + Finsupp.single i₀ (1 : ℕ)
  set β := β' + Finsupp.single j₀ (1 : ℕ)
  have hα : α ∈ P.support := (mem_support_pderiv_iff i₀ α').mp hα'
  have hβ : β ∈ P.support := (mem_support_pderiv_iff j₀ β').mp hβ'
  have hαi₀ : 0 < α i₀ := by
    simp only [α, FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    omega
  have hβj₀ : 0 < β j₀ := by
    simp only [β, FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    omega
  have hβi₀ : β i₀ = 0 := (hno_cross β hβ i₀ hi₀ j₀ hj₀).resolve_right (by omega)
  -- Apply M-convex exchange from `α` toward `β` at `i₀`, producing a cross-cut monomial `γ`.
  obtain ⟨j, hj, hγ⟩ := hmc α hα β hβ i₀ (by omega)
  have hjS : j ∈ S := by
    rw [hS, Finset.mem_filter]
    exact ⟨Finset.mem_univ j, hmem_pderiv j β hβ (by omega)⟩
  have hjB : j ∈ S \ A := Finset.mem_sdiff.mpr ⟨hjS, fun hjA =>
    absurd (hno_cross β hβ j hjA j₀ hj₀) (by omega)⟩
  set γ := α - Finsupp.single i₀ (1 : ℕ) + Finsupp.single j (1 : ℕ)
  have hγj : 0 < γ j := by
    simp only [γ, FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_same]
    omega
  have hα_out : ∀ k, k ∉ A → α k = 0 := by
    intro k hk
    by_contra hk0
    have hkS : k ∈ S := by
      rw [hS, Finset.mem_filter]
      exact ⟨Finset.mem_univ k, hmem_pderiv k α hα (Nat.pos_of_ne_zero hk0)⟩
    exact absurd (hno_cross α hα i₀ hi₀ k (Finset.mem_sdiff.mpr ⟨hkS, hk⟩)) (by omega)
  have hα_sumA : ∑ k ∈ A, α k = d + 3 := by
    have htot : ∑ k : σ, α k = d + 3 :=
      (finsupp_weight_one_eq_sum α).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hα))
    rw [← htot, Finset.sum_subset (Finset.subset_univ A)]
    exact fun k _ hk => hα_out k hk
  have hγ_sumA : ∑ k ∈ A, γ k = d + 2 := by
    have hterm : ∀ k ∈ A, γ k + (if k = i₀ then 1 else 0) = α k := fun k hk => by
      have hjk : ¬ j = k := fun h => (Finset.mem_sdiff.mp hjB).2 (h ▸ hk)
      simp only [γ, add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hjk,
        ↓reduceIte, add_zero]
      by_cases hki : k = i₀
      · subst hki
        simp only [↓reduceIte]
        omega
      · simp only [hki, ↓reduceIte, Nat.sub_zero, add_zero]
    have hsubA : ∑ k ∈ A, γ k + 1 = ∑ k ∈ A, α k := by
      calc ∑ k ∈ A, γ k + 1
          = ∑ k ∈ A, γ k + ∑ k ∈ A, (if k = i₀ then 1 else 0) := by
            simp only [Finset.sum_ite_eq', hi₀, ↓reduceIte]
        _ = ∑ k ∈ A, (γ k + if k = i₀ then 1 else 0) := (Finset.sum_add_distrib).symm
        _ = ∑ k ∈ A, α k := Finset.sum_congr rfl hterm
    omega
  obtain ⟨i₁, hi₁A, hi₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k ∈ A, γ k ≠ 0)
  exact absurd (hno_cross γ hγ i₁ hi₁A j hjB) (by omega)

/-- Weighted inner product `∑ i ∈ S, π i * u i * v i` on a finite support `S`. -/
private abbrev weightedIP (S : Finset σ) (π u v : σ → ℝ) : ℝ :=
  ∑ i ∈ S, π i * u i * v i

private lemma weightedIP_comm (S : Finset σ) (π u v : σ → ℝ) :
    weightedIP S π u v = weightedIP S π v u := by
  sum_ring [weightedIP]

private lemma weightedIP_self_nonneg {S : Finset σ} {π : σ → ℝ}
    (hπ_pos : ∀ i ∈ S, 0 < π i) (u : σ → ℝ) :
    0 ≤ weightedIP S π u u :=
  Finset.sum_nonneg fun i hi => by
    have := mul_nonneg (hπ_pos i hi).le (sq_nonneg (u i))
    linarith [sq (u i)]

private lemma weightedIP_self_eq_zero {S : Finset σ} {π : σ → ℝ}
    (hπ_pos : ∀ i ∈ S, 0 < π i) {u : σ → ℝ} (hu0 : weightedIP S π u u = 0) :
    ∀ i ∈ S, u i = 0 := fun i hi => by
  have hnn : ∀ j ∈ S, 0 ≤ π j * u j * u j := fun j hj => by
    have := mul_nonneg (hπ_pos j hj).le (sq_nonneg (u j))
    linarith [sq (u j)]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hu0 i hi
  exact sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith [sq (u i)] : π i * u i ^ 2 = 0)).resolve_left (hπ_pos i hi).ne')

/-- Unit vector in the `π`-weighted orthogonal complement of `1` supported on `S`. -/
private structure UnitOrthVec (S : Finset σ) (π : σ → ℝ) (u : σ → ℝ) : Prop where
  zero_outside : ∀ i, i ∉ S → u i = 0
  norm_eq_one : weightedIP S π u u = 1
  orth_one : weightedIP S π (fun _ => 1) u = 0

/-- Every `π`-unit vector orthogonal to `1` on `S` attains a strictly positive maximum on `S`
and is not constant on `S`. -/
private lemma UnitOrthVec.exists_pos_max_ne_const [DecidableEq σ] {S : Finset σ} {π u : σ → ℝ}
    (hπ_pos : ∀ i ∈ S, 0 < π i) (hu : UnitOrthVec S π u) :
    ∃ i_max ∈ S, 0 < u i_max ∧ (∀ j ∈ S, u j ≤ u i_max) ∧
      (S \ S.filter (fun i => u i = u i_max)).Nonempty := by
  have hS_ne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hSe => by
    simpa only [hSe, weightedIP, Finset.sum_empty, zero_ne_one] using hu.norm_eq_one
  obtain ⟨i_max, hi_maxS, hi_max⟩ := Finset.exists_max_image S u hS_ne
  have ha_pos : 0 < u i_max := lt_of_not_ge fun hle0 => by
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos fun j hj => by
      nlinarith [hπ_pos j hj, hi_max j hj]).mp hu.orth_one
    have h0 : weightedIP S π u u = 0 := Finset.sum_eq_zero fun i hi =>
      mul_eq_zero_of_left (by simpa only [mul_one] using hzero i hi) (u i)
    linarith [hu.norm_eq_one]
  refine ⟨i_max, hi_maxS, ha_pos, hi_max, Finset.ne_empty_iff_nonempty.mp fun hBe => ?_⟩
  have hpos : 0 < weightedIP S π (fun _ => 1) u := Finset.sum_pos (fun i hi => by
    rw [(Finset.mem_filter.mp (Finset.sdiff_eq_empty_iff_subset.mp hBe hi)).2, mul_one]
    exact mul_pos (hπ_pos i hi) ha_pos) hS_ne
  linarith [hu.orth_one]

/-- Finite-dimensional Rayleigh-quotient theorem on `{1}⊥` for a `π`-self-adjoint operator `M`
supported on `S`: if `x` is a `1`-orthogonal vector with positive `π`-norm, then the Rayleigh
quotient achieves its maximum at a `π`-unit eigenvector `uStar` orthogonal to `1` on `S`. -/
private lemma exists_rayleigh_eigenvector_on_orth [Finite σ]
    {S : Finset σ} {π : σ → ℝ} {M : (σ → ℝ) → (σ → ℝ)}
    (hπ_pos : ∀ i ∈ S, 0 < π i)
    (hM_out : ∀ u i, i ∉ S → M u i = 0)
    (hM_lin : ∀ (s t : ℝ) (u v : σ → ℝ), M (s • (u + t • v)) = s • (M u + t • M v))
    (hM_cont : Continuous (fun u : σ → ℝ => weightedIP S π u (M u)))
    (hM_symm : ∀ u v : σ → ℝ, weightedIP S π u (M v) = weightedIP S π (M u) v)
    (hM_orth_one : ∀ u : σ → ℝ,
      weightedIP S π (fun _ => 1) (M u) = weightedIP S π (fun _ => 1) u)
    {x₀ : σ → ℝ} (hx₀_out : ∀ i, i ∉ S → x₀ i = 0)
    (hx₀_pos : 0 < weightedIP S π x₀ x₀)
    (hx₀_one : weightedIP S π (fun _ => 1) x₀ = 0) :
    ∃ uStar : σ → ℝ, ∃ lam : ℝ,
      UnitOrthVec S π uStar ∧
      lam = weightedIP S π uStar (M uStar) ∧
      (∀ i ∈ S, M uStar i = lam * uStar i) ∧
      weightedIP S π x₀ (M x₀) ≤ lam * weightedIP S π x₀ x₀ := by
  classical
  have := Fintype.ofFinite σ
  let K : Set (σ → ℝ) := {u | UnitOrthVec S π u}
  have hnorm_mem_K : ∀ u : σ → ℝ,
      (∀ i, i ∉ S → u i = 0) → 0 < weightedIP S π u u → weightedIP S π (fun _ => 1) u = 0 →
      ((Real.sqrt (weightedIP S π u u))⁻¹ • u) ∈ K := fun u hu_out hu_pos hu_1 => by
    set s := (Real.sqrt (weightedIP S π u u))⁻¹
    have hs2 : s ^ 2 = (weightedIP S π u u)⁻¹ := by simp only [s, inv_pow, Real.sq_sqrt hu_pos.le]
    refine ⟨fun i hi => by simp only [Pi.smul_apply, smul_eq_mul, hu_out i hi, mul_zero], ?_, ?_⟩
    · have h1 : weightedIP S π (s • u) (s • u) = s ^ 2 * weightedIP S π u u := by
        sum_ring [weightedIP, Pi.smul_apply, smul_eq_mul]
      rw [h1, hs2, inv_mul_cancel₀ hu_pos.ne']
    · have h1 : weightedIP S π (fun _ => 1) (s • u) = s * weightedIP S π (fun _ => 1) u := by
        sum_ring [weightedIP, Pi.smul_apply, smul_eq_mul]
      rw [h1, hu_1, mul_zero]
  -- Establish compactness of the weighted sphere `K` to obtain a Rayleigh maximizer `uStar`.
  have hK_closed : IsClosed K := by
    have hK_eq : K = (⋂ i : σ, ⋂ (_ : i ∉ S), {u : σ → ℝ | u i = 0}) ∩
        ({u : σ → ℝ | weightedIP S π u u = 1} ∩
          {u : σ → ℝ | weightedIP S π (fun _ => 1) u = 0}) := by
      ext u
      simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun hu => ⟨hu.zero_outside, hu.norm_eq_one, hu.orth_one⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hK_eq]
    refine (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const).inter <|
      (isClosed_eq (continuous_finsetSum S fun i _ =>
        (continuous_const.mul (continuous_apply i)).mul (continuous_apply i))
        continuous_const).inter
      (isClosed_eq (continuous_finsetSum S fun i _ =>
        continuous_const.mul (continuous_apply i)) continuous_const)
  have hK_bounded : Bornology.IsBounded K := by
    set B : ℝ := ∑ i ∈ S, (π i)⁻¹ + 1
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt B, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg B)]
    intro i
    by_cases hi : i ∈ S
    · have hle : π i * u i ^ 2 ≤ 1 := by
        rw [← hu.norm_eq_one, show π i * u i ^ 2 = π i * u i * u i by ring]
        exact Finset.single_le_sum (f := fun j => π j * u j * u j) (fun j hj => by
          have := mul_nonneg (hπ_pos j hj).le (sq_nonneg (u j))
          linarith [sq (u j)]) hi
      have hpi := hπ_pos i hi
      have hu2 : u i ^ 2 ≤ (π i)⁻¹ := by nlinarith [inv_pos.mpr hpi, mul_inv_cancel₀ hpi.ne']
      have hinv_le : (π i)⁻¹ ≤ ∑ j ∈ S, (π j)⁻¹ :=
        Finset.single_le_sum (fun j hj => inv_nonneg.mpr (hπ_pos j hj).le) hi
      rw [Real.norm_eq_abs]
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]
      linarith
    · rw [hu.zero_outside i hi, norm_zero]
      exact Real.sqrt_nonneg B
  obtain ⟨uStar, huStarK, huStarMax⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bounded).exists_isMaxOn
      ⟨_, hnorm_mem_K x₀ hx₀_out hx₀_pos hx₀_one⟩ hM_cont.continuousOn
  -- Show the residual `r = M uStar - lam • uStar` vanishes on `S` via `uStar + t • r`.
  set lam := weightedIP S π uStar (M uStar)
  let r : σ → ℝ := M uStar - lam • uStar
  have hr_out : ∀ i, i ∉ S → r i = 0 := fun i hi => by
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM_out uStar i hi,
      huStarK.zero_outside i hi, mul_zero, sub_self]
  have hr_1 : weightedIP S π (fun _ => 1) r = 0 := by
    have hsub : weightedIP S π (fun _ => 1) r =
        weightedIP S π (fun _ => 1) (M uStar) - lam * weightedIP S π (fun _ => 1) uStar := by
      sum_ring [weightedIP, r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsub, hM_orth_one, huStarK.orth_one, mul_zero, sub_zero]
  have hr_u : weightedIP S π uStar r = 0 := by
    have hsub : weightedIP S π uStar r =
        weightedIP S π uStar (M uStar) - lam * weightedIP S π uStar uStar := by
      sum_ring [weightedIP, r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsub, huStarK.norm_eq_one, mul_one, sub_self]
  have hrr_zero : weightedIP S π r r = 0 := by
    by_contra hrr_ne
    have hrr_pos : 0 < weightedIP S π r r :=
      lt_of_le_of_ne (weightedIP_self_nonneg hπ_pos r) (Ne.symm hrr_ne)
    have hquad_le : ∀ t : ℝ,
        2 * t * weightedIP S π r r + t ^ 2 * (weightedIP S π r (M r) - lam * weightedIP S π r r) ≤
          0 := fun t => by
      let z : σ → ℝ := uStar + t • r
      have hz_norm : weightedIP S π z z = 1 + t ^ 2 * weightedIP S π r r := by
        have hexp : weightedIP S π z z =
            weightedIP S π uStar uStar + 2 * t * weightedIP S π uStar r +
              t ^ 2 * weightedIP S π r r := by
          sum_ring [weightedIP, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hexp, huStarK.norm_eq_one, hr_u, mul_zero, add_zero]
      have hz_pos : 0 < weightedIP S π z z := by
        rw [hz_norm]
        positivity
      set s := (Real.sqrt (weightedIP S π z z))⁻¹
      have hmax : weightedIP S π (s • z) (M (s • z)) ≤ lam := huStarMax <| hnorm_mem_K z
        (fun i hi => by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, huStarK.zero_outside i hi,
            hr_out i hi, mul_zero, add_zero])
        hz_pos (by
          have h1 : weightedIP S π (fun _ => 1) z =
              weightedIP S π (fun _ => 1) uStar + t * weightedIP S π (fun _ => 1) r := by
            sum_ring [weightedIP, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [h1, huStarK.orth_one, hr_1, mul_zero, add_zero])
      have hΦsz : weightedIP S π (s • z) (M (s • z)) =
          s ^ 2 * (lam + 2 * t * weightedIP S π r r + t ^ 2 * weightedIP S π r (M r)) := by
        rw [hM_lin s t uStar r]
        have hcross : weightedIP S π uStar (M r) = weightedIP S π r (M uStar) :=
          (hM_symm uStar r).trans (weightedIP_comm S π (M uStar) r)
        have hrMu : weightedIP S π r (M uStar) = weightedIP S π r r := by
          have h1 : weightedIP S π r (M uStar) =
              weightedIP S π r r + lam * weightedIP S π uStar r := by
            sum_ring [weightedIP, r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [h1, hr_u, mul_zero, add_zero]
        have hexp : weightedIP S π (s • z) (s • (M uStar + t • M r)) =
            s ^ 2 * (lam + t * weightedIP S π uStar (M r) +
              t * weightedIP S π r (M uStar) + t ^ 2 * weightedIP S π r (M r)) := by
          sum_ring [weightedIP, lam, z, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [hexp, hcross, hrMu]
        ring
      rw [hΦsz, show s ^ 2 = (weightedIP S π z z)⁻¹ by
        simp only [s, inv_pow, Real.sq_sqrt hz_pos.le]] at hmax
      have := (inv_mul_le_iff₀ hz_pos).mp hmax
      rw [hz_norm] at this
      linarith
    set C := |weightedIP S π r (M r) - lam * weightedIP S π r r| + 1
    have hC : 0 < C := by positivity
    set t₀ := weightedIP S π r r / C
    have hbad := hquad_le t₀
    have habs := neg_le_abs (weightedIP S π r (M r) - lam * weightedIP S π r r)
    have h1 : t₀ * C = weightedIP S π r r := div_mul_cancel₀ _ hC.ne'
    nlinarith [div_pos hrr_pos hC, sq_nonneg t₀]
  have hMeig : ∀ i ∈ S, M uStar i = lam * uStar i := fun i hi => by
    have hr0 := weightedIP_self_eq_zero hπ_pos hrr_zero i hi
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at hr0
    exact hr0
  -- Compare `x₀` against the maximum `lam` on `K`.
  set sx := (Real.sqrt (weightedIP S π x₀ x₀))⁻¹
  have hle_lam : weightedIP S π (sx • x₀) (M (sx • x₀)) ≤ lam :=
    huStarMax (hnorm_mem_K x₀ hx₀_out hx₀_pos hx₀_one)
  have hscale : weightedIP S π (sx • x₀) (M (sx • x₀)) = sx ^ 2 * weightedIP S π x₀ (M x₀) := by
    have hM_sx : M (sx • x₀) = sx • M x₀ := by
      simpa only [zero_smul, add_zero] using hM_lin sx 0 x₀ 0
    rw [hM_sx]
    sum_ring [weightedIP, Pi.smul_apply, smul_eq_mul]
  rw [hscale, show sx ^ 2 = (weightedIP S π x₀ x₀)⁻¹ by
    simp only [sx, inv_pow, Real.sq_sqrt hx₀_pos.le]] at hle_lam
  exact ⟨uStar, lam, huStarK, rfl, hMeig, by linarith [(inv_mul_le_iff₀ hx₀_pos).mp hle_lam]⟩

variable [Fintype σ]

/-- Euler identity applied to a Hessian row: `(hessian w Q *ᵥ w) i = m * ∂_i Q(w)` for
degree-`(m + 1)` homogeneous `Q`. -/
private lemma hessian_mulVec_self {m : ℕ} {Q : MvPolynomial σ ℝ}
    (hdeg : Q.IsHomogeneous (m + 1)) (w : σ → ℝ) (i : σ) :
    ((MvPolynomial.hessian w Q).mulVec w) i =
      (m : ℝ) * MvPolynomial.eval w (MvPolynomial.pderiv i Q) := by
  simp only [mulVec, dotProduct, MvPolynomial.hessian]
  have hrew : ∑ j : σ, MvPolynomial.eval w (MvPolynomial.pderiv i (MvPolynomial.pderiv j Q)) * w j =
      ∑ j : σ, w j * MvPolynomial.eval w (MvPolynomial.pderiv j (MvPolynomial.pderiv i Q)) :=
    Finset.sum_congr rfl fun j _ => by rw [MvPolynomial.pderiv_comm, mul_comm]
  rw [hrew, euler_identity (isHomogeneous_pderiv hdeg i) w]

/-- Double Euler identity for the Hessian quadratic form:
`w ⬝ᵥ (hessian w Q *ᵥ w) = (m + 1) * m * Q(w)` for degree-`(m + 1)` homogeneous `Q`. -/
private lemma dotProduct_hessian_mulVec_self {m : ℕ} {Q : MvPolynomial σ ℝ}
    (hdeg : Q.IsHomogeneous (m + 1)) (w : σ → ℝ) :
    dotProduct w ((MvPolynomial.hessian w Q).mulVec w) =
      (m + 1 : ℝ) * (m : ℝ) * MvPolynomial.eval w Q := by
  have h1 : dotProduct w ((MvPolynomial.hessian w Q).mulVec w) =
      (m : ℝ) * ∑ i : σ, w i * MvPolynomial.eval w (MvPolynomial.pderiv i Q) := by
    sum_ring [dotProduct, hessian_mulVec_self hdeg w]
  rw [h1, euler_identity hdeg w]
  push_cast
  ring

/-- Weighted sum of partial-derivative Hessian quadratic forms equals `m` times the Hessian
quadratic form for degree-`(m + 2)` homogeneous `P`. -/
private lemma sum_hessian_pderiv_quad {m : ℕ} {P : MvPolynomial σ ℝ}
    (hdeg : P.IsHomogeneous (m + 2)) (w v : σ → ℝ) :
    ∑ i : σ, w i * dotProduct v ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec v) =
      (m : ℝ) * dotProduct v ((MvPolynomial.hessian w P).mulVec v) := by
  calc ∑ i : σ, w i * dotProduct v ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec v)
      = ∑ j : σ, ∑ k : σ, v j * v k * ∑ i : σ, w i * MvPolynomial.eval w
          (MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P))) := by
        simp only [dotProduct, mulVec, MvPolynomial.hessian, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        rw [MvPolynomial.pderiv_comm k i, MvPolynomial.pderiv_comm j i]
        ring
    _ = (m : ℝ) * dotProduct v ((MvPolynomial.hessian w P).mulVec v) := by
        simp_rw [fun j k => euler_identity (isHomogeneous_pderiv (isHomogeneous_pderiv hdeg k) j) w]
        sum_ring [dotProduct, mulVec, MvPolynomial.hessian]

/-- ALOV local-to-global theorem: every Lorentzian polynomial has a Hessian with at most one
positive eigenvalue at every point of `posOrthant σ`. -/
private lemma isLorentzian_hessian_posOrthant
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) :
    ∀ w ∈ posOrthant σ, HasAtMostOnePosEig (MvPolynomial.hessian w P) := by
  classical
  induction d generalizing P with
  | zero =>
    exact fun w _ => (show MvPolynomial.hessian w P = 0 from Matrix.ext fun i j => by
      simp only [MvPolynomial.hessian, pderiv_eq_zero_of_isHomogeneous_zero hP.isHomogeneous j,
        map_zero, Matrix.zero_apply]) ▸ hasAtMostOnePosEig_zero
  | succ d ih =>
    rcases d with _ | _ | d
    · exact fun w _ => (show MvPolynomial.hessian w P = 0 from Matrix.ext fun i j => by
        simp [MvPolynomial.hessian,
          pderiv_eq_zero_of_isHomogeneous_zero (isHomogeneous_pderiv hP.isHomogeneous j) i]) ▸
        hasAtMostOnePosEig_zero
    · intro w _
      rw [hessian_eq_zero_eval_of_deg_two hP.isHomogeneous w]
      simpa only [iterPDeriv_zero] using hP.hessian_hasAtMostOnePosEig 0 (by
        simp only [FunLike.coe_zero, Pi.zero_apply, Finset.sum_const_zero, zero_add])
    · intro w hw
      -- Set up the active-variable weighted Markov operator `M` and inner product `weightedIP S π`.
      let H := MvPolynomial.hessian w P
      have hHsym : H.IsSymm := hessian_isSymm P w
      let S : Finset σ := Finset.univ.filter (fun i => MvPolynomial.pderiv i P ≠ 0)
      let g : σ → ℝ := fun i => MvPolynomial.eval w (MvPolynomial.pderiv i P)
      let π : σ → ℝ := fun i => w i * g i
      let c : ℝ := (d + 2 : ℝ)
      have hc : 0 < c := by positivity
      have hpderiv_zero : ∀ i, i ∉ S → MvPolynomial.pderiv i P = 0 := fun i hi => by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
      have hg_pos : ∀ i ∈ S, 0 < g i := fun i hi =>
        eval_pos_of_nonneg_ne_zero (isNonnegCoeff_pderiv hP.coeff_nonneg i)
          (Finset.mem_filter.mp hi).2 hw
      have hπ_pos : ∀ i ∈ S, 0 < π i := fun i hi => mul_pos (hw i) (hg_pos i hi)
      have hH_zero_left : ∀ i, i ∉ S → ∀ j, H i j = 0 := fun i hi j => by
        simp only [H, hessian, pderiv_comm i j, hpderiv_zero i hi, map_zero]
      have hsum_S : ∀ i (f : σ → ℝ), ∑ j ∈ S, H i j * f j = ∑ j : σ, H i j * f j := fun i f =>
        sum_subset (subset_univ S) fun j _ hj => by
          rw [(hHsym.apply i j).symm.trans (hH_zero_left j hj i), zero_mul]
      have hH_nonneg : ∀ i j, 0 ≤ H i j := fun i j => by
        rw [show H i j = eval w (pderiv i (pderiv j P)) from rfl, eval_eq]
        exact sum_nonneg fun α _ => mul_nonneg
          (isNonnegCoeff_pderiv (isNonnegCoeff_pderiv hP.coeff_nonneg j) i α)
          (prod_nonneg fun k _ => pow_nonneg (hw k).le _)
      have heuler_g : ∀ i, (H.mulVec w) i = c * g i := fun i => by
        simpa only [H, c, g, Nat.cast_add, Nat.cast_ofNat] using
          hessian_mulVec_self hP.isHomogeneous w i
      let M : (σ → ℝ) → (σ → ℝ) := fun x i =>
        if i ∈ S then (∑ j ∈ S, H i j * (w j * x j)) / (c * g i) else 0
      have hM_quad : ∀ x y : σ → ℝ,
          weightedIP S π x (M y) =
            (1 / c) * dotProduct (fun i => w i * x i) (H.mulVec (fun j => w j * y j)) := by
        intro x y
        simp only [weightedIP, M, π, dotProduct, mulVec]
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp only [hi, ↓reduceIte, hsum_S i (fun j => w j * y j)]
          field_simp [hc.ne', (hg_pos i hi).ne']
        · intro i _ hi
          rw [sum_eq_zero fun j _ => by rw [hH_zero_left i hi j, zero_mul], mul_zero, mul_zero]
      have hM_symm : ∀ x y : σ → ℝ, weightedIP S π x (M y) = weightedIP S π (M x) y := fun x y => by
        rw [weightedIP_comm S π (M x) y, hM_quad, hM_quad, dotProduct_mulVec_symm hHsym]
      have hM_orth_one : ∀ x : σ → ℝ,
          weightedIP S π (fun _ => 1) (M x) = weightedIP S π (fun _ => 1) x := fun x => by
        rw [hM_symm]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hrow : ∑ j ∈ S, H i j * w j = c * g i := (hsum_S i w).trans (heuler_g i)
        simp only [M, hi, ↓reduceIte, mul_one, hrow, div_self (mul_pos hc (hg_pos i hi)).ne']
      -- Induction hypothesis on each `pderiv i P` yields the Oppenheim contraction bound.
      have hM_le_sq : ∀ x : σ → ℝ, weightedIP S π x (M x) ≤ weightedIP S π (M x) (M x) := by
        intro x
        let wx : σ → ℝ := fun k => w k * x k
        have h_each : ∀ i ∈ S,
            dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) ≤
              ((d + 1 : ℝ) * c * g i) * (M x i) ^ 2 := fun i hi => by
          have hHi := ih (hP.pderiv i) w hw
          have hHi_w : ∀ j, ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec w) j =
              (d + 1 : ℝ) * H i j := fun j => by
            simpa only [H, MvPolynomial.hessian, MvPolynomial.pderiv_comm j i, Nat.cast_add,
              Nat.cast_one] using hessian_mulVec_self (isHomogeneous_pderiv hP.isHomogeneous i) w j
          have hwHiw : dotProduct w ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec w) =
              (d + 1 : ℝ) * c * g i := by
            rw [dotProduct_hessian_mulVec_self (isHomogeneous_pderiv hP.isHomogeneous i) w]
            dsimp only [c, g]
            push_cast
            ring
          have hwHiwx : dotProduct w ((hessian w (pderiv i P)).mulVec wx) =
              (d + 1 : ℝ) * c * g i * M x i := by
            rw [dotProduct_mulVec_symm hHi.isSymm w wx]
            simp only [dotProduct, hHi_w, M, hi, ↓reduceIte]
            have hsum_eq : ∑ j : σ, wx j * ((d + 1 : ℝ) * H i j) =
                (d + 1 : ℝ) * ∑ j ∈ S, H i j * (w j * x j) := by
              rw [hsum_S i (fun j => w j * x j)]
              sum_ring [wx]
            rw [hsum_eq]
            field_simp [hc.ne', (hg_pos i hi).ne']
          have hpos_den : 0 < (d + 1 : ℝ) * c * g i :=
            mul_pos (mul_pos (by positivity) hc) (hg_pos i hi)
          have hcs := hHi.cauchy_sylvester w wx (hwHiw ▸ hpos_den)
          rw [hwHiw, hwHiwx] at hcs
          nlinarith
        have hlhs : ∑ i ∈ S, w i *
            dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) =
            (d + 1 : ℝ) * c * weightedIP S π x (M x) := by
          rw [hM_quad, show (d + 1 : ℝ) * c * ((1 / c) * dotProduct wx (H.mulVec wx)) =
              (d + 1 : ℝ) * dotProduct wx (H.mulVec wx) by field_simp [hc.ne'],
            Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
              rw [hpderiv_zero i hi, hessian_zero, zero_mulVec, dotProduct_zero, mul_zero]]
          simpa only [H, Nat.cast_add, Nat.cast_one] using
            sum_hessian_pderiv_quad hP.isHomogeneous w wx
        have hsum_le : (d + 1 : ℝ) * c * weightedIP S π x (M x) ≤
            (d + 1 : ℝ) * c * weightedIP S π (M x) (M x) := by
          rw [← hlhs, show (d + 1 : ℝ) * c * weightedIP S π (M x) (M x) =
              ∑ i ∈ S, w i * (((d + 1 : ℝ) * c * g i) * (M x i) ^ 2) by
            sum_ring [weightedIP, π]]
          exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h_each i hi) (hw i).le
        nlinarith [mul_pos (by positivity : (0 : ℝ) < d + 1) hc]
      -- Apply Rayleigh maximization on `{1}⊥` and rule out `lam ≥ 1` via M-convexity.
      have hM_lin : ∀ (s t : ℝ) (u v : σ → ℝ), M (s • (u + t • v)) = s • (M u + t • M v) := by
        intro s t u v
        ext i
        by_cases hi : i ∈ S
        · sum_ring [M, hi, ↓reduceIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        · simp only [M, hi, ↓reduceIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_zero,
            add_zero]
      have hM_cont : Continuous (fun u : σ → ℝ => weightedIP S π u (M u)) := by
        simp_rw [hM_quad]
        exact continuous_const.mul (continuous_finsetSum univ fun i _ =>
          (continuous_const.mul (continuous_apply i)).mul (continuous_finsetSum univ fun j _ =>
            continuous_const.mul (continuous_const.mul (continuous_apply j))))
      refine hasAtMostOnePosEig_of_orth_nonpos hHsym (w := w) fun y hy => ?_
      let x : σ → ℝ := fun i => y i / w i
      have hwx : (fun i => w i * x i) = y := funext fun i => mul_div_cancel₀ _ (hw i).ne'
      have hx1 : weightedIP S π (fun _ => 1) x = 0 := by
        rw [← hM_orth_one x, hM_quad,
          show (fun i => w i * 1) = w from funext fun i => mul_one (w i), hwx, hy, mul_zero]
      have hxM_le : weightedIP S π x (M x) ≤ 0 := by
        let x₀ : σ → ℝ := fun i => if i ∈ S then x i else 0
        have hx0_1 : weightedIP S π (fun _ => 1) x₀ = 0 :=
          (Finset.sum_congr rfl fun i hi => by simp only [x₀, hi, ↓reduceIte]).trans hx1
        have hx0_M : weightedIP S π x₀ (M x₀) = weightedIP S π x (M x) :=
          Finset.sum_congr rfl fun i hi => by
            simp only [M, x₀, hi, ↓reduceIte]
            congr 2
            exact Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte]
        rw [← hx0_M]
        by_cases hnorm0 : weightedIP S π x₀ x₀ = 0
        · have h0 : weightedIP S π x₀ (M x₀) = 0 := Finset.sum_eq_zero fun i hi => by
            rw [weightedIP_self_eq_zero hπ_pos hnorm0 i hi, mul_zero, zero_mul]
          linarith
        · have hnorm_pos : 0 < weightedIP S π x₀ x₀ :=
            lt_of_le_of_ne (weightedIP_self_nonneg hπ_pos x₀) (Ne.symm hnorm0)
          obtain ⟨uStar, lam, huStarK, hlam_eq, hMeig, hx0_le⟩ :=
            exists_rayleigh_eigenvector_on_orth hπ_pos
              (fun _ i hi => by simp only [M, hi, ↓reduceIte]) hM_lin hM_cont hM_symm hM_orth_one
              (fun i hi => by simp only [x₀, hi, ↓reduceIte]) hnorm_pos hx0_1
          have hlam_sq : lam ≤ lam ^ 2 := by
            have hle := hM_le_sq uStar
            have hsq : weightedIP S π (M uStar) (M uStar) =
                lam ^ 2 * weightedIP S π uStar uStar := by
              simp only [weightedIP, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hMeig i hi]
              ring
            rw [hsq, huStarK.norm_eq_one, mul_one, ← hlam_eq] at hle
            exact hle
          have hlam_lt_one : lam < 1 := by
            by_contra hge
            push Not at hge
            obtain ⟨i_max, hi_maxS, ha_pos, hi_max, hB_ne⟩ := huStarK.exists_pos_max_ne_const hπ_pos
            set a := uStar i_max
            let A : Finset σ := S.filter (fun i => uStar i = a)
            refine mconvex_graph_connected hP.isHomogeneous hP.mConvexSupport rfl (A := A)
              (Finset.filter_subset _ S) ⟨i_max, Finset.mem_filter.mpr ⟨hi_maxS, rfl⟩⟩ hB_ne
              fun i hiA j hjB => ?_
            obtain ⟨hiS, hui⟩ := Finset.mem_filter.mp hiA
            obtain ⟨hjS, hjNA⟩ := Finset.mem_sdiff.mp hjB
            have huj_lt : uStar j < a := lt_of_le_of_ne (hi_max j hjS) fun heq =>
              hjNA (Finset.mem_filter.mpr ⟨hjS, heq⟩)
            have hdiff_nn : ∀ k ∈ S, 0 ≤ H i k * w k * (a - uStar k) := fun k hk =>
              mul_nonneg (mul_nonneg (hH_nonneg i k) (hw k).le) (sub_nonneg.mpr (hi_max k hk))
            have hsum_diff : ∑ k ∈ S, H i k * w k * (a - uStar k) ≤ 0 := by
              have hM_i : M uStar i = lam * a := by rw [hMeig i hiS, hui]
              simp only [M, hiS, ↓reduceIte] at hM_i
              have hsum_u := (div_eq_iff (mul_pos hc (hg_pos i hiS)).ne').mp hM_i
              rw [show ∑ k ∈ S, H i k * w k * (a - uStar k) =
                  a * (∑ k ∈ S, H i k * w k) - ∑ k ∈ S, H i k * (w k * uStar k) by sum_ring,
                (hsum_S i w).trans (heuler_g i), hsum_u,
                show a * (c * g i) - lam * a * (c * g i) = (1 - lam) * (a * (c * g i)) by ring]
              exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
                (mul_pos ha_pos (mul_pos hc (hg_pos i hiS))).le
            have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp
              (le_antisymm hsum_diff (Finset.sum_nonneg hdiff_nn)) j hjS
            have hHij0 : H i j = 0 :=
              (mul_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_right
                (sub_pos.mpr huj_lt).ne')).resolve_right (hw j).ne'
            by_contra hpd_ne
            exact (eval_pos_of_nonneg_ne_zero
              (isNonnegCoeff_pderiv (isNonnegCoeff_pderiv hP.coeff_nonneg j) i) hpd_ne hw).ne' hHij0
          nlinarith
      have hquad := hM_quad x x
      rw [hwx] at hquad
      nlinarith [one_div_pos.mpr hc]

/-- Directional derivative along a line `t ↦ eval (x + t • v) P`. -/
private lemma hasDerivAt_eval_line (P : MvPolynomial σ ℝ) (x v : σ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => MvPolynomial.eval (x + s • v) P)
      (∑ i : σ, v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i P)) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, mul_zero,
      Finset.sum_const_zero]
    exact hasDerivAt_const t r
  | add P Q ihP ihQ =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact ihP.add ihQ
  | mul_X P i ihP =>
    have hXi : HasDerivAt (fun s => x i + s * v i) (v i) t := by
      have h1 : HasDerivAt (fun _ : ℝ => x i) 0 t := hasDerivAt_const t (x i)
      have h2 : HasDerivAt (fun s : ℝ => s * v i) (1 * v i) t :=
        (hasDerivAt_id t).mul_const (v i)
      simpa only [zero_add, one_mul] using h1.fun_add h2
    have hmul := ihP.mul hXi
    have hfun : (fun s => MvPolynomial.eval (x + s • v) (P * MvPolynomial.X i)) =
        (fun s => MvPolynomial.eval (x + s • v) P * (x i + s * v i)) := by
      funext s
      simp only [map_mul, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    convert hmul using 1
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
      MvPolynomial.eval_X]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hrew : ∀ j : σ,
        MvPolynomial.eval (x + t • v) (if i = j then (1 : MvPolynomial σ ℝ) else 0) =
          if j = i then 1 else 0 := fun j => by
      by_cases h : j = i
      · subst h
        simp only [↓reduceIte, map_one]
      · have h' : ¬ i = j := Ne.symm h
        simp only [h, h', ↓reduceIte, map_zero]
    simp_rw [hrew]
    have hsplit : ∑ j : σ, v j *
        (MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv j P) * (x i + t * v i) +
          MvPolynomial.eval (x + t • v) P * (if j = i then 1 else 0)) =
        (∑ j : σ, v j * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv j P)) * (x i + t * v i) +
          ∑ j : σ, if j = i then MvPolynomial.eval (x + t • v) P * v i else 0 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hji
      · subst hji
        ring
      · ring
    rw [hsplit]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- A nonzero homogeneous polynomial with nonnegative coefficients whose Hessian has at most one
positive eigenvalue throughout `posOrthant σ` is log-concave on `posOrthant σ`. -/
private lemma concaveOn_log_of_hessian_posOrthant
    {d : ℕ} {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous d) (hnn : ∀ α, 0 ≤ P.coeff α)
    (hP0 : P ≠ 0)
    (hhess : ∀ w ∈ posOrthant σ, HasAtMostOnePosEig (MvPolynomial.hessian w P)) :
    ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P)) := by
  refine ⟨convex_posOrthant σ, fun x hx y hy a b ha hb hab => ?_⟩
  let v : σ → ℝ := y - x
  let φ : ℝ → ℝ := fun t => MvPolynomial.eval (x + t • v) P
  let φ' : ℝ → ℝ := fun t => ∑ i : σ, v i * MvPolynomial.eval (x + t • v) (MvPolynomial.pderiv i P)
  let φ'' : ℝ → ℝ := fun t => dotProduct v ((MvPolynomial.hessian (x + t • v) P).mulVec v)
  let ψ : ℝ → ℝ := fun t => Real.log (φ t)
  have hmem_orth : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • v ∈ posOrthant σ := fun t ht => by
    have heq : x + t • v = (1 - t) • x + t • y := by
      ext i
      simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact convex_posOrthant σ hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hφ_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t := fun t ht =>
    eval_pos_of_nonneg_ne_zero hnn hP0 (hmem_orth t ht)
  -- Compute first and second derivatives of `ψ(t) = log (P (x + t v))` on `[0, 1]`.
  have hdφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t => hasDerivAt_eval_line P x v t
  have hdφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t => by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_eval_line (MvPolynomial.pderiv i P) x v t).const_mul (v i)
    convert hsum using 1
    simp only [φ'', dotProduct, mulVec, MvPolynomial.hessian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.pderiv_comm]
    ring
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := fun t ht =>
    ((hdφ t).continuousAt.log (hφ_pos t ht).ne').continuousWithinAt
  have hψ' : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt ψ (φ' t / φ t) (interior (Set.Icc 0 1)) t := fun t ht =>
    ((hdφ t).log (hφ_pos t (interior_subset ht)).ne').hasDerivWithinAt
  have hψ'' : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt (fun s => φ' s / φ s) ((φ'' t * φ t - (φ' t) ^ 2) / (φ t) ^ 2)
        (interior (Set.Icc 0 1)) t := fun t ht => by
    have hdiv := ((hdφ' t).div (hdφ t) (hφ_pos t (interior_subset ht)).ne').hasDerivWithinAt
      (s := interior (Set.Icc 0 1))
    convert hdiv using 1
    ring
  -- Nonpositivity of `ψ''` follows from Cauchy–Sylvester at `w = x + t v` and Euler's identity.
  have hψ''_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      (φ'' t * φ t - (φ' t) ^ 2) / (φ t) ^ 2 ≤ 0 := fun t ht => by
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have hpos := hφ_pos t htIcc
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    let w := x + t • v
    have hw : w ∈ posOrthant σ := hmem_orth t htIcc
    cases d with
    | zero =>
      have h0' : φ' t = 0 := Finset.sum_eq_zero fun i _ => by
        rw [pderiv_eq_zero_of_isHomogeneous_zero hdeg i, map_zero, mul_zero]
      have h0'' : φ'' t = 0 := by
        simp [φ'', dotProduct, mulVec, MvPolynomial.hessian,
          pderiv_eq_zero_of_isHomogeneous_zero hdeg]
      rw [h0', h0'']
      norm_num
    | succ d =>
      cases d with
      | zero =>
        have h0'' : φ'' t = 0 := by
          simp only [φ'', dotProduct, mulVec, MvPolynomial.hessian]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hrow : ∑ j : σ, MvPolynomial.eval w
              (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) * v j = 0 :=
            Finset.sum_eq_zero fun j _ => by
              rw [pderiv_eq_zero_of_isHomogeneous_zero (isHomogeneous_pderiv hdeg j) i,
                map_zero, zero_mul]
          rw [hrow, mul_zero]
        rw [h0'']
        nlinarith [sq_nonneg (φ' t)]
      | succ d =>
        let Hw := MvPolynomial.hessian w P
        have hHw : HasAtMostOnePosEig Hw := hhess w hw
        have hHw_w : ∀ i, (Hw.mulVec w) i =
            (d + 1 : ℝ) * MvPolynomial.eval w (MvPolynomial.pderiv i P) := fun i => by
          simpa only [Hw, Nat.cast_add, Nat.cast_one] using hessian_mulVec_self hdeg w i
        have hwHw : dotProduct w (Hw.mulVec w) = (d + 2 : ℝ) * (d + 1 : ℝ) * φ t := by
          simpa only [Hw, φ, w, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
            dotProduct_hessian_mulVec_self hdeg w
        have hwHv : dotProduct w (Hw.mulVec v) = (d + 1 : ℝ) * φ' t := by
          rw [dotProduct_mulVec_symm hHw.isSymm w v]
          sum_ring [dotProduct, hHw_w, φ', w]
        have hpos_w : 0 < dotProduct w (Hw.mulVec w) := by
          rw [hwHw]
          positivity
        have hcs := hHw.cauchy_sylvester w v hpos_w
        have hvv : dotProduct v (Hw.mulVec v) = φ'' t := rfl
        rw [hwHw, hwHv, hvv] at hcs
        have hd1 : (0 : ℝ) < d + 1 := by positivity
        have hcs' : (d + 2 : ℝ) * (φ t * φ'' t) ≤ (d + 1 : ℝ) * (φ' t) ^ 2 := by
          have hrew : (d + 2 : ℝ) * (d + 1 : ℝ) * φ t * φ'' t =
              (d + 1 : ℝ) * ((d + 2 : ℝ) * (φ t * φ'' t)) := by ring
          have hrew2 : ((d + 1 : ℝ) * φ' t) ^ 2 = (d + 1 : ℝ) * ((d + 1 : ℝ) * (φ' t) ^ 2) := by
            ring
          rw [hrew, hrew2] at hcs
          nlinarith
        nlinarith [sq_nonneg (φ' t)]
  have hconc := concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (0 : ℝ) 1)
    hψ_cont hψ' hψ'' hψ''_nonpos
  have hineq := hconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    ha hb hab
  have h0 : x + (0 : ℝ) • v = x := by simp only [zero_smul, add_zero]
  have h1 : x + (1 : ℝ) • v = y := by simp only [one_smul, v, add_sub_cancel]
  have hmid : x + (a * 0 + b * 1) • v = a • x + b • y := by
    ext i
    simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have ha' : a = 1 - b := by linarith
    rw [ha']
    ring
  simpa only [ψ, φ, smul_eq_mul, h0, h1, hmid] using hineq

/-- Log-concavity (when `P ≠ 0`) and unconditional positive-orthant Lorentzian Hessian of every
Lorentzian polynomial. At `P = 0` the first conjunct takes the `P = 0` branch (matching
`IsStronglyLogConcave`) rather than relying on `Real.log 0 = 0`, while the Hessian signature
holds unconditionally. -/
theorem IsLorentzian.concaveOn_log_and_hessian
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) :
    (P = 0 ∨ ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P))) ∧
      ∀ w ∈ posOrthant σ, HasAtMostOnePosEig (MvPolynomial.hessian w P) :=
  ⟨(Classical.em (P = 0)).imp_right fun hP0 =>
      concaveOn_log_of_hessian_posOrthant hP.isHomogeneous hP.coeff_nonneg hP0
        (isLorentzian_hessian_posOrthant hP),
    isLorentzian_hessian_posOrthant hP⟩

end LogConcavity

end Cslib.Lorentzian
