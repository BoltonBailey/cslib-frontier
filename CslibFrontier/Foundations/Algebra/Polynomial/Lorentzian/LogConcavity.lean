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

/-- Unit vector in the `π`-weighted orthogonal complement of `1` supported on `S`. -/
private structure UnitOrthVec (S : Finset σ) (π : σ → ℝ) (u : σ → ℝ) : Prop where
  zero_outside : ∀ i, i ∉ S → u i = 0
  norm_eq_one : weightedIP S π u u = 1
  orth_one : weightedIP S π (fun _ => 1) u = 0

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
  have hip_eq_zero : ∀ u : σ → ℝ, weightedIP S π u u = 0 → ∀ i ∈ S, u i = 0 := fun u hu0 i hi => by
    have hnonneg : ∀ j ∈ S, 0 ≤ π j * u j * u j := fun j hj => by
      have := mul_nonneg (hπ_pos j hj).le (sq_nonneg (u j))
      linarith [sq (u j)]
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hu0 i hi
    have hsq0 : u i ^ 2 = 0 := by
      have h1 : π i * u i ^ 2 = 0 := by linarith [sq (u i)]
      exact (mul_eq_zero.mp h1).resolve_left (hπ_pos i hi).ne'
    exact sq_eq_zero_iff.mp hsq0
  let K : Set (σ → ℝ) := {u | UnitOrthVec S π u}
  have hnorm_mem_K : ∀ u : σ → ℝ,
      (∀ i, i ∉ S → u i = 0) → 0 < weightedIP S π u u → weightedIP S π (fun _ => 1) u = 0 →
      ((Real.sqrt (weightedIP S π u u))⁻¹ • u) ∈ K := fun u hu_out hu_pos hu_1 => by
    set s := (Real.sqrt (weightedIP S π u u))⁻¹
    have hs2 : s ^ 2 = (weightedIP S π u u)⁻¹ := by
      simp only [s, inv_pow, Real.sq_sqrt hu_pos.le]
    refine ⟨fun i hi => by simp only [Pi.smul_apply, smul_eq_mul, hu_out i hi, mul_zero], ?_, ?_⟩
    · have h1 : weightedIP S π (s • u) (s • u) = s ^ 2 * weightedIP S π u u := by
        sum_ring [weightedIP, Pi.smul_apply, smul_eq_mul]
      rw [h1, hs2]
      exact inv_mul_cancel₀ hu_pos.ne'
    · have h1 : weightedIP S π (fun _ => 1) (s • u) = s * weightedIP S π (fun _ => 1) u := by
        sum_ring [weightedIP, Pi.smul_apply, smul_eq_mul]
      rw [h1, hu_1, mul_zero]
  -- Establish compactness of the weighted sphere `K` to obtain a Rayleigh maximizer `uStar`.
  have hK_ne : K.Nonempty := ⟨_, hnorm_mem_K x₀ hx₀_out hx₀_pos hx₀_one⟩
  have hip_cont : Continuous (fun u : σ → ℝ => weightedIP S π u u) :=
    continuous_finsetSum S fun i _ =>
      (continuous_const.mul (continuous_apply i)).mul (continuous_apply i)
  have hip1_cont : Continuous (fun u : σ → ℝ => weightedIP S π (fun _ => 1) u) :=
    continuous_finsetSum S fun i _ => continuous_const.mul (continuous_apply i)
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {u : σ → ℝ | ∀ i, i ∉ S → u i = 0} := by
      have heq : {u : σ → ℝ | ∀ i, i ∉ S → u i = 0} =
          ⋂ i : σ, ⋂ (_ : i ∉ S), {u : σ → ℝ | u i = 0} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have hK_eq : K = {u : σ → ℝ | ∀ i, i ∉ S → u i = 0} ∩
        ({u : σ → ℝ | weightedIP S π u u = 1} ∩
          {u : σ → ℝ | weightedIP S π (fun _ => 1) u = 0}) := by
      ext u
      exact ⟨fun hu => ⟨hu.zero_outside, hu.norm_eq_one, hu.orth_one⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hK_eq]
    exact h1.inter ((isClosed_eq hip_cont continuous_const).inter
      (isClosed_eq hip1_cont continuous_const))
  have hK_bounded : Bornology.IsBounded K := by
    set B : ℝ := ∑ i ∈ S, (π i)⁻¹ + 1
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt B, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg B)]
    intro i
    by_cases hi : i ∈ S
    · have hle : π i * u i ^ 2 ≤ weightedIP S π u u := by
        have hterm : π i * u i ^ 2 = π i * u i * u i := by ring
        rw [hterm]
        exact Finset.single_le_sum (f := fun j => π j * u j * u j) (fun j hj => by
          have h1 : 0 ≤ π j * u j ^ 2 := mul_nonneg (hπ_pos j hj).le (sq_nonneg (u j))
          have h2 : π j * u j * u j = π j * u j ^ 2 := by ring
          linarith) hi
      rw [hu.norm_eq_one] at hle
      have hu2 : u i ^ 2 ≤ (π i)⁻¹ := by
        have hpi := hπ_pos i hi
        nlinarith [inv_pos.mpr hpi, mul_inv_cancel₀ hpi.ne']
      have hinv_le : (π i)⁻¹ ≤ B := by
        have h1 : (π i)⁻¹ ≤ ∑ j ∈ S, (π j)⁻¹ :=
          Finset.single_le_sum (fun j hj => inv_nonneg.mpr (hπ_pos j hj).le) hi
        linarith
      have hsq : |u i| ^ 2 ≤ B := by
        rw [sq_abs]
        linarith
      calc ‖u i‖ = |u i| := Real.norm_eq_abs _
        _ = Real.sqrt (|u i| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt B := Real.sqrt_le_sqrt hsq
    · rw [hu.zero_outside i hi, norm_zero]
      exact Real.sqrt_nonneg B
  obtain ⟨uStar, huStarK, huStarMax⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bounded).exists_isMaxOn
      hK_ne hM_cont.continuousOn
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
  have hrr_nonneg : 0 ≤ weightedIP S π r r := Finset.sum_nonneg fun i hi => by
    have := mul_nonneg (hπ_pos i hi).le (sq_nonneg (r i))
    linarith [sq (r i)]
  have hrr_zero : weightedIP S π r r = 0 := by
    by_contra hrr_ne
    have hrr_pos : 0 < weightedIP S π r r := lt_of_le_of_ne hrr_nonneg (Ne.symm hrr_ne)
    have hquad_le : ∀ t : ℝ,
        2 * t * weightedIP S π r r + t ^ 2 * (weightedIP S π r (M r) - lam * weightedIP S π r r) ≤
          0 := by
      intro t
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
      have hs2 : s ^ 2 = (weightedIP S π z z)⁻¹ := by
        simp only [s, inv_pow, Real.sq_sqrt hz_pos.le]
      have hszK : s • z ∈ K := hnorm_mem_K z
        (fun i hi => by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, huStarK.zero_outside i hi,
            hr_out i hi, mul_zero, add_zero])
        hz_pos
        (by
          have h1 : weightedIP S π (fun _ => 1) z =
              weightedIP S π (fun _ => 1) uStar + t * weightedIP S π (fun _ => 1) r := by
            sum_ring [weightedIP, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [h1, huStarK.orth_one, hr_1, mul_zero, add_zero])
      have hmax : weightedIP S π (s • z) (M (s • z)) ≤ lam := huStarMax hszK
      have hΦsz : weightedIP S π (s • z) (M (s • z)) =
          s ^ 2 * (weightedIP S π uStar (M uStar) + 2 * t * weightedIP S π r (M uStar) +
            t ^ 2 * weightedIP S π r (M r)) := by
        have hMsz : M (s • z) = s • (M uStar + t • M r) := hM_lin s t uStar r
        rw [hMsz]
        have hcross : weightedIP S π uStar (M r) = weightedIP S π r (M uStar) := by
          rw [hM_symm]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hexp : weightedIP S π (s • z) (s • (M uStar + t • M r)) =
            s ^ 2 * (weightedIP S π uStar (M uStar) + t * weightedIP S π uStar (M r) +
              t * weightedIP S π r (M uStar) + t ^ 2 * weightedIP S π r (M r)) := by
          sum_ring [weightedIP, z, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [hexp, hcross]
        ring
      have hrMu : weightedIP S π r (M uStar) = weightedIP S π r r := by
        have h1 : weightedIP S π r (M uStar) =
            weightedIP S π r r + lam * weightedIP S π uStar r := by
          sum_ring [weightedIP, r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [h1, hr_u, mul_zero, add_zero]
      rw [hΦsz, hrMu, hs2] at hmax
      have hmul : lam + 2 * t * weightedIP S π r r + t ^ 2 * weightedIP S π r (M r) ≤
          lam * weightedIP S π z z := by
        have := (inv_mul_le_iff₀ hz_pos).mp hmax
        linarith
      rw [hz_norm] at hmul
      linarith
    set C := |weightedIP S π r (M r) - lam * weightedIP S π r r| + 1
    have hC : 0 < C := by positivity
    set t₀ := weightedIP S π r r / C
    have ht₀ : 0 < t₀ := div_pos hrr_pos hC
    have hbad := hquad_le t₀
    have habs : -(weightedIP S π r (M r) - lam * weightedIP S π r r) ≤ C := by
      have := neg_le_abs (weightedIP S π r (M r) - lam * weightedIP S π r r)
      linarith
    have h1 : t₀ * C = weightedIP S π r r := div_mul_cancel₀ _ hC.ne'
    nlinarith [sq_nonneg t₀]
  have hMeig : ∀ i ∈ S, M uStar i = lam * uStar i := fun i hi => by
    have hr0 : r i = 0 := hip_eq_zero r hrr_zero i hi
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at hr0
    exact hr0
  -- Compare `x₀` against the maximum `lam` on `K`.
  set sx := (Real.sqrt (weightedIP S π x₀ x₀))⁻¹
  have hsx2 : sx ^ 2 = (weightedIP S π x₀ x₀)⁻¹ := by
    simp only [sx, inv_pow, Real.sq_sqrt hx₀_pos.le]
  have hle_lam : weightedIP S π (sx • x₀) (M (sx • x₀)) ≤ lam :=
    huStarMax (hnorm_mem_K x₀ hx₀_out hx₀_pos hx₀_one)
  have hscale : weightedIP S π (sx • x₀) (M (sx • x₀)) = sx ^ 2 * weightedIP S π x₀ (M x₀) := by
    have hM_sx : M (sx • x₀) = sx • M x₀ := by
      have := hM_lin sx 0 x₀ 0
      simpa only [zero_smul, add_zero] using this
    rw [hM_sx]
    sum_ring [weightedIP, Pi.smul_apply, smul_eq_mul]
  rw [hscale, hsx2] at hle_lam
  have hx₀_le : weightedIP S π x₀ (M x₀) ≤ lam * weightedIP S π x₀ x₀ := by
    have := (inv_mul_le_iff₀ hx₀_pos).mp hle_lam
    linarith
  exact ⟨uStar, lam, huStarK, rfl, hMeig, hx₀_le⟩

variable [Fintype σ]

/-- ALOV local-to-global theorem: every Lorentzian polynomial has a Hessian with at most one
positive eigenvalue at every point of `posOrthant σ`. -/
private lemma isLorentzian_hessian_posOrthant
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) :
    ∀ w ∈ posOrthant σ, HasAtMostOnePosEig (MvPolynomial.hessian w P) := by
  classical
  induction d generalizing P with
  | zero =>
    intro w _
    have hH : MvPolynomial.hessian w P = 0 := by
      ext i j
      simp only [MvPolynomial.hessian, pderiv_eq_zero_of_isHomogeneous_zero hP.isHomogeneous j,
        map_zero, Matrix.zero_apply]
    rw [hH]
    exact hasAtMostOnePosEig_zero
  | succ d ih =>
    cases d with
    | zero =>
      intro w _
      have hH : MvPolynomial.hessian w P = 0 := by
        ext i j
        have h0 := pderiv_eq_zero_of_isHomogeneous_zero (isHomogeneous_pderiv hP.isHomogeneous j) i
        simp [MvPolynomial.hessian, h0]
      rw [hH]
      exact hasAtMostOnePosEig_zero
    | succ d =>
      cases d with
      | zero =>
        intro w _
        rw [hessian_eq_zero_eval_of_deg_two hP.isHomogeneous w]
        simpa only [iterPDeriv_zero] using hP.hessian_hasAtMostOnePosEig 0 (by
          simp only [FunLike.coe_zero, Pi.zero_apply, Finset.sum_const_zero, zero_add])
      | succ d =>
        intro w hw
        by_cases hP0 : P = 0
        · subst hP0
          rw [hessian_zero]
          exact hasAtMostOnePosEig_zero
        -- Set up the active-variable weighted Markov operator `M` and inner product `ip`.
        let H := MvPolynomial.hessian w P
        have hHsym : H.IsSymm := hessian_isSymm P w
        let S : Finset σ := Finset.univ.filter (fun i => MvPolynomial.pderiv i P ≠ 0)
        let g : σ → ℝ := fun i => MvPolynomial.eval w (MvPolynomial.pderiv i P)
        let π : σ → ℝ := fun i => w i * g i
        let c : ℝ := (d + 2 : ℝ)
        have hc : 0 < c := by positivity
        have hπ_pos : ∀ i ∈ S, 0 < π i := fun i hi =>
          mul_pos (hw i)
            (eval_pos_of_nonneg_ne_zero (isNonnegCoeff_pderiv hP.coeff_nonneg i)
              (Finset.mem_filter.mp hi).2 hw)
        have hg_pos : ∀ i ∈ S, 0 < g i := fun i hi =>
          eval_pos_of_nonneg_ne_zero (isNonnegCoeff_pderiv hP.coeff_nonneg i)
            (Finset.mem_filter.mp hi).2 hw
        have hg_zero : ∀ i, i ∉ S → g i = 0 := fun i hi => by
          have h0 : MvPolynomial.pderiv i P = 0 := by
            by_contra hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp only [g, h0, map_zero]
        have hH_zero_left : ∀ i, i ∉ S → ∀ j, H i j = 0 := fun i hi j => by
          have h0 : MvPolynomial.pderiv i P = 0 := by
            by_contra hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp only [H, MvPolynomial.hessian]
          rw [MvPolynomial.pderiv_comm, h0, map_zero, map_zero]
        have hH_zero_right : ∀ i j, j ∉ S → H i j = 0 := fun i j hj => by
          rw [← hHsym.apply i j]
          exact hH_zero_left j hj i
        have hH_nonneg : ∀ i j, 0 ≤ H i j := fun i j => by
          by_cases h0 : MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = 0
          · simp only [H, MvPolynomial.hessian, h0, map_zero, le_refl]
          · exact (eval_pos_of_nonneg_ne_zero
              (isNonnegCoeff_pderiv (isNonnegCoeff_pderiv hP.coeff_nonneg j) i) h0 hw).le
        have heuler_g : ∀ i, ∑ j : σ, H i j * w j = c * g i := fun i => by
          have h1 := euler_identity (isHomogeneous_pderiv hP.isHomogeneous i) w
          have hrew : ∑ j : σ, H i j * w j =
              ∑ j : σ, w j *
                MvPolynomial.eval w (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) :=
            Finset.sum_congr rfl fun j _ => by
              simp only [H, MvPolynomial.hessian, MvPolynomial.pderiv_comm, mul_comm]
          rw [hrew, h1]
          simp only [c, g, Nat.cast_add, Nat.cast_ofNat]
        let M : (σ → ℝ) → (σ → ℝ) := fun x i =>
          if i ∈ S then (∑ j ∈ S, H i j * (w j * x j)) / (c * g i) else 0
        let ip : (σ → ℝ) → (σ → ℝ) → ℝ := weightedIP S π
        have hM_quad : ∀ x y : σ → ℝ,
            ip x (M y) = (1 / c) *
              dotProduct (fun i => w i * x i) (H.mulVec (fun j => w j * y j)) := by
          intro x y
          simp only [ip, M, π, dotProduct, mulVec]
          rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun i hi => ?_
            simp only [hi, ↓reduceIte]
            have hgi : g i ≠ 0 := (hg_pos i hi).ne'
            have hsum_eq : ∑ j ∈ S, H i j * (w j * y j) = ∑ j : σ, H i j * (w j * y j) :=
              Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
                rw [hH_zero_right i j hj, zero_mul]
            rw [hsum_eq]
            field_simp [hc.ne', hgi]
          · intro i _ hi
            have hrow : ∑ j : σ, H i j * (w j * y j) = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [hH_zero_left i hi j, zero_mul]
            rw [hrow, mul_zero, mul_zero]
        have hM_symm : ∀ x y : σ → ℝ, ip x (M y) = ip (M x) y := by
          intro x y
          have hsym_ip : ip (M x) y = ip y (M x) := by sum_ring [ip, weightedIP]
          rw [hsym_ip, hM_quad, hM_quad, dotProduct_mulVec_symm hHsym]
        have hM_one : ∀ i ∈ S, M (fun _ => 1) i = 1 := fun i hi => by
          simp only [M, hi, ↓reduceIte, mul_one]
          have hsum_eq : ∑ j ∈ S, H i j * w j = ∑ j : σ, H i j * w j :=
            Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
              rw [hH_zero_right i j hj, zero_mul]
          rw [hsum_eq, heuler_g i]
          exact div_self (mul_pos hc (hg_pos i hi)).ne'
        have hM_orth_one : ∀ x : σ → ℝ, ip (fun _ => 1) (M x) = ip (fun _ => 1) x := fun x => by
          rw [hM_symm]
          exact Finset.sum_congr rfl fun i hi => by rw [hM_one i hi]
        -- Induction hypothesis on each `pderiv i P` yields the Oppenheim contraction bound.
        have hM_le_sq : ∀ x : σ → ℝ, ip x (M x) ≤ ip (M x) (M x) := by
          intro x
          let wx : σ → ℝ := fun k => w k * x k
          have h_each : ∀ i ∈ S,
              dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) ≤
                ((d + 1 : ℝ) * c * g i) * (M x i) ^ 2 := by
            intro i hi
            let Hi := MvPolynomial.hessian w (MvPolynomial.pderiv i P)
            have hHi : HasAtMostOnePosEig Hi := ih (hP.pderiv i) w hw
            have hHi_w : ∀ j, (Hi.mulVec w) j = (d + 1 : ℝ) * H i j := fun j => by
              simp only [Hi, mulVec, dotProduct, MvPolynomial.hessian]
              have h1 := euler_identity
                (isHomogeneous_pderiv (isHomogeneous_pderiv hP.isHomogeneous i) j) w
              have hrew : ∑ k : σ,
                  MvPolynomial.eval w (MvPolynomial.pderiv j (MvPolynomial.pderiv k
                    (MvPolynomial.pderiv i P))) * w k =
                  ∑ k : σ, w k *
                    MvPolynomial.eval w (MvPolynomial.pderiv k (MvPolynomial.pderiv j
                      (MvPolynomial.pderiv i P))) :=
                Finset.sum_congr rfl fun k _ => by rw [mul_comm, MvPolynomial.pderiv_comm j k]
              rw [hrew, h1]
              simp only [H, MvPolynomial.hessian, MvPolynomial.pderiv_comm j i,
                Nat.cast_add, Nat.cast_one]
            have hwHiw : dotProduct w (Hi.mulVec w) = (d + 1 : ℝ) * c * g i := by
              have h2 : dotProduct w (Hi.mulVec w) = (d + 1 : ℝ) * ∑ j : σ, H i j * w j := by
                sum_ring [dotProduct, hHi_w]
              rw [h2, heuler_g i, mul_assoc]
            have hwHiwx : dotProduct w (Hi.mulVec wx) = (d + 1 : ℝ) * c * g i * M x i := by
              rw [dotProduct_mulVec_symm hHi.isSymm w wx]
              simp only [dotProduct, hHi_w, M, hi, ↓reduceIte]
              have hsum_eq : ∑ j : σ, wx j * ((d + 1 : ℝ) * H i j) =
                  (d + 1 : ℝ) * ∑ j ∈ S, H i j * (w j * x j) := by
                rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
                · refine Finset.sum_congr rfl fun j _ => ?_
                  dsimp only [wx]
                  ring
                · intro j _ hj
                  rw [hH_zero_right i j hj, mul_zero, mul_zero]
              rw [hsum_eq]
              have hgi : g i ≠ 0 := (hg_pos i hi).ne'
              field_simp [hc.ne', hgi]
            have hpos_den : 0 < (d + 1 : ℝ) * c * g i :=
              mul_pos (mul_pos (by positivity) hc) (hg_pos i hi)
            have hpos_w : 0 < dotProduct w (Hi.mulVec w) := by
              rw [hwHiw]
              exact hpos_den
            have hcs := hHi.cauchy_sylvester w wx hpos_w
            rw [hwHiw, hwHiwx] at hcs
            nlinarith
          have hsum_le : ∑ i ∈ S, w i *
              dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) ≤
              ∑ i ∈ S, w i * (((d + 1 : ℝ) * c * g i) * (M x i) ^ 2) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h_each i hi) (hw i).le
          have hlhs : ∑ i ∈ S, w i *
              dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) =
              (d + 1 : ℝ) * c * ip x (M x) := by
            rw [hM_quad]
            have hmul : (d + 1 : ℝ) * c * ((1 / c) * dotProduct wx (H.mulVec wx)) =
                (d + 1 : ℝ) * dotProduct wx (H.mulVec wx) := by field_simp [hc.ne']
            rw [hmul]
            have hext : ∑ i ∈ S, w i *
                dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) =
                ∑ i : σ, w i *
                  dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) :=
              Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
                have h0 : MvPolynomial.pderiv i P = 0 := by
                  by_contra hne
                  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
                rw [h0, hessian_zero, zero_mulVec, dotProduct_zero, mul_zero]
            rw [hext]
            have hcomm : ∀ i j k : σ,
                MvPolynomial.pderiv j (MvPolynomial.pderiv k (MvPolynomial.pderiv i P)) =
                  MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P)) :=
              fun i j k => by rw [MvPolynomial.pderiv_comm k i, MvPolynomial.pderiv_comm j i]
            have hstep1 : ∑ i : σ, w i *
                dotProduct wx ((MvPolynomial.hessian w (MvPolynomial.pderiv i P)).mulVec wx) =
                ∑ j : σ, ∑ i : σ, w i * (wx j * ∑ k : σ,
                  MvPolynomial.eval w (MvPolynomial.pderiv i (MvPolynomial.pderiv j
                    (MvPolynomial.pderiv k P))) * wx k) := by
              sum_ring [dotProduct, mulVec, MvPolynomial.hessian, hcomm]
            have hstep2 : ∑ j : σ, ∑ i : σ, w i * (wx j * ∑ k : σ,
                  MvPolynomial.eval w (MvPolynomial.pderiv i (MvPolynomial.pderiv j
                    (MvPolynomial.pderiv k P))) * wx k) =
                ∑ j : σ, wx j * ∑ k : σ, wx k * ∑ i : σ,
                  w i * MvPolynomial.eval w (MvPolynomial.pderiv i (MvPolynomial.pderiv j
                    (MvPolynomial.pderiv k P))) := by
              sum_ring
            have heul : ∀ j k : σ, ∑ i : σ,
                w i * MvPolynomial.eval w (MvPolynomial.pderiv i (MvPolynomial.pderiv j
                  (MvPolynomial.pderiv k P))) = (d + 1 : ℝ) * H j k := fun j k => by
              have h1 := euler_identity
                (isHomogeneous_pderiv (isHomogeneous_pderiv hP.isHomogeneous k) j) w
              simpa only [H, MvPolynomial.hessian, Nat.cast_add, Nat.cast_one] using h1
            rw [hstep1, hstep2]
            simp_rw [heul]
            sum_ring [dotProduct, mulVec]
          have hrhs : ∑ i ∈ S, w i * (((d + 1 : ℝ) * c * g i) * (M x i) ^ 2) =
              (d + 1 : ℝ) * c * ip (M x) (M x) := by
            sum_ring [ip, weightedIP, π]
          rw [hlhs, hrhs] at hsum_le
          have hpos : 0 < (d + 1 : ℝ) * c := mul_pos (by positivity) hc
          nlinarith
        -- Apply the Rayleigh-quotient theorem on `{1}⊥` and rule out `lam ≥ 1` via M-convexity.
        have horth_ip : ∀ x : σ → ℝ, ip (fun _ => 1) x = 0 → ip x (M x) ≤ 0 := by
          intro x hx1
          let x₀ : σ → ℝ := fun i => if i ∈ S then x i else 0
          have hx0_1 : ip (fun _ => 1) x₀ = 0 := by
            rw [← hx1]
            exact Finset.sum_congr rfl fun i hi => by simp only [x₀, hi, ↓reduceIte]
          have hx0_M : ip x₀ (M x₀) = ip x (M x) := by
            simp only [ip, M, x₀]
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [hi, ↓reduceIte]
            congr 2
            exact Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte]
          rw [← hx0_M]
          by_cases hnorm0 : ip x₀ x₀ = 0
          · have hzero : ∀ i ∈ S, x₀ i = 0 := fun i hi => by
              have hnonneg : ∀ j ∈ S, 0 ≤ π j * x₀ j * x₀ j := fun j hj => by
                have := mul_nonneg (hπ_pos j hj).le (sq_nonneg (x₀ j))
                linarith [sq (x₀ j)]
              have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hnorm0 i hi
              have h1 : π i * x₀ i ^ 2 = 0 := by linarith [sq (x₀ i)]
              exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (hπ_pos i hi).ne')
            have hval : ip x₀ (M x₀) = 0 := Finset.sum_eq_zero fun i hi => by
              rw [hzero i hi, mul_zero, zero_mul]
            rw [hval]
          · have hnorm_pos : 0 < ip x₀ x₀ := lt_of_le_of_ne
              (Finset.sum_nonneg fun i hi => by
                have := mul_nonneg (hπ_pos i hi).le (sq_nonneg (x₀ i))
                linarith [sq (x₀ i)]) (Ne.symm hnorm0)
            have hM_out : ∀ u i, i ∉ S → M u i = 0 := fun u i hi => by
              simp only [M, hi, ↓reduceIte]
            have hM_lin : ∀ (s t : ℝ) (u v : σ → ℝ),
                M (s • (u + t • v)) = s • (M u + t • M v) := by
              intro s t u v
              ext i
              by_cases hi : i ∈ S
              · sum_ring [M, hi, ↓reduceIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
              · simp only [M, hi, ↓reduceIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
                  mul_zero, add_zero]
            have hM_cont : Continuous (fun u : σ → ℝ => ip u (M u)) := by
              refine continuous_finsetSum S fun i _ =>
                (continuous_const.mul (continuous_apply i)).mul ?_
              by_cases hi : i ∈ S
              · simp only [M, hi, ↓reduceIte]
                exact (continuous_finsetSum S fun j _ =>
                  continuous_const.mul (continuous_const.mul (continuous_apply j))).div_const _
              · simp only [M, hi, ↓reduceIte]
                exact continuous_const
            obtain ⟨uStar, lam, huStarK, hlam_eq, hMeig, hx0_le⟩ :=
              exists_rayleigh_eigenvector_on_orth hπ_pos hM_out hM_lin hM_cont hM_symm hM_orth_one
                (fun i hi => by simp only [x₀, hi, ↓reduceIte]) hnorm_pos hx0_1
            have hlam_sq : lam ≤ lam ^ 2 := by
              have hle := hM_le_sq uStar
              have hsq : ip (M uStar) (M uStar) = lam ^ 2 * ip uStar uStar := by
                simp only [ip, weightedIP, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [hMeig i hi]
                ring
              rw [hsq] at hle
              change weightedIP S π uStar (M uStar) ≤ lam ^ 2 * weightedIP S π uStar uStar at hle
              rw [huStarK.norm_eq_one, mul_one, ← hlam_eq] at hle
              exact hle
            -- Rule out `lam ≥ 1` by taking the maximum-entry set `A ⊂ S` as a graph cut.
            have hlam_lt_one : lam < 1 := by
              by_contra hge
              push Not at hge
              have hS_ne : S.Nonempty := by
                by_contra hSe
                rw [Finset.not_nonempty_iff_eq_empty] at hSe
                have := huStarK.norm_eq_one
                simp only [hSe, Finset.sum_empty] at this
                norm_num at this
              obtain ⟨i_max, hi_maxS, hi_max⟩ := Finset.exists_max_image S uStar hS_ne
              set a := uStar i_max
              have ha_pos : 0 < a := by
                by_contra hle0
                push Not at hle0
                have hall_le : ∀ i ∈ S, uStar i ≤ 0 := fun i hi => (hi_max i hi).trans hle0
                have hzero_all : ∀ i ∈ S, uStar i = 0 := fun i hi => by
                  have hnonpos : ∀ j ∈ S, 0 ≤ -(π j * 1 * uStar j) := fun j hj => by
                    have := mul_nonpos_of_nonneg_of_nonpos (hπ_pos j hj).le (hall_le j hj)
                    linarith
                  have hsum0 : ∑ j ∈ S, -(π j * 1 * uStar j) = 0 := by
                    rw [Finset.sum_neg_distrib]
                    linarith [huStarK.orth_one]
                  have hti := (Finset.sum_eq_zero_iff_of_nonneg hnonpos).mp hsum0 i hi
                  exact (mul_eq_zero.mp (by linarith : π i * uStar i = 0)).resolve_left
                    (hπ_pos i hi).ne'
                have h0 : ip uStar uStar = 0 := Finset.sum_eq_zero fun i hi => by
                  rw [hzero_all i hi, mul_zero]
                linarith [huStarK.norm_eq_one]
              let A : Finset σ := S.filter (fun i => uStar i = a)
              have hAS : A ⊆ S := Finset.filter_subset _ S
              have hA_ne : A.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨hi_maxS, rfl⟩⟩
              have hB_ne : (S \ A).Nonempty := by
                by_contra hBe
                rw [Finset.not_nonempty_iff_eq_empty] at hBe
                have hall_a : ∀ i ∈ S, uStar i = a := fun i hi => by
                  have hiA : i ∈ A := by
                    by_contra hnot
                    exact Finset.notMem_empty i (hBe ▸ Finset.mem_sdiff.mpr ⟨hi, hnot⟩)
                  exact (Finset.mem_filter.mp hiA).2
                have hsum_pos : 0 < ip (fun _ => 1) uStar :=
                  Finset.sum_pos (fun i hi => by
                    rw [hall_a i hi, mul_one]
                    exact mul_pos (hπ_pos i hi) ha_pos) hS_ne
                linarith [huStarK.orth_one]
              have hcut : ∀ i ∈ A, ∀ j ∈ S \ A,
                  MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = 0 := by
                intro i hiA j hjB
                have hiS : i ∈ S := hAS hiA
                have hjS : j ∈ S := (Finset.mem_sdiff.mp hjB).1
                have hui : uStar i = a := (Finset.mem_filter.mp hiA).2
                have huj_lt : uStar j < a := lt_of_le_of_ne (hi_max j hjS) fun heq =>
                  (Finset.mem_sdiff.mp hjB).2 (Finset.mem_filter.mpr ⟨hjS, heq⟩)
                have hdiff_nonneg : ∀ k ∈ S, 0 ≤ H i k * w k * (a - uStar k) := fun k hk =>
                  mul_nonneg (mul_nonneg (hH_nonneg i k) (hw k).le)
                    (sub_nonneg.mpr (hi_max k hk))
                have hsum_diff : ∑ k ∈ S, H i k * w k * (a - uStar k) ≤ 0 := by
                  have hM_i : M uStar i = lam * a := by rw [hMeig i hiS, hui]
                  have hsum_u : ∑ k ∈ S, H i k * (w k * uStar k) = lam * a * (c * g i) := by
                    simp only [M, hiS, ↓reduceIte] at hM_i
                    exact (div_eq_iff (mul_pos hc (hg_pos i hiS)).ne').mp hM_i
                  have hsum_1 : ∑ k ∈ S, H i k * w k = c * g i := by
                    rw [← heuler_g i]
                    exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by
                      rw [hH_zero_right i k hk, zero_mul]
                  have hexp : ∑ k ∈ S, H i k * w k * (a - uStar k) =
                      a * (∑ k ∈ S, H i k * w k) - ∑ k ∈ S, H i k * (w k * uStar k) := by
                    sum_ring
                  rw [hexp, hsum_1, hsum_u]
                  have hpos_acg : 0 < a * (c * g i) := mul_pos ha_pos (mul_pos hc (hg_pos i hiS))
                  have hfac : a * (c * g i) - lam * a * (c * g i) =
                      (1 - lam) * (a * (c * g i)) := by ring
                  rw [hfac]
                  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos_acg.le
                have hsum0 : ∑ k ∈ S, H i k * w k * (a - uStar k) = 0 :=
                  le_antisymm hsum_diff (Finset.sum_nonneg hdiff_nonneg)
                have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsum0 j hjS
                have hHij0 : H i j = 0 :=
                  (mul_eq_zero.mp
                    ((mul_eq_zero.mp hterm0).resolve_right (sub_pos.mpr huj_lt).ne')).resolve_right
                    (hw j).ne'
                by_contra hpd_ne
                have hpos := eval_pos_of_nonneg_ne_zero
                  (isNonnegCoeff_pderiv (isNonnegCoeff_pderiv hP.coeff_nonneg j) i) hpd_ne hw
                simp only [H, MvPolynomial.hessian] at hHij0
                linarith
              exact mconvex_graph_connected hP.isHomogeneous hP.mConvexSupport
                rfl hAS hA_ne hB_ne hcut
            have hlam_nonpos : lam ≤ 0 := by nlinarith
            nlinarith
        -- Convert `ip x (M x) ≤ 0` on `{1}⊥` back into `yᵀ H y ≤ 0` on `{H w}⊥`.
        refine hasAtMostOnePosEig_of_orth_nonpos hHsym (w := w) fun y hy => ?_
        let x : σ → ℝ := fun i => y i / w i
        have hwx : (fun i => w i * x i) = y := by
          ext i
          exact mul_div_cancel₀ _ (hw i).ne'
        have hx1 : ip (fun _ => 1) x = 0 := by
          have h1 : dotProduct w (H.mulVec y) = c * ip (fun _ => 1) x := by
            rw [dotProduct_mulVec_symm hHsym w y]
            simp only [dotProduct, mulVec, ip, π, x]
            rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [heuler_g i]
              have hwi := (hw i).ne'
              field_simp [hwi]
            · intro i _ hi
              rw [heuler_g i, hg_zero i hi, mul_zero, mul_zero]
          rw [h1] at hy
          exact (mul_eq_zero.mp hy).resolve_left hc.ne'
        have hquad := hM_quad x x
        rw [hwx] at hquad
        have hle := horth_ip x hx1
        rw [hquad] at hle
        have h1 : 0 < 1 / c := one_div_pos.mpr hc
        nlinarith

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
          simp only [Hw, mulVec, dotProduct, MvPolynomial.hessian]
          have h1 := euler_identity (isHomogeneous_pderiv hdeg i) w
          have hrew : ∑ j : σ, MvPolynomial.eval w
                (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) * w j =
              ∑ j : σ, w j *
                MvPolynomial.eval w (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) :=
            Finset.sum_congr rfl fun j _ => by rw [MvPolynomial.pderiv_comm, mul_comm]
          rw [hrew, h1]
          push_cast
          rfl
        have hwHw : dotProduct w (Hw.mulVec w) = (d + 2 : ℝ) * (d + 1 : ℝ) * φ t := by
          have h2 : dotProduct w (Hw.mulVec w) =
              (d + 1 : ℝ) * ∑ i : σ, w i * MvPolynomial.eval w (MvPolynomial.pderiv i P) := by
            sum_ring [dotProduct, hHw_w]
          rw [h2, euler_identity hdeg w]
          simp only [φ, w, Nat.cast_add]
          ring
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
