/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Circuit.Arithmetic.TwoCutCoherence.Basic
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Second-Derivative Transfer and Completeness for Quintic Forms

This module develops constant-coefficient directional derivatives on multivariate polynomials, the
three-group Leibniz identity and slice-rank transfer bound `C_1(∂_u^2 H) ≤ 3 r` for width-`r`
quintic two-cut representations, quadratic evaluation duality over infinite fields, and the exact
second-derivative completeness inequality `C_{1,3}(f) ≤ C_3(f) Δ_2(f) + 2 C_3(f)^2` over
characteristic-zero fields. These second-derivative transfer and completeness bounds are
original to this formalization for homogeneous quintics over characteristic-zero fields.

## Main definitions

* `Cslib.Circuits.Arithmetic.dirDeriv`,
  `Cslib.Circuits.Arithmetic.dirDerivSq`: first- and second-order
  constant-coefficient directional derivatives.
* `Cslib.Circuits.Arithmetic.secondDerivSliceMax`: maximal second-derivative
  slice rank `Δ_2(f) = sup_u C_1(∂_u^2 f)` in `ℕ∞` for quintic forms.
* `Cslib.Circuits.Arithmetic.quadEvalDual`: point-evaluation dual functional on
  a subspace of homogeneous quadrics.

## Main results

* `Cslib.Circuits.Arithmetic.three_group_leibniz_identity` &
  `Cslib.Circuits.Arithmetic.oneCutComplexity_dirDerivSq_le_three_mul`:
  three-group Leibniz identity and slice-rank transfer `C_1(∂_u^2 H) ≤ 3 r`.
* `Cslib.Circuits.Arithmetic.secondDerivSliceMax_le_three_mul_twoCutComplexity`
  (lower bound `Δ_2(f) ≤ 3 C_{1,3}(f)`).
* `Cslib.Circuits.Arithmetic.span_quadEvalDual_eq_top`: quadratic point
  evaluations span the dual of every finite-dimensional subspace of quadrics over an infinite
  field.
* `Cslib.Circuits.Arithmetic.twoCutComplexity_le_completeness_bound`:
  exact completeness upper bound `C_{1,3}(f) ≤ C_3(f) Δ_2(f) + 2 C_3(f)^2` over any
  characteristic-zero field.
-/

public section

noncomputable section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open scoped BigOperators

/-! ### Directional derivatives, three-group Leibniz transfer, and completeness -/

section SecondDerivativeTheory

section DerivBasics

variable {σ F : Type*} [CommSemiring F]

/-- The constant-coefficient directional derivative `∂_u` along `u : σ → F`. -/
def dirDeriv (u : σ → F) : Derivation F (MvPolynomial σ F) (MvPolynomial σ F) :=
  MvPolynomial.mkDerivation F fun i ↦ C (u i)

@[simp]
theorem dirDeriv_X (u : σ → F) (i : σ) : dirDeriv u (X i) = C (u i) :=
  MvPolynomial.mkDerivation_X _ _ _

/-- `dirDeriv u` vanishes on constant polynomials. -/
theorem dirDeriv_C (u : σ → F) (a : F) : dirDeriv u (C a) = 0 :=
  Derivation.map_algebraMap (dirDeriv u) a

private lemma dirDeriv_eq_sum_vars (u : σ → F) (g : MvPolynomial σ F) :
    dirDeriv u g = ∑ i ∈ g.vars, C (u i) * pderiv i g := by
  classical
  let D : Derivation F (MvPolynomial σ F) (MvPolynomial σ F) :=
    ∑ i ∈ g.vars, (C (u i) : MvPolynomial σ F) • pderiv (R := F) i
  have hD : D g = ∑ i ∈ g.vars, C (u i) * pderiv i g := by simp [D]
  rw [← hD]
  refine derivation_eqOn_supported (fun k hk ↦ ?_) (mem_supported_vars g)
  simp [D, pderiv_X, Pi.single_apply, Finset.mem_coe.mp hk]

/-- `dirDeriv u` decreases homogeneity degree by `1`. -/
theorem isHomogeneous_dirDeriv {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (u : σ → F) :
    (dirDeriv u f).IsHomogeneous (d - 1) := by
  classical
  rw [dirDeriv_eq_sum_vars]
  exact IsHomogeneous.sum _ _ (d - 1) fun i _ ↦ (hf.pderiv).C_mul (u i)

private lemma isHomogeneous_two_mul {n : ℕ} {f : MvPolynomial σ F} (hf : f.IsHomogeneous n) :
    (2 * f).IsHomogeneous n := by
  rw [← map_ofNat C 2]
  exact hf.C_mul 2

/-- The square directional derivative `∂_u^2 f`. -/
def dirDerivSq (u : σ → F) (f : MvPolynomial σ F) : MvPolynomial σ F :=
  dirDeriv u (dirDeriv u f)

/-- Unfolding of `dirDerivSq` as the iterated directional derivative `∂_u (∂_u f)`. -/
theorem dirDerivSq_apply (u : σ → F) (f : MvPolynomial σ F) :
    dirDerivSq u f = dirDeriv u (dirDeriv u f) := by
  rfl

/-- `dirDerivSq u` decreases homogeneity degree by `2`. -/
theorem isHomogeneous_dirDerivSq {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (u : σ → F) :
    (dirDerivSq u f).IsHomogeneous (d - 2) := by
  simpa [dirDerivSq_apply, Nat.sub_sub] using isHomogeneous_dirDeriv (isHomogeneous_dirDeriv hf u) u

/-- `dirDerivSq u` vanishes on any homogeneous linear form. -/
theorem dirDerivSq_of_isHomogeneous_one {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous 1) (u : σ → F) :
    dirDerivSq u f = 0 := by
  have h0 : (dirDeriv u f).IsHomogeneous 0 := isHomogeneous_dirDeriv hf u
  have htd : (dirDeriv u f).totalDegree = 0 := by
    rw [MvPolynomial.totalDegree_zero_iff_isHomogeneous]; exact h0
  rw [dirDerivSq_apply, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd, dirDeriv_C]

/-- Second-order Leibniz rule for `dirDerivSq`. -/
theorem dirDerivSq_mul (u : σ → F) (f g : MvPolynomial σ F) :
    dirDerivSq u (f * g) =
      dirDerivSq u f * g + 2 * (dirDeriv u f * dirDeriv u g) + f * dirDerivSq u g := by
  simp only [dirDerivSq_apply, Derivation.leibniz, map_add, smul_eq_mul]
  ring

/-- `dirDerivSq u` commutes with finite sums. -/
theorem dirDerivSq_sum {ι : Type*} (u : σ → F) (s : Finset ι) (f : ι → MvPolynomial σ F) :
    dirDerivSq u (∑ i ∈ s, f i) = ∑ i ∈ s, dirDerivSq u (f i) := by
  simp [dirDerivSq_apply, map_sum]

/-- For a homogeneous quadratic form `Q`, `∂_u^2 Q = 2 * C (eval u Q)`. -/
theorem dirDerivSq_quadratic_eq_two_mul_eval {Q : MvPolynomial σ F}
    (hQ : Q.IsHomogeneous 2) (u : σ → F) :
    dirDerivSq u Q = C (2 * eval u Q) := by
  classical
  rw [Q.as_sum, dirDerivSq_sum, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : m.degree = 2 := by
    rw [Finsupp.degree_apply]; exact (hQ.degree_eq_sum_deg_support hm).symm
  obtain ⟨m₁, hm₁le, hd1⟩ := Finsupp.exists_le_degree_eq m 1 (by omega)
  obtain ⟨m₂, hm12⟩ := le_iff_exists_add.mp hm₁le
  have hd2 : m₂.degree = 1 := by
    have := congrArg Finsupp.degree hm12
    rw [map_add, hd1, hdeg] at this
    omega
  obtain ⟨i, rfl⟩ := Finsupp.range_single_one.ge hd1
  obtain ⟨j, rfl⟩ := Finsupp.range_single_one.ge hd2
  have hmon : monomial m (Q.coeff m) = C (Q.coeff m) * (X i * X j) := by
    rw [hm12, X, X, monomial_mul_monomial, C_mul_monomial, mul_one, mul_one]
  rw [hmon, dirDerivSq_apply, Derivation.leibniz, dirDeriv_C, smul_zero, add_zero]
  simp only [smul_eq_mul, Derivation.leibniz, dirDeriv_X, dirDeriv_C, map_add, map_mul,
    mul_zero, add_zero, zero_add, eval_C, eval_X, map_ofNat]
  ring

/-- The maximal second-derivative slice rank `Δ_2(f) = sup_{u : σ → F} C_1(∂_u^2 f)` in `ℕ∞` for
a quintic form `f`. -/
def secondDerivSliceMax (f : MvPolynomial σ F) : ℕ∞ :=
  ⨆ u : σ → F, oneCutComplexity 1 3 (dirDerivSq u f)

/-- For every direction `u`, `C_1(∂_u^2 f) ≤ Δ_2(f)`. -/
theorem oneCutComplexity_dirDerivSq_le_secondDerivSliceMax (f : MvPolynomial σ F) (u : σ → F) :
    oneCutComplexity 1 3 (dirDerivSq u f) ≤ secondDerivSliceMax f :=
  le_iSup (fun u ↦ oneCutComplexity 1 3 (dirDerivSq u f)) u

/-- `Δ_2(f) ≤ B` iff `C_1(∂_u^2 f) ≤ B` for every direction `u`. -/
theorem secondDerivSliceMax_le_iff {f : MvPolynomial σ F} {B : ℕ∞} :
    secondDerivSliceMax f ≤ B ↔ ∀ u : σ → F, oneCutComplexity 1 3 (dirDerivSq u f) ≤ B :=
  iSup_le_iff

end DerivBasics

/-- Three-group Leibniz identity for a quintic two-cut representation
`H = ∑ i, ∑ j, p i * m i j * q j`. -/
theorem three_group_leibniz_identity {σ F : Type*} [CommSemiring F] {r : ℕ}
    (u : σ → F)
    (p : Fin r → MvPolynomial σ F)
    (m : Fin r → Fin r → MvPolynomial σ F)
    (q : Fin r → MvPolynomial σ F)
    (hp : ∀ i, (p i).IsHomogeneous 1) :
    dirDerivSq u (∑ i, ∑ j, p i * m i j * q j) =
      (∑ j, (∑ i, (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j))) * q j)
      + (∑ j, (∑ i, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j))) *
          dirDeriv u (q j))
      + (∑ i, p i * (∑ j, m i j * dirDerivSq u (q j))) := by
  have hterm : ∀ i j : Fin r,
      dirDerivSq u (p i * m i j * q j) =
        (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j)) * q j +
        (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j)) * dirDeriv u (q j) +
        p i * (m i j * dirDerivSq u (q j)) := by
    intro i j
    rw [dirDerivSq_mul, dirDerivSq_mul, Derivation.leibniz,
      dirDerivSq_of_isHomogeneous_one (hp i) u]
    ring
  have h1 : dirDerivSq u (∑ i, ∑ j, p i * m i j * q j) =
      (∑ i, ∑ j, (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j)) * q j) +
      (∑ i, ∑ j, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j)) * dirDeriv u (q j)) +
      (∑ i, p i * ∑ j, m i j * dirDerivSq u (q j)) := by
    sum_ring [dirDerivSq_sum, hterm]
  rw [h1]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    sum_ring
  · rw [Finset.sum_comm]
    sum_ring

/-- Every width-`r` two-cut representation of a quintic `H` at cuts `(1, 3)` satisfies
`C_1(∂_u^2 H) ≤ 3 r` for every direction `u`. -/
theorem oneCutComplexity_dirDerivSq_le_three_mul {σ F : Type*} [CommSemiring F]
    {H : MvPolynomial σ F} {r : ℕ} (u : σ → F) (hH : HasTwoCutWidth 1 3 5 H r) :
    oneCutComplexity 1 3 (dirDerivSq u H) ≤ 3 * (r : ℕ∞) := by
  rw [hasTwoCutWidth_iff] at hH
  rcases hH with ⟨_, _, p, m, q, hp, hm, hq, rfl⟩
  rw [three_group_leibniz_identity u p m q hp]
  have h1 : HasOneCutWidth 1 3
      (∑ j, (∑ i, (2 * dirDeriv u (p i) * dirDeriv u (m i j) + p i * dirDerivSq u (m i j))) *
        q j) r := by
    rw [hasOneCutWidth_iff]
    refine ⟨by omega, fun j ↦ ∑ i, (2 * dirDeriv u (p i) * dirDeriv u (m i j) +
        p i * dirDerivSq u (m i j)), q, ?_, hq, rfl⟩
    intro j
    refine IsHomogeneous.sum _ _ 1 fun i _ ↦ ?_
    have ht1 : (2 * dirDeriv u (p i) * dirDeriv u (m i j)).IsHomogeneous 1 := by
      simpa using
        (isHomogeneous_two_mul (isHomogeneous_dirDeriv (hp i) u)).mul
          (isHomogeneous_dirDeriv (hm i j) u)
    have ht2 : (p i * dirDerivSq u (m i j)).IsHomogeneous 1 := by
      simpa using (hp i).mul (isHomogeneous_dirDerivSq (hm i j) u)
    exact ht1.add ht2
  have h2 : HasOneCutWidth 1 3
      (∑ j, (∑ i, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j))) *
        dirDeriv u (q j)) r := by
    rw [hasOneCutWidth_iff]
    refine ⟨by omega, fun j ↦ dirDeriv u (q j),
      fun j ↦ ∑ i, (2 * dirDeriv u (p i) * m i j + 2 * p i * dirDeriv u (m i j)),
      fun j ↦ isHomogeneous_dirDeriv (hq j) u, ?_,
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩
    intro j
    refine IsHomogeneous.sum _ _ 2 fun i _ ↦ ?_
    have ht1 : (2 * dirDeriv u (p i) * m i j).IsHomogeneous 2 := by
      simpa using (isHomogeneous_two_mul (isHomogeneous_dirDeriv (hp i) u)).mul (hm i j)
    have ht2 : (2 * p i * dirDeriv u (m i j)).IsHomogeneous 2 := by
      simpa using (isHomogeneous_two_mul (hp i)).mul (isHomogeneous_dirDeriv (hm i j) u)
    exact ht1.add ht2
  have h3 : HasOneCutWidth 1 3 (∑ i, p i * (∑ j, m i j * dirDerivSq u (q j))) r := by
    rw [hasOneCutWidth_iff]
    refine ⟨by omega, p, fun i ↦ ∑ j, m i j * dirDerivSq u (q j), hp, ?_, rfl⟩
    intro i
    refine IsHomogeneous.sum _ _ 2 fun j _ ↦ ?_
    simpa using (hm i j).mul (isHomogeneous_dirDerivSq (hq j) u)
  have htot := oneCutComplexity_le ((h1.add h2).add h3)
  refine htot.trans_eq ?_
  have hmul : r + r + r = 3 * r := by omega
  rw [hmul, Nat.cast_mul, Nat.cast_ofNat]

/-- Lower bound `Δ_2(f) ≤ 3 C_{1,3}(f)` in `ℕ∞` (when `f` is not homogeneous of degree `5`,
the right-hand side is `⊤`). -/
theorem secondDerivSliceMax_le_three_mul_twoCutComplexity {σ F : Type*} [CommSemiring F]
    (f : MvPolynomial σ F) :
    secondDerivSliceMax f ≤ 3 * twoCutComplexity 1 3 5 f := by
  cases h : twoCutComplexity 1 3 5 f with
  | top =>
    simp
  | coe r =>
    rw [secondDerivSliceMax_le_iff]
    intro u
    exact oneCutComplexity_dirDerivSq_le_three_mul u (twoCutComplexity_le_iff.mp h.le)

/-- Point evaluation functional `e_u : W →ₗ[F] F`, `e_u(Q) = Q(u)`, on a subspace `W ≤ R_2` of
homogeneous quadrics. -/
def quadEvalDual {σ F : Type*} [CommSemiring F]
    (W : Submodule F (MvPolynomial.homogeneousSubmodule σ F 2)) (u : σ → F) :
    Module.Dual F W where
  toFun Q := MvPolynomial.eval u Q.val.val
  map_add' Q₁ Q₂ := by simp
  map_smul' c Q := by simp

/-- Evaluation formula for `quadEvalDual`. -/
@[simp]
theorem quadEvalDual_apply {σ F : Type*} [CommSemiring F]
    (W : Submodule F (MvPolynomial.homogeneousSubmodule σ F 2)) (u : σ → F) (Q : W) :
    quadEvalDual W u Q = MvPolynomial.eval u Q.val.val := by
  rfl

/-- Over an infinite field, quadratic point evaluations span the dual `W^*` of every
finite-dimensional subspace `W ≤ R_2`. -/
theorem span_quadEvalDual_eq_top {σ F : Type*} [Field F] [Infinite F]
    (W : Submodule F (MvPolynomial.homogeneousSubmodule σ F 2)) [FiniteDimensional F W] :
    Submodule.span F (Set.range (quadEvalDual W)) = ⊤ := by
  have := Module.Free.of_basis (Module.Basis.ofVectorSpace F W)
  refine Submodule.span_eq_top_of_ne_zero (R := F) (M := W) fun Q hQ ↦ ?_
  by_contra! h
  exact hQ (Subtype.ext (Subtype.ext (MvPolynomial.funext fun u ↦ by simpa using h _ ⟨u, rfl⟩)))

/-- Second-derivative completeness upper bound for quintic forms over a characteristic-zero field:
`C_{1,3}(f) ≤ C_3(f) Δ_2(f) + 2 C_3(f)^2` in `ℕ∞` (when `f` is not homogeneous of degree `5`,
both sides are `⊤`). -/
theorem twoCutComplexity_le_completeness_bound {σ F : Type*} [Field F] [CharZero F]
    (f : MvPolynomial σ F) :
    twoCutComplexity 1 3 5 f ≤
      oneCutComplexity 3 5 f * secondDerivSliceMax f + 2 * (oneCutComplexity 3 5 f) ^ 2 := by
  classical
  cases ht : oneCutComplexity 3 5 f with
  | top =>
    simp [sq]
  | coe t =>
    have hw2 : HasOneCutWidth 2 5 f t :=
      oneCutComplexity_le_iff.mp ((oneCutComplexity_symm (by omega : 2 ≤ 5)).trans ht).le
    obtain ⟨W, hWfin, hWdim, hfW⟩ := hw2.exists_subspace
    have : Module.Free F W := Module.Free.of_basis (Module.Basis.ofVectorSpace F W)
    set s := Module.finrank F W
    have hΔ_ne_top : secondDerivSliceMax f ≠ ⊤ :=
      ne_top_of_le_ne_top
        (WithTop.mul_ne_top (ENat.natCast_ne_top 3)
          (twoCutComplexity_ne_top_iff.mpr ⟨by omega, by omega, hw2.isHomogeneous⟩))
        (secondDerivSliceMax_le_three_mul_twoCutComplexity f)
    obtain ⟨Δ, hΔ⟩ := ENat.ne_top_iff_exists.mp hΔ_ne_top
    -- Points `u j` whose (doubled) evaluations form a basis of `W^*`, and the dual basis `bQ`
    -- of `W`, so that `∂_{u j}^2 (bQ i) = δ_{ij}`.
    obtain ⟨κ, u, -, hspan, hli⟩ := exists_linearIndependent' F (quadEvalDual W)
    let b₀ : Module.Basis κ F (Module.Dual F W) :=
      .mk hli (hspan.trans (span_quadEvalDual_eq_top W)).ge
    have : Fintype κ := @Fintype.ofFinite _ (Module.Finite.finite_basis b₀)
    have hcard : Fintype.card κ = s := by
      rw [← Module.finrank_eq_card_basis b₀,
        (Module.Free.chooseBasis F W).toDualEquiv.symm.finrank_eq]
    let bDual := b₀.unitsSMul fun _ ↦ Units.mk0 (2 : F) two_ne_zero
    let bQ : Module.Basis κ F W := bDual.dualBasis.map (Module.evalEquiv F W).symm
    have hbQ_orth : ∀ i j, dirDerivSq (u j) (bQ i).val.val = if i = j then 1 else 0 := by
      intro i j
      have hev : bDual j (bQ i) = if j = i then 1 else 0 := by
        simp [bQ, Finsupp.single_apply, eq_comm]
      simp only [bDual, b₀, Module.Basis.unitsSMul_apply, Module.Basis.mk_apply, Units.smul_mk0,
        LinearMap.smul_apply, Function.comp_apply, quadEvalDual_apply, smul_eq_mul] at hev
      simp [dirDerivSq_quadratic_eq_two_mul_eval (bQ i).val.property, hev, apply_ite C, eq_comm]
    obtain ⟨G, hG, hfeq⟩ := exists_sum_basis_mul_of_mem_oneCutEndpointSpan bQ hfW
    -- Isolation: `∂_{u j}^2 f = G j + (error of one-cut width `2 s`)`.
    have hG_width : ∀ j, HasOneCutWidth 1 3 (G j) (Δ + 2 * s) := by
      intro j
      have hisol : G j = dirDerivSq (u j) f - ∑ i, (2 * dirDeriv (u j) (bQ i).val.val *
          dirDeriv (u j) (G i) + dirDerivSq (u j) (G i) * (bQ i).val.val) := by
        rw [eq_sub_iff_add_eq, hfeq, dirDerivSq_sum]
        simp only [dirDerivSq_mul, hbQ_orth, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm ((bQ _).val.val) (dirDerivSq _ _)]
        ring_nf
      have herr : HasOneCutWidth 1 3 (∑ i, (2 * dirDeriv (u j) (bQ i).val.val *
          dirDeriv (u j) (G i) + dirDerivSq (u j) (G i) * (bQ i).val.val)) (∑ _i : κ, (1 + 1)) :=
        HasOneCutWidth.sum _ (by omega) fun i _ ↦
          (hasOneCutWidth_mul (by omega) (isHomogeneous_two_mul
              (isHomogeneous_dirDeriv (bQ i).val.property (u j)))
            (isHomogeneous_dirDeriv (hG i) (u j))).add
          (hasOneCutWidth_mul (by omega) (isHomogeneous_dirDerivSq (hG i) (u j))
            (bQ i).val.property)
      have hw_main : HasOneCutWidth 1 3 (dirDerivSq (u j) f) Δ :=
        oneCutComplexity_le_iff.mp <|
          (oneCutComplexity_dirDerivSq_le_secondDerivSliceMax f (u j)).trans_eq hΔ.symm
      have htot := hw_main.sub herr
      rw [← hisol] at htot
      simp only [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at htot
      have hmul : Δ + s * (1 + 1) = Δ + 2 * s := by omega
      rwa [hmul] at htot
    -- Flatten `f = ∑ j, G j * bQ j` with `G j = ∑ ℓ * A` into a three-factor decomposition.
    have hf_sum : f = ∑ j, G j * (bQ j).val.val :=
      hfeq.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    calc twoCutComplexity 1 3 5 f
        ≤ ((∑ _j : κ, (Δ + 2 * s) : ℕ) : ℕ∞) :=
          hf_sum ▸ twoCutComplexity_le
            (HasThreeFactorWidth.sum_mul (l := 3) (d := 5) (by omega) (by omega) hG_width
              fun j ↦ (bQ j).val.property).hasTwoCutWidth
      _ = ((s * (Δ + 2 * s) : ℕ) : ℕ∞) := by simp [hcard]
      _ ≤ ((t * (Δ + 2 * t) : ℕ) : ℕ∞) := by exact_mod_cast Nat.mul_le_mul hWdim (by omega)
      _ = (t : ℕ∞) * secondDerivSliceMax f + 2 * (t : ℕ∞) ^ 2 := by
          rw [← hΔ]
          push_cast
          ring

end SecondDerivativeTheory

end Cslib.Circuits.Arithmetic
