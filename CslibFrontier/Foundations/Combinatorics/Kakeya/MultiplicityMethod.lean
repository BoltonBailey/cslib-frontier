/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import CslibFrontier.Foundations.Data.MvPolynomial.AffineTaylor
import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
# Finite-Field Kakeya Sets and the Method of Multiplicities

This module develops characteristic-free multivariate Hasse derivatives and vanishing
multiplicities atop `MvPolynomial.shift`, and applies them to the polynomial and multiplicity
methods over finite fields:

* **Multivariate Hasse derivatives and vanishing multiplicity** (`mvHasseDeriv`,
  `VanishesToOrder`, `vanishingMult`): defined over any commutative semiring/ring in arbitrary
  characteristic via `MvPolynomial.shift` without factorial division, satisfying the Taylor-shift
  identity (`coeff_shift_eq_eval_mvHasseDeriv`), composition rule, Leibniz rule, and curve
  root-multiplicity bound [DvirKoppartySarafSudan2013].
* **Extended Schwartz–Zippel with multiplicities** (`sum_vanishingMult_piFinset_le`): over any
  integral domain, the sum of vanishing multiplicities of a nonzero polynomial over a finite grid
  `S ^ n` is at most `P.totalDegree * S.card ^ (n - 1)`, extending [Schwartz1980] and [Zippel1979]
  via the multiplicity method [DvirKoppartySarafSudan2013].
* **Finite-field Kakeya bounds** (`card_kakeya_mul_choose_ge`, `card_kakeya_ge_dkss`): both the
  exact finite-multiplicity binomial bound (recovering [Dvir2009] at `m = ℓ = 1`) and the sharp
  asymptotic bound `(q ^ 2 / (2 * q - 1)) ^ n ≤ K.card` of [DvirKoppartySarafSudan2013].
* **Wolff hairbrush bound** (`card_hairbrush_ge_wolff`): for any `M`-direction line family in a
  finite vector space contained in `K`, proves `q + q (q - 1) / 2 * (q M / |K| - 1) ≤ |K|`,
  following [Wolff1999] and [MockenhauptTao2004].
* **Lagrange curve mergers and Curve-Kakeya** (`lagrangeCurveMerger`, `card_curveKakeya_ge_dkss`,
  `card_badSeeds_affineCurveMerger_le`): the Lagrange curve merger [DvirWigderson2011], the
  Curve-Kakeya lower bound [DvirKoppartySarafSudan2013], and the seeded linear-independence
  bad-seed bound over an arbitrary finite base ring.

## Main definitions

* `Cslib.Combinatorics.Kakeya.mvHasseDeriv`: multivariate Hasse derivative of order `α`.
* `Cslib.Combinatorics.Kakeya.VanishesToOrder`: vanishing to multiplicity at least `m` at `a`.
* `Cslib.Combinatorics.Kakeya.vanishingMult`: exact vanishing multiplicity of `P` at `a`.
* `Cslib.Combinatorics.Kakeya.IsKakeyaSet`: finite-field Kakeya set.
* `Cslib.Combinatorics.Kakeya.DirectedLineFamily`: line family with pairwise distinct directions.
* `Cslib.Combinatorics.Kakeya.lagrangeCurveMerger`: Dvir–Wigderson Lagrange curve merger.

## Main results

* `Cslib.Combinatorics.Kakeya.coeff_shift_eq_eval_mvHasseDeriv`: Taylor-shift identity.
* `Cslib.Combinatorics.Kakeya.sum_vanishingMult_piFinset_le`: Extended Schwartz–Zippel lemma.
* `Cslib.Combinatorics.Kakeya.card_kakeya_mul_choose_ge`,
  `Cslib.Combinatorics.Kakeya.card_kakeya_ge_dkss`: finite-multiplicity and sharp Kakeya bounds.
* `Cslib.Combinatorics.Kakeya.card_hairbrush_ge_wolff`: finite-field Wolff hairbrush bound.
* `Cslib.Combinatorics.Kakeya.card_curveKakeya_ge_dkss`: DKSS Curve-Kakeya lower bound.
* `Cslib.Combinatorics.Kakeya.card_badSeeds_affineCurveMerger_le`: seeded affine curve-merger
  bad-seed bound.

## References

* [Z. Dvir, *On the Size of Kakeya Sets in Finite Fields*][Dvir2009]
* [Z. Dvir, S. Kopparty, S. Saraf, and M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers*][DvirKoppartySarafSudan2013]
* [Z. Dvir and A. Wigderson, *Kakeya Sets, New Mergers, and Old Extractors*][DvirWigderson2011]
* [G. Mockenhaupt and T. Tao, *Restriction and Kakeya Phenomena for Finite
  Fields*][MockenhauptTao2004]
* [J. T. Schwartz, *Fast Probabilistic Algorithms for Verification of Polynomial
  Identities*][Schwartz1980]
* [T. H. Wolff, *Recent Work Connected with the Kakeya Problem*][Wolff1999]
* [R. Zippel, *Probabilistic Algorithms for Sparse Polynomials*][Zippel1979]
-/

public section

namespace Cslib.Combinatorics.Kakeya

open scoped BigOperators
open Finset

/-! ### 1. Multivariate Hasse derivatives -/

section HasseDeriv

variable {σ R : Type*} [CommSemiring R]

/-- Multivariate Hasse derivative of order `α` over any commutative semiring (all characteristics),
defined via `MvPolynomial.shift` as the `α`-coefficient of `P(X + Y)`. -/
@[expose] noncomputable def mvHasseDeriv (α : σ →₀ ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  (MvPolynomial.shift (fun i => (MvPolynomial.X i : MvPolynomial σ R)) P).coeff α

/-- Fundamental Taylor-shift identity: the `α`-coefficient of `MvPolynomial.shift a P` equals the
evaluation of `mvHasseDeriv α P` at `a`. -/
theorem coeff_shift_eq_eval_mvHasseDeriv (a : σ → R) (P : MvPolynomial σ R) (α : σ →₀ ℕ) :
    (MvPolynomial.shift a P).coeff α = MvPolynomial.eval a (mvHasseDeriv α P) := by
  have hmap : MvPolynomial.map (MvPolynomial.eval a)
      (MvPolynomial.shift (fun i => (MvPolynomial.X i : MvPolynomial σ R)) P) =
      MvPolynomial.shift a P := by
    have h := MvPolynomial.map_shift (MvPolynomial.aeval a)
      (fun i => (MvPolynomial.X i : MvPolynomial σ R)) P
    have hev : (MvPolynomial.aeval a : MvPolynomial σ R →ₐ[R] R).toRingHom =
        MvPolynomial.eval a := by
      ext x <;> simp
    rw [← hev]
    simpa only [AlgHom.toRingHom_eq_coe, MvPolynomial.aeval_X] using h
  rw [mvHasseDeriv, ← hmap, MvPolynomial.coeff_map]

@[simp]
theorem mvHasseDeriv_zero (α : σ →₀ ℕ) : mvHasseDeriv α (0 : MvPolynomial σ R) = 0 := by
  simp only [mvHasseDeriv, map_zero, AddMonoidAlgebra.coeff_zero, zero_apply]

theorem mvHasseDeriv_add (α : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    mvHasseDeriv α (P + Q) = mvHasseDeriv α P + mvHasseDeriv α Q := by
  simp only [mvHasseDeriv, map_add, AddMonoidAlgebra.coeff_add, add_apply]

theorem mvHasseDeriv_smul (α : σ →₀ ℕ) (r : R) (P : MvPolynomial σ R) :
    mvHasseDeriv α (r • P) = r • mvHasseDeriv α P := by
  simp only [mvHasseDeriv, map_smul, AddMonoidAlgebra.coeff_smul, smul_apply]

@[simp]
theorem mvHasseDeriv_zero_order (P : MvPolynomial σ R) :
    mvHasseDeriv (0 : σ →₀ ℕ) P = P := by
  rw [mvHasseDeriv, ← MvPolynomial.constantCoeff_eq]
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.shift, MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (MvPolynomial σ (MvPolynomial σ R)),
      MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.constantCoeff_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.shift_X, map_add, MvPolynomial.constantCoeff_X,
      MvPolynomial.constantCoeff_C, zero_add, hp]

/-- Multivariate Hasse Leibniz rule over any commutative semiring. -/
theorem mvHasseDeriv_mul [DecidableEq σ] (α : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    mvHasseDeriv α (P * Q) =
      ∑ x ∈ Finset.antidiagonal α, mvHasseDeriv x.fst P * mvHasseDeriv x.snd Q := by
  rw [mvHasseDeriv, map_mul, MvPolynomial.coeff_mul]
  rfl

private theorem mvHasseDeriv_X_pow [DecidableEq σ] (i : σ) (k : ℕ) (γ : σ →₀ ℕ) :
    mvHasseDeriv γ (MvPolynomial.X i ^ k : MvPolynomial σ R) =
      if γ = Finsupp.single i (γ i) then
        MvPolynomial.monomial (Finsupp.single i (k - γ i)) ((Nat.choose k (γ i) : ℕ) : R)
      else 0 := by
  rw [mvHasseDeriv, map_pow, MvPolynomial.shift_X, add_pow, MvPolynomial.coeff_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (MvPolynomial.X i ^ j * MvPolynomial.C (MvPolynomial.X i : MvPolynomial σ R) ^ (k - j) *
        (Nat.choose k j : MvPolynomial σ (MvPolynomial σ R))).coeff γ =
        if γ = Finsupp.single i j then
          MvPolynomial.monomial (Finsupp.single i (k - j)) ((Nat.choose k j : ℕ) : R)
        else 0 := by
    intro j _
    have h1 : MvPolynomial.X i ^ j *
        MvPolynomial.C (MvPolynomial.X i : MvPolynomial σ R) ^ (k - j) *
        (Nat.choose k j : MvPolynomial σ (MvPolynomial σ R)) =
        MvPolynomial.monomial (Finsupp.single i j)
          ((MvPolynomial.X i : MvPolynomial σ R) ^ (k - j) *
            (Nat.choose k j : MvPolynomial σ R)) := by
      rw [← MvPolynomial.C_pow, ← MvPolynomial.C_eq_natCast, mul_assoc, ← map_mul,
        mul_comm (MvPolynomial.X i ^ j), MvPolynomial.X_pow_eq_monomial (R := MvPolynomial σ R),
        MvPolynomial.C_mul_monomial, mul_one]
    rw [h1, MvPolynomial.coeff_monomial]
    by_cases hγ : Finsupp.single i j = γ
    · rw [ite_eq_left hγ.symm, ite_eq_left hγ.symm, MvPolynomial.X_pow_eq_monomial,
        ← MvPolynomial.C_eq_natCast, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
    · simp only [Ne.symm hγ, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  by_cases hγ : γ = Finsupp.single i (γ i)
  · rw [ite_eq_left hγ]
    by_cases hle : γ i ≤ k
    · rw [Finset.sum_eq_single (γ i)]
      · rw [ite_eq_left hγ]
      · intro j _ hjne
        refine ite_eq_right fun heq => hjne ?_
        have h1 := congrArg (fun f : σ →₀ ℕ => f i) heq
        simpa only [Finsupp.single_eq_same] using h1.symm
      · exact fun hnot => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle), Nat.cast_zero,
        MvPolynomial.monomial_zero]
      refine Finset.sum_eq_zero fun j hj => ite_eq_right fun heq => ?_
      have h1 := congrArg (fun f : σ →₀ ℕ => f i) heq
      simp only [Finsupp.single_eq_same] at h1
      have hjk := Finset.mem_range.mp hj
      omega
  · rw [ite_eq_right hγ]
    refine Finset.sum_eq_zero fun j _ => ite_eq_right fun heq => hγ ?_
    have h1 : γ i = j := by
      have := congrArg (fun f : σ →₀ ℕ => f i) heq
      simpa only [Finsupp.single_eq_same] using this
    exact h1 ▸ heq

private theorem mvHasseDeriv_monomial_zero (α : σ →₀ ℕ) (r : R) :
    mvHasseDeriv α (MvPolynomial.monomial 0 r) =
      MvPolynomial.monomial (0 - α)
        (((∏ i ∈ α.support, Nat.choose ((0 : σ →₀ ℕ) i) (α i) : ℕ) : R) * r) := by
  classical
  rw [MvPolynomial.monomial_zero', mvHasseDeriv]
  have hC : MvPolynomial.shift (fun i => (MvPolynomial.X i : MvPolynomial σ R))
      (MvPolynomial.C r) = MvPolynomial.C (MvPolynomial.C r) := by
    rw [MvPolynomial.shift, MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (MvPolynomial σ (MvPolynomial σ R)),
      MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  rw [hC, MvPolynomial.coeff_C]
  by_cases hα : 0 = α
  · subst hα
    simp only [tsub_zero, Finsupp.support_zero, Finset.prod_empty, Nat.cast_one, one_mul,
      MvPolynomial.monomial_zero', ite_true]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (Ne.symm hα)
    have hzero : ∏ j ∈ α.support, Nat.choose ((0 : σ →₀ ℕ) j) (α j) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
        (Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi))
    rw [ite_eq_right (Ne.symm hα), hzero, Nat.cast_zero, zero_mul, MvPolynomial.monomial_zero]

private theorem prod_choose_single_add {i : σ} {k : ℕ} {β α : σ →₀ ℕ}
    (hi : i ∉ β.support) :
    Nat.choose k (α i) *
        ∏ j ∈ (α - Finsupp.single i (α i)).support,
          Nat.choose (β j) ((α - Finsupp.single i (α i)) j) =
      ∏ j ∈ α.support, Nat.choose ((Finsupp.single i k + β) j) (α j) := by
  classical
  set α₂ : σ →₀ ℕ := α - Finsupp.single i (α i)
  have hsupp : α₂.support = α.support.erase i := by
    ext j
    simp only [Finsupp.mem_support_iff, Finset.mem_erase, ne_eq, α₂, Finsupp.tsub_apply]
    by_cases hj : i = j
    · rw [← hj, Finsupp.single_eq_same, tsub_self]
      simp only [not_true_eq_false, false_and]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hj), tsub_zero]
      simp only [Ne.symm hj, not_false_eq_true, true_and]
  have hbody : ∀ j ∈ α₂.support,
      Nat.choose (β j) (α₂ j) = Nat.choose ((Finsupp.single i k + β) j) (α j) := by
    intro j hj
    rw [hsupp, Finset.mem_erase] at hj
    simp only [add_apply, Finsupp.single_eq_of_ne hj.left, zero_add, α₂,
      Finsupp.tsub_apply, tsub_zero]
  rw [Finset.prod_congr rfl hbody, hsupp]
  by_cases hiα : i ∈ α.support
  · have hbi : β i = 0 := Finsupp.notMem_support_iff.mp hi
    have hi_val : (Finsupp.single i k + β) i = k := by
      simp only [add_apply, Finsupp.single_eq_same, hbi, add_zero]
    have hch : Nat.choose k (α i) = Nat.choose ((Finsupp.single i k + β) i) (α i) := by
      rw [hi_val]
    rw [hch]
    exact Finset.mul_prod_erase α.support
      (fun j => Nat.choose ((Finsupp.single i k + β) j) (α j)) hiα
  · rw [Finsupp.notMem_support_iff.mp hiα, Nat.choose_zero_right, one_mul,
      Finset.erase_eq_of_notMem hiα]

private theorem mvHasseDeriv_antidiagonal_single [DecidableEq σ] {i : σ} {k : ℕ} {β α : σ →₀ ℕ}
    (r : R) (hi : i ∉ β.support)
    (ih : ∀ γ r', mvHasseDeriv γ (MvPolynomial.monomial β r') =
      MvPolynomial.monomial (β - γ)
        (((∏ j ∈ γ.support, Nat.choose (β j) (γ j) : ℕ) : R) * r')) :
    ∑ x ∈ Finset.antidiagonal α,
        mvHasseDeriv x.fst (MvPolynomial.X i ^ k) *
          mvHasseDeriv x.snd (MvPolynomial.monomial β r) =
      mvHasseDeriv (Finsupp.single i (α i)) (MvPolynomial.X i ^ k) *
        mvHasseDeriv (α - Finsupp.single i (α i)) (MvPolynomial.monomial β r) := by
  set α₁ : σ →₀ ℕ := Finsupp.single i (α i)
  set α₂ : σ →₀ ℕ := α - α₁
  have hα_split : α₁ + α₂ = α := by
    ext j
    simp only [add_apply, Finsupp.tsub_apply, α₁, α₂]
    by_cases hj : i = j
    · rw [← hj, Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne (Ne.symm hj), zero_add, tsub_zero]
  refine Finset.sum_eq_single (α₁, α₂) ?_
    (fun hnot => absurd (Finset.mem_antidiagonal.mpr hα_split) hnot)
  intro x hx hne
  rw [Finset.mem_antidiagonal] at hx
  rw [mvHasseDeriv_X_pow]
  by_cases hxf : x.fst = Finsupp.single i (x.fst i)
  · rw [ite_eq_left hxf, ih x.snd r]
    by_cases hx2i : x.snd i = 0
    · exfalso
      apply hne
      have hfst_i : x.fst i = α i := by
        have h := congrArg (fun f : σ →₀ ℕ => f i) hx
        simpa only [add_apply, hx2i, add_zero] using h
      have hfst_eq : x.fst = α₁ := by rw [hxf, hfst_i]
      exact Prod.ext hfst_eq (add_left_cancel (by rwa [hfst_eq, ← hα_split] at hx))
    · have hzero : ∏ j ∈ x.snd.support, Nat.choose (β j) (x.snd j) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hx2i)
          (by rw [Finsupp.notMem_support_iff.mp hi]
              exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hx2i))
      rw [hzero, Nat.cast_zero, zero_mul, MvPolynomial.monomial_zero, mul_zero]
  · rw [ite_eq_right hxf, zero_mul]

/-- Explicit monomial formula for `mvHasseDeriv`. -/
theorem mvHasseDeriv_monomial (α β : σ →₀ ℕ) (r : R) :
    mvHasseDeriv α (MvPolynomial.monomial β r) =
      MvPolynomial.monomial (β - α)
        (((∏ i ∈ α.support, Nat.choose (β i) (α i) : ℕ) : R) * r) := by
  classical
  induction β using Finsupp.induction generalizing α r with
  | zero => exact mvHasseDeriv_monomial_zero α r
  | single_add i k β hi _ ih =>
    have hmon : MvPolynomial.monomial (Finsupp.single i k + β) r =
        MvPolynomial.X i ^ k * MvPolynomial.monomial β r := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon, mvHasseDeriv_mul, mvHasseDeriv_antidiagonal_single r hi ih, mvHasseDeriv_X_pow]
    have hα₁_eq : Finsupp.single i (α i) = Finsupp.single i ((Finsupp.single i (α i)) i) := by
      simp only [Finsupp.single_eq_same]
    rw [ite_eq_left hα₁_eq, ih (α - Finsupp.single i (α i)) r, MvPolynomial.monomial_mul_monomial,
      Finsupp.single_eq_same]
    have hexp : Finsupp.single i (k - α i) + (β - (α - Finsupp.single i (α i))) =
        Finsupp.single i k + β - α := by
      ext j
      simp only [add_apply, Finsupp.tsub_apply]
      by_cases hj : i = j
      · rw [← hj]
        simp only [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hi, zero_tsub, add_zero]
      · simp only [Finsupp.single_eq_of_ne (Ne.symm hj), zero_add, tsub_zero]
    rw [hexp, ← mul_assoc, ← Nat.cast_mul, prod_choose_single_add hi]

/-- Coefficient formula for `mvHasseDeriv`. -/
theorem coeff_mvHasseDeriv (α γ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (mvHasseDeriv α P).coeff γ =
      ((∏ i ∈ α.support, Nat.choose (γ i + α i) (α i) : ℕ) : R) * P.coeff (γ + α) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial β r =>
    rw [mvHasseDeriv_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hαβ : α ≤ β
    · have hiff : β - α = γ ↔ β = γ + α := by
        constructor
        · intro h
          rw [← h]
          ext i
          simp only [add_apply, Finsupp.tsub_apply]
          exact (Nat.sub_add_cancel (hαβ i)).symm
        · intro h
          rw [h]
          ext i
          simp only [Finsupp.tsub_apply, add_apply, Nat.add_sub_cancel]
      by_cases h : β = γ + α
      · rw [ite_eq_left (hiff.mpr h).symm, ite_eq_left h.symm, h]
        simp only [add_apply]
      · rw [ite_eq_right (Ne.symm (mt hiff.mp h)), ite_eq_right (Ne.symm h), mul_zero]
    · have hne : β ≠ γ + α := fun h =>
        hαβ fun i => by
          rw [h, add_apply]
          exact Nat.le_add_left _ _
      rw [ite_eq_right hne.symm, mul_zero]
      by_cases hsub : β - α = γ
      · rw [ite_eq_left hsub.symm]
        have hex : ∃ i, β i < α i := by
          by_contra hall
          push Not at hall
          exact hαβ hall
        obtain ⟨i, hi⟩ := hex
        have hzero : ∏ j ∈ α.support, Nat.choose (β j) (α j) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by omega))
            (Nat.choose_eq_zero_of_lt hi)
        rw [hzero, Nat.cast_zero, zero_mul]
      · rw [ite_eq_right (Ne.symm hsub)]
  | add p q hp hq =>
    rw [mvHasseDeriv_add, AddMonoidAlgebra.coeff_add, add_apply,
      AddMonoidAlgebra.coeff_add, add_apply, hp, hq, mul_add]

/-- Degree bound for `mvHasseDeriv`: differentiating by `α` drops total degree by at least
`α.sum (fun _ k => k)`. -/
theorem totalDegree_mvHasseDeriv_le (α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (mvHasseDeriv α P).totalDegree ≤ P.totalDegree - α.sum (fun _ k => k) := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro γ hγ
  have hne : (mvHasseDeriv α P).coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
  rw [coeff_mvHasseDeriv] at hne
  have hmem : γ + α ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hle : (γ + α).sum (fun _ k => k) ≤ P.totalDegree := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hle
  omega

/-- If `P.totalDegree < α.sum (fun _ k => k)`, then `mvHasseDeriv α P = 0`. -/
theorem mvHasseDeriv_eq_zero_of_totalDegree_lt {α : σ →₀ ℕ} {P : MvPolynomial σ R}
    (h : P.totalDegree < α.sum (fun _ k => k)) : mvHasseDeriv α P = 0 := by
  ext γ
  rw [coeff_mvHasseDeriv, AddMonoidAlgebra.coeff_zero, zero_apply]
  have hnot : γ + α ∉ P.support := by
    intro hmem
    have hle := MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hle
    omega
  rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]

/-- Composition rule for multivariate Hasse derivatives (all characteristics). -/
theorem mvHasseDeriv_mvHasseDeriv (β α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    mvHasseDeriv β (mvHasseDeriv α P) =
      ((∏ i ∈ (α + β).support, Nat.choose (α i + β i) (α i) : ℕ) : R) •
        mvHasseDeriv (α + β) P := by
  ext γ
  rw [coeff_mvHasseDeriv, coeff_mvHasseDeriv, AddMonoidAlgebra.coeff_smul, smul_apply,
    smul_eq_mul, coeff_mvHasseDeriv, ← mul_assoc, ← mul_assoc, add_assoc, add_comm β α]
  congr 1
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  congr 1
  have hsub_β : β.support ⊆ (α + β).support := fun i hi => by
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [add_apply]
    omega
  have hsub_α : α.support ⊆ (α + β).support := fun i hi => by
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [add_apply]
    omega
  have hprod_β : ∏ i ∈ β.support, Nat.choose (γ i + β i) (β i) =
      ∏ i ∈ (α + β).support, Nat.choose (γ i + β i) (β i) :=
    Finset.prod_subset hsub_β fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, Nat.choose_zero_right]
  have hprod_α : ∏ i ∈ α.support, Nat.choose ((γ + β) i + α i) (α i) =
      ∏ i ∈ (α + β).support, Nat.choose (γ i + β i + α i) (α i) :=
    Finset.prod_subset hsub_α fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, Nat.choose_zero_right]
  rw [hprod_β, hprod_α, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [add_apply, mul_comm (Nat.choose (γ i + β i) (β i))]
  have hcm := Nat.choose_mul (n := γ i + (α i + β i)) (k := α i + β i) (s := α i) (by omega)
  have hsub1 : γ i + (α i + β i) - α i = γ i + β i := by omega
  have hsub2 : α i + β i - α i = β i := by omega
  have hadd1 : γ i + β i + α i = γ i + (α i + β i) := by omega
  rw [hsub1, hsub2] at hcm
  rw [hadd1, ← hcm, mul_comm]

/-- Shifting commutes with multivariate Hasse derivatives. -/
theorem shift_mvHasseDeriv (a : σ → R) (α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    MvPolynomial.shift a (mvHasseDeriv α P) = mvHasseDeriv α (MvPolynomial.shift a P) := by
  ext γ
  rw [coeff_shift_eq_eval_mvHasseDeriv, mvHasseDeriv_mvHasseDeriv, MvPolynomial.smul_eq_C_mul,
    map_mul, MvPolynomial.eval_C, coeff_mvHasseDeriv, coeff_shift_eq_eval_mvHasseDeriv,
    add_comm γ α]
  congr 2
  have hsub : α.support ⊆ (α + γ).support := fun i hi => by
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [add_apply]
    omega
  have hcomm : ∏ i ∈ α.support, Nat.choose (γ i + α i) (α i) =
      ∏ i ∈ α.support, Nat.choose (α i + γ i) (α i) :=
    Finset.prod_congr rfl fun i _ => by rw [add_comm]
  rw [hcomm]
  exact (Finset.prod_subset hsub fun i _ hi => by
    rw [Finsupp.notMem_support_iff.mp hi, Nat.choose_zero_right]).symm

/-- The `(D - |α|)`-homogeneous component of `mvHasseDeriv α P` equals `mvHasseDeriv α` of the
`D`-homogeneous component of `P`. -/
theorem homogeneousComponent_mvHasseDeriv (α : σ →₀ ℕ) (P : MvPolynomial σ R) {D : ℕ}
    (hα : α.sum (fun _ k => k) ≤ D) :
    MvPolynomial.homogeneousComponent (D - α.sum (fun _ k => k)) (mvHasseDeriv α P) =
      mvHasseDeriv α (MvPolynomial.homogeneousComponent D P) := by
  ext γ
  rw [MvPolynomial.coeff_homogeneousComponent, coeff_mvHasseDeriv, coeff_mvHasseDeriv,
    MvPolynomial.coeff_homogeneousComponent]
  have hiff : γ.degree = D - α.sum (fun _ k => k) ↔ (γ + α).degree = D := by
    change γ.sum (fun _ k => k) = D - α.sum (fun _ k => k) ↔ (γ + α).sum (fun _ k => k) = D
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    omega
  by_cases h : γ.degree = D - α.sum (fun _ k => k)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), mul_zero]

/-- If `P` is homogeneous of degree `D` and `α.sum = D`, then `mvHasseDeriv α P = C (P.coeff α)`. -/
theorem mvHasseDeriv_homogeneous_eq_C {D : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous D) {α : σ →₀ ℕ} (hα : α.sum (fun _ k => k) = D) :
    mvHasseDeriv α P = MvPolynomial.C (P.coeff α) := by
  classical
  ext γ
  rw [coeff_mvHasseDeriv, MvPolynomial.coeff_C]
  by_cases hγ : 0 = γ
  · subst hγ
    simp only [zero_apply, zero_add, Nat.choose_self, Finset.prod_const_one, Nat.cast_one,
      one_mul, ite_true]
  · rw [ite_eq_right (Ne.symm hγ)]
    have hγ_pos : 0 < γ.sum (fun _ k => k) := by
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (Ne.symm hγ)
      have hi_pos : 0 < γ i := Nat.pos_of_ne_zero (by simpa only [zero_apply] using hi)
      have hle := Finset.single_le_sum (f := fun j => γ j) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr (by omega))
      change γ i ≤ γ.sum (fun _ k => k) at hle
      omega
    have hsum_ne : (γ + α).sum (fun _ k => k) ≠ D := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hα]
      omega
    have hzero : P.coeff (γ + α) = 0 := by
      by_contra hne
      have hw := hP hne
      rw [Finsupp.weight_apply] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      exact hsum_ne hw
    rw [hzero, mul_zero]

end HasseDeriv

/-! ### 2. Vanishing multiplicity and curve root-multiplicity -/

section VanishingMult

/-- `P` vanishes to multiplicity at least `m` at `a`: all multivariate Hasse derivatives of order
strictly less than `m` vanish at `a`. -/
@[expose] def VanishesToOrder {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) (a : σ → R) (m : ℕ) : Prop :=
  ∀ α : σ →₀ ℕ, α.sum (fun _ k => k) < m → MvPolynomial.eval a (mvHasseDeriv α P) = 0

/-- Exact vanishing multiplicity of `P` at `a` (defined as `0` for `P = 0`). -/
@[expose] noncomputable def vanishingMult {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (a : σ → R) : ℕ :=
  letI := Classical.propDecidable
  if P = 0 then 0 else Nat.findGreatest (VanishesToOrder P a) P.totalDegree

theorem vanishesToOrder_zero {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) (a : σ → R) :
    VanishesToOrder P a 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem vanishesToOrder_mono {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R} {a : σ → R}
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (hP : VanishesToOrder P a m₂) : VanishesToOrder P a m₁ :=
  fun α hα => hP α (hα.trans_le h)

theorem vanishesToOrder_mvHasseDeriv {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    {a : σ → R} {m : ℕ} (hP : VanishesToOrder P a m) (α : σ →₀ ℕ) :
    VanishesToOrder (mvHasseDeriv α P) a (m - α.sum (fun _ k => k)) := by
  intro β hβ
  rw [mvHasseDeriv_mvHasseDeriv, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  have hlt : (α + β).sum (fun _ k => k) < m := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    omega
  rw [hP (α + β) hlt, mul_zero]

private theorem not_vanishesToOrder_succ_totalDegree {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} (hP : P ≠ 0) (a : σ → R) :
    ¬ VanishesToOrder P a (P.totalDegree + 1) := by
  intro hvan
  have hshift_ne : MvPolynomial.shift a P ≠ 0 := fun h0 =>
    hP (by rw [← MvPolynomial.shift_neg_shift a P, h0, map_zero])
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hshift_ne
  have hdeg : α.sum (fun _ k => k) ≤ P.totalDegree :=
    (MvPolynomial.le_totalDegree hα).trans (MvPolynomial.totalDegree_shift_le a P)
  have hev := hvan α (Nat.lt_succ_of_le hdeg)
  rw [← coeff_shift_eq_eval_mvHasseDeriv] at hev
  exact MvPolynomial.mem_support_iff.mp hα hev

@[simp]
theorem vanishingMult_zero {σ R : Type*} [CommRing R] (a : σ → R) :
    vanishingMult (0 : MvPolynomial σ R) a = 0 := by
  simp only [vanishingMult, ite_true]

theorem vanishingMult_le_totalDegree {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (a : σ → R) :
    vanishingMult P a ≤ P.totalDegree := by
  classical
  simp only [vanishingMult]
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.findGreatest_le P.totalDegree

theorem vanishesToOrder_vanishingMult {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (a : σ → R) :
    VanishesToOrder P a (vanishingMult P a) := by
  classical
  simp only [vanishingMult]
  split_ifs with hP
  · exact vanishesToOrder_zero P a
  · exact Nat.findGreatest_spec (m := 0) (Nat.zero_le _) (vanishesToOrder_zero P a)

/-- Characterization of `vanishingMult` for nonzero polynomials: `m ≤ vanishingMult P a` if and
only if `P` vanishes to order `m` at `a`. -/
theorem le_vanishingMult_iff {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} (hP : P ≠ 0) (a : σ → R) (m : ℕ) :
    m ≤ vanishingMult P a ↔ VanishesToOrder P a m := by
  classical
  constructor
  · exact fun hle => vanishesToOrder_mono hle (vanishesToOrder_vanishingMult P a)
  · intro hvan
    have hm : m ≤ P.totalDegree := by
      by_contra hgt
      exact not_vanishesToOrder_succ_totalDegree hP a (vanishesToOrder_mono (by omega) hvan)
    simp only [vanishingMult, ite_eq_right hP]
    exact Nat.le_findGreatest hm hvan

/-- Every nonzero polynomial has a nonvanishing Hasse derivative of order equal to its vanishing
multiplicity at `a`. -/
theorem exists_eval_mvHasseDeriv_ne_zero {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} (hP : P ≠ 0) (a : σ → R) :
    ∃ α : σ →₀ ℕ, α.sum (fun _ k => k) = vanishingMult P a ∧
      MvPolynomial.eval a (mvHasseDeriv α P) ≠ 0 := by
  have hnot : ¬ VanishesToOrder P a (vanishingMult P a + 1) := fun hvan => by
    have hle := (le_vanishingMult_iff hP a (vanishingMult P a + 1)).mpr hvan
    omega
  unfold VanishesToOrder at hnot
  push Not at hnot
  obtain ⟨α, hlt, hne⟩ := hnot
  refine ⟨α, ?_, hne⟩
  by_contra hne_deg
  exact hne (vanishesToOrder_vanishingMult P a α (by omega))

/-- Taking the `α`-th Hasse derivative drops vanishing multiplicity by at most `|α|`. -/
theorem vanishingMult_mvHasseDeriv_ge {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} {a : σ → R} {α : σ →₀ ℕ} (hα : mvHasseDeriv α P ≠ 0) :
    vanishingMult P a - α.sum (fun _ k => k) ≤ vanishingMult (mvHasseDeriv α P) a := by
  rw [le_vanishingMult_iff hα]
  exact vanishesToOrder_mvHasseDeriv (vanishesToOrder_vanishingMult P a) α

private theorem taylor_aeval_eq_aeval_shift {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (C : σ → Polynomial R) (t₀ : R) :
    Polynomial.taylor t₀ (MvPolynomial.aeval C P) =
      MvPolynomial.aeval (fun i => Polynomial.taylor t₀ (C i) - Polynomial.C ((C i).eval t₀))
        (MvPolynomial.shift (fun i => (C i).eval t₀) P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.taylor_C,
      MvPolynomial.shift, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.shift_X, map_add,
      MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.taylor_mul, hp, sub_add_cancel]

/-- Polynomial curve multiplicity lemma: if `P` vanishes to order `m` at `C(t₀)`, then
`(X - C t₀) ^ m` divides `aeval C P`. -/
theorem pow_X_sub_C_dvd_aeval_of_vanishesToOrder {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (C : σ → Polynomial R) (t₀ : R) {m : ℕ}
    (hvan : VanishesToOrder P (fun i => (C i).eval t₀) m) :
    (Polynomial.X - Polynomial.C t₀) ^ m ∣ MvPolynomial.aeval C P := by
  classical
  set c₀ : σ → R := fun i => (C i).eval t₀
  set Δ : σ → Polynomial R := fun i => Polynomial.taylor t₀ (C i) - Polynomial.C (c₀ i)
  have hdvd_X : Polynomial.X ^ m ∣ Polynomial.taylor t₀ (MvPolynomial.aeval C P) := by
    rw [taylor_aeval_eq_aeval_shift, (MvPolynomial.shift c₀ P).as_sum, map_sum]
    refine Finset.dvd_sum fun α hα => ?_
    have hα_ge : m ≤ α.sum (fun _ k => k) := by
      by_contra hlt
      have h0 := hvan α (Nat.lt_of_not_ge hlt)
      rw [← coeff_shift_eq_eval_mvHasseDeriv] at h0
      exact MvPolynomial.mem_support_iff.mp hα h0
    rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
    refine dvd_mul_of_dvd_right ?_ _
    have hpow_eq : Polynomial.X ^ (α.sum (fun _ k => k)) =
        ∏ i ∈ α.support, (Polynomial.X : Polynomial R) ^ (α i) := by
      rw [Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    refine (pow_dvd_pow Polynomial.X hα_ge).trans (hpow_eq ▸ Finset.prod_dvd_prod_of_dvd _ _ ?_)
    intro i _
    rw [map_pow, MvPolynomial.aeval_X]
    exact pow_dvd_pow_of_dvd (Cslib.AffineTaylor.X_dvd_taylor_sub_C_eval t₀ (C i)) (α i)
  obtain ⟨q, hq⟩ := hdvd_X
  refine ⟨Polynomial.taylor (-t₀) q, ?_⟩
  have hback := congrArg (Polynomial.taylor (-t₀)) hq
  rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero,
    Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X, map_neg,
    ← sub_eq_add_neg] at hback
  exact hback

/-- Along any polynomial curve `C` with `aeval C P ≠ 0`, the vanishing multiplicity of `P` at
`C(t₀)` is bounded by the univariate root multiplicity of `aeval C P` at `t₀`. -/
theorem vanishingMult_le_rootMultiplicity_aeval {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (C : σ → Polynomial R) (t₀ : R) (hC : MvPolynomial.aeval C P ≠ 0) :
    vanishingMult P (fun i => (C i).eval t₀) ≤ (MvPolynomial.aeval C P).rootMultiplicity t₀ := by
  rw [Polynomial.le_rootMultiplicity_iff hC]
  exact pow_X_sub_C_dvd_aeval_of_vanishesToOrder P C t₀
    (vanishesToOrder_vanishingMult P (fun i => (C i).eval t₀))

end VanishingMult

/-! ### 3. Extended Schwartz–Zippel with multiplicities -/

section ExtendedSchwartzZippel

private theorem lastVariableEquiv_monomial_castSucc {R : Type*} [CommSemiring R] {n : ℕ}
    (β' : Fin n →₀ ℕ) (r : R) :
    MvPolynomial.lastVariableEquiv R n (MvPolynomial.monomial (β'.mapDomain Fin.castSucc) r) =
      Polynomial.C (MvPolynomial.monomial β' r) := by
  classical
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod, MvPolynomial.lastVariableEquiv_C,
    MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
  congr 1
  rw [show (β'.mapDomain Fin.castSucc).support = β'.support.map Fin.castSuccEmb from
      Finsupp.support_mapDomain_embedding Fin.castSuccEmb β', Finset.prod_map]
  refine Finset.prod_congr rfl fun k _ => ?_
  change MvPolynomial.lastVariableEquiv R n
    (MvPolynomial.X k.castSucc ^ (β'.mapDomain Fin.castSucc) k.castSucc) = _
  rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n), map_pow,
    MvPolynomial.lastVariableEquiv_X_castSucc, map_pow]

private theorem lastVariableEquiv_coeff_coeff {R : Type*} [CommSemiring R] {n : ℕ}
    (Q : MvPolynomial (Fin (n + 1)) R) (j : ℕ) (δ' : Fin n →₀ ℕ) :
    ((MvPolynomial.lastVariableEquiv R n Q).coeff j).coeff δ' =
      Q.coeff (δ'.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) j) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial β r =>
    set β' : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.init β)
    have hmon_split : MvPolynomial.monomial β r =
        MvPolynomial.monomial (β'.mapDomain Fin.castSucc) r *
          MvPolynomial.X (Fin.last n) ^ (β (Fin.last n)) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      refine congrArg (fun e => MvPolynomial.monomial e r) ?_
      ext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [add_apply, Finsupp.single_eq_same,
          Finsupp.mapDomain_of_notMem_range _ (Fin.last n)
            (by rw [Fin.range_castSucc]; simp), zero_add]
      · rw [add_apply, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last k), add_zero,
          Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]
        rfl
    have hiff : β = δ'.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) j ↔
        j = β (Fin.last n) ∧ Finsupp.equivFunOnFinite.symm (Fin.init β) = δ' := by
      constructor
      · intro h
        rw [h]
        refine ⟨?_, ?_⟩
        · rw [add_apply, Finsupp.single_eq_same,
            Finsupp.mapDomain_of_notMem_range _ (Fin.last n)
              (by rw [Fin.range_castSucc]; simp), zero_add]
        · ext k
          change (δ'.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) j) k.castSucc = δ' k
          rw [add_apply, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last k), add_zero,
            Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]
      · rintro ⟨hj, hinit⟩
        ext i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · rw [add_apply, Finsupp.single_eq_same,
            Finsupp.mapDomain_of_notMem_range _ (Fin.last n)
              (by rw [Fin.range_castSucc]; simp), zero_add, hj]
        · rw [add_apply, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last k), add_zero,
            Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n), ← hinit]
          rfl
    rw [MvPolynomial.coeff_monomial]
    conv_lhs => rw [hmon_split]
    rw [map_mul, map_pow, MvPolynomial.lastVariableEquiv_X_last,
      lastVariableEquiv_monomial_castSucc, Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j = β (Fin.last n)
    · rw [ite_eq_left hj, MvPolynomial.coeff_monomial]
      by_cases hinit : β' = δ'
      · rw [ite_eq_left hinit.symm, ite_eq_left (hiff.mpr ⟨hj, hinit⟩).symm]
      · rw [ite_eq_right (Ne.symm hinit), ite_eq_right (fun h => hinit (hiff.mp h.symm).right)]
    · rw [ite_eq_right hj, AddMonoidAlgebra.coeff_zero, zero_apply,
        ite_eq_right (fun h => hj (hiff.mp h.symm).left)]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
      AddMonoidAlgebra.coeff_add, add_apply, hp, hq]

private theorem lastVariableEquiv_mvHasseDeriv_castSucc {R : Type*} [CommSemiring R] {n : ℕ}
    (α' : Fin n →₀ ℕ) (P : MvPolynomial (Fin (n + 1)) R) (j : ℕ) :
    (MvPolynomial.lastVariableEquiv R n
        (mvHasseDeriv (α'.mapDomain Fin.castSucc) P)).coeff j =
      mvHasseDeriv α' ((MvPolynomial.lastVariableEquiv R n P).coeff j) := by
  classical
  ext γ'
  rw [coeff_mvHasseDeriv, lastVariableEquiv_coeff_coeff, lastVariableEquiv_coeff_coeff,
    coeff_mvHasseDeriv, Finsupp.mapDomain_add, add_right_comm]
  congr 2
  rw [show (α'.mapDomain Fin.castSucc).support = α'.support.map Fin.castSuccEmb from
      Finsupp.support_mapDomain_embedding Fin.castSuccEmb α', Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Fin.castSuccEmb_apply, add_apply,
    Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero,
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]

private theorem totalDegree_leadingCoeff_lastVariableEquiv_add_le {R : Type*} [CommSemiring R]
    {n : ℕ} (P : MvPolynomial (Fin (n + 1)) R) :
    (MvPolynomial.lastVariableEquiv R n P).leadingCoeff.totalDegree +
      (MvPolynomial.lastVariableEquiv R n P).natDegree ≤ P.totalDegree := by
  classical
  set q := MvPolynomial.lastVariableEquiv R n P
  set d := q.natDegree
  by_cases hq : q = 0
  · simp only [d, hq, Polynomial.leadingCoeff_zero, MvPolynomial.totalDegree_zero,
      Polynomial.natDegree_zero, add_zero, Nat.zero_le]
  · obtain ⟨δ', hδ'⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)
    have hsup : ∀ β' ∈ q.leadingCoeff.support, β'.sum (fun _ k => k) + d ≤ P.totalDegree := by
      intro β' hβ'
      have hne : P.coeff (β'.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) d) ≠ 0 := by
        rw [← lastVariableEquiv_coeff_coeff P d β']
        exact MvPolynomial.mem_support_iff.mp hβ'
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl] at hle
      exact hle
    have htd : q.leadingCoeff.totalDegree ≤ P.totalDegree - d := by
      rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro β' hβ'
      have := hsup β' hβ'
      omega
    have hd_le : d ≤ P.totalDegree := by
      have := hsup δ' hδ'
      omega
    omega

private theorem aeval_X_fin1_coeff {R : Type*} [CommSemiring R]
    (Q : MvPolynomial (Fin 1) R) (k : ℕ) :
    (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) Q).coeff k =
      Q.coeff (Finsupp.single 0 k) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial β r =>
    rw [MvPolynomial.coeff_monomial, MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod,
      MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
    have hprod : ∏ i ∈ β.support, MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X)
        (MvPolynomial.X (R := R) i ^ β i) = (Polynomial.X : Polynomial R) ^ (β 0) := by
      by_cases h0 : 0 ∈ β.support
      · have hsupp : β.support = {0} := by
          ext i
          rw [Finset.mem_singleton]
          exact ⟨fun _ => Fin.eq_zero i, fun h => h ▸ h0⟩
        rw [hsupp, Finset.prod_singleton, map_pow, MvPolynomial.aeval_X]
      · have hsupp : β.support = ∅ := by
          ext i
          exact ⟨fun hi => absurd (Fin.eq_zero i ▸ hi) h0,
            fun h => absurd h (Finset.notMem_empty i)⟩
        rw [hsupp, Finset.prod_empty, Finsupp.notMem_support_iff.mp h0, pow_zero]
    rw [hprod, Polynomial.coeff_C_mul_X_pow]
    have hiff : β = Finsupp.single 0 k ↔ k = β 0 :=
      ⟨fun h => by rw [h, Finsupp.single_eq_same],
       fun h => Finsupp.ext fun i => by rw [Fin.eq_zero i, Finsupp.single_eq_same, h]⟩
    by_cases hk : k = β 0
    · rw [ite_eq_left hk, ite_eq_left (hiff.mpr hk).symm]
    · rw [ite_eq_right hk, ite_eq_right (Ne.symm (mt hiff.mp hk))]
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, h₁, h₂]

private theorem sum_vanishingMult_piFinset_one_le {R : Type*} [CommRing R] [IsDomain R]
    {P : MvPolynomial (Fin 1) R} (hP : P ≠ 0) (S : Finset R) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin 1 => S), vanishingMult P a ≤ P.totalDegree := by
  classical
  set p : Polynomial R := MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) P
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply hP
    ext β
    have hβ : β = Finsupp.single 0 (β 0) :=
      Finsupp.ext fun i => by rw [Fin.eq_zero i, Finsupp.single_eq_same]
    rw [hβ, ← aeval_X_fin1_coeff P (β 0)]
    change p.coeff (β 0) = (0 : MvPolynomial (Fin 1) R).coeff (Finsupp.single 0 (β 0))
    rw [hp0, Polynomial.coeff_zero, AddMonoidAlgebra.coeff_zero, zero_apply]
  have hdeg : p.natDegree ≤ P.totalDegree := by
    simpa only [Nat.mul_one] using
      MvPolynomial.natDegree_aeval_le_mul (fun _ : Fin 1 => Polynomial.natDegree_X_le) P
  have hbij : ∑ a ∈ Fintype.piFinset (fun _ : Fin 1 => S), vanishingMult P a =
      ∑ t ∈ S, vanishingMult P (fun _ => t) := by
    refine Finset.sum_nbij (fun a => a 0) (fun a ha => (Fintype.mem_piFinset.mp ha) 0)
      (fun a₁ _ a₂ _ h => funext fun i => by
        rw [Subsingleton.elim i 0]
        exact h)
      (fun t ht => ⟨fun _ => t, Fintype.mem_piFinset.mpr fun _ => ht, rfl⟩) ?_
    intro a _
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
  rw [hbij]
  calc
    ∑ t ∈ S, vanishingMult P (fun _ => t)
        ≤ ∑ t ∈ S, p.rootMultiplicity t := Finset.sum_le_sum fun t _ => by
      simpa only [Polynomial.eval_X] using
        vanishingMult_le_rootMultiplicity_aeval P (fun _ : Fin 1 => Polynomial.X) t hp_ne
    _ ≤ p.natDegree := Cslib.ForMathlib.Polynomial.sum_rootMultiplicity_le_natDegree p S
    _ ≤ P.totalDegree := hdeg

private theorem sum_piFinset_snoc_split {R : Type*} {m : ℕ} (S : Finset R)
    (f : (Fin (m + 1) → R) → ℕ) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin (m + 1) => S), f a =
      ∑ a' ∈ Fintype.piFinset (fun _ : Fin m => S), ∑ b ∈ S, f (Fin.snoc a' b) := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_nbij (fun a => (Fin.init a, a (Fin.last m))) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_product, Fintype.mem_piFinset]
    have ha' := Fintype.mem_piFinset.mp ha
    exact ⟨fun i => ha' i.castSucc, ha' (Fin.last m)⟩
  · intro a₁ _ a₂ _ h
    rcases Prod.ext_iff.mp h with ⟨hinit, hlast⟩
    funext i
    exact Fin.lastCases hlast (fun k => congrFun hinit k) i
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset] at hp
    refine ⟨Fin.snoc p.fst p.snd, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => ?_), ?_⟩
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa only [Fin.snoc_last] using hp.right
      · simpa only [Fin.snoc_castSucc] using hp.left k
    · exact Prod.ext (Fin.init_snoc (α := fun _ => R) p.snd p.fst)
        (Fin.snoc_last (α := fun _ => R) p.snd p.fst)
  · exact fun a _ => congrArg f (Fin.snoc_init_self a).symm

private theorem map_lastVariableEquiv_eq_aeval_snoc {R : Type*} [CommSemiring R] {m : ℕ}
    (a' : Fin m → R) (F : MvPolynomial (Fin (m + 1)) R) :
    (MvPolynomial.lastVariableEquiv R m F).map (MvPolynomial.eval a') =
      MvPolynomial.aeval (Fin.snoc (fun i : Fin m => Polynomial.C (a' i)) Polynomial.X) F := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.lastVariableEquiv_C, Polynomial.map_C, MvPolynomial.eval_C,
      MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  | add p₁ p₂ h₁ h₂ =>
    simp only [map_add, Polynomial.map_add, h₁, h₂]
  | mul_X p₁ i h₁ =>
    simp only [map_mul, Polynomial.map_mul, h₁, MvPolynomial.aeval_X]
    congr 1
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [MvPolynomial.lastVariableEquiv_X_last, Polynomial.map_X, Fin.snoc_last]
    · simp only [MvPolynomial.lastVariableEquiv_X_castSucc, Polynomial.map_C,
        MvPolynomial.eval_X, Fin.snoc_castSucc]

private theorem sum_vanishingMult_fiber_le {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    {P : MvPolynomial (Fin (m + 1)) R}
    (hlead_ne : (MvPolynomial.lastVariableEquiv R m P).leadingCoeff ≠ 0)
    (S : Finset R) (a' : Fin m → R) :
    ∑ b ∈ S, vanishingMult P (Fin.snoc a' b) ≤
      S.card * vanishingMult (MvPolynomial.lastVariableEquiv R m P).leadingCoeff a' +
        (MvPolynomial.lastVariableEquiv R m P).natDegree := by
  classical
  set q := MvPolynomial.lastVariableEquiv R m P
  set dn := q.natDegree
  set P_lead := q.leadingCoeff
  obtain ⟨α', hα'_deg, hα'_ne⟩ := exists_eval_mvHasseDeriv_ne_zero hlead_ne a'
  set α : Fin (m + 1) →₀ ℕ := α'.mapDomain Fin.castSucc
  set Q : MvPolynomial (Fin (m + 1)) R := mvHasseDeriv α P
  set g : Polynomial R := (MvPolynomial.lastVariableEquiv R m Q).map (MvPolynomial.eval a')
  have hg_coeff : ∀ j, g.coeff j = MvPolynomial.eval a' (mvHasseDeriv α' (q.coeff j)) := fun j => by
    rw [Polynomial.coeff_map, lastVariableEquiv_mvHasseDeriv_castSucc]
  have hg_dn : g.coeff dn ≠ 0 := by
    rw [hg_coeff dn]
    exact hα'_ne
  have hg_ne : g ≠ 0 := fun h0 => hg_dn (by rw [h0, Polynomial.coeff_zero])
  have hg_deg : g.natDegree ≤ dn :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [hg_coeff j, Polynomial.coeff_eq_zero_of_natDegree_lt hj, mvHasseDeriv_zero, map_zero]
  have hQ_ne : Q ≠ 0 := fun h0 => hg_ne (by
    change (MvPolynomial.lastVariableEquiv R m Q).map (MvPolynomial.eval a') = 0
    rw [h0, map_zero, Polynomial.map_zero])
  set C : Fin (m + 1) → Polynomial R :=
    Fin.snoc (fun i : Fin m => Polynomial.C (a' i)) Polynomial.X
  have hg_eq_aeval : g = MvPolynomial.aeval C Q := map_lastVariableEquiv_eq_aeval_snoc a' Q
  have hα_sum : α.sum (fun _ k => k) = vanishingMult P_lead a' := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), hα'_deg]
  have hpt : ∀ b ∈ S,
      vanishingMult P (Fin.snoc a' b) ≤ vanishingMult P_lead a' + g.rootMultiplicity b := by
    intro b _
    have h1 : vanishingMult P (Fin.snoc a' b) - vanishingMult P_lead a' ≤
        vanishingMult Q (Fin.snoc a' b) := hα_sum ▸ vanishingMult_mvHasseDeriv_ge hQ_ne
    have hCev : (fun i => (C i).eval b) = Fin.snoc a' b := funext fun i =>
      Fin.lastCases (by simp [C]) (fun k => by simp [C]) i
    have h2 : vanishingMult Q (Fin.snoc a' b) ≤ g.rootMultiplicity b := by
      have h := vanishingMult_le_rootMultiplicity_aeval Q C b (hg_eq_aeval ▸ hg_ne)
      rwa [hCev, ← hg_eq_aeval] at h
    omega
  calc
    ∑ b ∈ S, vanishingMult P (Fin.snoc a' b)
        ≤ ∑ b ∈ S, (vanishingMult P_lead a' + g.rootMultiplicity b) := Finset.sum_le_sum hpt
    _ = S.card * vanishingMult P_lead a' + ∑ b ∈ S, g.rootMultiplicity b := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ S.card * vanishingMult P_lead a' + dn :=
      Nat.add_le_add_left
        ((Cslib.ForMathlib.Polynomial.sum_rootMultiplicity_le_natDegree g S).trans hg_deg) _

/-- **Extended Schwartz–Zippel lemma with multiplicities** ([DvirKoppartySarafSudan2013];
extending [Schwartz1980] and [Zippel1979]): over any integral domain `R`, the sum of vanishing
multiplicities of a nonzero polynomial `P` over a finite grid `S ^ n` is at most
`P.totalDegree * S.card ^ (n - 1)`. -/
theorem sum_vanishingMult_piFinset_le {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : 1 ≤ n) {P : MvPolynomial (Fin n) R} (hP : P ≠ 0) (S : Finset R) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin n => S), vanishingMult P a ≤
      P.totalDegree * S.card ^ (n - 1) := by
  classical
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, pow_zero, mul_one]
    exact sum_vanishingMult_piFinset_one_le hP S
  | succ m hm ih =>
    set q := MvPolynomial.lastVariableEquiv R m P
    have hq_ne : q ≠ 0 := fun h0 =>
      hP ((MvPolynomial.lastVariableEquiv R m).injective (by
        change q = MvPolynomial.lastVariableEquiv R m 0
        rw [h0, map_zero]))
    set dn : ℕ := q.natDegree
    set P_lead : MvPolynomial (Fin m) R := q.leadingCoeff
    have hlead_ne : P_lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hdeg_split : P_lead.totalDegree + dn ≤ P.totalDegree :=
      totalDegree_leadingCoeff_lastVariableEquiv_add_le P
    rw [sum_piFinset_snoc_split, Nat.add_sub_cancel]
    calc
      ∑ a' ∈ Fintype.piFinset (fun _ : Fin m => S), ∑ b ∈ S, vanishingMult P (Fin.snoc a' b)
          ≤ ∑ a' ∈ Fintype.piFinset (fun _ : Fin m => S),
              (S.card * vanishingMult P_lead a' + dn) :=
        Finset.sum_le_sum fun a' _ => sum_vanishingMult_fiber_le hlead_ne S a'
      _ = S.card * (∑ a' ∈ Fintype.piFinset (fun _ : Fin m => S), vanishingMult P_lead a') +
            dn * S.card ^ m := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Fintype.card_piFinset_const,
          smul_eq_mul, mul_comm (S.card ^ m) dn]
      _ ≤ S.card * (P_lead.totalDegree * S.card ^ (m - 1)) + dn * S.card ^ m :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih hlead_ne)) _
      _ = (P_lead.totalDegree + dn) * S.card ^ m := by
        have hpow : S.card * S.card ^ (m - 1) = S.card ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel hm]
        calc
          S.card * (P_lead.totalDegree * S.card ^ (m - 1)) + dn * S.card ^ m
              = P_lead.totalDegree * (S.card * S.card ^ (m - 1)) + dn * S.card ^ m := by ring
          _ = P_lead.totalDegree * S.card ^ m + dn * S.card ^ m := by rw [hpow]
          _ = (P_lead.totalDegree + dn) * S.card ^ m := by ring
      _ ≤ P.totalDegree * S.card ^ m := Nat.mul_le_mul_right _ hdeg_split

end ExtendedSchwartzZippel

/-! ### 4. Multiplicity interpolation via linear algebra -/

section Interpolation

private noncomputable def expsLe (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter
      (fun α => α.sum (fun _ k => k) ≤ d)

private theorem mem_expsLe {n d : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ expsLe n d ↔ α.sum (fun _ k => k) ≤ d := by
  simp only [expsLe, Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Equiv.toEmbedding_apply, and_iff_right_iff_imp]
  intro hle
  refine ⟨α, fun i => ?_, Finsupp.equivFunOnFinite.symm_apply_apply α⟩
  have hi : α i ≤ α.sum (fun _ k => k) := by
    by_cases him : i ∈ α.support
    · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) him
    · rw [Finsupp.notMem_support_iff.mp him]
      exact Nat.zero_le _
  omega

private theorem card_expsLe_succ_eq_sum (n d : ℕ) :
    (expsLe (n + 1) d).card = ∑ k ∈ Finset.range (d + 1), (expsLe n (d - k)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_nbij
    (fun α => (⟨α (Fin.last n), (Finsupp.equivFunOnFinite.symm (Fin.init α))⟩ :
      Σ _ : ℕ, Fin n →₀ ℕ)) ?_ ?_ ?_
  · intro α hα
    rw [Finset.mem_coe, mem_expsLe] at hα
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, mem_expsLe]
    have hsum : α.sum (fun _ c => c) =
        (Finsupp.equivFunOnFinite.symm (Fin.init α)).sum (fun _ c => c) + α (Fin.last n) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
        Fin.sum_univ_castSucc]
      rfl
    dsimp only
    exact ⟨by omega, by omega⟩
  · intro α₁ _ α₂ _ h
    rcases Sigma.mk.inj_iff.mp h with ⟨hlast, hinit_heq⟩
    have hinit : Fin.init α₁ = Fin.init α₂ :=
      Finsupp.equivFunOnFinite.symm.injective (eq_of_heq hinit_heq)
    ext i
    exact Fin.lastCases hlast (fun k => congrFun hinit k) i
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, mem_expsLe] at hp
    set α : Fin (n + 1) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ => ℕ) p.snd p.fst)
    refine ⟨α, Finset.mem_coe.mpr (mem_expsLe.mpr ?_), ?_⟩
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
      have h1 : ∑ i : Fin n, α i.castSucc = p.snd.sum (fun _ c => c) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.sum_congr rfl fun i _ => Fin.snoc_castSucc (α := fun _ => ℕ) p.fst p.snd i
      have h2 : α (Fin.last n) = p.fst := Fin.snoc_last (α := fun _ => ℕ) p.fst p.snd
      rw [h1, h2]
      omega
    · refine Sigma.ext (Fin.snoc_last (α := fun _ => ℕ) p.fst p.snd) (heq_of_eq ?_)
      ext k
      exact Fin.snoc_castSucc (α := fun _ => ℕ) p.fst p.snd k

private theorem card_expsLe (n d : ℕ) : (expsLe n d).card = Nat.choose (d + n) n := by
  induction n generalizing d with
  | zero =>
    have heq : expsLe 0 d = {0} := by
      ext α
      rw [mem_expsLe, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim α 0, fun h => by
        rw [h]
        simp⟩
    rw [heq, Finset.card_singleton, Nat.choose_zero_right]
  | succ n ih =>
    rw [card_expsLe_succ_eq_sum]
    have hrew : ∑ k ∈ Finset.range (d + 1), (expsLe n (d - k)).card =
        ∑ k ∈ Finset.range (d + 1), Nat.choose (k + n) n := by
      rw [Finset.sum_congr rfl fun k _ => ih (d - k)]
      exact Finset.sum_range_reflect (fun k => Nat.choose (k + n) n) (d + 1)
    rw [hrew, Nat.sum_range_add_choose, show d + n + 1 = d + (n + 1) by omega]

private noncomputable def expsLt (n m : ℕ) : Finset (Fin n →₀ ℕ) :=
  match m with
  | 0 => ∅
  | m + 1 => expsLe n m

private theorem mem_expsLt {n m : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ expsLt n m ↔ α.sum (fun _ k => k) < m := by
  cases m with
  | zero => simp [expsLt]
  | succ m => simp only [expsLt, mem_expsLe, Nat.lt_succ_iff]

private theorem card_expsLt {n m : ℕ} (hn : 1 ≤ n) :
    (expsLt n m).card = Nat.choose (m + n - 1) n := by
  cases m with
  | zero =>
    simp only [expsLt, Finset.card_empty, zero_add]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ m =>
    simp only [expsLt, card_expsLe, show m + 1 + n - 1 = m + n by omega]

/-- **Multiplicity interpolation lemma**: whenever `K.card * Nat.choose (m + n - 1) n < Nat.choose
(d + n) n`, there exists a nonzero polynomial of total degree at most `d` vanishing to order `m` at
every point of `K`. -/
theorem exists_ne_zero_forall_vanishesToOrder {F : Type*} [Field F] {n d m : ℕ} (hn : 1 ≤ n)
    (K : Finset (Fin n → F))
    (hcard : K.card * Nat.choose (m + n - 1) n < Nat.choose (d + n) n) :
    ∃ P : MvPolynomial (Fin n) F, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      ∀ a ∈ K, VanishesToOrder P a m := by
  classical
  set V := {β : Fin n →₀ ℕ // β ∈ expsLe n d} → F
  set W := {p : (Fin n → F) × (Fin n →₀ ℕ) // p ∈ K ×ˢ expsLt n m} → F
  let buildPoly : V →ₗ[F] MvPolynomial (Fin n) F :=
    { toFun := fun c => ∑ β : {β // β ∈ expsLe n d}, MvPolynomial.monomial β.val (c β)
      map_add' := fun c₁ c₂ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun β _ => by rw [Pi.add_apply, map_add]
      map_smul' := fun r c => by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun β _ => by
          rw [Pi.smul_apply, smul_eq_mul, MvPolynomial.smul_monomial, smul_eq_mul] }
  let evalMap : V →ₗ[F] W :=
    { toFun := fun c p => MvPolynomial.eval p.val.fst (mvHasseDeriv p.val.snd (buildPoly c))
      map_add' := fun c₁ c₂ => by
        ext p
        rw [Pi.add_apply, map_add, mvHasseDeriv_add, map_add]
      map_smul' := fun r c => by
        ext p
        rw [Pi.smul_apply, RingHom.id_apply, map_smul, mvHasseDeriv_smul,
          MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, smul_eq_mul] }
  have hfinW : Module.finrank F W = K.card * Nat.choose (m + n - 1) n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_product, card_expsLt hn]
  have hfinV : Module.finrank F V = Nat.choose (d + n) n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_expsLe]
  have hker : LinearMap.ker evalMap ≠ ⊥ := fun hbot => by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [hfinW, hfinV] at hle
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hc_mem
  refine ⟨buildPoly c, ?_, ?_, fun a ha α hα =>
    congrFun hc_mem ⟨(a, α), Finset.mem_product.mpr ⟨ha, mem_expsLt.mpr hα⟩⟩⟩
  · intro h0
    apply hc_ne
    ext β
    have hcoeff : (buildPoly c).coeff β.val = c β := by
      simp only [buildPoly, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single β
        (fun γ _ hne => by
          rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => hne (Subtype.ext h.symm))])
        (fun hnot => absurd (Finset.mem_univ β) hnot), MvPolynomial.coeff_monomial, ite_eq_left rfl]
    rw [← hcoeff, h0, AddMonoidAlgebra.coeff_zero, zero_apply, Pi.zero_apply]
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le_iff.mpr fun β _ => ?_)
    exact (MvPolynomial.totalDegree_monomial_le β.val (c β)).trans (mem_expsLe.mp β.property)

end Interpolation

/-! ### 5. Finite-field Kakeya: finite-multiplicity and sharp DKSS bounds -/

section KakeyaBounds

/-- Finite-field Kakeya set: contains an affine line in every nonzero direction. -/
@[expose] def IsKakeyaSet {F : Type*} [Field F] {n : ℕ} (K : Finset (Fin n → F)) : Prop :=
  ∀ v : Fin n → F, v ≠ 0 → ∃ a : Fin n → F, ∀ t : F, a + t • v ∈ K

private theorem kakeya_restrictAffineLine_eq_zero {F : Type*} [Field F] [Fintype F] {n d m ℓ : ℕ}
    {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) {P : MvPolynomial (Fin n) F}
    (hP_deg : P.totalDegree ≤ d) (hP_van : ∀ a ∈ K, VanishesToOrder P a m)
    (hd_line : ∀ j : ℕ, j < ℓ → d - j < (m - j) * Fintype.card F)
    {α : Fin n →₀ ℕ} (hα : α.sum (fun _ k => k) < ℓ) {v : Fin n → F} (hv : v ≠ 0) :
    ∃ a : Fin n → F, (mvHasseDeriv α P).restrictAffineLine a v = 0 := by
  classical
  obtain ⟨a, ha⟩ := hK v hv
  refine ⟨a, ?_⟩
  set g := (mvHasseDeriv α P).restrictAffineLine a v
  by_contra hg_ne
  have hroot : ∀ t : F, m - α.sum (fun _ k => k) ≤ g.rootMultiplicity t := by
    intro t
    rw [Polynomial.le_rootMultiplicity_iff hg_ne]
    have hvan_t := vanishesToOrder_mvHasseDeriv (hP_van (a + t • v) (ha t)) α
    have hline_eval :
        (fun i => (Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X).eval t) = a + t • v := by
      funext i
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (v i) t]
    rw [← hline_eval] at hvan_t
    exact pow_X_sub_C_dvd_aeval_of_vanishesToOrder (mvHasseDeriv α P)
      (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) t hvan_t
  have hsum_le : (m - α.sum (fun _ k => k)) * Fintype.card F ≤ g.natDegree := by
    calc
      (m - α.sum (fun _ k => k)) * Fintype.card F
          = ∑ _t : F, (m - α.sum (fun _ k => k)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ t : F, g.rootMultiplicity t := Finset.sum_le_sum fun t _ => hroot t
      _ ≤ g.natDegree :=
        Cslib.ForMathlib.Polynomial.sum_rootMultiplicity_le_natDegree g Finset.univ
  have hg_deg : g.natDegree ≤ d - α.sum (fun _ k => k) :=
    (MvPolynomial.natDegree_restrictAffineLine_le _ _ _).trans
      ((totalDegree_mvHasseDeriv_le α P).trans (Nat.sub_le_sub_right hP_deg _))
  have hstrict := hd_line (α.sum (fun _ k => k)) hα
  omega

/-- **Homogeneous-component vanishing contradiction**: a nonzero polynomial `P` of total degree
`< r * |F|` in `n ≥ 1` variables cannot have every Hasse derivative of order `< r` (and `≤ deg P`)
of its top homogeneous component vanish on `Fⁿ \ {0}`. -/
theorem false_of_eval_mvHasseDeriv_homogeneousComponent_eq_zero
    {F : Type*} [Field F] [Fintype F] {n r : ℕ}
    (hn : 1 ≤ n) {P : MvPolynomial (Fin n) F} (hP_ne : P ≠ 0)
    (hP_deg : P.totalDegree < r * Fintype.card F)
    (hvan : ∀ α : Fin n →₀ ℕ, α.sum (fun _ k => k) < r → α.sum (fun _ k => k) ≤ P.totalDegree →
      ∀ v : Fin n → F, v ≠ 0 →
        (mvHasseDeriv α (MvPolynomial.homogeneousComponent P.totalDegree P)).eval v = 0) :
    False := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set D := P.totalDegree
  set PD := MvPolynomial.homogeneousComponent D P
  have hPD_hom : PD.IsHomogeneous D := MvPolynomial.homogeneousComponent_isHomogeneous D P
  have hPD_ne : PD ≠ 0 := MvPolynomial.homogeneousComponent_totalDegree_ne_zero hP_ne
  by_cases hD : D < r
  · obtain ⟨α, hα_mem⟩ := MvPolynomial.support_nonempty.mpr hPD_ne
    have hα_deg : α.sum (fun _ k => k) = D := by
      have hw := hPD_hom (MvPolynomial.mem_support_iff.mp hα_mem)
      rw [Finsupp.weight_apply] at hw
      simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hw
    have hv₀ : (fun _ : Fin n => (1 : F)) ≠ 0 := fun h0 =>
      one_ne_zero (congrFun h0 ⟨0, by omega⟩)
    have h0 := hvan α (hα_deg ▸ hD) hα_deg.le (fun _ => 1) hv₀
    rw [mvHasseDeriv_homogeneous_eq_C hPD_hom hα_deg, MvPolynomial.eval_C] at h0
    exact MvPolynomial.mem_support_iff.mp hα_mem h0
  · have hrD : r ≤ D := Nat.le_of_not_lt hD
    have hPD_van : ∀ v : Fin n → F, VanishesToOrder PD v r := by
      intro v α hα
      by_cases hv : v = 0
      · subst hv
        have hhom_deg : (mvHasseDeriv α PD).IsHomogeneous (D - α.sum (fun _ k => k)) := by
          rw [← homogeneousComponent_mvHasseDeriv α P (hα.le.trans hrD)]
          exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        by_contra hne
        have h0deg := hhom_deg hne
        rw [Finsupp.weight_apply] at h0deg
        simp only [Finsupp.sum_zero_index] at h0deg
        omega
      · exact hvan α hα (hα.le.trans hrD) v hv
    have hsum_ge : r * q ^ n ≤
        ∑ v ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset F)), vanishingMult PD v := by
      calc
        r * q ^ n = ∑ _v ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset F)), r := by
          rw [Finset.sum_const, Fintype.card_piFinset_const, Finset.card_univ, smul_eq_mul,
            mul_comm]
        _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset F)),
              vanishingMult PD v :=
          Finset.sum_le_sum fun v _ => (le_vanishingMult_iff hPD_ne v r).mpr (hPD_van v)
    have hsz := sum_vanishingMult_piFinset_le hn hPD_ne (Finset.univ : Finset F)
    rw [Finset.card_univ] at hsz
    have hle_pow : r * q ^ n ≤ D * q ^ (n - 1) :=
      hsum_ge.trans (hsz.trans (Nat.mul_le_mul_right _ hPD_hom.totalDegree_le))
    have hqn : q ^ n = q * q ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [hqn, ← mul_assoc] at hle_pow
    have hle_final : r * q ≤ D := Nat.le_of_mul_le_mul_right hle_pow (pow_pos (by omega) _)
    omega

/-- Exact finite-multiplicity Kakeya bound (recovering [Dvir2009] at `m = ℓ = 1` and feeding the
sharp bound of [DvirKoppartySarafSudan2013] as `m, ℓ → ∞`). -/
theorem card_kakeya_mul_choose_ge {F : Type*} [Field F] [Fintype F] {n m ℓ : ℕ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    Nat.choose (min (ℓ * Fintype.card F)
      (m * Fintype.card F - (ℓ - 1) * (Fintype.card F - 1)) - 1 + n) n ≤
      K.card * Nat.choose (m + n - 1) n := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set M := min (ℓ * q) (m * q - (ℓ - 1) * (q - 1))
  have hsub_le : (ℓ - 1) * (q - 1) + 1 ≤ m * q := by
    zify [hℓ, show 1 ≤ q by omega]
    nlinarith
  have hM_pos : 1 ≤ M := le_min (by nlinarith) (by omega)
  set d := M - 1
  have hd_lt_lq : d < ℓ * q := by
    have : M ≤ ℓ * q := min_le_left _ _
    omega
  have hd_line : ∀ j : ℕ, j < ℓ → d - j < (m - j) * q := by
    intro j hj
    have hM_le : M ≤ m * q - (ℓ - 1) * (q - 1) := min_le_right _ _
    have hj_le : j * (q - 1) ≤ (ℓ - 1) * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
    have hmul : j * (q - 1) + j = j * q := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : j ≤ j * q := Nat.le_mul_of_pos_right j (by omega)
      omega
    have hmq : (m - j) * q + j * q = m * q := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    by_cases hjd : j ≤ d
    · omega
    · have hpos : 0 < (m - j) * q := Nat.mul_pos (by omega) (by omega)
      omega
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP_ne, hP_deg, hP_van⟩ := exists_ne_zero_forall_vanishesToOrder hn K hlt
  refine false_of_eval_mvHasseDeriv_homogeneousComponent_eq_zero hn hP_ne
    (hP_deg.trans_lt hd_lt_lq) fun α hα hαD v hv => ?_
  obtain ⟨a, ha⟩ := kakeya_restrictAffineLine_eq_zero hK hP_deg hP_van hd_line hα hv
  have hcoeff := MvPolynomial.coeff_affineLineHom_of_totalDegree_le a v (mvHasseDeriv α P)
    (totalDegree_mvHasseDeriv_le α P)
  rw [← MvPolynomial.restrictAffineLine, MvPolynomial.aeval_eq_eval] at hcoeff
  rw [ha, Polynomial.coeff_zero, homogeneousComponent_mvHasseDeriv α P hαD] at hcoeff
  exact hcoeff.symm

private theorem pow_le_card_mul_pow_of_choose_le {K d m n : ℕ} (hm : 1 ≤ m)
    (h : Nat.choose (d + n) n ≤ K * Nat.choose (m + n - 1) n) :
    d ^ n ≤ K * (m + n) ^ n := by
  have hmul : n.factorial * Nat.choose (d + n) n ≤
      K * (n.factorial * Nat.choose (m + n - 1) n) := by
    rw [← mul_left_comm]
    exact Nat.mul_le_mul_left n.factorial h
  have hrhs : n.factorial * Nat.choose (m + n - 1) n ≤ (m + n - 1) ^ n := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose']
    simpa only [Nat.sub_add_cancel hm, Nat.sub_add_comm hm] using
      Nat.ascFactorial_le_pow_add (m - 1) n
  calc
    d ^ n ≤ (d + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ d) n
    _ ≤ (d + 1).ascFactorial n := Nat.pow_succ_le_ascFactorial (d + 1) n
    _ = n.factorial * Nat.choose (d + n) n := Nat.ascFactorial_eq_factorial_mul_choose d n
    _ ≤ K * (n.factorial * Nat.choose (m + n - 1) n) := hmul
    _ ≤ K * (m + n - 1) ^ n := Nat.mul_le_mul_left _ hrhs
    _ ≤ K * (m + n) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ 1) n)

private theorem dkss_min_eq {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) :
    min (k * q * q) (k * (2 * q - 1) * q - (k * q - 1) * (q - 1)) = k * q ^ 2 := by
  have hℓk : 1 ≤ k * q := by nlinarith
  have h1 : (k * q - 1) * (q - 1) + k * q ^ 2 ≤ k * (2 * q - 1) * q := by
    zify [hℓk, show 1 ≤ q by omega, show 1 ≤ 2 * q by omega]
    have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast (by omega : 1 ≤ q)
    nlinarith
  rw [show k * q * q = k * q ^ 2 by ring]
  exact min_eq_left (by omega)

private theorem card_kakeya_ge_dkss_step {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) {k : ℕ} (hk : 1 ≤ k) :
    ((Fintype.card F : ℝ) ^ 2) ^ n ≤
      (K.card : ℝ) * ((2 * (Fintype.card F : ℝ) - 1) + (n : ℝ) / (k : ℝ)) ^ n := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set mk := k * (2 * q - 1)
  have hℓk : 1 ≤ k * q := by nlinarith
  have hbound := card_kakeya_mul_choose_ge hn hℓk
    (Nat.mul_le_mul_left k (show q ≤ 2 * q - 1 by omega)) hK
  rw [dkss_min_eq hk hq] at hbound
  have hmul_fac : n.factorial * Nat.choose (k * q ^ 2 - 1 + n) n ≤
      K.card * (n.factorial * Nat.choose (mk + n - 1) n) := by
    rw [← mul_left_comm]
    exact Nat.mul_le_mul_left n.factorial hbound
  have hk1 : 1 ≤ k * q ^ 2 := by nlinarith
  have hlhs_tight : (k * q ^ 2) ^ n ≤ n.factorial * Nat.choose (k * q ^ 2 - 1 + n) n := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.sub_add_cancel hk1]
    exact Nat.pow_succ_le_ascFactorial (k * q ^ 2) n
  have hmk_pos : 1 ≤ mk := Nat.mul_pos hk (by omega)
  have hrhs_pow : n.factorial * Nat.choose (mk + n - 1) n ≤ (mk + n - 1) ^ n := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose']
    simpa only [Nat.sub_add_cancel hmk_pos, Nat.sub_add_comm hmk_pos] using
      Nat.ascFactorial_le_pow_add (mk - 1) n
  have hnat_tight : (k * q ^ 2) ^ n ≤ K.card * (mk + n) ^ n :=
    hlhs_tight.trans (hmul_fac.trans (Nat.mul_le_mul_left _
      (hrhs_pow.trans (Nat.pow_le_pow_left (by omega) n))))
  have hcast : ((mk : ℕ) : ℝ) = (k : ℝ) * (2 * (q : ℝ) - 1) := by
    dsimp [mk]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * q), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
  have hreal : ((k : ℝ) * (q : ℝ) ^ 2) ^ n ≤
      (K.card : ℝ) * ((k : ℝ) * (2 * (q : ℝ) - 1) + (n : ℝ)) ^ n := by
    have hreal' : (((k * q ^ 2 : ℕ) : ℝ)) ^ n ≤ (K.card : ℝ) * (((mk + n : ℕ) : ℝ)) ^ n := by
      exact_mod_cast hnat_tight
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, hcast] using hreal'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdiv : ((k : ℝ) ^ n) * ((q : ℝ) ^ 2) ^ n ≤
      ((k : ℝ) ^ n) * ((K.card : ℝ) * ((2 * (q : ℝ) - 1) + (n : ℝ) / (k : ℝ)) ^ n) := by
    calc
      ((k : ℝ) ^ n) * ((q : ℝ) ^ 2) ^ n = ((k : ℝ) * (q : ℝ) ^ 2) ^ n := (mul_pow _ _ _).symm
      _ ≤ (K.card : ℝ) * ((k : ℝ) * (2 * (q : ℝ) - 1) + (n : ℝ)) ^ n := hreal
      _ = (K.card : ℝ) * ((k : ℝ) * ((2 * (q : ℝ) - 1) + (n : ℝ) / (k : ℝ))) ^ n := by
        congr 2
        field_simp [hk_pos.ne']
      _ = ((k : ℝ) ^ n) * ((K.card : ℝ) * ((2 * (q : ℝ) - 1) + (n : ℝ) / (k : ℝ)) ^ n) := by
        rw [mul_pow]
        ring
  exact le_of_mul_le_mul_left hdiv (pow_pos hk_pos n)

/-- **Sharp DKSS finite-field Kakeya bound** [DvirKoppartySarafSudan2013]: every Kakeya set
`K ⊆ F ^ n` (`n ≥ 1`) satisfies `(|F| ^ 2 / (2 * |F| - 1)) ^ n ≤ K.card`. -/
theorem card_kakeya_ge_dkss {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    ((Fintype.card F : ℝ) ^ 2 / (2 * Fintype.card F - 1)) ^ n ≤ K.card := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hdenom_pos : (0 : ℝ) < 2 * (q : ℝ) - 1 := by cast_linarith
  have htend : Filter.Tendsto
      (fun k : ℕ => (K.card : ℝ) * ((2 * (q : ℝ) - 1) + (n : ℝ) / (k : ℝ)) ^ n)
      Filter.atTop (nhds ((K.card : ℝ) * (2 * (q : ℝ) - 1) ^ n)) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (2 * (q : ℝ) - 1) + (n : ℝ) / (k : ℝ))
        Filter.atTop (nhds ((2 * (q : ℝ) - 1) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ))
    rw [add_zero] at h1
    exact tendsto_const_nhds.mul (h1.pow n)
  have hlim : ((q : ℝ) ^ 2) ^ n ≤ (K.card : ℝ) * (2 * (q : ℝ) - 1) ^ n :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun _ hk =>
      card_kakeya_ge_dkss_step hn hK hk⟩)
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos hdenom_pos n)).mpr hlim

end KakeyaBounds

/-! ### 6. Finite-field Wolff hairbrush bound -/

section WolffHairbrush

/-- A finite family of affine lines in `F ^ n` with pairwise distinct projective directions. -/
structure DirectedLineFamily (F : Type*) [Field F] (n : ℕ) where
  /-- Finite set of direction vectors indexing the lines in the family. -/
  base : Finset (Fin n → F)
  /-- Base point (anchor) of the affine line associated with each direction vector. -/
  anchor : (Fin n → F) → (Fin n → F)
  /-- Every direction vector in `base` is nonzero. -/
  nonzero : ∀ v ∈ base, v ≠ 0
  /-- Distinct direction vectors in `base` are not scalar multiples of one another. -/
  distinctDirs : ∀ u ∈ base, ∀ v ∈ base, u ≠ v → ∀ c : F, u ≠ c • v

private noncomputable def DirectedLineFamily.line {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (L : DirectedLineFamily F n) (v : Fin n → F) : Finset (Fin n → F) :=
  Finset.univ.image (fun t : F => L.anchor v + t • v)

private theorem DirectedLineFamily.card_line {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (L : DirectedLineFamily F n) {v : Fin n → F} (hv : v ∈ L.base) :
    (L.line v).card = Fintype.card F := by
  unfold DirectedLineFamily.line
  rw [Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro t₁ t₂ heq
    have h2 : (t₁ - t₂) • v = 0 := by rw [sub_smul, add_left_cancel heq, sub_self]
    rcases smul_eq_zero.mp h2 with h0 | hv0
    · exact sub_eq_zero.mp h0
    · exact absurd hv0 (L.nonzero v hv)

private theorem DirectedLineFamily.card_line_inter_le_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (L : DirectedLineFamily F n) {u v : Fin n → F}
    (hu : u ∈ L.base) (hv : v ∈ L.base) (huv : u ≠ v) :
    (L.line u ∩ L.line v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  rcases Finset.mem_inter.mp hx with ⟨hxu, hxv⟩
  rcases Finset.mem_inter.mp hy with ⟨hyu, hyv⟩
  unfold DirectedLineFamily.line at hxu hxv hyu hyv
  rcases Finset.mem_image.mp hxu with ⟨s₁, _, rfl⟩
  rcases Finset.mem_image.mp hxv with ⟨t₁, _, hxt⟩
  rcases Finset.mem_image.mp hyu with ⟨s₂, _, rfl⟩
  rcases Finset.mem_image.mp hyv with ⟨t₂, _, hyt⟩
  have hdiff : (s₁ - s₂) • u = (t₁ - t₂) • v := by
    have h1 : L.anchor u + s₁ • u - (L.anchor u + s₂ • u) =
        L.anchor v + t₁ • v - (L.anchor v + t₂ • v) := by rw [hxt, hyt]
    simpa only [add_sub_add_left_eq_sub, sub_smul] using h1
  by_cases hs : s₁ = s₂
  · rw [hs]
  · exfalso
    have hscal : u = ((s₁ - s₂)⁻¹ * (t₁ - t₂)) • v := by
      rw [mul_smul, ← hdiff, inv_smul_smul₀ (sub_ne_zero.mpr hs)]
    exact L.distinctDirs u hu v hv huv _ hscal

private theorem DirectedLineFamily.exists_heavy_stem {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (L : DirectedLineFamily F n) {K : Finset (Fin n → F)}
    (hline_sub : ∀ v ∈ L.base, L.line v ⊆ K) (hM : 1 ≤ L.base.card) :
    ∃ v₀ ∈ L.base,
      (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) * L.base.card / K.card) ≤
        ∑ x ∈ L.line v₀, ((L.base.filter (fun v => x ∈ L.line v)).card : ℝ) := by
  set q := Fintype.card F
  let μ : (Fin n → F) → ℕ := fun x => (L.base.filter (fun v => x ∈ L.line v)).card
  obtain ⟨v_any, hv_any⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by omega : L.base.card ≠ 0))
  have hK_ge_q : q ≤ K.card :=
    (L.card_line hv_any).symm.trans_le (Finset.card_le_card (hline_sub v_any hv_any))
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast (by omega : 0 < K.card)
  have hsum_μ : ∑ x ∈ K, μ x = q * L.base.card := by
    calc
      ∑ x ∈ K, μ x = ∑ x ∈ K, ∑ v ∈ L.base, if x ∈ L.line v then 1 else 0 :=
        Finset.sum_congr rfl fun x _ => by simp only [μ, Finset.card_filter]
      _ = ∑ v ∈ L.base, ∑ x ∈ K, if x ∈ L.line v then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ L.base, (L.line v).card := Finset.sum_congr rfl fun v hv => by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hline_sub v hv)]
      _ = ∑ _v ∈ L.base, q := Finset.sum_congr rfl fun v hv => L.card_line hv
      _ = q * L.base.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_μ_sq : ∑ v ∈ L.base, ∑ x ∈ L.line v, μ x = ∑ x ∈ K, μ x ^ 2 := by
    calc
      ∑ v ∈ L.base, ∑ x ∈ L.line v, μ x
          = ∑ v ∈ L.base, ∑ x ∈ K, if x ∈ L.line v then μ x else 0 :=
        Finset.sum_congr rfl fun v hv => by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (hline_sub v hv)]
      _ = ∑ x ∈ K, ∑ v ∈ L.base, if x ∈ L.line v then μ x else 0 := Finset.sum_comm
      _ = ∑ x ∈ K, μ x ^ 2 := Finset.sum_congr rfl fun x _ => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
  obtain ⟨v₀, hv₀, hv₀_max⟩ := Finset.exists_max_image L.base
    (fun v => ∑ x ∈ L.line v, μ x) ⟨v_any, hv_any⟩
  refine ⟨v₀, hv₀, ?_⟩
  change (q : ℝ) * ((q : ℝ) * L.base.card / K.card) ≤ ∑ x ∈ L.line v₀, (μ x : ℝ)
  have hcs := sq_sum_le_card_mul_sum_sq (s := K) (f := fun x => (μ x : ℝ))
  have hsum_real : ∑ x ∈ K, (μ x : ℝ) = (q : ℝ) * (L.base.card : ℝ) := by exact_mod_cast hsum_μ
  have hsq_real : ∑ x ∈ K, (μ x : ℝ) ^ 2 = ∑ v ∈ L.base, ∑ x ∈ L.line v, (μ x : ℝ) := by
    exact_mod_cast hsum_μ_sq.symm
  have hmax_sum : ∑ v ∈ L.base, ∑ x ∈ L.line v, (μ x : ℝ) ≤
      (L.base.card : ℝ) * ∑ x ∈ L.line v₀, (μ x : ℝ) := by
    have hle : ∀ v ∈ L.base, ∑ x ∈ L.line v, (μ x : ℝ) ≤ ∑ x ∈ L.line v₀, (μ x : ℝ) :=
      fun v hv => by exact_mod_cast hv₀_max v hv
    exact (Finset.sum_le_sum hle).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  rw [hsum_real, hsq_real] at hcs
  have hcomb := hcs.trans (mul_le_mul_of_nonneg_left hmax_sum (Nat.cast_nonneg _))
  rw [mul_div_assoc', div_le_iff₀ hK_pos]
  cast_nlinarith

private theorem DirectedLineFamily.card_hairbrush_eq_sum {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (L : DirectedLineFamily F n) {v₀ : Fin n → F} (hv₀ : v₀ ∈ L.base) :
    (L.base.filter (fun v => v ≠ v₀ ∧ (L.line v ∩ L.line v₀).Nonempty)).card =
      ∑ x ∈ L.line v₀, ((L.base.filter (fun v => x ∈ L.line v)).card - 1) := by
  let μ : (Fin n → F) → ℕ := fun x => (L.base.filter (fun v => x ∈ L.line v)).card
  have hμ_sub : ∀ x ∈ L.line v₀,
      μ x - 1 = (L.base.filter (fun v => v ≠ v₀ ∧ x ∈ L.line v)).card := by
    intro x hx
    have h1 : L.base.filter (fun v => x ∈ L.line v) =
        insert v₀ (L.base.filter (fun v => v ≠ v₀ ∧ x ∈ L.line v)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨hv, hxv⟩ => ?_, ?_⟩
      · by_cases heq : v = v₀
        · exact Or.inl heq
        · exact Or.inr ⟨hv, heq, hxv⟩
      rintro (rfl | ⟨hv, _, hxv⟩)
      exacts [⟨hv₀, hx⟩, ⟨hv, hxv⟩]
    have hnot : v₀ ∉ L.base.filter (fun v => v ≠ v₀ ∧ x ∈ L.line v) := by
      simp only [Finset.mem_filter, ne_eq, not_true_eq_false, false_and, and_false,
        not_false_eq_true]
    have hcard := congrArg Finset.card h1
    rw [Finset.card_insert_of_notMem hnot] at hcard
    change μ x = _ at hcard
    omega
  symm
  change ∑ x ∈ L.line v₀, (μ x - 1) = _
  calc
    ∑ x ∈ L.line v₀, (μ x - 1)
        = ∑ x ∈ L.line v₀, ∑ v ∈ L.base, if v ≠ v₀ ∧ x ∈ L.line v then 1 else 0 :=
      Finset.sum_congr rfl fun x hx => by rw [hμ_sub x hx, Finset.card_filter]
    _ = ∑ v ∈ L.base, ∑ x ∈ L.line v₀, if v ≠ v₀ ∧ x ∈ L.line v then 1 else 0 := Finset.sum_comm
    _ = ∑ v ∈ L.base, if v ≠ v₀ ∧ (L.line v ∩ L.line v₀).Nonempty then 1 else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      by_cases hne : v = v₀
      · subst hne
        simp
      · by_cases hne_int : (L.line v ∩ L.line v₀).Nonempty
        · rw [ite_eq_left ⟨hne, hne_int⟩]
          have heq1 : (L.line v ∩ L.line v₀).card = 1 :=
            le_antisymm (L.card_line_inter_le_one hv hv₀ hne) (Finset.card_pos.mpr hne_int)
          have hfilt : (L.line v₀).filter (fun x => v ≠ v₀ ∧ x ∈ L.line v) =
              L.line v ∩ L.line v₀ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_inter, hne, ne_eq, not_false_eq_true,
              true_and, and_comm]
          rw [← Finset.card_filter, hfilt, heq1]
        · rw [ite_eq_right (fun hp => hne_int hp.right)]
          refine Finset.sum_eq_zero fun x hx => ite_eq_right fun ⟨_, hxv⟩ =>
            hne_int ⟨x, Finset.mem_inter.mpr ⟨hxv, hx⟩⟩
    _ = (L.base.filter (fun v => v ≠ v₀ ∧ (L.line v ∩ L.line v₀).Nonempty)).card := by
      simp only [Finset.card_filter]

private noncomputable def DirectedLineFamily.plane {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (L : DirectedLineFamily F n) (v₀ v : Fin n → F) :
    Finset (Fin n → F) :=
  (Finset.univ ×ˢ Finset.univ).image (fun p : F × F => L.anchor v₀ + p.fst • v₀ + p.snd • v)

private theorem DirectedLineFamily.line_sub_plane {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (L : DirectedLineFamily F n) {v₀ v : Fin n → F}
    (hinter : (L.line v ∩ L.line v₀).Nonempty) : L.line v ⊆ L.plane v₀ v := by
  intro x hx
  obtain ⟨y, hy⟩ := hinter
  rcases Finset.mem_inter.mp hy with ⟨hyv, hyv₀⟩
  unfold DirectedLineFamily.line at hyv hyv₀ hx
  rcases Finset.mem_image.mp hyv₀ with ⟨t₀, _, rfl⟩
  rcases Finset.mem_image.mp hyv with ⟨s₀, _, hys₀⟩
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  unfold DirectedLineFamily.plane
  refine Finset.mem_image.mpr ⟨(t₀, s - s₀), Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_univ _⟩, ?_⟩
  rw [eq_sub_of_add_eq hys₀, sub_smul]
  abel

private theorem DirectedLineFamily.plane_eq_of_mem_sdiff {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (L : DirectedLineFamily F n) (v₀ v : Fin n → F) {x : Fin n → F}
    (hx : x ∈ L.plane v₀ v \ L.line v₀) :
    L.plane v₀ v = (Finset.univ ×ˢ Finset.univ).image
      (fun p : F × F => L.anchor v₀ + p.fst • v₀ + p.snd • (x - L.anchor v₀)) := by
  rcases Finset.mem_sdiff.mp hx with ⟨hxp, hxn⟩
  unfold DirectedLineFamily.plane at hxp ⊢
  rcases Finset.mem_image.mp hxp with ⟨⟨α, β⟩, _, rfl⟩
  have hβ : β ≠ 0 := by
    intro h0
    apply hxn
    unfold DirectedLineFamily.line
    refine Finset.mem_image.mpr ⟨α, Finset.mem_univ _, ?_⟩
    simp only [h0, zero_smul, add_zero]
  ext z
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_self, true_and, Prod.exists]
  constructor
  · rintro ⟨r, s, rfl⟩
    refine ⟨r - s * β⁻¹ * α, s * β⁻¹, ?_⟩
    have hxa : L.anchor v₀ + α • v₀ + β • v - L.anchor v₀ = α • v₀ + β • v := by abel
    rw [hxa, smul_add, sub_smul, mul_smul, mul_smul, ← mul_smul (s * β⁻¹) β v,
      mul_assoc, inv_mul_cancel₀ hβ, mul_one]
    abel
  · rintro ⟨r, s, rfl⟩
    refine ⟨r + s * α, s * β, ?_⟩
    have hxa : L.anchor v₀ + α • v₀ + β • v - L.anchor v₀ = α • v₀ + β • v := by abel
    rw [hxa, smul_add, add_smul, mul_smul, mul_smul]
    abel

private theorem DirectedLineFamily.card_plane_lines_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (L : DirectedLineFamily F n) {v₀ : Fin n → F} (hv₀ : v₀ ∈ L.base)
    (v : Fin n → F) :
    ((L.base.filter (fun u => u ≠ v₀ ∧ (L.line u ∩ L.line v₀).Nonempty)).filter
      (fun u => L.plane v₀ u = L.plane v₀ v)).card ≤ Fintype.card F := by
  set H := L.base.filter (fun u => u ≠ v₀ ∧ (L.line u ∩ L.line v₀).Nonempty)
  have hex_slope : ∀ u ∈ H.filter (fun u => L.plane v₀ u = L.plane v₀ v),
      ∃ lam c : F, c ≠ 0 ∧ u = c • (lam • v₀ + v) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huH, huP⟩
    have hu_spec := Finset.mem_filter.mp huH
    obtain ⟨y, hy⟩ := hu_spec.right.right
    rcases Finset.mem_inter.mp hy with ⟨hyu, hyv₀⟩
    unfold DirectedLineFamily.line at hyu hyv₀
    rcases Finset.mem_image.mp hyv₀ with ⟨t₀, _, rfl⟩
    rcases Finset.mem_image.mp hyu with ⟨s₀, _, hys₀⟩
    have hpt : L.anchor v₀ + t₀ • v₀ + (1 : F) • u ∈ L.plane v₀ v := by
      rw [← huP]
      apply L.line_sub_plane hu_spec.right.right
      unfold DirectedLineFamily.line
      refine Finset.mem_image.mpr ⟨s₀ + 1, Finset.mem_univ _, ?_⟩
      rw [add_smul, ← add_assoc, hys₀]
    unfold DirectedLineFamily.plane at hpt
    rcases Finset.mem_image.mp hpt with ⟨⟨r, s⟩, _, hEq⟩
    have hu_eq : u = (r - t₀) • v₀ + s • v := by
      have h1 : (L.anchor v₀ + r • v₀ + s • v) - (L.anchor v₀ + t₀ • v₀) =
          (L.anchor v₀ + t₀ • v₀ + (1 : F) • u) - (L.anchor v₀ + t₀ • v₀) := by rw [hEq]
      simp only [one_smul, add_sub_cancel_left] at h1
      rw [← h1, sub_smul]
      abel
    have hs : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_smul, add_zero] at hu_eq
      exact L.distinctDirs u hu_spec.left v₀ hv₀ hu_spec.right.left (r - t₀) hu_eq
    refine ⟨(r - t₀) * s⁻¹, s, hs, ?_⟩
    rw [smul_add, ← mul_smul, mul_comm s, mul_assoc, inv_mul_cancel₀ hs, mul_one, hu_eq]
  choose slope coeff hcoeff_ne hslope_eq using
    fun u (hu : u ∈ H.filter (fun u => L.plane v₀ u = L.plane v₀ v)) => hex_slope u hu
  have hinj : ∀ u₁ (hu₁ : u₁ ∈ H.filter (fun u => L.plane v₀ u = L.plane v₀ v)),
      ∀ u₂ (hu₂ : u₂ ∈ H.filter (fun u => L.plane v₀ u = L.plane v₀ v)),
        slope u₁ hu₁ = slope u₂ hu₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have h1 := hslope_eq u₁ hu₁
    rw [heq] at h1
    have hscal : u₁ = (coeff u₁ hu₁ * (coeff u₂ hu₂)⁻¹) • u₂ := by
      calc
        u₁ = coeff u₁ hu₁ • (slope u₂ hu₂ • v₀ + v) := h1
        _ = (coeff u₁ hu₁ * (coeff u₂ hu₂)⁻¹) • (coeff u₂ hu₂ • (slope u₂ hu₂ • v₀ + v)) := by
          rw [mul_smul, inv_smul_smul₀ (hcoeff_ne u₂ hu₂)]
        _ = (coeff u₁ hu₁ * (coeff u₂ hu₂)⁻¹) • u₂ := by rw [← hslope_eq u₂ hu₂]
    exact L.distinctDirs u₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).left).left
      u₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).left).left hne _ hscal
  have hcard_le :
      (H.filter (fun u => L.plane v₀ u = L.plane v₀ v)).attach.card ≤ Fintype.card F := by
    have h := Finset.card_le_card_of_injOn
      (s := (H.filter (fun u => L.plane v₀ u = L.plane v₀ v)).attach)
      (t := (Finset.univ : Finset F)) (f := fun p => slope p.val p.property)
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ _ p₂ _ h => Subtype.ext (hinj p₁.val p₁.property p₂.val p₂.property h))
    simpa only [Finset.card_univ] using h
  simpa only [Finset.card_attach] using hcard_le

private theorem DirectedLineFamily.card_plane_union_quad {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (L : DirectedLineFamily F n) {v₀ : Fin n → F} (hv₀ : v₀ ∈ L.base)
    {S : Finset (Fin n → F)}
    (hS : S ⊆ L.base.filter (fun u => u ≠ v₀ ∧ (L.line u ∩ L.line v₀).Nonempty))
    (hS_le : S.card ≤ Fintype.card F) :
    S.card * (2 * Fintype.card F - 1 - S.card) ≤
      2 * (S.biUnion (fun u => L.line u \ L.line v₀)).card := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  induction S using Finset.induction_on with
  | empty => simp
  | insert u S hu_not ih =>
    have hu_spec := Finset.mem_filter.mp (hS (Finset.mem_insert_self u S))
    have hS_sub : S ⊆ L.base.filter (fun w => w ≠ v₀ ∧ (L.line w ∩ L.line v₀).Nonempty) :=
      fun w hw => hS (Finset.mem_insert_of_mem hw)
    rw [Finset.card_insert_of_notMem hu_not] at hS_le ⊢
    have hlu_card : (L.line u \ L.line v₀).card = q - 1 := by
      finset_card [L.line u, L.line v₀, L.card_line hu_spec.left,
        L.card_line_inter_le_one hu_spec.left hv₀ hu_spec.right.left]
    have hinter_U :
        ((L.line u \ L.line v₀) ∩ S.biUnion (fun w => L.line w \ L.line v₀)).card ≤ S.card := by
      have hsub_bi : (L.line u \ L.line v₀) ∩ S.biUnion (fun w => L.line w \ L.line v₀) ⊆
          S.biUnion (fun w => L.line u ∩ L.line w) := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxu, hxS⟩
        rcases Finset.mem_biUnion.mp hxS with ⟨w, hw, hxw⟩
        exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp hxu).left, (Finset.mem_sdiff.mp hxw).left⟩⟩
      calc
        ((L.line u \ L.line v₀) ∩ S.biUnion (fun w => L.line w \ L.line v₀)).card
            ≤ (S.biUnion (fun w => L.line u ∩ L.line w)).card := Finset.card_le_card hsub_bi
        _ ≤ ∑ w ∈ S, (L.line u ∩ L.line w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ S, 1 := Finset.sum_le_sum fun w hw =>
          L.card_line_inter_le_one hu_spec.left (Finset.mem_filter.mp (hS_sub hw)).left
            (fun h => hu_not (h ▸ hw))
        _ = S.card := by simp
    have hunion_card : (S.biUnion (fun w => L.line w \ L.line v₀)).card + (q - 1 - S.card) ≤
        ((insert u S).biUnion (fun w => L.line w \ L.line v₀)).card := by
      rw [Finset.biUnion_insert]
      finset_card [L.line u \ L.line v₀, S.biUnion (fun w => L.line w \ L.line v₀)]
    have hih := ih hS_sub (by omega)
    have halg : (S.card + 1) * (2 * q - 1 - (S.card + 1)) =
        S.card * (2 * q - 1 - S.card) + 2 * (q - 1 - S.card) := by
      zify [show S.card + 1 ≤ 2 * q - 1 by omega, show S.card ≤ 2 * q - 1 by omega,
        show 1 ≤ 2 * q by omega, show S.card ≤ q - 1 by omega, show 1 ≤ q by omega]
      ring
    rw [halg]
    omega

private theorem DirectedLineFamily.card_plane_points_ge {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (L : DirectedLineFamily F n) {K : Finset (Fin n → F)}
    (hline_sub : ∀ v ∈ L.base, L.line v ⊆ K) {v₀ : Fin n → F} (hv₀ : v₀ ∈ L.base)
    {P : Finset (Fin n → F)}
    (hP : P ∈ (L.base.filter (fun v => v ≠ v₀ ∧ (L.line v ∩ L.line v₀).Nonempty)).image
      (L.plane v₀)) :
    (Fintype.card F - 1) *
        ((L.base.filter (fun v => v ≠ v₀ ∧ (L.line v ∩ L.line v₀).Nonempty)).filter
          (fun u => L.plane v₀ u = P)).card ≤
      2 * (K ∩ (P \ L.line v₀)).card := by
  set q := Fintype.card F
  set H := L.base.filter (fun v => v ≠ v₀ ∧ (L.line v ∩ L.line v₀).Nonempty)
  rcases Finset.mem_image.mp hP with ⟨v, _, rfl⟩
  set HP := H.filter (fun u => L.plane v₀ u = L.plane v₀ v)
  have hHP_le : HP.card ≤ q := L.card_plane_lines_le hv₀ v
  have hU_sub : HP.biUnion (fun u => L.line u \ L.line v₀) ⊆ K ∩ (L.plane v₀ v \ L.line v₀) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨u, hu, hxu⟩
    rcases Finset.mem_filter.mp hu with ⟨huH, huP⟩
    rcases Finset.mem_sdiff.mp hxu with ⟨hxu_line, hxn⟩
    have hu_spec := Finset.mem_filter.mp huH
    exact Finset.mem_inter.mpr ⟨hline_sub u hu_spec.left hxu_line,
      Finset.mem_sdiff.mpr ⟨huP ▸ L.line_sub_plane hu_spec.right.right hxu_line, hxn⟩⟩
  calc
    (q - 1) * HP.card = HP.card * (q - 1) := mul_comm _ _
    _ ≤ HP.card * (2 * q - 1 - HP.card) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2 * (HP.biUnion (fun u => L.line u \ L.line v₀)).card :=
      L.card_plane_union_quad hv₀ (Finset.filter_subset _ H) hHP_le
    _ ≤ 2 * (K ∩ (L.plane v₀ v \ L.line v₀)).card :=
      Nat.mul_le_mul_left 2 (Finset.card_le_card hU_sub)

/-- **Finite-field Wolff hairbrush bound** ([Wolff1999]; [MockenhauptTao2004]): any set `K ⊆ F ^ n`
containing an `M`-direction line family (`M ≥ 1`) satisfies
`q + q * (q - 1) / 2 * (q * M / K.card - 1) ≤ K.card`. -/
theorem card_hairbrush_ge_wolff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (L : DirectedLineFamily F n) {K : Finset (Fin n → F)}
    (hsub : ∀ v ∈ L.base, ∀ t : F, L.anchor v + t • v ∈ K) (hM : 1 ≤ L.base.card) :
    (Fintype.card F : ℝ) +
      (Fintype.card F : ℝ) * (Fintype.card F - 1) / 2 *
        ((Fintype.card F : ℝ) * L.base.card / K.card - 1) ≤ K.card := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hline_sub : ∀ v ∈ L.base, L.line v ⊆ K := fun v hv x hx => by
    unfold DirectedLineFamily.line at hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact hsub v hv t
  obtain ⟨v₀, hv₀, hstem_avg⟩ := L.exists_heavy_stem hline_sub hM
  have hK_ge_q : q ≤ K.card :=
    (L.card_line hv₀).symm.trans_le (Finset.card_le_card (hline_sub v₀ hv₀))
  set H := L.base.filter (fun v => v ≠ v₀ ∧ (L.line v ∩ L.line v₀).Nonempty)
  have hH_lower : (q : ℝ) * ((q : ℝ) * L.base.card / K.card - 1) ≤ (H.card : ℝ) := by
    let μ : (Fin n → F) → ℕ := fun x => (L.base.filter (fun v => x ∈ L.line v)).card
    have hμ_ge1 : ∀ x ∈ L.line v₀, 1 ≤ μ x := fun x hx =>
      Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, hx⟩⟩
    have hH_real : (H.card : ℝ) = (∑ x ∈ L.line v₀, (μ x : ℝ)) - (q : ℝ) := by
      have hcast : (H.card : ℝ) = ∑ x ∈ L.line v₀, ((μ x - 1 : ℕ) : ℝ) := by
        exact_mod_cast L.card_hairbrush_eq_sum hv₀
      rw [hcast, Finset.sum_congr rfl fun x hx => by rw [Nat.cast_sub (hμ_ge1 x hx), Nat.cast_one],
        Finset.sum_sub_distrib, Finset.sum_const, L.card_line hv₀, nsmul_eq_mul, mul_one]
    change (q : ℝ) * ((q : ℝ) * L.base.card / K.card) ≤ ∑ x ∈ L.line v₀, (μ x : ℝ) at hstem_avg
    rw [hH_real]
    linarith
  have hplanes_disj : (H.image (L.plane v₀) : Set (Finset (Fin n → F))).PairwiseDisjoint
      (fun P => K ∩ (P \ L.line v₀)) := by
    intro P₁ hP₁ P₂ hP₂ hne
    rcases Finset.mem_image.mp hP₁ with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hP₂ with ⟨v, _, rfl⟩
    refine (Finset.disjoint_left.mpr fun x hxu hxv => hne ?_).mono
      Finset.inter_subset_right Finset.inter_subset_right
    exact (L.plane_eq_of_mem_sdiff v₀ u hxu).trans (L.plane_eq_of_mem_sdiff v₀ v hxv).symm
  have hbi_sub : (H.image (L.plane v₀)).biUnion (fun P => K ∩ (P \ L.line v₀)) ⊆ K \ L.line v₀ := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨P, _, hxP⟩
    rcases Finset.mem_inter.mp hxP with ⟨hxK, hxS⟩
    exact Finset.mem_sdiff.mpr ⟨hxK, (Finset.mem_sdiff.mp hxS).right⟩
  have hK_diff : (q - 1) * H.card ≤ 2 * (K.card - q) := by
    calc
      (q - 1) * H.card
          = (q - 1) * ∑ P ∈ H.image (L.plane v₀), (H.filter (fun u => L.plane v₀ u = P)).card :=
        congrArg ((q - 1) * ·) (Finset.card_eq_sum_card_fiberwise
          (fun u hu => Finset.mem_image_of_mem (L.plane v₀) hu))
      _ = ∑ P ∈ H.image (L.plane v₀), (q - 1) * (H.filter (fun u => L.plane v₀ u = P)).card :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ P ∈ H.image (L.plane v₀), 2 * (K ∩ (P \ L.line v₀)).card :=
        Finset.sum_le_sum fun _ hP => L.card_plane_points_ge hline_sub hv₀ hP
      _ = 2 * ((H.image (L.plane v₀)).biUnion (fun P => K ∩ (P \ L.line v₀))).card := by
        rw [← Finset.mul_sum, Finset.card_biUnion hplanes_disj]
      _ ≤ 2 * (K \ L.line v₀).card := Nat.mul_le_mul_left 2 (Finset.card_le_card hbi_sub)
      _ = 2 * (K.card - q) := by
        rw [Finset.card_sdiff_of_subset (hline_sub v₀ hv₀), L.card_line hv₀]
  have hK_diff_real : ((q : ℝ) - 1) * (H.card : ℝ) ≤ 2 * ((K.card : ℝ) - (q : ℝ)) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hK_diff
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.le_of_succ_le hq),
      Nat.cast_sub hK_ge_q, Nat.cast_one, Nat.cast_ofNat] at h
  have hq1_nonneg : (0 : ℝ) ≤ (q : ℝ) - 1 := by cast_linarith
  have hcomb := (mul_le_mul_of_nonneg_left hH_lower hq1_nonneg).trans hK_diff_real
  linarith

end WolffHairbrush

/-! ### 7. Lagrange curve mergers, DKSS Curve-Kakeya, and seeded affine curve mergers -/

section LagrangeCurveMerger

/-- Coordinate polynomials of the Lagrange curve through `r` points `x` at distinct interpolation
nodes `α` [DvirWigderson2011]. -/
@[expose] noncomputable def lagrangeCurvePoly {F : Type*} [Field F] {n r : ℕ}
    (α : Fin r ↪ F) (x : Fin r → Fin n → F) (j : Fin n) : Polynomial F :=
  Lagrange.interpolate Finset.univ α (fun i => x i j)

/-- Lagrange curve merger through `r` blocks at distinct nodes `α` [DvirWigderson2011]. -/
@[expose] noncomputable def lagrangeCurveMerger {F : Type*} [Field F] {n r : ℕ}
    (α : Fin r ↪ F) (x : Fin r → Fin n → F) (y : F) : Fin n → F :=
  fun j => (lagrangeCurvePoly α x j).eval y

/-- At interpolation node `α i₀`, the Lagrange curve merger recovers the `i₀`-th input block. -/
theorem eval_lagrangeCurveMerger_node {F : Type*} [Field F] {n r : ℕ}
    (α : Fin r ↪ F) (x : Fin r → Fin n → F) (i₀ : Fin r) :
    lagrangeCurveMerger α x (α i₀) = x i₀ := by
  funext j
  exact Lagrange.eval_interpolate_at_node (fun i => x i j)
    (Set.injOn_of_injective α.injective) (Finset.mem_univ i₀)

/-- Each coordinate polynomial of `lagrangeCurvePoly` has degree at most `r - 1`. -/
theorem natDegree_lagrangeCurvePoly_le {F : Type*} [Field F] {n r : ℕ}
    (α : Fin r ↪ F) (x : Fin r → Fin n → F) (j : Fin n) :
    (lagrangeCurvePoly α x j).natDegree ≤ r - 1 := by
  unfold lagrangeCurvePoly
  have hlt := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin r)))
    (fun i => x i j) (Set.injOn_of_injective α.injective)
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  nat_degree

private theorem curveKakeya_vanishes_on_U {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r m ℓ d : ℕ} (hr : 2 ≤ r) (α : Fin r ↪ F) (i₀ : Fin r)
    {U K : Finset (Fin n → F)} {δ : ℝ} (hδq : (r - 1 : ℝ) < δ * Fintype.card F)
    (hcov : ∀ u ∈ U, ∃ x : Fin r → Fin n → F, x i₀ = u ∧
      δ * Fintype.card F ≤ #{y : F | lagrangeCurveMerger α x y ∈ K})
    (hℓm : ℓ ≤ m)
    (hA : (d : ℝ) * ((r : ℝ) - 1) + (ℓ : ℝ) * (δ * (Fintype.card F : ℝ) - ((r : ℝ) - 1)) <
      (m : ℝ) * (δ * (Fintype.card F : ℝ)))
    {P : MvPolynomial (Fin n) F} (hP_deg : P.totalDegree ≤ d)
    (hP_van : ∀ a ∈ K, VanishesToOrder P a m) :
    ∀ u ∈ U, VanishesToOrder P u (ℓ + 1) := by
  classical
  set q := Fintype.card F
  intro u hu β hβ
  have hβ_le : β.sum (fun _ c => c) ≤ ℓ := Nat.lt_succ_iff.mp hβ
  by_cases hzero : mvHasseDeriv β P = 0
  · rw [hzero, map_zero]
  · have hβ_le_d : β.sum (fun _ c => c) ≤ d := by
      by_contra hgt
      exact hzero (mvHasseDeriv_eq_zero_of_totalDegree_lt
        (hP_deg.trans_lt (Nat.lt_of_not_ge hgt)))
    obtain ⟨x, hx_i0, hx_cov⟩ := hcov u hu
    set g : Polynomial F := MvPolynomial.aeval (lagrangeCurvePoly α x) (mvHasseDeriv β P)
    have hg_zero : g = 0 := by
      by_contra hg_ne
      set Kx : Finset F := Finset.univ.filter (fun y : F => lagrangeCurveMerger α x y ∈ K)
      have hroot : ∀ y ∈ Kx, m - β.sum (fun _ c => c) ≤ g.rootMultiplicity y := fun y hy => by
        rw [Polynomial.le_rootMultiplicity_iff hg_ne]
        exact pow_X_sub_C_dvd_aeval_of_vanishesToOrder (mvHasseDeriv β P) (lagrangeCurvePoly α x) y
          (vanishesToOrder_mvHasseDeriv (hP_van _ (Finset.mem_filter.mp hy).right) β)
      have hsum_le : (m - β.sum (fun _ c => c)) * Kx.card ≤ g.natDegree :=
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm] :
            (m - β.sum (fun _ c => c)) * Kx.card = ∑ _y ∈ Kx, (m - β.sum (fun _ c => c))).trans_le
          ((Finset.sum_le_sum hroot).trans
            (Cslib.ForMathlib.Polynomial.sum_rootMultiplicity_le_natDegree g Kx))
      have hg_deg : g.natDegree ≤ (d - β.sum (fun _ c => c)) * (r - 1) :=
        (MvPolynomial.natDegree_aeval_le_mul (fun j => natDegree_lagrangeCurvePoly_le α x j)
          (mvHasseDeriv β P)).trans (Nat.mul_le_mul_right (r - 1)
          ((totalDegree_mvHasseDeriv_le β P).trans (Nat.sub_le_sub_right hP_deg _)))
      have hreal_le : ((m : ℝ) - ((β.sum (fun _ c => c) : ℕ) : ℝ)) * (Kx.card : ℝ) ≤
          ((d : ℝ) - ((β.sum (fun _ c => c) : ℕ) : ℝ)) * ((r : ℝ) - 1) := by
        have h := (Nat.cast_le (α := ℝ)).mpr (hsum_le.trans hg_deg)
        rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (hβ_le.trans hℓm),
          Nat.cast_sub hβ_le_d, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h
      have hmβ_nonneg : (0 : ℝ) ≤ (m : ℝ) - ((β.sum (fun _ c => c) : ℕ) : ℝ) := by
        have : ((β.sum (fun _ c => c) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hβ_le.trans hℓm)
        linarith
      have hcov_mul := (mul_le_mul_of_nonneg_left hx_cov hmβ_nonneg).trans hreal_le
      have hβ_le_real : ((β.sum (fun _ c => c) : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hβ_le
      nlinarith
    have hev0 := congrArg (fun p => Polynomial.eval (α i₀) p) hg_zero
    rw [Polynomial.eval_zero, Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval] at hev0
    change MvPolynomial.eval (lagrangeCurveMerger α x (α i₀)) (mvHasseDeriv β P) = 0 at hev0
    rwa [eval_lagrangeCurveMerger_node, hx_i0] at hev0

private theorem curveKakeya_finite_choose_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r m ℓ d : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (α : Fin r ↪ F) (i₀ : Fin r)
    {U K : Finset (Fin n → F)} {δ : ℝ} (hδq : (r - 1 : ℝ) < δ * Fintype.card F)
    (hcov : ∀ u ∈ U, ∃ x : Fin r → Fin n → F, x i₀ = u ∧
      δ * Fintype.card F ≤ #{y : F | lagrangeCurveMerger α x y ∈ K})
    (hℓm : ℓ ≤ m)
    (hA : (d : ℝ) * ((r : ℝ) - 1) + (ℓ : ℝ) * (δ * (Fintype.card F : ℝ) - ((r : ℝ) - 1)) <
      (m : ℝ) * (δ * (Fintype.card F : ℝ)))
    (hB : (d : ℝ) < ((ℓ + 1 : ℕ) : ℝ) * ((U.card : ℝ) / (Fintype.card F : ℝ) ^ (n - 1))) :
    Nat.choose (d + n) n ≤ K.card * Nat.choose (m + n - 1) n := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP_ne, hP_deg, hP_van⟩ := exists_ne_zero_forall_vanishesToOrder hn K hlt
  have hU_van := curveKakeya_vanishes_on_U hr α i₀ hδq hcov hℓm hA hP_deg hP_van
  have hU_sub : U ⊆ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset F)) := fun u _ =>
    Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _
  have hsum_ge : (ℓ + 1) * U.card ≤
      ∑ a ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset F)), vanishingMult P a :=
    (by rw [Finset.sum_const, smul_eq_mul, mul_comm] :
        (ℓ + 1) * U.card = ∑ _u ∈ U, (ℓ + 1)).trans_le
      ((Finset.sum_le_sum fun u hu =>
          (le_vanishingMult_iff hP_ne u (ℓ + 1)).mpr (hU_van u hu)).trans
        (Finset.sum_le_sum_of_subset hU_sub))
  have hsz := sum_vanishingMult_piFinset_le hn hP_ne (Finset.univ : Finset F)
  rw [Finset.card_univ] at hsz
  have hreal_ineq : ((ℓ + 1 : ℕ) : ℝ) * (U.card : ℝ) ≤ (d : ℝ) * (q : ℝ) ^ (n - 1) := by
    exact_mod_cast hsum_ge.trans (hsz.trans (Nat.mul_le_mul_right _ hP_deg))
  have hqnm1_pos : (0 : ℝ) < (q : ℝ) ^ (n - 1) := pow_pos hq_pos (n - 1)
  have hle_d : ((ℓ + 1 : ℕ) : ℝ) * ((U.card : ℝ) / (q : ℝ) ^ (n - 1)) ≤ (d : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hqnm1_pos]
    exact hreal_ineq
  linarith

private theorem curveKakeya_floor_params {r m : ℕ} {δ q γq t ρ : ℝ}
    (hr1 : 0 < (r : ℝ) - 1) (hδq : (r : ℝ) - 1 < δ * q) (hγq : 1 ≤ γq)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hρ : ρ = t * γq)
    (hbal : ρ * ((r : ℝ) - 1) + t * (δ * q - ((r : ℝ) - 1)) = δ * q)
    (hm : 1 ≤ m) (hρm : 2 ≤ ρ * (m : ℝ)) :
    let ℓ : ℕ := Nat.floor (t * (m : ℝ))
    let d : ℕ := Nat.floor (ρ * (m : ℝ)) - 1
    ℓ ≤ m ∧
      ρ * (m : ℝ) - 2 < (d : ℝ) ∧
      (d : ℝ) * ((r : ℝ) - 1) + (ℓ : ℝ) * (δ * q - ((r : ℝ) - 1)) < (m : ℝ) * (δ * q) ∧
      (d : ℝ) < ((ℓ + 1 : ℕ) : ℝ) * γq := by
  intro ℓ d
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hρ_pos : (0 : ℝ) < ρ := by
    rw [hρ]
    exact mul_pos ht0 (by linarith)
  have hℓ_le_tm : (ℓ : ℝ) ≤ t * (m : ℝ) := Nat.floor_le (mul_nonneg ht0.le hm_pos.le)
  have htm_lt_ℓ1 : t * (m : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one (t * (m : ℝ))
  have hfl_ge2 : 2 ≤ Nat.floor (ρ * (m : ℝ)) := Nat.le_floor hρm
  have hd_real : (d : ℝ) = (Nat.floor (ρ * (m : ℝ)) : ℝ) - 1 := by
    dsimp [d]
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor (ρ * (m : ℝ))), Nat.cast_one]
  have hd_lt : (d : ℝ) < ρ * (m : ℝ) := by
    have := Nat.floor_le (mul_nonneg hρ_pos.le hm_pos.le)
    linarith
  have hd_gt : ρ * (m : ℝ) - 2 < (d : ℝ) := by
    have := Nat.lt_floor_add_one (ρ * (m : ℝ))
    linarith
  refine ⟨by exact_mod_cast (hℓ_le_tm.trans (by nlinarith) : (ℓ : ℝ) ≤ (m : ℝ)), hd_gt, ?_, ?_⟩
  · have h1 := mul_lt_mul_of_pos_right hd_lt hr1
    have h2 := mul_le_mul_of_nonneg_right hℓ_le_tm (show (0 : ℝ) ≤ δ * q - ((r : ℝ) - 1) by
      linarith)
    have h3 : (ρ * (m : ℝ)) * ((r : ℝ) - 1) + (t * (m : ℝ)) * (δ * q - ((r : ℝ) - 1)) =
        (m : ℝ) * (δ * q) := by
      calc
        _ = (m : ℝ) * (ρ * ((r : ℝ) - 1) + t * (δ * q - ((r : ℝ) - 1))) := by ring
        _ = (m : ℝ) * (δ * q) := by rw [hbal]
    linarith
  · calc
      (d : ℝ) < ρ * (m : ℝ) := hd_lt
      _ = (t * (m : ℝ)) * γq := by
        rw [hρ]
        ring
      _ < ((ℓ + 1 : ℕ) : ℝ) * γq := mul_lt_mul_of_pos_right htm_lt_ℓ1 (by linarith)

private theorem sub_div_pow_le_of_mul_sub_pow {ρ C : ℝ} {n m : ℕ} (hm : (0 : ℝ) < (m : ℝ))
    (hlow : (ρ * (m : ℝ) - 2) ^ n ≤ C * ((m : ℝ) + (n : ℝ)) ^ n) :
    (ρ - 2 / (m : ℝ)) ^ n ≤ C * (1 + (n : ℝ) / (m : ℝ)) ^ n := by
  have hdiv : ((m : ℝ) ^ n) * (ρ - 2 / (m : ℝ)) ^ n ≤
      ((m : ℝ) ^ n) * (C * (1 + (n : ℝ) / (m : ℝ)) ^ n) := by
    calc
      ((m : ℝ) ^ n) * (ρ - 2 / (m : ℝ)) ^ n = ((m : ℝ) * (ρ - 2 / (m : ℝ))) ^ n :=
        (mul_pow _ _ _).symm
      _ = (ρ * (m : ℝ) - 2) ^ n := by
        congr 1
        field_simp [hm.ne']
      _ ≤ C * ((m : ℝ) + (n : ℝ)) ^ n := hlow
      _ = C * ((m : ℝ) * (1 + (n : ℝ) / (m : ℝ))) ^ n := by
        congr 2
        field_simp [hm.ne']
      _ = ((m : ℝ) ^ n) * (C * (1 + (n : ℝ) / (m : ℝ)) ^ n) := by
        rw [mul_pow]
        ring
  exact le_of_mul_le_mul_left hdiv (pow_pos hm n)

private theorem curveKakeya_asymp_step {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (α : Fin r ↪ F) (i₀ : Fin r)
    {U K : Finset (Fin n → F)} {δ : ℝ} (hδ0 : 0 < δ)
    (hδq : (r - 1 : ℝ) < δ * Fintype.card F)
    (hU : (Fintype.card F : ℝ) ^ (n - 1) ≤ U.card)
    (hcov : ∀ u ∈ U, ∃ x : Fin r → Fin n → F, x i₀ = u ∧
      δ * Fintype.card F ≤ #{y : F | lagrangeCurveMerger α x y ∈ K})
    {m : ℕ}
    (hm : Nat.ceil (2 / (((U.card : ℝ) / (Fintype.card F : ℝ) ^ n) * δ * (Fintype.card F : ℝ) ^ 2 /
      (δ * Fintype.card F +
        (((U.card : ℝ) / (Fintype.card F : ℝ) ^ n) * Fintype.card F - 1) * (r - 1)))) + 1 ≤ m) :
    let γ : ℝ := (U.card : ℝ) / (Fintype.card F : ℝ) ^ n
    let ρ : ℝ := γ * δ * (Fintype.card F : ℝ) ^ 2 /
      (δ * Fintype.card F + (γ * Fintype.card F - 1) * (r - 1))
    (ρ - 2 / (m : ℝ)) ^ n ≤ (K.card : ℝ) * (1 + (n : ℝ) / (m : ℝ)) ^ n := by
  intro γ ρ
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by cast_linarith
  have hqn : (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hqnm1_pos : (0 : ℝ) < (q : ℝ) ^ (n - 1) := pow_pos hq_pos (n - 1)
  have hγq : γ * (q : ℝ) = (U.card : ℝ) / (q : ℝ) ^ (n - 1) := by
    dsimp [γ]
    rw [hqn]
    field_simp [hq_pos.ne', hqnm1_pos.ne']
  have hγq_ge1 : (1 : ℝ) ≤ γ * (q : ℝ) := by
    rw [hγq, one_le_div hqnm1_pos]
    exact hU
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by cast_linarith
  set D_den : ℝ := δ * (q : ℝ) + (γ * (q : ℝ) - 1) * ((r : ℝ) - 1)
  have hD_pos : (0 : ℝ) < D_den := by
    have := mul_nonneg (show (0 : ℝ) ≤ γ * (q : ℝ) - 1 by linarith) hr1_pos.le
    have := mul_pos hδ0 hq_pos
    linarith
  set t : ℝ := δ * (q : ℝ) / D_den
  have ht_pos : (0 : ℝ) < t := div_pos (mul_pos hδ0 hq_pos) hD_pos
  have ht_le1 : t ≤ 1 := (div_le_one hD_pos).mpr (by
    have := mul_nonneg (show (0 : ℝ) ≤ γ * (q : ℝ) - 1 by linarith) hr1_pos.le
    linarith)
  have hρ_eq : ρ = t * (γ * (q : ℝ)) := by
    dsimp [ρ, t, D_den]
    ring
  have hρ_pos : (0 : ℝ) < ρ := by
    rw [hρ_eq]
    exact mul_pos ht_pos (by linarith)
  have hbal : ρ * ((r : ℝ) - 1) + t * (δ * (q : ℝ) - ((r : ℝ) - 1)) = δ * (q : ℝ) := by
    have hmul : t * (γ * (q : ℝ)) * ((r : ℝ) - 1) + t * (δ * (q : ℝ) - ((r : ℝ) - 1)) =
        t * D_den := by
      dsimp [D_den]
      ring
    rw [hρ_eq, hmul]
    exact div_mul_cancel₀ _ hD_pos.ne'
  have hm_pos_nat : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by cast_linarith
  have hρm_ge2 : (2 : ℝ) ≤ ρ * (m : ℝ) := by
    have hm_ceil : Nat.ceil (2 / ρ) + 1 ≤ m := hm
    have h1 : 2 / ρ ≤ (m : ℝ) := (Nat.le_ceil (2 / ρ)).trans
      (by exact_mod_cast (by omega : Nat.ceil (2 / ρ) ≤ m))
    have h2 := (div_le_iff₀ hρ_pos).mp h1
    linarith
  obtain ⟨hℓm, hd_gt, hA, hB⟩ := curveKakeya_floor_params hr1_pos hδq hγq_ge1 ht_pos ht_le1 hρ_eq
    hbal hm_pos_nat hρm_ge2
  have hreal_pow : ((Nat.floor (ρ * (m : ℝ)) - 1 : ℕ) : ℝ) ^ n ≤
      (K.card : ℝ) * ((m : ℝ) + (n : ℝ)) ^ n := by
    exact_mod_cast pow_le_card_mul_pow_of_choose_le hm_pos_nat
      (curveKakeya_finite_choose_le hn hr α i₀ hδq hcov hℓm hA (hγq ▸ hB))
  exact sub_div_pow_le_of_mul_sub_pow hm_pos
    ((pow_le_pow_left₀ (by linarith) hd_gt.le n).trans hreal_pow)

/-- **DKSS Curve-Kakeya lower bound** ([DvirWigderson2011]; [DvirKoppartySarafSudan2013]). -/
theorem card_curveKakeya_ge_dkss {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (α : Fin r ↪ F) (i₀ : Fin r)
    {U K : Finset (Fin n → F)} {δ : ℝ} (hδ0 : 0 < δ)
    (hδq : (r - 1 : ℝ) < δ * Fintype.card F)
    (hU : (Fintype.card F : ℝ) ^ (n - 1) ≤ U.card)
    (hcov : ∀ u ∈ U, ∃ x : Fin r → Fin n → F, x i₀ = u ∧
      δ * Fintype.card F ≤ #{y : F | lagrangeCurveMerger α x y ∈ K}) :
    let γ : ℝ := (U.card : ℝ) / (Fintype.card F : ℝ) ^ n
    (γ * δ * (Fintype.card F : ℝ) ^ 2 /
      (δ * Fintype.card F + (γ * Fintype.card F - 1) * (r - 1))) ^ n ≤ K.card := by
  intro γ
  set ρ : ℝ := γ * δ * (Fintype.card F : ℝ) ^ 2 /
    (δ * Fintype.card F + (γ * Fintype.card F - 1) * (r - 1))
  have htend_lhs : Filter.Tendsto (fun m : ℕ => (ρ - 2 / (m : ℝ)) ^ n)
      Filter.atTop (nhds (ρ ^ n)) := by
    have h1 : Filter.Tendsto (fun m : ℕ => ρ - 2 / (m : ℝ)) Filter.atTop (nhds (ρ - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 2)
    rw [sub_zero] at h1
    exact h1.pow n
  have htend_rhs : Filter.Tendsto (fun m : ℕ => (K.card : ℝ) * (1 + (n : ℝ) / (m : ℝ)) ^ n)
      Filter.atTop (nhds (K.card : ℝ)) := by
    have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) + (n : ℝ) / (m : ℝ))
        Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ))
    rw [add_zero] at h1
    simpa only [one_pow, mul_one] using tendsto_const_nhds (x := (K.card : ℝ)).mul (h1.pow n)
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (Filter.eventually_atTop.mpr ⟨Nat.ceil (2 / ρ) + 1, fun _ hm =>
      curveKakeya_asymp_step hn hr α i₀ hδ0 hδq hU hcov hm⟩)

private theorem exists_nonzero_poly_eval_eq_zero_of_not_linearIndependent {K F : Type*}
    [CommRing K] [Field F] [Algebra K F] {r k : ℕ}
    (α : Fin r ↪ F) (v : Fin k → Fin r → F) {y : F}
    (hnot : ¬ LinearIndependent K
      (fun a => lagrangeCurveMerger (n := 1) α (fun i _ => v a i) y 0)) :
    ∃ c : Fin k → K, c ≠ 0 ∧
      (∑ a : Fin k, Polynomial.C (algebraMap K F (c a)) *
        lagrangeCurvePoly (n := 1) α (fun i _ => v a i) 0).eval y = 0 := by
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨c, hsum, a, ha⟩ := hnot
  refine ⟨c, fun h0 => ha (by rw [h0, Pi.zero_apply]), ?_⟩
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Algebra.smul_def, lagrangeCurveMerger] using hsum

/-- **Seeded affine curve-merger dimension bound**: over any finite base ring `K` acting on `F`,
if `v 0 i₀, …, v (k - 1) i₀` are `K`-linearly independent, then at most
`(r - 1) * (Fintype.card K ^ k - 1)` seeds `y ∈ F` destroy their `K`-linear independence under
`lagrangeCurveMerger` [DvirWigderson2011]. -/
theorem card_badSeeds_affineCurveMerger_le {K F : Type*} [CommRing K] [Fintype K]
    [Field F] [Fintype F] [Algebra K F] {r k : ℕ} (α : Fin r ↪ F) (i₀ : Fin r)
    (v : Fin k → Fin r → F) (hind : LinearIndependent K (fun a => v a i₀)) :
    letI := Classical.propDecidable
    #{y : F | ¬ LinearIndependent K
        (fun a => lagrangeCurveMerger (n := 1) α (fun i _ => v a i) y 0)} ≤
      (r - 1) * (Fintype.card K ^ k - 1) := by
  classical
  let polyOf : (Fin k → K) → Polynomial F := fun c =>
    ∑ a : Fin k, Polynomial.C (algebraMap K F (c a)) *
      lagrangeCurvePoly (n := 1) α (fun i _ => v a i) 0
  have hpoly_eval : ∀ c y, (polyOf c).eval y =
      ∑ a : Fin k, c a • lagrangeCurveMerger (n := 1) α (fun i _ => v a i) y 0 := fun c y => by
    simp only [polyOf, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Algebra.smul_def, lagrangeCurveMerger]
  have hpoly_deg : ∀ c, (polyOf c).natDegree ≤ r - 1 := fun c => by
    have _ (a : Fin k) := natDegree_lagrangeCurvePoly_le (n := 1) α (fun i _ => v a i) 0
    nat_degree
  have hpoly_ne : ∀ c : Fin k → K, c ≠ 0 → polyOf c ≠ 0 := fun c hc h0 => by
    have hev := congrArg (fun p => Polynomial.eval (α i₀) p) h0
    rw [hpoly_eval, Polynomial.eval_zero] at hev
    have hev' : ∑ a : Fin k, c a • v a i₀ = 0 := by
      simpa only [eval_lagrangeCurveMerger_node] using hev
    exact hc (funext (Fintype.linearIndependent_iff.mp hind c hev'))
  have hbad_sub :
      Finset.univ.filter (fun y : F =>
        ¬ LinearIndependent K (fun a => lagrangeCurveMerger (n := 1) α (fun i _ => v a i) y 0)) ⊆
      ((Finset.univ : Finset (Fin k → K)).erase 0).biUnion
        (fun c => Finset.univ.filter (fun y : F => (polyOf c).eval y = 0)) := fun y hy => by
    obtain ⟨c, hc, hev⟩ := exists_nonzero_poly_eval_eq_zero_of_not_linearIndependent α v
      (Finset.mem_filter.mp hy).right
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hev⟩⟩
  have hbound :
      (Finset.univ.filter (fun y : F =>
        ¬ LinearIndependent K
          (fun a => lagrangeCurveMerger (n := 1) α (fun i _ => v a i) y 0))).card ≤
        (r - 1) * (Fintype.card K ^ k - 1) := by
    calc
      _ ≤ (((Finset.univ : Finset (Fin k → K)).erase 0).biUnion
            (fun c => Finset.univ.filter (fun y : F => (polyOf c).eval y = 0))).card :=
        Finset.card_le_card hbad_sub
      _ ≤ ∑ c ∈ (Finset.univ : Finset (Fin k → K)).erase 0,
            (Finset.univ.filter (fun y : F => (polyOf c).eval y = 0)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ (Finset.univ : Finset (Fin k → K)).erase 0, (r - 1) :=
        Finset.sum_le_sum fun c hc =>
          (Polynomial.card_filter_eval_eq_zero_le
            (hpoly_ne c (Finset.mem_erase.mp hc).left) _).trans (hpoly_deg c)
      _ = (r - 1) * (Fintype.card K ^ k - 1) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, mul_comm]
  convert hbound using 2
  ext y
  simp only [Finset.mem_filter]

end LagrangeCurveMerger

end Cslib.Combinatorics.Kakeya
