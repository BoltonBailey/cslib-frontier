/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuits.GaleCircuits
public import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.Jacobian
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Set.Card

import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuits.ScaleCascade
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp `n + 1` Positive-Zero Attainment for `MvPolynomial` Circuits

This module lifts the 1D scale cascade from `ScaleCascade` to an explicit polynomial circuit system
in `MvPolynomial (Fin n) ℝ` supported on `n + 2` monomials with **exactly `n + 1`** strictly
positive common zeros, all of which are Jacobian-nondegenerate.

## Main results

* `Cslib.ForMathlib.MvPolynomial.exists_mvPolyCircuit_nondegPosZeros_eq`: for every `n ≥ 1`, there
  exist `n` polynomials in `MvPolynomial (Fin n) ℝ` supported on a common finset of `n + 2`
  monomials with exactly `n + 1` strictly positive common zeros, every one of which is
  Jacobian-nondegenerate.

## Implementation notes

Given `sc : ScaleCascade n`, `liftMonom sc.w` constructs `n + 2` distinct exponent vectors in
`Fin n →₀ ℕ` satisfying the integer linear relation `liftAlpha_int_rel` matching `sc.w`. The
lifted polynomial system `circuitLiftPoly` then realizes an explicit bijection (`circuitLiftSOf`
and `circuitLiftXOf`) between its positive zeros and `sc.zeroSet`, while simplicity of every
zero in `sc.zeroSet` transfers directly to Jacobian nondegeneracy (`circuitLift_nondeg`).

## References

* F. Bihan, *J. London Math. Soc.* 75(1):116-132, 2007 (arXiv:math/0509219, Theorem A p. 2 and
  Theorem 3.7 p. 17).
-/

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

open Finset
open scoped BigOperators

/-! ### Non-negative integer monomial lifting from scale-cascade weights -/

section MonomialLift

private def liftAlphaFun {n : ℕ} (w : Fin (n + 1) → ℤ) : Fin (n + 1) → Fin n → ℕ :=
  let K : ℕ := 1 + ∑ j : Fin (n + 1), (w j).natAbs
  fun j r =>
    if j.val = 0 then
      if hr : r.val = 0 then 2 else (2 * (K : ℤ) - w ⟨r.val + 1, by omega⟩).toNat
    else if j.val = 1 then
      if r.val = 0 then 1 else K
    else
      if r.val + 1 = j.val then 1 else 0

private noncomputable def liftAlpha {n : ℕ} (w : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (liftAlphaFun w j)

@[simp]
private lemma liftAlpha_apply {n : ℕ} (w : Fin (n + 1) → ℤ) (j : Fin (n + 1)) (r : Fin n) :
    liftAlpha w j r = liftAlphaFun w j r :=
  rfl

private lemma liftAlpha_succ_r0 {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 1) → ℤ) (r : Fin n) :
    liftAlpha w (⟨0, hn⟩ : Fin n).succ r =
      if r.val = 0 then 1 else 1 + ∑ j : Fin (n + 1), (w j).natAbs := by
  simp [liftAlphaFun]

private lemma liftAlpha_succ_ne_r0 {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 1) → ℤ)
    {k : Fin n} (hk : k ≠ ⟨0, hn⟩) (r : Fin n) :
    liftAlpha w k.succ r = if r = k then 1 else 0 := by
  have hk0 : k.val + 1 ≠ 0 := by omega
  have hk1 : k.val + 1 ≠ 1 := fun h => hk (Fin.ext (show k.val = 0 by omega))
  have hiff : r.val + 1 = k.val + 1 ↔ r = k :=
    ⟨fun h => Fin.ext (by omega), fun h => h ▸ rfl⟩
  simp only [liftAlpha_apply, liftAlphaFun, Fin.val_succ, hk0, hk1, ↓reduceIte, hiff]

private lemma liftAlpha_int_rel {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 1) → ℤ)
    (hw1 : w ⟨1, Nat.lt_succ_of_le hn⟩ = -2) (r : Fin n) :
    (liftAlpha w 0 r : ℤ) + ∑ k : Fin n, w k.succ * (liftAlpha w k.succ r : ℤ) = 0 := by
  let K : ℕ := 1 + ∑ j : Fin (n + 1), (w j).natAbs
  let k₀ : Fin n := ⟨0, hn⟩
  by_cases hr0 : r.val = 0
  · have ha0 : (liftAlpha w 0 r : ℤ) = 2 := by
      simp [liftAlphaFun, hr0]
    have hsum :
        (∑ k : Fin n, w k.succ * (liftAlpha w k.succ r : ℤ)) = -2 := by
      rw [Finset.sum_eq_single k₀]
      · have hk0 : k₀.succ = ⟨1, Nat.lt_succ_of_le hn⟩ := Fin.ext rfl
        have ha1 : (liftAlpha w k₀.succ r : ℤ) = 1 := by
          rw [liftAlpha_succ_r0 hn w r]
          simp [hr0]
        rw [ha1, mul_one, hk0, hw1]
      · intro k _ hkne
        have hkr : r ≠ k := fun h => hkne (Fin.ext (show k.val = 0 by
          have := congr_arg Fin.val h
          omega))
        rw [liftAlpha_succ_ne_r0 hn w hkne r]
        simp [hkr]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ k₀))
    rw [ha0, hsum]
    ring
  · have hr_ge : 1 ≤ r.val := Nat.pos_iff_ne_zero.mpr hr0
    let jr : Fin (n + 1) := ⟨r.val + 1, by omega⟩
    have hw_le_K : |w jr| < (K : ℤ) := by
      have hmem : (w jr).natAbs ≤ ∑ j : Fin (n + 1), (w j).natAbs :=
        Finset.single_le_sum (f := fun j => (w j).natAbs)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ jr)
      have hK : (w jr).natAbs < K := by
        dsimp only [K]
        omega
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hK
    have hnonneg : 0 ≤ 2 * (K : ℤ) - w jr := by
      have := le_abs_self (w jr)
      have hposK : 1 ≤ K := by
        dsimp only [K]
        omega
      have : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hposK
      linarith
    have ha0 : (liftAlpha w 0 r : ℤ) = 2 * (K : ℤ) - w jr := by
      have hraw : liftAlpha w 0 r = (2 * (K : ℤ) - w jr).toNat := by
        simp [liftAlphaFun, hr0, K, jr]
      rw [hraw, Int.toNat_of_nonneg hnonneg]
    have hk0_ne_r : k₀ ≠ r := fun heq => hr0 (congr_arg Fin.val heq).symm
    have hsum :
        (∑ k : Fin n, w k.succ * (liftAlpha w k.succ r : ℤ)) =
          -2 * (K : ℤ) + w jr := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hterm0 : w k₀.succ * (liftAlpha w k₀.succ r : ℤ) = -2 * (K : ℤ) := by
        have hk0_succ : k₀.succ = ⟨1, Nat.lt_succ_of_le hn⟩ := Fin.ext rfl
        have ha1 : (liftAlpha w k₀.succ r : ℤ) = (K : ℤ) := by
          rw [liftAlpha_succ_r0 hn w r]
          simp [hr0, K]
        rw [ha1, hk0_succ, hw1]
      have hrest :
          (∑ k ∈ Finset.univ.erase k₀, w k.succ * (liftAlpha w k.succ r : ℤ)) = w jr := by
        rw [Finset.sum_eq_single r]
        · have har : (liftAlpha w r.succ r : ℤ) = 1 := by
            rw [liftAlpha_succ_ne_r0 hn w hk0_ne_r.symm r]
            simp
          have hr_succ : r.succ = jr := Fin.ext rfl
          rw [har, mul_one, hr_succ]
        · intro k hk hkr
          have hkne : k ≠ k₀ := Finset.ne_of_mem_erase hk
          rw [liftAlpha_succ_ne_r0 hn w hkne r]
          simp [Ne.symm hkr]
        · intro hnot
          exact False.elim (hnot (Finset.mem_erase.mpr ⟨hk0_ne_r.symm, Finset.mem_univ r⟩))
      rw [hterm0, hrest]
    rw [ha0, hsum]
    ring

private lemma sum_liftAlpha_mul_vec_eq_zero {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 1) → ℤ)
    (hw1 : w ⟨1, Nat.lt_succ_of_le hn⟩ = -2) (v : Fin n → ℝ) :
    (∑ r : Fin n, (liftAlpha w 0 r : ℝ) * v r) +
      ∑ k : Fin n, (w k.succ : ℝ) * ∑ r : Fin n, (liftAlpha w k.succ r : ℝ) * v r = 0 := by
  have hsum : (∑ r : Fin n, ((liftAlpha w 0 r : ℝ) +
      ∑ k : Fin n, (w k.succ : ℝ) * (liftAlpha w k.succ r : ℝ)) * v r) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      have h : (liftAlpha w 0 r : ℝ) +
          ∑ k : Fin n, (w k.succ : ℝ) * (liftAlpha w k.succ r : ℝ) = 0 := by
        exact_mod_cast liftAlpha_int_rel hn w hw1 r
      rw [h, zero_mul]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc] at hsum
  rw [Finset.sum_comm] at hsum
  simpa only [Finset.mul_sum] using hsum

private noncomputable def liftMonom {n : ℕ} (w : Fin (n + 1) → ℤ) :
    Fin (n + 2) → (Fin n →₀ ℕ) :=
  Fin.cases 0 (liftAlpha w)

private lemma liftMonom_r0_eq {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 1) → ℤ) (i : Fin (n + 2)) :
    liftMonom w i ⟨0, hn⟩ = if i.val = 1 then 2 else if i.val = 2 then 1 else 0 := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [liftMonom]
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · have h1 : ((0 : Fin (n + 1)).succ).val = 1 := rfl
      rw [h1]
      change liftAlpha w 0 ⟨0, hn⟩ = 2
      simp [liftAlphaFun]
    · by_cases hk : k = ⟨0, hn⟩
      · subst hk
        have h2 : ((⟨0, hn⟩ : Fin n).succ.succ).val = 2 := rfl
        rw [h2]
        change liftAlpha w (⟨0, hn⟩ : Fin n).succ ⟨0, hn⟩ = 1
        simp [liftAlphaFun]
      · have hne2 : k.val + 1 + 1 ≠ 2 := fun h => hk (Fin.ext (show k.val = 0 by omega))
        have hval : liftMonom w k.succ.succ ⟨0, hn⟩ = 0 := by
          change liftAlpha w k.succ ⟨0, hn⟩ = 0
          rw [liftAlpha_succ_ne_r0 hn w hk ⟨0, hn⟩]
          simp [Ne.symm hk]
        simp [hval, hne2]

private lemma liftMonom_ge_two_apply {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 1) → ℤ)
    {k : Fin n} (hk : k ≠ ⟨0, hn⟩) (r : Fin n) :
    liftMonom w k.succ.succ r = if r = k then 1 else 0 := by
  change liftAlpha w k.succ r = _
  exact liftAlpha_succ_ne_r0 hn w hk r

private lemma liftMonom_injective {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 1) → ℤ) :
    Function.Injective (liftMonom w) := by
  let r₀ : Fin n := ⟨0, hn⟩
  intro i₁ i₂ heq
  have hr0 := congr_arg (fun m : Fin n →₀ ℕ => m r₀) heq
  rw [liftMonom_r0_eq hn w i₁, liftMonom_r0_eq hn w i₂] at hr0
  -- Distinguish indices `1` and `2` immediately via coordinate `r₀`.
  by_cases h1 : i₁.val = 1
  · simp only [h1, ↓reduceIte] at hr0
    by_cases h2 : i₂.val = 1
    · exact Fin.ext (h1.trans h2.symm)
    · simp only [h2, ↓reduceIte] at hr0
      split_ifs at hr0
      omega
  · simp only [h1, ↓reduceIte] at hr0
    by_cases h1' : i₁.val = 2
    · simp only [h1', ↓reduceIte] at hr0
      by_cases h2 : i₂.val = 1
      · simp only [h2, ↓reduceIte] at hr0
        omega
      · simp only [h2, ↓reduceIte] at hr0
        by_cases h2' : i₂.val = 2
        · exact Fin.ext (h1'.trans h2'.symm)
        · simp only [h2', ↓reduceIte] at hr0
          omega
    · simp only [h1', ↓reduceIte] at hr0
      have hi₂_not1 : i₂.val ≠ 1 := fun h2 => by
        simp only [h2, ↓reduceIte] at hr0
        omega
      have hi₂_not2 : i₂.val ≠ 2 := fun h2' => by
        rw [h2'] at hr0
        norm_num at hr0
      -- Remaining indices are `0` or `≥ 3` (`k.succ.succ` for `k ≠ r₀`), separated by `k`.
      by_cases hi₁0 : i₁.val = 0
      · by_cases hi₂0 : i₂.val = 0
        · exact Fin.ext (hi₁0.trans hi₂0.symm)
        · have hi₂_ge3 : 3 ≤ i₂.val := by omega
          let k₂ : Fin n := ⟨i₂.val - 2, by omega⟩
          have hk₂ : k₂ ≠ r₀ := fun h => by
            have := congr_arg Fin.val h
            dsimp only [k₂, r₀] at this
            omega
          have hi₂_eq : i₂ = k₂.succ.succ := Fin.ext (by
            simp only [Fin.val_succ, k₂]
            omega)
          have hi₁_eq : i₁ = 0 := Fin.ext hi₁0
          have hk := congr_arg (fun m : Fin n →₀ ℕ => m k₂) heq
          rw [hi₁_eq, hi₂_eq, liftMonom_ge_two_apply hn w hk₂ k₂] at hk
          simp [liftMonom] at hk
      · have hi₁_ge3 : 3 ≤ i₁.val := by omega
        let k₁ : Fin n := ⟨i₁.val - 2, by omega⟩
        have hk₁ : k₁ ≠ r₀ := fun h => by
          have := congr_arg Fin.val h
          dsimp only [k₁, r₀] at this
          omega
        have hi₁_eq : i₁ = k₁.succ.succ := Fin.ext (by
          simp only [Fin.val_succ, k₁]
          omega)
        have hk := congr_arg (fun m : Fin n →₀ ℕ => m k₁) heq
        rw [hi₁_eq, liftMonom_ge_two_apply hn w hk₁ k₁] at hk
        simp only [↓reduceIte] at hk
        by_cases hi₂0 : i₂.val = 0
        · have hi₂_eq : i₂ = 0 := Fin.ext hi₂0
          rw [hi₂_eq] at hk
          simp [liftMonom] at hk
        · have hi₂_ge3 : 3 ≤ i₂.val := by omega
          let k₂ : Fin n := ⟨i₂.val - 2, by omega⟩
          have hk₂ : k₂ ≠ r₀ := fun h => by
            have := congr_arg Fin.val h
            dsimp only [k₂, r₀] at this
            omega
          have hi₂_eq : i₂ = k₂.succ.succ := Fin.ext (by
            simp only [Fin.val_succ, k₂]
            omega)
          rw [hi₂_eq, liftMonom_ge_two_apply hn w hk₂ k₁] at hk
          split_ifs at hk with hk_eq
          rw [hi₁_eq, hi₂_eq, hk_eq]

end MonomialLift

/-! ### Lifted polynomial circuit and zero-set correspondence -/

section CircuitLift

private def liftK {n : ℕ} (w : Fin (n + 1) → ℤ) : ℕ :=
  1 + ∑ j : Fin (n + 1), (w j).natAbs

private noncomputable def circuitLiftExps {n : ℕ} (sc : ScaleCascade n) :
    Fin (n + 2) → Fin n → ℝ :=
  fun j r => (liftMonom sc.w j r : ℝ)

variable {n : ℕ} (hn : 1 ≤ n) (sc : ScaleCascade n)

private noncomputable def circuitLiftCoeff0 (i : Fin n) : ℝ :=
  let r₀ : Fin n := ⟨0, hn⟩
  if i = r₀ then -Real.exp sc.c * (sc.b 0 - sc.b r₀.succ)
  else -(sc.b i.succ - sc.b r₀.succ)

private noncomputable def circuitLiftMatrix :
    Matrix (Fin n) (Fin (n + 1)) ℝ :=
  let r₀ : Fin n := ⟨0, hn⟩
  Matrix.of fun i j =>
    if i = r₀ then
      (if j = 0 then 1 else 0) + (if j = r₀.succ then -Real.exp sc.c else 0)
    else
      (if j = r₀.succ then -1 else 0) + (if j = i.succ then 1 else 0)

private noncomputable def circuitLiftCmat :
    Fin n → Fin (n + 2) → ℝ :=
  fun i => Fin.cases (circuitLiftCoeff0 hn sc i) (circuitLiftMatrix hn sc i)

private noncomputable def circuitLiftPoly :
    Fin n → MvPolynomial (Fin n) ℝ :=
  fun i => ∑ j : Fin (n + 2), monomial (liftMonom sc.w j) (circuitLiftCmat hn sc i j)

private noncomputable def circuitLiftXOf (s : ℝ) (r : Fin n) : ℝ :=
  let r₀ : Fin n := ⟨0, hn⟩
  if r = r₀ then
    (sc.b r₀.succ + s) * (∏ r' ∈ Finset.univ.erase r₀, (sc.b r'.succ + s) ^ liftK sc.w)⁻¹
  else
    sc.b r.succ + s

private noncomputable def circuitLiftSOf (x : Fin n → ℝ) : ℝ :=
  let r₀ : Fin n := ⟨0, hn⟩
  fewnomialMonom (circuitLiftExps sc) r₀.succ.succ x - sc.b r₀.succ

/-- Structured correspondence linking a positive zero `x` of `circuitLiftPoly` to its image
`s = circuitLiftSOf hn sc x` in `sc.zeroSet`. -/
private structure CircuitLiftZeroData (x : Fin n → ℝ) (s : ℝ) : Prop where
  mem_zeroSet : s ∈ sc.zeroSet
  eq_xOf : x = circuitLiftXOf hn sc s
  monom0_eq :
    fewnomialMonom (circuitLiftExps sc) (0 : Fin (n + 1)).succ x = Real.exp sc.c * (sc.b 0 + s)
  monom_succ_eq :
    ∀ k : Fin n, fewnomialMonom (circuitLiftExps sc) k.succ.succ x = sc.b k.succ + s

/-- Structured properties of `circuitLiftXOf hn sc s` for a root `s ∈ sc.zeroSet`. -/
private structure CircuitLiftPointData (s : ℝ) : Prop where
  pos : ∀ r : Fin n, 0 < circuitLiftXOf hn sc s r
  eval_zero : ∀ i : Fin n, eval (circuitLiftXOf hn sc s) (circuitLiftPoly hn sc i) = 0
  monom_r0_eq :
    fewnomialMonom (circuitLiftExps sc) (⟨0, hn⟩ : Fin n).succ.succ (circuitLiftXOf hn sc s) =
      sc.b (⟨0, hn⟩ : Fin n).succ + s

private lemma circuitLiftMatrix_mulVec_r0 (u : Fin (n + 1) → ℝ) :
    (circuitLiftMatrix hn sc).mulVec u ⟨0, hn⟩ =
      u 0 - Real.exp sc.c * u (⟨0, hn⟩ : Fin n).succ := by
  simp only [circuitLiftMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ↓reduceIte]
  simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

private lemma circuitLiftMatrix_mulVec_ne {i : Fin n} (hi : i ≠ ⟨0, hn⟩)
    (u : Fin (n + 1) → ℝ) :
    (circuitLiftMatrix hn sc).mulVec u i = u i.succ - u (⟨0, hn⟩ : Fin n).succ := by
  simp only [circuitLiftMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ↓reduceIte]
  simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

private lemma circuitLift_monom_zero (x : Fin n → ℝ) :
    fewnomialMonom (circuitLiftExps sc) 0 x = 1 :=
  Finset.prod_eq_one fun r _ => by simp [circuitLiftExps, liftMonom]

private lemma circuitLift_monom_rest {k : Fin n} (hk : k ≠ ⟨0, hn⟩) (x : Fin n → ℝ) :
    fewnomialMonom (circuitLiftExps sc) k.succ.succ x = x k := by
  refine (Finset.prod_eq_single k (fun r _ hrk => ?_)
    (fun hk_mem => (hk_mem (Finset.mem_univ k)).elim)).trans ?_
  · change (x r) ^ ((liftMonom sc.w k.succ.succ r : ℕ) : ℝ) = 1
    rw [liftMonom_ge_two_apply hn sc.w hk r]
    simp [hrk]
  · change (x k) ^ ((liftMonom sc.w k.succ.succ k : ℕ) : ℝ) = x k
    rw [liftMonom_ge_two_apply hn sc.w hk k]
    simp

private lemma circuitLift_eval_eq (x : Fin n → ℝ) (i : Fin n) :
    eval x (circuitLiftPoly hn sc i) =
      ∑ j : Fin (n + 2), circuitLiftCmat hn sc i j * fewnomialMonom (circuitLiftExps sc) j x := by
  simp only [circuitLiftPoly, map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    eval_monomial_eq_rpow_prod (liftMonom sc.w j) (circuitLiftCmat hn sc i j) x

private lemma circuitLift_eval_r0 (x : Fin n → ℝ) :
    eval x (circuitLiftPoly hn sc ⟨0, hn⟩) =
      fewnomialMonom (circuitLiftExps sc) (0 : Fin (n + 1)).succ x -
        Real.exp sc.c * fewnomialMonom (circuitLiftExps sc) (⟨0, hn⟩ : Fin n).succ.succ x -
        Real.exp sc.c * (sc.b 0 - sc.b (⟨0, hn⟩ : Fin n).succ) := by
  have hsucc : eval x (circuitLiftPoly hn sc ⟨0, hn⟩) =
      circuitLiftCoeff0 hn sc ⟨0, hn⟩ +
        (circuitLiftMatrix hn sc).mulVec
          (fun j => fewnomialMonom (circuitLiftExps sc) j.succ x) ⟨0, hn⟩ := by
    rw [circuitLift_eval_eq hn sc x ⟨0, hn⟩, Fin.sum_univ_succ, circuitLift_monom_zero sc x]
    simp only [circuitLiftCmat, Fin.cases_zero, Fin.cases_succ, mul_one]
    rfl
  rw [hsucc, circuitLiftMatrix_mulVec_r0]
  simp only [circuitLiftCoeff0, ↓reduceIte]
  ring

private lemma circuitLift_eval_ne {r : Fin n} (hr : r ≠ ⟨0, hn⟩) (x : Fin n → ℝ) :
    eval x (circuitLiftPoly hn sc r) =
      x r - fewnomialMonom (circuitLiftExps sc) (⟨0, hn⟩ : Fin n).succ.succ x -
        (sc.b r.succ - sc.b (⟨0, hn⟩ : Fin n).succ) := by
  have hsucc : eval x (circuitLiftPoly hn sc r) =
      circuitLiftCoeff0 hn sc r +
        (circuitLiftMatrix hn sc).mulVec
          (fun j => fewnomialMonom (circuitLiftExps sc) j.succ x) r := by
    rw [circuitLift_eval_eq hn sc x r, Fin.sum_univ_succ, circuitLift_monom_zero sc x]
    simp only [circuitLiftCmat, Fin.cases_zero, Fin.cases_succ, mul_one]
    rfl
  rw [hsucc, circuitLiftMatrix_mulVec_ne hn sc hr, circuitLift_monom_rest hn sc hr]
  simp only [circuitLiftCoeff0, hr, ↓reduceIte]
  ring

private lemma circuitLift_jac_eq {x : Fin n → ℝ} (hx : ∀ r, 0 < x r) :
    (jacobianMatrix (circuitLiftPoly hn sc)).map (eval x) =
      fewnomialJacMatrix (circuitLiftCmat hn sc) (circuitLiftExps sc) x := by
  ext i r
  simp only [Matrix.map_apply, jacobianMatrix, fewnomialJacMatrix, Matrix.of_apply,
    circuitLiftPoly, map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    eval_pderiv_monomial_eq_rpow (liftMonom sc.w j) (circuitLiftCmat hn sc i j) r (hx r).ne'

private lemma circuitLift_monom_j1_iff {x : Fin n → ℝ} {s : ℝ} (hx_pos : ∀ r, 0 < x r)
    (htail : ∀ r, r ≠ ⟨0, hn⟩ → x r = sc.b r.succ + s) :
    fewnomialMonom (circuitLiftExps sc) (⟨0, hn⟩ : Fin n).succ.succ x =
        sc.b (⟨0, hn⟩ : Fin n).succ + s ↔
      x ⟨0, hn⟩ = (sc.b (⟨0, hn⟩ : Fin n).succ + s) *
        (∏ r' ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (sc.b r'.succ + s) ^ liftK sc.w)⁻¹ := by
  let r₀ : Fin n := ⟨0, hn⟩
  have hmonom_j1 : fewnomialMonom (circuitLiftExps sc) r₀.succ.succ x =
      x r₀ * ∏ r ∈ Finset.univ.erase r₀, (x r) ^ liftK sc.w := by
    unfold fewnomialMonom
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    congr 1
    · change (x r₀) ^ ((liftAlpha sc.w r₀.succ r₀ : ℕ) : ℝ) = x r₀
      rw [liftAlpha_succ_r0 hn sc.w r₀]
      simp [r₀]
    · refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r.val ≠ 0 := fun h0 => Finset.ne_of_mem_erase hr (Fin.ext h0)
      change (x r) ^ ((liftAlpha sc.w r₀.succ r : ℕ) : ℝ) = (x r) ^ liftK sc.w
      rw [liftAlpha_succ_r0 hn sc.w r]
      simp only [hne, ↓reduceIte, Real.rpow_natCast, liftK]
  have hprod_eq : (∏ r' ∈ Finset.univ.erase r₀, (x r') ^ liftK sc.w) =
      ∏ r' ∈ Finset.univ.erase r₀, (sc.b r'.succ + s) ^ liftK sc.w :=
    Finset.prod_congr rfl fun r' hr' => by rw [htail r' (Finset.ne_of_mem_erase hr')]
  have hprod_ne : (∏ r' ∈ Finset.univ.erase r₀, (sc.b r'.succ + s) ^ liftK sc.w) ≠ 0 :=
    hprod_eq ▸ ne_of_gt (Finset.prod_pos fun r' _ => pow_pos (hx_pos r') (liftK sc.w))
  rw [hmonom_j1, hprod_eq]
  exact (eq_mul_inv_iff_mul_eq₀ hprod_ne).symm

private lemma circuitLift_xOf_pos {s : ℝ} (hs_pos : ∀ j : Fin (n + 1), 0 < sc.b j + s)
    (r : Fin n) : 0 < circuitLiftXOf hn sc s r := by
  dsimp only [circuitLiftXOf]
  split_ifs
  · exact mul_pos (hs_pos (⟨0, hn⟩ : Fin n).succ)
      (inv_pos.mpr (Finset.prod_pos fun r' _ => pow_pos (hs_pos r'.succ) (liftK sc.w)))
  · exact hs_pos r.succ

private lemma circuitLift_xOf_monom_succ {s : ℝ} (hs_pos : ∀ j : Fin (n + 1), 0 < sc.b j + s)
    (k : Fin n) :
    fewnomialMonom (circuitLiftExps sc) k.succ.succ (circuitLiftXOf hn sc s) = sc.b k.succ + s := by
  let r₀ : Fin n := ⟨0, hn⟩
  by_cases hk : k = r₀
  · subst hk
    exact (circuitLift_monom_j1_iff hn sc (circuitLift_xOf_pos hn sc hs_pos)
      fun r hr => by simp only [circuitLiftXOf, hr, ↓reduceIte]).mpr
      (by simp only [circuitLiftXOf, ↓reduceIte])
  · rw [circuitLift_monom_rest hn sc hk]
    simp [circuitLiftXOf, r₀, hk]

include hn in
private lemma circuitLift_monom0_iff_phi {x : Fin n → ℝ} {s : ℝ}
    (hx_pos : ∀ r, 0 < x r) (hb0_pos : 0 < sc.b 0 + s)
    (hmk : ∀ k : Fin n, fewnomialMonom (circuitLiftExps sc) k.succ.succ x = sc.b k.succ + s) :
    fewnomialMonom (circuitLiftExps sc) (0 : Fin (n + 1)).succ x = Real.exp sc.c * (sc.b 0 + s) ↔
      sc.c + ∑ j : Fin (n + 1), (sc.w j : ℝ) * Real.log (sc.b j + s) = 0 := by
  have hlog_monom : ∀ j : Fin (n + 1),
      Real.log (fewnomialMonom (circuitLiftExps sc) j.succ x) =
        ∑ r : Fin n, (liftAlpha sc.w j r : ℝ) * Real.log (x r) := fun j => by
    have hm := fewnomialMonom_succ_eq (circuitLiftExps sc) j hx_pos
    rw [circuitLift_monom_zero sc x, one_mul] at hm
    rw [hm, Real.log_exp]
    exact Finset.sum_congr rfl fun r _ => by simp [circuitLiftExps, liftMonom]
  have hsum := sum_liftAlpha_mul_vec_eq_zero hn sc.w (sc.hw1 hn) (fun r => Real.log (x r))
  simp_rw [← hlog_monom] at hsum
  have hlog := Real.log_injOn_pos.eq_iff
    (fewnomialMonom_pos (circuitLiftExps sc) (0 : Fin (n + 1)).succ hx_pos)
    (mul_pos (Real.exp_pos sc.c) hb0_pos)
  rw [← hlog, Real.log_mul (Real.exp_ne_zero sc.c) hb0_pos.ne', Real.log_exp,
    Fin.sum_univ_succ, sc.hw0, Int.cast_one, one_mul]
  simp_rw [hmk] at hsum ⊢
  constructor <;> intro h <;> linarith

private lemma circuitLift_xOf_spec {s : ℝ} (hs : s ∈ sc.zeroSet) :
    CircuitLiftPointData hn sc s := by
  rcases hs with ⟨hs_pos, hs_phi⟩
  let r₀ : Fin n := ⟨0, hn⟩
  have hx_pos := circuitLift_xOf_pos hn sc hs_pos
  have hmk := circuitLift_xOf_monom_succ hn sc hs_pos
  have hm0 := (circuitLift_monom0_iff_phi hn sc hx_pos (hs_pos 0) hmk).mpr hs_phi
  refine ⟨hx_pos, fun i => ?_, hmk r₀⟩
  by_cases hi : i = r₀
  · subst hi
    rw [circuitLift_eval_r0, hm0, hmk r₀]
    ring
  · rw [circuitLift_eval_ne hn sc hi, hmk r₀]
    have hxi : circuitLiftXOf hn sc s i = sc.b i.succ + s := by
      simp [circuitLiftXOf, r₀, hi]
    rw [hxi]
    ring

private lemma circuitLift_sOf_spec {x : Fin n → ℝ}
    (hx_pos : ∀ r, 0 < x r) (hx_zero : ∀ i, eval x (circuitLiftPoly hn sc i) = 0) :
    CircuitLiftZeroData hn sc x (circuitLiftSOf hn sc x) := by
  let r₀ : Fin n := ⟨0, hn⟩
  let s := circuitLiftSOf hn sc x
  have hmj1 : fewnomialMonom (circuitLiftExps sc) r₀.succ.succ x = sc.b r₀.succ + s := by
    dsimp only [s, circuitLiftSOf]
    ring
  have hxr_tail : ∀ r : Fin n, r ≠ r₀ → x r = sc.b r.succ + s := fun r hr => by
    have hz := hx_zero r
    rw [circuitLift_eval_ne hn sc hr x, hmj1] at hz
    linarith
  have hx_eq : x = circuitLiftXOf hn sc s := by
    ext r
    by_cases hr : r = r₀
    · subst hr
      simp only [circuitLiftXOf, r₀, ↓reduceIte]
      exact (circuitLift_monom_j1_iff hn sc hx_pos hxr_tail).mp hmj1
    · rw [hxr_tail r hr]
      simp [circuitLiftXOf, r₀, hr]
  have hm0 : fewnomialMonom (circuitLiftExps sc) (0 : Fin (n + 1)).succ x =
      Real.exp sc.c * (sc.b 0 + s) := by
    have hz0 := hx_zero r₀
    rw [circuitLift_eval_r0 hn sc x, hmj1] at hz0
    linarith
  have hb0_pos : 0 < sc.b 0 + s := pos_of_mul_pos_right
    (hm0 ▸ fewnomialMonom_pos (circuitLiftExps sc) _ hx_pos) (Real.exp_pos sc.c).le
  have hs_pos : ∀ j : Fin (n + 1), 0 < sc.b j + s := fun j => by
    linarith [sc.hb_mono.monotone (Fin.zero_le j)]
  have hmk : ∀ k : Fin n, fewnomialMonom (circuitLiftExps sc) k.succ.succ x = sc.b k.succ + s :=
    fun k => hx_eq.symm ▸ circuitLift_xOf_monom_succ hn sc hs_pos k
  exact ⟨⟨hs_pos, (circuitLift_monom0_iff_phi hn sc hx_pos hb0_pos hmk).mp hm0⟩, hx_eq, hm0, hmk⟩

private lemma circuitLift_nondeg
    (hsimple : ∀ s ∈ sc.zeroSet, ∑ j : Fin (n + 1), (sc.w j : ℝ) / (sc.b j + s) ≠ 0)
    {x : Fin n → ℝ} (hx_pos : ∀ r, 0 < x r)
    (hx_zero : ∀ i, eval x (circuitLiftPoly hn sc i) = 0) :
    ((jacobianMatrix (circuitLiftPoly hn sc)).map (eval x)).det ≠ 0 := by
  let r₀ : Fin n := ⟨0, hn⟩
  let s := circuitLiftSOf hn sc x
  have hdata := circuitLift_sOf_spec hn sc hx_pos hx_zero
  -- Phase 1: pass to the factored Jacobian `M * diag(y) * B` and assume `M * diag(y) * B *ᵥ v = 0`.
  have hzero_few : ∀ i : Fin n,
      ∑ j : Fin (n + 2), circuitLiftCmat hn sc i j * fewnomialMonom (circuitLiftExps sc) j x = 0 :=
    fun i => (circuitLift_eval_eq hn sc x i).symm.trans (hx_zero i)
  rw [circuitLift_jac_eq hn sc hx_pos]
  refine (fewnomialJacMatrix_det_ne_zero_iff (circuitLiftCmat hn sc) (circuitLiftExps sc)
    hx_pos hzero_few).mpr ?_
  let M := circuitLiftMatrix hn sc
  let B := fewnomialShiftExpMatrix (circuitLiftExps sc)
  let y := fewnomialLogMonomVec (circuitLiftExps sc) x
  have hM_eq : fewnomialTailCoeffMatrix (circuitLiftCmat hn sc) = M := by
    ext i j
    rfl
  rw [hM_eq]
  have hB_entry : ∀ j r, B j r = (liftAlpha sc.w j r : ℝ) := fun j r => by
    simp [B, fewnomialShiftExpMatrix, circuitLiftExps, liftMonom]
  have hy_eq : ∀ j : Fin (n + 1), y j = fewnomialMonom (circuitLiftExps sc) j.succ x := fun j => by
    have hm := fewnomialMonom_succ_eq (circuitLiftExps sc) j hx_pos
    rw [circuitLift_monom_zero sc x, one_mul] at hm
    exact hm.symm
  have hy0 : y 0 = Real.exp sc.c * (sc.b 0 + s) := (hy_eq 0).trans hdata.monom0_eq
  have hy_succ : ∀ k : Fin n, y k.succ = sc.b k.succ + s := fun k =>
    (hy_eq k.succ).trans (hdata.monom_succ_eq k)
  refine isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp fun v₁ v₂ hv => sub_eq_zero.mp ?_))
  have hv_sub : (M * Matrix.diagonal y * B).mulVec (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, sub_eq_zero]
    exact hv
  generalize v₁ - v₂ = v at hv_sub
  -- Phase 2: solve `M *ᵥ (y * z) = 0` for `z = B *ᵥ v` in terms of `u r₀.succ`.
  let z : Fin (n + 1) → ℝ := B.mulVec v
  let u : Fin (n + 1) → ℝ := fun j => y j * z j
  have hMu : M.mulVec u = 0 := by
    have hu_eq : u = (Matrix.diagonal y).mulVec z := by
      ext j
      exact (Matrix.mulVec_diagonal y z j).symm
    rw [hu_eq]
    simpa only [z, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hv_sub
  have hz_eq : ∀ j : Fin (n + 1), z j = u r₀.succ / (sc.b j + s) := by
    intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · have h0 := congr_fun hMu r₀
      rw [circuitLiftMatrix_mulVec_r0, Pi.zero_apply] at h0
      have hu0 : u 0 = Real.exp sc.c * (z 0 * (sc.b 0 + s)) := by
        dsimp only [u]
        rw [hy0]
        ring
      have hmul : Real.exp sc.c * (z 0 * (sc.b 0 + s)) = Real.exp sc.c * u r₀.succ := by linarith
      exact (eq_div_iff (hdata.mem_zeroSet.1 0).ne').mpr
        (mul_left_cancel₀ (Real.exp_ne_zero sc.c) hmul)
    · by_cases hk : k = r₀
      · subst hk
        refine (eq_div_iff (hdata.mem_zeroSet.1 r₀.succ).ne').mpr ?_
        dsimp only [u]
        rw [hy_succ r₀, mul_comm]
      · have hk_row := congr_fun hMu k
        rw [circuitLiftMatrix_mulVec_ne hn sc hk, Pi.zero_apply] at hk_row
        refine (eq_div_iff (hdata.mem_zeroSet.1 k.succ).ne').mpr ?_
        dsimp only [u]
        rw [← hy_succ k]
        linarith
  -- Phase 3: simplicity at `s` forces `z = 0`, and full column rank of `B` forces `v = 0`.
  have hrel_z : z 0 + ∑ k : Fin n, (sc.w k.succ : ℝ) * z k.succ = 0 := by
    simpa only [z, Matrix.mulVec, dotProduct, hB_entry] using
      sum_liftAlpha_mul_vec_eq_zero hn sc.w (sc.hw1 hn) v
  have hu_prod : u r₀.succ * (∑ j : Fin (n + 1), (sc.w j : ℝ) / (sc.b j + s)) = 0 := by
    rw [← hrel_z]
    sum_ring [Fin.sum_univ_succ, sc.hw0, Int.cast_one, hz_eq]
  have hu_r0 : u r₀.succ = 0 := (mul_eq_zero.mp hu_prod).resolve_right (hsimple s hdata.mem_zeroSet)
  have hz_zero : ∀ j : Fin (n + 1), z j = 0 := fun j => by
    rw [hz_eq j, hu_r0, zero_div]
  have hv_ne : ∀ {k : Fin n}, k ≠ r₀ → v k = 0 := fun {k} hk => by
    have hzk := hz_zero k.succ
    simp only [z, Matrix.mulVec, dotProduct, hB_entry, liftAlpha_succ_ne_r0 hn sc.w hk] at hzk
    simpa using hzk
  have hv_r0 : v r₀ = 0 := by
    have hzr0 := hz_zero r₀.succ
    simp only [z, Matrix.mulVec, dotProduct, hB_entry] at hzr0
    rw [Finset.sum_eq_single r₀ (fun r _ hr => by rw [hv_ne hr, mul_zero])
      (fun h => (h (Finset.mem_univ r₀)).elim)] at hzr0
    have hb1 : (liftAlpha sc.w r₀.succ r₀ : ℝ) = 1 := by
      rw [liftAlpha_succ_r0 hn sc.w r₀]
      simp [r₀]
    rw [hb1, one_mul] at hzr0
    exact hzr0
  ext r
  by_cases hr : r = r₀
  · exact hr ▸ hv_r0
  · exact hv_ne hr

end CircuitLift

/-- **Unit-exact `= n + 1` attainment for every `n ≥ 1`:** for every `n ≥ 1`, there exist `n`
multivariate real polynomials in `n` variables supported on a common finset of `n + 2` monomials
with **exactly `n + 1`** strictly positive common zeros, every one of which is
Jacobian-nondegenerate. -/
public theorem exists_mvPolyCircuit_nondegPosZeros_eq (n : ℕ) (hn : 1 ≤ n) :
    ∃ (P : Fin n → MvPolynomial (Fin n) ℝ) (S : Finset (Fin n →₀ ℕ)),
      (∀ i, (P i).support ⊆ S) ∧ S.card = n + 2 ∧
      (mvPolyNondegPosZeros P).Finite ∧ (mvPolyNondegPosZeros P).ncard = n + 1 ∧
      ∀ x : Fin n → ℝ, (∀ r, 0 < x r) → (∀ i, eval x (P i) = 0) →
        ((jacobianMatrix P).map (eval x)).det ≠ 0 := by
  let sc := scaleCascade n
  rcases scaleCascade_zeros_eq sc with ⟨hZΦ_fin, hZΦ_ncard, hZΦ_simple⟩
  let S : Finset (Fin n →₀ ℕ) := Finset.univ.map ⟨liftMonom sc.w, liftMonom_injective hn sc.w⟩
  have hS_card : S.card = n + 2 := by simp [S]
  let P := circuitLiftPoly hn sc
  have hsupp : ∀ i : Fin n, (P i).support ⊆ S := by
    intro i m hm
    classical
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (support_sum hm)
    exact Finset.mem_map.mpr
      ⟨j, Finset.mem_univ j, (Finset.mem_singleton.mp (support_monomial_subset hj)).symm⟩
  have hnondeg_all : ∀ x : Fin n → ℝ, (∀ r, 0 < x r) → (∀ i, eval x (P i) = 0) →
      ((jacobianMatrix P).map (eval x)).det ≠ 0 :=
    fun _ hx_pos hx_zero => circuitLift_nondeg hn sc hZΦ_simple hx_pos hx_zero
  -- Biject `mvPolyNondegPosZeros P` with `sc.zeroSet` via `circuitLiftSOf` and `circuitLiftXOf`.
  let eZ : mvPolyNondegPosZeros P ≃ sc.zeroSet :=
    { toFun := fun x =>
        ⟨circuitLiftSOf hn sc x.val,
          (circuitLift_sOf_spec hn sc x.property.1 x.property.2.1).mem_zeroSet⟩
      invFun := fun s =>
        have hpt := circuitLift_xOf_spec hn sc s.property
        ⟨circuitLiftXOf hn sc s.val, hpt.pos, hpt.eval_zero,
          hnondeg_all (circuitLiftXOf hn sc s.val) hpt.pos hpt.eval_zero⟩
      left_inv := fun x =>
        Subtype.ext (circuitLift_sOf_spec hn sc x.property.1 x.property.2.1).eq_xOf.symm
      right_inv := fun s => Subtype.ext (by
        have hmj1 := (circuitLift_xOf_spec hn sc s.property).monom_r0_eq
        dsimp only [circuitLiftSOf]
        linarith) }
  have : Finite (mvPolyNondegPosZeros P) := @Finite.of_equiv _ _ hZΦ_fin eZ.symm
  have hZ_ncard : (mvPolyNondegPosZeros P).ncard = n + 1 := by
    rw [Set.ncard_def (mvPolyNondegPosZeros P)]
    rw [Set.ncard_def sc.zeroSet] at hZΦ_ncard
    exact (Nat.card_congr eZ).trans hZΦ_ncard
  exact ⟨P, S, hsupp, hS_card, Set.toFinite _, hZ_ncard, hnondeg_all⟩

end Cslib.ForMathlib.MvPolynomial
