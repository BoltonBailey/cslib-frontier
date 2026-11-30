/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Knuth–Schönhage Half-GCD and Modular Polynomial Inversion over `ZMod p`

Implements the divide-and-conquer Half-GCD recursion (`hgcd`), extended Euclidean algorithm
(`fastExtGCDCore`), and modular polynomial inversion (`fastInvMod`) for univariate polynomials
over prime fields `ZMod p`, proving exact algebraic correctness, unimodularity, degree reduction
below `d / 2`, and matrix entry-degree invariants.

## Scope and Provenance

This module is an **algebraic correctness milestone** for the Half-GCD recursion following
Knuth (1970), Schönhage (1971), and [vonZurGathenGerhard2013], Chapter 11 (fast Euclidean
algorithm). Polynomial division, remainder, and
multiplication use Mathlib's abstract `(ZMod p)[X]` operations without a machine-level
Word-RAM or multi-tape running-time certificate; certifying the `Õ(d * log p)` bit complexity in
a concrete machine model is left as future work.

## Main definitions

- `Cslib.Algorithms.PolynomialArithmetic.PolyMat2`: `2 × 2` polynomial transition matrix
  over a field with determinant and entry-degree invariants.
- `Cslib.Algorithms.PolynomialArithmetic.hgcd`, `fastExtGCDCore`, `fastInvMod`:
  divide-and-conquer Half-GCD, extended GCD, and modular polynomial inversion.

## Main results

- `Cslib.Algorithms.PolynomialArithmetic.hgcd_spec`: unimodularity, degree reduction
  below `d / 2`, and matrix entry-degree bounds.
- `Cslib.Algorithms.PolynomialArithmetic.fastExtGCDCore_spec`: Bézout correctness and GCD
  universality.
- `Cslib.Algorithms.PolynomialArithmetic.fastInvMod_spec`: modular inversion correctness
  for coprime polynomials in `(ZMod p)[X]`.
-/
public section

namespace Cslib.Algorithms.PolynomialArithmetic

open Polynomial

/-! ### `2 × 2` Polynomial Matrices and Shift-Quotient Helpers -/

/-- A `2 × 2` matrix over `F[X]` tracking Euclidean transition steps in Half-GCD. -/
@[ext]
structure PolyMat2 (F : Type*) [Semiring F] where
  /-- Top-left entry. -/
  a : F[X]
  /-- Top-right entry. -/
  b : F[X]
  /-- Bottom-left entry. -/
  c : F[X]
  /-- Bottom-right entry. -/
  d : F[X]

namespace PolyMat2

/-- Identity `2 × 2` polynomial matrix. -/
@[expose] noncomputable def one {F : Type*} [Semiring F] : PolyMat2 F :=
  ⟨1, 0, 0, 1⟩

/-- Product of two `2 × 2` polynomial matrices. -/
@[expose] noncomputable def mul {F : Type*} [Semiring F] (M N : PolyMat2 F) : PolyMat2 F :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

/-- Single Euclidean step matrix `[[0, 1], [1, -q]]`. -/
@[expose] noncomputable def euclidStep {F : Type*} [Ring F] (q : F[X]) : PolyMat2 F :=
  ⟨0, 1, 1, -q⟩

/-- Determinant `a * d - b * c`. -/
@[expose] noncomputable def det {F : Type*} [Ring F] (M : PolyMat2 F) : F[X] :=
  M.a * M.d - M.b * M.c

/-- Matrix-vector action on a pair of polynomials. -/
@[expose] noncomputable def apply {F : Type*} [Semiring F] (M : PolyMat2 F) (u v : F[X]) :
    F[X] × F[X] :=
  (M.a * u + M.b * v, M.c * u + M.d * v)

theorem apply_one {F : Type*} [Semiring F] (u v : F[X]) :
    (one : PolyMat2 F).apply u v = (u, v) := by
  simp [apply, one]

theorem apply_mul {F : Type*} [CommRing F] (M N : PolyMat2 F) (u v : F[X]) :
    (M.mul N).apply u v = M.apply (N.apply u v).1 (N.apply u v).2 := by
  simp only [apply, mul, Prod.mk.injEq]
  constructor <;> ring

theorem apply_euclidStep {F : Type*} [Field F] (u v : F[X]) :
    (euclidStep (u / v)).apply u v = (v, u % v) := by
  simp only [apply, euclidStep, zero_mul, one_mul, zero_add, neg_mul, Prod.mk.injEq, true_and]
  have h := EuclideanDomain.div_add_mod u v
  linear_combination -h

theorem det_one {F : Type*} [Ring F] : (one : PolyMat2 F).det = 1 := by
  simp [det, one]

theorem det_euclidStep {F : Type*} [Ring F] (q : F[X]) :
    (euclidStep q).det = -1 := by
  simp [det, euclidStep]

theorem det_mul {F : Type*} [CommRing F] (M N : PolyMat2 F) :
    (M.mul N).det = M.det * N.det := by
  simp only [det, mul]
  ring

/-- Degree bound on all four entries of `M`: every entry has `natDegree ≤ k`. -/
@[expose] def EntryDegLe {F : Type*} [Semiring F] (M : PolyMat2 F) (k : ℕ) : Prop :=
  M.a.natDegree ≤ k ∧ M.b.natDegree ≤ k ∧ M.c.natDegree ≤ k ∧ M.d.natDegree ≤ k

theorem entryDegLe_one {F : Type*} [Semiring F] (k : ℕ) :
    (one : PolyMat2 F).EntryDegLe k := by
  simp [EntryDegLe, one]

theorem entryDegLe_mono {F : Type*} [Semiring F] {M : PolyMat2 F} {k₁ k₂ : ℕ}
    (h : M.EntryDegLe k₁) (hle : k₁ ≤ k₂) : M.EntryDegLe k₂ :=
  ⟨h.1.trans hle, h.2.1.trans hle, h.2.2.1.trans hle, h.2.2.2.trans hle⟩

theorem entryDegLe_mul {F : Type*} [Semiring F] {M N : PolyMat2 F} {k₁ k₂ : ℕ}
    (hM : M.EntryDegLe k₁) (hN : N.EntryDegLe k₂) :
    (M.mul N).EntryDegLe (k₁ + k₂) := by
  obtain ⟨hma, hmb, hmc, hmd⟩ := hM
  obtain ⟨hna, hnb, hnc, hnd⟩ := hN
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
    · exact Polynomial.natDegree_mul_le.trans (by omega)

theorem entryDegLe_euclidStep_mul {F : Type*} [Ring F] {M : PolyMat2 F} {q : F[X]} {k dq : ℕ}
    (hM : M.EntryDegLe k) (hq : q.natDegree ≤ dq) :
    ((euclidStep q).mul M).EntryDegLe (k + dq) := by
  obtain ⟨hma, hmb, hmc, hmd⟩ := hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [mul, euclidStep] using hmc.trans (Nat.le_add_right k dq)
  · simpa [mul, euclidStep] using hmd.trans (Nat.le_add_right k dq)
  · simp only [mul, euclidStep, one_mul, neg_mul]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact hma.trans (Nat.le_add_right k dq)
    · rw [Polynomial.natDegree_neg]
      exact Polynomial.natDegree_mul_le.trans (by omega)
  · simp only [mul, euclidStep, one_mul, neg_mul]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact hmb.trans (Nat.le_add_right k dq)
    · rw [Polynomial.natDegree_neg]
      exact Polynomial.natDegree_mul_le.trans (by omega)

/-- Every common divisor of `(u, v)` divides `(M.apply u v)`, and when `det M = ±1`, conversely. -/
theorem dvd_iff_of_det_eq_pm_one {F : Type*} [CommRing F] {M : PolyMat2 F}
    (hdet : M.det = 1 ∨ M.det = -1) (u v g : F[X]) :
    (g ∣ u ∧ g ∣ v) ↔ (g ∣ (M.apply u v).1 ∧ g ∣ (M.apply u v).2) := by
  constructor
  · rintro ⟨hu, hv⟩
    exact ⟨dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _),
      dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)⟩
  · rintro ⟨h1, h2⟩
    have hu_eq : M.det * u = M.d * (M.apply u v).1 - M.b * (M.apply u v).2 := by
      simp only [det, apply]; ring
    have hv_eq : M.det * v = M.a * (M.apply u v).2 - M.c * (M.apply u v).1 := by
      simp only [det, apply]; ring
    have hdu : g ∣ M.det * u :=
      hu_eq ▸ dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    have hdv : g ∣ M.det * v :=
      hv_eq ▸ dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
    rcases hdet with hd1 | hd1
    · rw [hd1, one_mul] at hdu hdv; exact ⟨hdu, hdv⟩
    · rw [hd1, neg_one_mul, dvd_neg] at hdu hdv; exact ⟨hdu, hdv⟩

end PolyMat2

/-! ### Polynomial Truncation by `X^m` -/

private theorem div_X_pow_add_mod {F : Type*} [Field F] (f : F[X]) (m : ℕ) :
    f = (f / X ^ m) * X ^ m + (f % X ^ m) := by
  have h := EuclideanDomain.div_add_mod f (X ^ m)
  rw [mul_comm] at h
  exact h.symm

private theorem mod_X_pow_deg_lt {F : Type*} [Field F] (f : F[X]) {m : ℕ}
    (hmod : f % X ^ m ≠ 0) : (f % X ^ m).natDegree < m := by
  have hlt := Polynomial.degree_mod_lt f (pow_ne_zero m (Polynomial.X_ne_zero : (X : F[X]) ≠ 0))
  rw [Polynomial.degree_eq_natDegree hmod, Polynomial.degree_X_pow] at hlt
  exact WithBot.coe_lt_coe.mp hlt

private theorem div_X_pow_ne_zero {F : Type*} [Field F] {f : F[X]} {m : ℕ}
    (hf : f ≠ 0) (hm : m ≤ f.natDegree) : f / X ^ m ≠ 0 := by
  intro h0
  have h := div_X_pow_add_mod f m
  rw [h0, zero_mul, zero_add] at h
  have hmod_ne : f % X ^ m ≠ 0 := by rwa [← h]
  have hlt := mod_X_pow_deg_lt f hmod_ne
  rw [← h] at hlt
  omega

private theorem natDegree_div_X_pow {F : Type*} [Field F] {f : F[X]} {m : ℕ}
    (hf : f ≠ 0) (hm : m ≤ f.natDegree) :
    (f / X ^ m).natDegree = f.natDegree - m := by
  have hq_ne : f / X ^ m ≠ 0 := div_X_pow_ne_zero hf hm
  have h := div_X_pow_add_mod f m
  have hdeg_mul : ((f / X ^ m) * X ^ m).natDegree = (f / X ^ m).natDegree + m :=
    Polynomial.natDegree_mul_X_pow m hq_ne
  by_cases hmod0 : f % X ^ m = 0
  · rw [hmod0, add_zero] at h
    have hdeg_f : f.natDegree = ((f / X ^ m) * X ^ m).natDegree := congrArg Polynomial.natDegree h
    rw [hdeg_mul] at hdeg_f
    omega
  · have hmod_lt : (f % X ^ m).natDegree < m := mod_X_pow_deg_lt f hmod0
    have hdeg_f : f.natDegree = ((f / X ^ m) * X ^ m).natDegree := by
      conv_lhs => rw [h]
      exact Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
    rw [hdeg_f, hdeg_mul]
    omega

private theorem natDegree_div_X_pow_le {F : Type*} [Field F] (f : F[X]) (m : ℕ) :
    (f / X ^ m).natDegree ≤ f.natDegree - m := by
  by_cases hf : f = 0
  · simp [hf]
  · by_cases hm : m ≤ f.natDegree
    · exact (natDegree_div_X_pow hf hm).le
    · have hq0 : f / X ^ m = 0 := by
        by_contra hq_ne
        have h := div_X_pow_add_mod f m
        have hdeg_mul : ((f / X ^ m) * X ^ m).natDegree = (f / X ^ m).natDegree + m :=
          Polynomial.natDegree_mul_X_pow m hq_ne
        by_cases hmod0 : f % X ^ m = 0
        · rw [hmod0, add_zero] at h
          have hdeg_f : f.natDegree = ((f / X ^ m) * X ^ m).natDegree :=
            congrArg Polynomial.natDegree h
          omega
        · have hmod_lt : (f % X ^ m).natDegree < m := mod_X_pow_deg_lt f hmod0
          have hdeg_f : f.natDegree = ((f / X ^ m) * X ^ m).natDegree := by
            conv_lhs => rw [h]
            exact Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
          omega
      simp [hq0]

private theorem apply_shift_deg {F : Type*} [Field F] {M : PolyMat2 F} {r₀ r₁ : F[X]} {m k : ℕ}
    (hm : 0 < m)
    (hM : M.EntryDegLe k)
    (ha' : (M.apply (r₀ / X ^ m) (r₁ / X ^ m)).1 ≠ 0)
    (hk : k ≤ (M.apply (r₀ / X ^ m) (r₁ / X ^ m)).1.natDegree) :
    let b := M.apply r₀ r₁
    let a := M.apply (r₀ / X ^ m) (r₁ / X ^ m)
    b.1 ≠ 0 ∧
    b.1.natDegree = a.1.natDegree + m ∧
    (a.2 = 0 → b.2 = 0 ∨ b.2.natDegree < k + m) ∧
    (a.2 ≠ 0 → b.2 = 0 ∨ b.2.natDegree < max (a.2.natDegree + 1) k + m) := by
  dsimp only
  set a0 := r₀ / X ^ m
  set a1 := r₁ / X ^ m
  set u0 := r₀ % X ^ m
  set u1 := r₁ % X ^ m
  have hr0 : r₀ = a0 * X ^ m + u0 := div_X_pow_add_mod r₀ m
  have hr1 : r₁ = a1 * X ^ m + u1 := div_X_pow_add_mod r₁ m
  have hu0_lt : u0 = 0 ∨ u0.natDegree < m := by
    by_cases h : u0 = 0
    · exact Or.inl h
    · exact Or.inr (mod_X_pow_deg_lt r₀ h)
  have hu1_lt : u1 = 0 ∨ u1.natDegree < m := by
    by_cases h : u1 = 0
    · exact Or.inl h
    · exact Or.inr (mod_X_pow_deg_lt r₁ h)
  have hmul_lt : ∀ (P Q : F[X]), P.natDegree ≤ k → (Q = 0 ∨ Q.natDegree < m) →
      P * Q = 0 ∨ (P * Q).natDegree < k + m := by
    intro P Q hP hQ
    rcases hQ with rfl | hQlt
    · left; simp
    · by_cases hP0 : P = 0
      · left; simp [hP0]
      · right
        exact Polynomial.natDegree_mul_le.trans_lt (by omega)
  have herr_lt : ∀ (P₁ P₂ : F[X]), P₁.natDegree ≤ k → P₂.natDegree ≤ k →
      P₁ * u0 + P₂ * u1 = 0 ∨ (P₁ * u0 + P₂ * u1).natDegree < k + m := by
    intro P₁ P₂ h1 h2
    by_cases h0 : P₁ * u0 + P₂ * u1 = 0
    · exact Or.inl h0
    · right
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rcases hmul_lt P₁ u0 h1 hu0_lt with heq | hlt
        · rw [heq, Polynomial.natDegree_zero]; omega
        · exact hlt
      · rcases hmul_lt P₂ u1 h2 hu1_lt with heq | hlt
        · rw [heq, Polynomial.natDegree_zero]; omega
        · exact hlt
  have hb1_eq : (M.apply r₀ r₁).1 = (M.apply a0 a1).1 * X ^ m + (M.a * u0 + M.b * u1) := by
    simp only [PolyMat2.apply]; rw [hr0, hr1]; ring
  have hb2_eq : (M.apply r₀ r₁).2 = (M.apply a0 a1).2 * X ^ m + (M.c * u0 + M.d * u1) := by
    simp only [PolyMat2.apply]; rw [hr0, hr1]; ring
  have hlead_deg : ((M.apply a0 a1).1 * X ^ m).natDegree = (M.apply a0 a1).1.natDegree + m :=
    Polynomial.natDegree_mul_X_pow m ha'
  have hb1_deg_ne : (M.apply r₀ r₁).1 ≠ 0 ∧
      (M.apply r₀ r₁).1.natDegree = (M.apply a0 a1).1.natDegree + m := by
    rcases herr_lt M.a M.b hM.1 hM.2.1 with herr0 | herr_deg
    · rw [hb1_eq, herr0, add_zero]
      exact ⟨mul_ne_zero ha' (pow_ne_zero m Polynomial.X_ne_zero), hlead_deg⟩
    · have hlt : (M.a * u0 + M.b * u1).natDegree < ((M.apply a0 a1).1 * X ^ m).natDegree := by
        omega
      have hdeg : (M.apply r₀ r₁).1.natDegree = (M.apply a0 a1).1.natDegree + m := by
        rw [hb1_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hlead_deg]
      have hne : (M.apply r₀ r₁).1 ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hdeg
        omega
      exact ⟨hne, hdeg⟩
  refine ⟨hb1_deg_ne.1, hb1_deg_ne.2, ?_, ?_⟩
  · intro ha2
    rw [hb2_eq, ha2, zero_mul, zero_add]
    exact herr_lt M.c M.d hM.2.2.1 hM.2.2.2
  · intro ha2
    by_cases hb20 : (M.apply r₀ r₁).2 = 0
    · exact Or.inl hb20
    · right
      rw [hb2_eq]
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [Polynomial.natDegree_mul_X_pow m ha2]
        have : (M.apply a0 a1).2.natDegree + 1 ≤
            max ((M.apply a0 a1).2.natDegree + 1) k := le_max_left _ _
        omega
      · rcases herr_lt M.c M.d hM.2.2.1 hM.2.2.2 with herr0 | herr_deg
        · rw [herr0, Polynomial.natDegree_zero]; omega
        · have : k ≤ max ((M.apply a0 a1).2.natDegree + 1) k := le_max_right _ _
          omega

/-! ### Knuth–Schönhage Half-GCD (`hgcd`) and Fast Extended GCD (`fastExtGCD`) -/

/-- Recursive Knuth–Schönhage Half-GCD over `ZMod p` (with prime `p`). Given `r₀, r₁` with
`r₁.natDegree < r₀.natDegree` (and `r₀ ≠ 0`), computes a unimodular transition matrix `R` reducing
`(r₀, r₁)` to `(b₀, b₁)` with `b₀.natDegree ≥ (r₀.natDegree + 1) / 2` and
`b₁ = 0 ∨ b₁.natDegree < (r₀.natDegree + 1) / 2`. -/
noncomputable def hgcd {p : ℕ} [Fact p.Prime] (r₀ r₁ : (ZMod p)[X]) : PolyMat2 (ZMod p) :=
  let d := r₀.natDegree
  let m := (d + 1) / 2
  if hbase : d ≤ 1 ∨ r₁ = 0 ∨ r₁.natDegree < m then
    PolyMat2.one
  else
    let a₀ : (ZMod p)[X] := r₀ / X ^ m
    let a₁ : (ZMod p)[X] := r₁ / X ^ m
    have hwf1 : a₀.natDegree < d := by
      have hm_pos : 0 < m := by omega
      have ha₀_le : a₀.natDegree ≤ d - m := natDegree_div_X_pow_le r₀ m
      omega
    let R := hgcd a₀ a₁
    let (b₀, b₁) := R.apply r₀ r₁
    if b₁ = 0 ∨ b₁.natDegree < m then
      R
    else
      let q := b₀ / b₁
      let b₂ := b₀ % b₁
      let R₁ := (PolyMat2.euclidStep q).mul R
      if b₂ = 0 ∨ b₂.natDegree < m then
        R₁
      else if hguard : b₁.natDegree < m + (d - m + 1) / 2 then
        let l := 2 * m - b₁.natDegree
        let c₀ : (ZMod p)[X] := b₁ / X ^ l
        let c₁' : (ZMod p)[X] := b₂ / X ^ l
        have hwf2 : c₀.natDegree < d := by
          have hc₀_le : c₀.natDegree ≤ b₁.natDegree - l := natDegree_div_X_pow_le b₁ l
          omega
        let S := hgcd c₀ c₁'
        S.mul R₁
      else
        R₁
termination_by r₀.natDegree

/-- Algebraic correctness and entry-degree bound for `hgcd`. -/
theorem hgcd_spec {p : ℕ} [Fact p.Prime] :
    ∀ (r₀ r₁ : (ZMod p)[X]),
      r₀ ≠ 0 → (r₁ = 0 ∨ r₁.natDegree < r₀.natDegree) →
      let R := hgcd r₀ r₁
      let (b₀, b₁) := R.apply r₀ r₁
      let m := (r₀.natDegree + 1) / 2
      (R.det = 1 ∨ R.det = -1) ∧
      b₀ ≠ 0 ∧
      m ≤ b₀.natDegree ∧
      b₀.natDegree ≤ r₀.natDegree ∧
      (b₁ = 0 ∨ b₁.natDegree < m) ∧
      R.EntryDegLe (r₀.natDegree - b₀.natDegree) := by
  intro r₀
  induction hdeg : r₀.natDegree using Nat.strong_induction_on generalizing r₀ with
  | ind d ih =>
    intro r₁ hr₀ hr₁
    subst hdeg
    rw [hgcd]
    dsimp only
    set m := (r₀.natDegree + 1) / 2
    by_cases hbase : r₀.natDegree ≤ 1 ∨ r₁ = 0 ∨ r₁.natDegree < m
    · simp only [hbase, ↓reduceDIte, PolyMat2.apply_one]
      refine ⟨Or.inl PolyMat2.det_one, hr₀, by omega, le_rfl, ?_,
        PolyMat2.entryDegLe_one _⟩
      rcases hbase with hd1 | rfl | hlt
      · rcases hr₁ with rfl | hlt1
        · exact Or.inl rfl
        · right; omega
      · exact Or.inl rfl
      · exact Or.inr hlt
    · simp only [hbase, ↓reduceDIte]
      push Not at hbase
      obtain ⟨hd2, hr₁0, hr₁_ge⟩ := hbase
      have hr₁_lt : r₁.natDegree < r₀.natDegree := hr₁.resolve_left hr₁0
      have hm_pos : 0 < m := by omega
      set a₀ := r₀ / X ^ m
      set a₁ := r₁ / X ^ m
      have ha₀_ne : a₀ ≠ 0 := div_X_pow_ne_zero hr₀ (by omega)
      have ha₀_deg : a₀.natDegree = r₀.natDegree - m := natDegree_div_X_pow hr₀ (by omega)
      have ha₁_ne : a₁ ≠ 0 := div_X_pow_ne_zero hr₁0 hr₁_ge
      have ha₁_deg : a₁.natDegree = r₁.natDegree - m := natDegree_div_X_pow hr₁0 hr₁_ge
      have ha₀_half : a₀.natDegree = r₀.natDegree / 2 := by omega
      have ha₀_lt : a₀.natDegree < r₀.natDegree := by omega
      have hih1 := ih a₀.natDegree ha₀_lt a₀ rfl a₁ ha₀_ne (Or.inr (by omega))
      set R := hgcd a₀ a₁
      dsimp only at hih1 ⊢
      obtain ⟨hRdet, ha'ne, ha'ge, ha'le, ha''lt, hRdeg⟩ := hih1
      set m₁ := (a₀.natDegree + 1) / 2
      have hk_le : a₀.natDegree - (R.apply a₀ a₁).1.natDegree ≤ (R.apply a₀ a₁).1.natDegree := by
        omega
      have hshift1 := apply_shift_deg (M := R) (r₀ := r₀) (r₁ := r₁) hm_pos hRdeg ha'ne hk_le
      dsimp only at hshift1
      set b₀ := (R.apply r₀ r₁).1
      set b₁ := (R.apply r₀ r₁).2
      change b₀ ≠ 0 ∧ b₀.natDegree = (R.apply a₀ a₁).1.natDegree + m ∧
        ((R.apply a₀ a₁).2 = 0 → b₁ = 0 ∨ b₁.natDegree <
          (a₀.natDegree - (R.apply a₀ a₁).1.natDegree) + m) ∧
        ((R.apply a₀ a₁).2 ≠ 0 → b₁ = 0 ∨ b₁.natDegree <
          max ((R.apply a₀ a₁).2.natDegree + 1)
            (a₀.natDegree - (R.apply a₀ a₁).1.natDegree) + m) at hshift1
      obtain ⟨hb₀_ne, hb₀_deg, hb₁_lt_zero, hb₁_lt_nz⟩ := hshift1
      have hb₁_lt_m1 : b₁ = 0 ∨ b₁.natDegree < m₁ + m := by
        rcases ha''lt with ha''0 | ha''_deg
        · rcases hb₁_lt_zero ha''0 with h0 | hlt
          · exact Or.inl h0
          · exact Or.inr (by omega)
        · by_cases h0 : (R.apply a₀ a₁).2 = 0
          · rcases hb₁_lt_zero h0 with hb0 | hlt
            · exact Or.inl hb0
            · exact Or.inr (by omega)
          · rcases hb₁_lt_nz h0 with hb0 | hlt
            · exact Or.inl hb0
            · exact Or.inr (by omega)
      have hRdeg_r₀ : R.EntryDegLe (r₀.natDegree - b₀.natDegree) := by
        have : a₀.natDegree - (R.apply a₀ a₁).1.natDegree = r₀.natDegree - b₀.natDegree := by omega
        rwa [← this]
      by_cases hb1 : b₁ = 0 ∨ b₁.natDegree < m
      · have hb1_cond : (b₁ = 0 ∨ b₁.natDegree < m) = True := eq_true hb1
        simp only [hb1_cond, ↓reduceIte]
        have hb₀_ge_m : m ≤ b₀.natDegree := by omega
        have hb₀_le_d : b₀.natDegree ≤ r₀.natDegree := by omega
        exact ⟨hRdet, hb₀_ne, hb₀_ge_m, hb₀_le_d, hb1, hRdeg_r₀⟩
      · simp only [hb1, ↓reduceIte]
        push Not at hb1
        obtain ⟨hb₁_ne, hb₁_ge⟩ := hb1
        have hb₁_lt_m1' : b₁.natDegree < m₁ + m := hb₁_lt_m1.resolve_left hb₁_ne
        have hb₁_lt_b₀ : b₁.natDegree < b₀.natDegree := by omega
        set q := b₀ / b₁
        set b₂ := b₀ % b₁
        set R₁ := (PolyMat2.euclidStep q).mul R
        have hR₁_apply : R₁.apply r₀ r₁ = (b₁, b₂) := by
          rw [PolyMat2.apply_mul]
          exact PolyMat2.apply_euclidStep b₀ b₁
        have hR₁_det : R₁.det = 1 ∨ R₁.det = -1 := by
          rw [PolyMat2.det_mul, PolyMat2.det_euclidStep]
          rcases hRdet with h | h <;> simp [h]
        have hb₂_lt : b₂ = 0 ∨ b₂.natDegree < b₁.natDegree := by
          by_cases h0 : b₂ = 0
          · exact Or.inl h0
          · right
            have hlt := Polynomial.degree_mod_lt b₀ hb₁_ne
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hb₁_ne] at hlt
            exact WithBot.coe_lt_coe.mp hlt
        have hq_deg : q.natDegree ≤ b₀.natDegree - b₁.natDegree := by
          by_cases hq0 : q = 0
          · simp [hq0]
          · have hdiv : b₁ * q + b₂ = b₀ := EuclideanDomain.div_add_mod b₀ b₁
            have hmul_deg : (b₁ * q).natDegree = b₁.natDegree + q.natDegree :=
              Polynomial.natDegree_mul hb₁_ne hq0
            have hb0_deg' : b₀.natDegree = (b₁ * q).natDegree := by
              rw [← hdiv]
              rcases hb₂_lt with hb20 | hb2lt
              · rw [hb20, add_zero]
              · exact Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
            omega
        have hR₁_deg : R₁.EntryDegLe (r₀.natDegree - b₁.natDegree) := by
          have hstep := PolyMat2.entryDegLe_euclidStep_mul hRdeg_r₀ hq_deg
          exact PolyMat2.entryDegLe_mono hstep (by omega)
        by_cases hb2 : b₂ = 0 ∨ b₂.natDegree < m
        · have hb2_cond : (b₂ = 0 ∨ b₂.natDegree < m) = True := eq_true hb2
          simp only [hb2_cond, ↓reduceIte, hR₁_apply]
          exact ⟨hR₁_det, hb₁_ne, hb₁_ge, by omega, trivial, hR₁_deg⟩
        · simp only [hb2, ↓reduceIte]
          push Not at hb2
          obtain ⟨hb₂_ne, hb₂_ge⟩ := hb2
          have hguard : b₁.natDegree < m + (r₀.natDegree - m + 1) / 2 := by omega
          simp only [hguard, ↓reduceDIte]
          set l := 2 * m - b₁.natDegree
          have hl_pos : 0 < l := by omega
          have hl_le_b₂ : l ≤ b₂.natDegree := by omega
          have hl_le_b₁ : l ≤ b₁.natDegree := by omega
          set c₀ := b₁ / X ^ l
          set c₁' := b₂ / X ^ l
          have hc₀_ne : c₀ ≠ 0 := div_X_pow_ne_zero hb₁_ne hl_le_b₁
          have hc₀_deg : c₀.natDegree = b₁.natDegree - l := natDegree_div_X_pow hb₁_ne hl_le_b₁
          have hc₁'_ne : c₁' ≠ 0 := div_X_pow_ne_zero hb₂_ne hl_le_b₂
          have hc₁'_deg : c₁'.natDegree = b₂.natDegree - l := natDegree_div_X_pow hb₂_ne hl_le_b₂
          have hb₂_lt_b₁ : b₂.natDegree < b₁.natDegree := hb₂_lt.resolve_left hb₂_ne
          have hc₀_le_half : c₀.natDegree ≤ r₀.natDegree / 2 := by omega
          have hc₀_lt : c₀.natDegree < r₀.natDegree := by omega
          have hih2 := ih c₀.natDegree hc₀_lt c₀ rfl c₁' hc₀_ne (Or.inr (by omega))
          set S := hgcd c₀ c₁'
          dsimp only at hih2 ⊢
          obtain ⟨hSdet, hc'ne, hc'ge, hc'le, hc''lt, hSdeg⟩ := hih2
          have hm2 : (c₀.natDegree + 1) / 2 = b₁.natDegree - m := by omega
          have hk2 : c₀.natDegree - (S.apply c₀ c₁').1.natDegree ≤
            (S.apply c₀ c₁').1.natDegree := by
            omega
          have hshift2 := apply_shift_deg (M := S) (r₀ := b₁) (r₁ := b₂) hl_pos hSdeg hc'ne hk2
          dsimp only at hshift2
          change (S.apply b₁ b₂).1 ≠ 0 ∧
            (S.apply b₁ b₂).1.natDegree = (S.apply c₀ c₁').1.natDegree + l ∧
            ((S.apply c₀ c₁').2 = 0 → (S.apply b₁ b₂).2 = 0 ∨ (S.apply b₁ b₂).2.natDegree <
              (c₀.natDegree - (S.apply c₀ c₁').1.natDegree) + l) ∧
            ((S.apply c₀ c₁').2 ≠ 0 → (S.apply b₁ b₂).2 = 0 ∨ (S.apply b₁ b₂).2.natDegree <
              max ((S.apply c₀ c₁').2.natDegree + 1)
                (c₀.natDegree - (S.apply c₀ c₁').1.natDegree) + l) at hshift2
          obtain ⟨hd₀_ne, hd₀_deg, hd₁_lt_zero, hd₁_lt_nz⟩ := hshift2
          have hfinal_apply : (S.mul R₁).apply r₀ r₁ = S.apply b₁ b₂ := by
            rw [PolyMat2.apply_mul, hR₁_apply]
          rw [hfinal_apply]
          have hfinal_det : (S.mul R₁).det = 1 ∨ (S.mul R₁).det = -1 := by
            rw [PolyMat2.det_mul]
            rcases hSdet with hs | hs <;> rcases hR₁_det with hr | hr <;> simp [hs, hr]
          have hd₁_lt_m : (S.apply b₁ b₂).2 = 0 ∨ (S.apply b₁ b₂).2.natDegree < m := by
            rcases hc''lt with hc''0 | hc''_deg
            · rcases hd₁_lt_zero hc''0 with h0 | hlt
              · exact Or.inl h0
              · exact Or.inr (by omega)
            · by_cases h0 : (S.apply c₀ c₁').2 = 0
              · rcases hd₁_lt_zero h0 with hb0 | hlt
                · exact Or.inl hb0
                · exact Or.inr (by omega)
              · rcases hd₁_lt_nz h0 with hb0 | hlt
                · exact Or.inl hb0
                · exact Or.inr (by omega)
          have hSdeg_b₁ : S.EntryDegLe (b₁.natDegree - (S.apply b₁ b₂).1.natDegree) := by
            have : c₀.natDegree - (S.apply c₀ c₁').1.natDegree =
                b₁.natDegree - (S.apply b₁ b₂).1.natDegree := by omega
            rwa [← this]
          have hfinal_deg : (S.mul R₁).EntryDegLe (r₀.natDegree - (S.apply b₁ b₂).1.natDegree) := by
            have hcomp := PolyMat2.entryDegLe_mul hSdeg_b₁ hR₁_deg
            exact PolyMat2.entryDegLe_mono hcomp (by omega)
          exact ⟨hfinal_det, hd₀_ne, by omega, by omega, hd₁_lt_m, hfinal_deg⟩

/-- Extended Euclidean algorithm using `hgcd`, returning `(g, u, v)` with
`u * r₀ + v * r₁ = g`, `g ∣ r₀`, and `g ∣ r₁`. -/
noncomputable def fastExtGCDCore {p : ℕ} [Fact p.Prime] (r₀ r₁ : (ZMod p)[X]) :
    (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] :=
  if r₁ = 0 then
    (r₀, 1, 0)
  else if r₀.natDegree ≤ r₁.natDegree then
    (r₀, 1, 0)
  else if r₀.natDegree ≤ 1 then
    (r₁, 0, 1)
  else
    let R := hgcd r₀ r₁
    let (b₀, b₁) := R.apply r₀ r₁
    if b₁ = 0 then
      (b₀, R.a, R.b)
    else
      let q := b₀ / b₁
      let b₂ := b₀ % b₁
      let R₁ := (PolyMat2.euclidStep q).mul R
      if b₂ = 0 then
        (b₁, R₁.a, R₁.b)
      else if b₁.natDegree < r₀.natDegree then
        let (g, u', v') := fastExtGCDCore b₁ b₂
        (g, u' * R₁.a + v' * R₁.c, u' * R₁.b + v' * R₁.d)
      else
        (b₁, R₁.a, R₁.b)
termination_by r₀.natDegree

/-- Correctness specification of `fastExtGCDCore` for `r₁.natDegree < r₀.natDegree`. -/
theorem fastExtGCDCore_spec {p : ℕ} [Fact p.Prime] :
    ∀ (r₀ r₁ : (ZMod p)[X]),
      r₀ ≠ 0 → (r₁ = 0 ∨ r₁.natDegree < r₀.natDegree) →
      let (g, u, v) := fastExtGCDCore r₀ r₁
      u * r₀ + v * r₁ = g ∧
      g ≠ 0 ∧
      g ∣ r₀ ∧
      g ∣ r₁ ∧
      (∀ d : (ZMod p)[X], d ∣ r₀ → d ∣ r₁ → d ∣ g) := by
  intro r₀
  induction hdeg : r₀.natDegree using Nat.strong_induction_on generalizing r₀ with
  | ind d ih =>
    intro r₁ hr₀ hr₁
    subst hdeg
    rw [fastExtGCDCore]
    by_cases h1 : r₁ = 0
    · simp only [h1, ↓reduceIte]
      exact ⟨by ring, hr₀, dvd_refl r₀, dvd_zero r₀, fun _ h _ ↦ h⟩
    · simp only [h1, ↓reduceIte]
      have hr₁_lt : r₁.natDegree < r₀.natDegree := hr₁.resolve_left h1
      have hnot_ge : ¬(r₀.natDegree ≤ r₁.natDegree) := by omega
      simp only [hnot_ge, ↓reduceIte]
      by_cases hdeg1 : r₀.natDegree ≤ 1
      · simp only [hdeg1, ↓reduceIte]
        have hr₀_1 : r₀.natDegree = 1 := by omega
        have hr₁_0 : r₁.natDegree = 0 := by omega
        have hr₂_zero : r₀ % r₁ = 0 := by
          by_contra hne
          have hlt := Polynomial.degree_mod_lt r₀ h1
          rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree h1, hr₁_0] at hlt
          exact not_lt_of_ge (Nat.zero_le _) (WithBot.coe_lt_coe.mp hlt)
        have hdvd : r₁ ∣ r₀ := by
          have hdiv := EuclideanDomain.div_add_mod r₀ r₁
          rw [hr₂_zero, add_zero] at hdiv
          exact ⟨r₀ / r₁, hdiv.symm⟩
        exact ⟨by ring, h1, hdvd, dvd_refl r₁, fun _ _ h ↦ h⟩
      · simp only [hdeg1, ↓reduceIte]
        have hd2 : 2 ≤ r₀.natDegree := by omega
        have hhgcd := hgcd_spec r₀ r₁ hr₀ (Or.inr hr₁_lt)
        set R := hgcd r₀ r₁
        dsimp only at hhgcd ⊢
        obtain ⟨hRdet, hb₀_ne, hb₀_ge, hb₀_le, hb₁_lt_m, _⟩ := hhgcd
        set b₀ := (R.apply r₀ r₁).1
        set b₁ := (R.apply r₀ r₁).2
        by_cases hb1 : b₁ = 0
        · simp only [hb1, ↓reduceIte]
          have hdvd_both : b₀ ∣ r₀ ∧ b₀ ∣ r₁ :=
            (PolyMat2.dvd_iff_of_det_eq_pm_one hRdet r₀ r₁ b₀).mpr
              ⟨dvd_refl b₀, by rw [show (R.apply r₀ r₁).2 = b₁ from rfl, hb1]; exact dvd_zero b₀⟩
          refine ⟨rfl, hb₀_ne, hdvd_both.1, hdvd_both.2, ?_⟩
          intro g hg0 hg1
          exact ((PolyMat2.dvd_iff_of_det_eq_pm_one hRdet r₀ r₁ g).mp ⟨hg0, hg1⟩).1
        · simp only [hb1, ↓reduceIte]
          have hb₁_deg_lt : b₁.natDegree < (r₀.natDegree + 1) / 2 := hb₁_lt_m.resolve_left hb1
          set q := b₀ / b₁
          set b₂ := b₀ % b₁
          set R₁ := (PolyMat2.euclidStep q).mul R
          have hR₁_apply : R₁.apply r₀ r₁ = (b₁, b₂) := by
            rw [PolyMat2.apply_mul]; exact PolyMat2.apply_euclidStep b₀ b₁
          have hR₁_det : R₁.det = 1 ∨ R₁.det = -1 := by
            rw [PolyMat2.det_mul, PolyMat2.det_euclidStep]
            rcases hRdet with h | h <;> simp [h]
          by_cases hb2 : b₂ = 0
          · simp only [hb2, ↓reduceIte]
            have hbez : R₁.a * r₀ + R₁.b * r₁ = b₁ := congrArg Prod.fst hR₁_apply
            have hdvd_both : b₁ ∣ r₀ ∧ b₁ ∣ r₁ :=
              (PolyMat2.dvd_iff_of_det_eq_pm_one hR₁_det r₀ r₁ b₁).mpr
                (by rw [hR₁_apply, hb2]; exact ⟨dvd_refl b₁, dvd_zero b₁⟩)
            refine ⟨hbez, hb1, hdvd_both.1, hdvd_both.2, ?_⟩
            intro g hg0 hg1
            have := ((PolyMat2.dvd_iff_of_det_eq_pm_one hR₁_det r₀ r₁ g).mp ⟨hg0, hg1⟩).1
            rwa [hR₁_apply] at this
          · simp only [hb2, ↓reduceIte]
            have hdrop : b₁.natDegree < r₀.natDegree := by omega
            simp only [hdrop, ↓reduceIte]
            have hb₂_lt : b₂.natDegree < b₁.natDegree := by
              have hlt := Polynomial.degree_mod_lt b₀ hb1
              rw [Polynomial.degree_eq_natDegree hb2, Polynomial.degree_eq_natDegree hb1] at hlt
              exact WithBot.coe_lt_coe.mp hlt
            have hih := ih b₁.natDegree hdrop b₁ rfl b₂ hb1 (Or.inr hb₂_lt)
            rcases hrec : fastExtGCDCore b₁ b₂ with ⟨g, u', v'⟩
            rw [hrec] at hih
            dsimp only at hih ⊢
            obtain ⟨hbez', hg_ne, hg_b1, hg_b2, hg_univ⟩ := hih
            have hbez : (u' * R₁.a + v' * R₁.c) * r₀ + (u' * R₁.b + v' * R₁.d) * r₁ = g := by
              have ha : R₁.a * r₀ + R₁.b * r₁ = b₁ := congrArg Prod.fst hR₁_apply
              have hc : R₁.c * r₀ + R₁.d * r₁ = b₂ := congrArg Prod.snd hR₁_apply
              calc
                (u' * R₁.a + v' * R₁.c) * r₀ + (u' * R₁.b + v' * R₁.d) * r₁
                    = u' * (R₁.a * r₀ + R₁.b * r₁) + v' * (R₁.c * r₀ + R₁.d * r₁) := by ring
                _ = u' * b₁ + v' * b₂ := by rw [ha, hc]
                _ = g := hbez'
            have hdvd_both : g ∣ r₀ ∧ g ∣ r₁ :=
              (PolyMat2.dvd_iff_of_det_eq_pm_one hR₁_det r₀ r₁ g).mpr
                (by rw [hR₁_apply]; exact ⟨hg_b1, hg_b2⟩)
            refine ⟨hbez, hg_ne, hdvd_both.1, hdvd_both.2, ?_⟩
            intro k hk0 hk1
            have hkb := (PolyMat2.dvd_iff_of_det_eq_pm_one hR₁_det r₀ r₁ k).mp ⟨hk0, hk1⟩
            rw [hR₁_apply] at hkb
            exact hg_univ k hkb.1 hkb.2

/-- Modular polynomial inverse in `(ZMod p)[X]` modulo `M` via `fastExtGCDCore`:
returns `some U` with `(U * G) % M = 1 % M` when `gcd(G, M)` is a nonzero constant, and `none`
otherwise. -/
noncomputable def fastInvMod {p : ℕ} [Fact p.Prime] (G M : (ZMod p)[X]) : Option (ZMod p)[X] :=
  if M = 0 then
    none
  else
    let G' := G % M
    let (g, _, v) := fastExtGCDCore M G'
    if g.natDegree = 0 ∧ g ≠ 0 then
      some ((C g.leadingCoeff⁻¹ * v) % M)
    else
      none

/-- Specification of `fastInvMod`: whenever `M ≠ 0` and `IsCoprime G M`, `fastInvMod G M`
returns `some U` satisfying `(U * G) % M = 1 % M`, and any returned `some U` satisfies
`(U * G) % M = 1 % M`. -/
theorem fastInvMod_spec {p : ℕ} [Fact p.Prime] {G M : (ZMod p)[X]}
    (hM : M ≠ 0) :
    let res := fastInvMod G M
    (IsCoprime G M → ∃ U : (ZMod p)[X], res = some U ∧ (U * G) % M = 1 % M) ∧
    (∀ U : (ZMod p)[X], res = some U → (U * G) % M = 1 % M) := by
  dsimp only
  unfold fastInvMod
  simp only [hM, ↓reduceIte]
  set G' := G % M
  have hG'_lt : G' = 0 ∨ G'.natDegree < M.natDegree := by
    by_cases h0 : G' = 0
    · exact Or.inl h0
    · right
      have hlt := Polynomial.degree_mod_lt G hM
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hM] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hspec := fastExtGCDCore_spec M G' hM hG'_lt
  rcases hgcd_eq : fastExtGCDCore M G' with ⟨g, u, v⟩
  rw [hgcd_eq] at hspec
  dsimp only at hspec ⊢
  obtain ⟨hbez, hg_ne, hg_M, hg_G', hg_univ⟩ := hspec
  have hinv_eq : g.natDegree = 0 → g ≠ 0 →
      (((C g.leadingCoeff⁻¹ * v) % M) * G) % M = 1 % M := by
    intro hg0 hgn
    have hg_eq : g = C g.leadingCoeff := by
      simpa [Polynomial.leadingCoeff, hg0] using Polynomial.eq_C_of_natDegree_eq_zero hg0
    have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgn
    have h1 : C g.leadingCoeff⁻¹ * g = 1 := by
      conv_lhs =>
        rhs
        rw [hg_eq]
      rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one]
    have hG_eq : G = M * (G / M) + G' := (EuclideanDomain.div_add_mod G M).symm
    have hdiff : ((C g.leadingCoeff⁻¹ * v) % M) * G - 1 =
        M * ((((C g.leadingCoeff⁻¹ * v) % M) * (G / M)) -
          (C g.leadingCoeff⁻¹ * v / M) * G' - C g.leadingCoeff⁻¹ * u) := by
      have hv_mod : C g.leadingCoeff⁻¹ * v = M * (C g.leadingCoeff⁻¹ * v / M) +
          (C g.leadingCoeff⁻¹ * v) % M := (EuclideanDomain.div_add_mod _ M).symm
      have hbez_scaled : C g.leadingCoeff⁻¹ * u * M + C g.leadingCoeff⁻¹ * v * G' = 1 := by
        calc
          C g.leadingCoeff⁻¹ * u * M + C g.leadingCoeff⁻¹ * v * G'
              = C g.leadingCoeff⁻¹ * (u * M + v * G') := by ring
          _ = C g.leadingCoeff⁻¹ * g := by rw [hbez]
          _ = 1 := h1
      calc
        ((C g.leadingCoeff⁻¹ * v) % M) * G - 1
            = ((C g.leadingCoeff⁻¹ * v) % M) * (M * (G / M) + G') - 1 := by rw [← hG_eq]
        _ = M * (((C g.leadingCoeff⁻¹ * v) % M) * (G / M)) +
              (C g.leadingCoeff⁻¹ * v - M * (C g.leadingCoeff⁻¹ * v / M)) * G' -
              (C g.leadingCoeff⁻¹ * u * M + C g.leadingCoeff⁻¹ * v * G') := by
              rw [← hbez_scaled]; linear_combination -G' * hv_mod
        _ = _ := by ring
    set A := ((C g.leadingCoeff⁻¹ * v) % M) * G
    set Q := (((C g.leadingCoeff⁻¹ * v) % M) * (G / M)) -
      (C g.leadingCoeff⁻¹ * v / M) * G' - C g.leadingCoeff⁻¹ * u
    have hmod_diff : A % M - 1 % M = M * (Q - A / M + 1 / M) := by
      have hA := EuclideanDomain.div_add_mod A M
      have h1m := EuclideanDomain.div_add_mod (1 : (ZMod p)[X]) M
      linear_combination hdiff + hA - h1m
    by_contra hne
    have hsub_ne : A % M - 1 % M ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : (A % M - 1 % M).degree < M.degree :=
      (Polynomial.degree_sub_le _ _).trans_lt
        (max_lt (Polynomial.degree_mod_lt A hM) (Polynomial.degree_mod_lt 1 hM))
    have hR_ne : Q - A / M + 1 / M ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmod_diff
      exact hsub_ne hmod_diff
    have hdeg_ge : M.degree ≤ (M * (Q - A / M + 1 / M)).degree := by
      rw [Polynomial.degree_mul]
      exact le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hR_ne)
    rw [hmod_diff] at hdeg_lt
    exact not_lt_of_ge hdeg_ge hdeg_lt
  by_cases hg : g.natDegree = 0 ∧ g ≠ 0
  · have hcond : (g.natDegree = 0 ∧ g ≠ 0) = True := eq_true hg
    simp only [hcond, ↓reduceIte]
    exact ⟨fun _ ↦ ⟨_, rfl, hinv_eq hg.1 hg.2⟩,
      fun U hU ↦ by cases hU; exact hinv_eq hg.1 hg.2⟩
  · have hcond : (g.natDegree = 0 ∧ g ≠ 0) = False := eq_false hg
    simp only [hcond, ↓reduceIte]
    refine ⟨fun hcop ↦ ?_, fun _ h ↦ by simp at h⟩
    exfalso
    -- `IsCoprime G M` implies `g ∣ 1`, contradicting `¬(g.natDegree = 0 ∧ g ≠ 0)`.
    have hg_G : g ∣ G := by
      have hG_eq : G = M * (G / M) + G' := (EuclideanDomain.div_add_mod G M).symm
      rw [hG_eq]
      exact dvd_add (dvd_mul_of_dvd_left hg_M _) hg_G'
    obtain ⟨a, b, hab⟩ := hcop
    have hg_one : g ∣ 1 := hab ▸ dvd_add (dvd_mul_of_dvd_right hg_G a) (dvd_mul_of_dvd_right hg_M b)
    have hdeg0 : g.natDegree = 0 := by
      obtain ⟨c, hc⟩ := hg_one
      have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
      have hdeg := congrArg Polynomial.natDegree hc
      rw [Polynomial.natDegree_one, Polynomial.natDegree_mul hg_ne hc0] at hdeg
      omega
    exact hg ⟨hdeg0, hg_ne⟩

end Cslib.Algorithms.PolynomialArithmetic
