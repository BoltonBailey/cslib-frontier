/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.FockSpace
public import CslibFrontier.Probability.MatrixCalculus
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Condensate Bounds and Flat Polynomial Approximations

This module develops intermediate polynomial-approximation machinery for the second-quantization
compressed-oracle engine (`#18368`, Slice 1), formalizing steps after Fact 9.2, Lemma 10.1,
Facts 10.1–10.2, and Lemma 10.2 of
[Bostanci, Haferkamp, Nirkhe, and Zhandry][BostanciHaferkampNirkheZhandry2026]: condensate
operator-norm bounds for the bosonic hopping operators `G̃_y` and `G̃_y^2`, truncated Taylor
approximations on condensate subspaces, Sachdeva–Vishnoi Chebyshev monomial approximations, and
Narayanan's flat polynomial approximation `flatPoly` to `exp(-W)` on `Con_r`.

## Main definitions

* `Cslib.Quantum.CompressedOracle.SecondQuantization.CondensateBounded`: predicate bundling the
  PSD, linear condensate-norm (`‖Con_m W Con_m‖ ≤ M (m + 1)`), and shift
  (`W Con_m = Con_{m+2} W Con_m`) hypotheses after [BostanciHaferkampNirkheZhandry2026], Lemma 10.1.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.realPolyEval`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.polyL1Norm`: matrix evaluation and monomial
  `ℓ₁`-norm of real polynomials.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.flatPoly`: flat exponential polynomial
  approximation on condensate subspaces.

## Main results

* `Cslib.Quantum.CompressedOracle.SecondQuantization.condensateBounded_singleHop_sq`:
  condensate operator-norm and shift bounds for `G̃_y^2` (`y ≠ 0`) (step after
  [BostanciHaferkampNirkheZhandry2026], Fact 9.2).
* `Cslib.Quantum.CompressedOracle.SecondQuantization.normBound_matExp_neg_sub_flatPoly_mul_conProj`:
  flat polynomial approximation of `exp(-W)` on `Con_r` (step after [Narayanan2024] and
  [BostanciHaferkampNirkheZhandry2026], Lemma 10.2).

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026]
* [S. Sachdeva and N. K. Vishnoi, *Faster Algorithms via Approximation
  Theory*][SachdevaVishnoi2014]
* [S. Narayanan, *Improved algorithms for learning quantum Hamiltonians, via flat
  polynomials*][Narayanan2024]
-/

public section

namespace Cslib.Quantum.CompressedOracle.SecondQuantization

open Matrix Finset Polynomial Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Probability
open Cslib.ForMathlib.Matrix (continuousOn_spectrum_matrix)
open scoped BigOperators ComplexOrder

/-! ### Condensate-bounded operators and Fact 9.2 -/

section Fact92

/-- An operator `W` on `Sym (BitString n) ℓ` is `M`-condensate-bounded if it is positive
semidefinite, has operator norm at most `M * (m + 1)` on the `m`-condensate subspace `Con_m`,
and shifts `Con_m` into `Con_{m + 2}` ([BostanciHaferkampNirkheZhandry2026], Lemma 10.1). -/
@[expose] def CondensateBounded (n ℓ : ℕ)
    (W : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) (M : ℝ) : Prop :=
  W.PosSemidef ∧
  (∀ m : ℕ, NormBound (conProj n ℓ m * W * conProj n ℓ m) (M * ((m + 1 : ℕ) : ℝ))) ∧
  (∀ m : ℕ, W * conProj n ℓ m = conProj n ℓ (m + 2) * W * conProj n ℓ m)

/-- Idempotence of condensate projectors. -/
@[simp]
theorem conProj_mul_self (n ℓ r : ℕ) : conProj n ℓ r * conProj n ℓ r = conProj n ℓ r := by
  rw [conProj_mul_conProj, min_self]

private theorem conProj_mul_conProj_of_le {n ℓ r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    conProj n ℓ r₁ * conProj n ℓ r₂ = conProj n ℓ r₁ := by
  rw [conProj_mul_conProj, min_eq_left h]

/-- Symmetric absorption of monotone condensate projectors: `Con_r₂ * Con_r₁ = Con_r₁` when
`r₁ ≤ r₂`. -/
theorem conProj_mul_conProj_of_ge {n ℓ r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    conProj n ℓ r₂ * conProj n ℓ r₁ = conProj n ℓ r₁ := by
  rw [conProj_mul_conProj, min_eq_right h]

private theorem conProj_mul_comm (n ℓ r₁ r₂ : ℕ) :
    conProj n ℓ r₁ * conProj n ℓ r₂ = conProj n ℓ r₂ * conProj n ℓ r₁ := by
  rw [conProj_mul_conProj, conProj_mul_conProj, min_comm]

/-- Condensate projectors are Hermitian. -/
theorem conProj_isHermitian (n ℓ r : ℕ) : (conProj n ℓ r).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [conProj, diagonal_conjTranspose]
  congr 1
  funext s
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- Complementary condensate projectors `1 - Con_r` have operator norm at most `1`. -/
theorem normBound_one_sub_conProj (n ℓ r : ℕ) : NormBound (1 - conProj n ℓ r) 1 := by
  have heq : 1 - conProj n ℓ r =
      diagonal fun s : Sym (BitString n) ℓ => if ¬IsCondensate n ℓ r s then (1 : ℂ) else 0 := by
    ext s t
    simp only [Matrix.sub_apply, Matrix.one_apply, conProj, diagonal_apply]
    split_ifs <;> simp_all
  rw [heq]
  exact normBound_diagonal_ite _

/-- Norm symmetry of hopping matrix entries: `‖hopOp ℓ a b u w‖ = ‖hopOp ℓ b a w u‖`. -/
theorem norm_hopOp_symm {X : Type*} [Fintype X] [DecidableEq X]
    (ℓ : ℕ) (a b : X) (u w : Sym X ℓ) :
    ‖hopOp ℓ a b u w‖ = ‖hopOp ℓ b a w u‖ := by
  have h := congrFun (congrFun (hopOp_conjTranspose ℓ b a) u) w
  have h' : hopOp ℓ a b u w = star (hopOp ℓ b a w u) := by
    simpa [Matrix.conjTranspose_apply] using h.symm
  rw [h', norm_star]

private theorem nonZeroOcc_le_of_hopOp_ne_zero {n ℓ : ℕ} {a b : BitString n}
    {u w : Sym (BitString n) ℓ} (h : hopOp ℓ a b u w ≠ 0) :
    nonZeroOcc n ℓ u ≤ nonZeroOcc n ℓ w + 1 := by
  rw [hopOp_apply] at h
  have hcond :
      b ∈ w ∧ (u : Multiset (BitString n)) = a ::ₘ ((w : Multiset (BitString n)).erase b) := by
    by_contra hc
    rw [ite_eq_right hc] at h
    exact h rfl
  have hf0 : fockOcc w 0 ≤ fockOcc u 0 + 1 := by
    have hcnt : fockOcc u 0 =
        Multiset.count (0 : BitString n) ((w : Multiset (BitString n)).erase b) +
          if (0 : BitString n) = a then 1 else 0 := by
      simp only [fockOcc, hcond.2, Multiset.count_cons]
    have her : Multiset.count (0 : BitString n) ((w : Multiset (BitString n)).erase b) =
        if (0 : BitString n) = b then fockOcc w 0 - 1 else fockOcc w 0 := by
      by_cases h0b : (0 : BitString n) = b
      · subst h0b
        simp only [fockOcc, ↓reduceIte, Multiset.count_erase_self]
      · simp only [fockOcc, h0b, ↓reduceIte, Multiset.count_erase_of_ne h0b]
    rw [hcnt, her]
    split_ifs <;> omega
  have hu0 := fockOcc_le u 0
  have hw0 := fockOcc_le w 0
  rw [nonZeroOcc_eq, nonZeroOcc_eq]
  omega

private theorem nonZeroOcc_eq_of_hopOp_ne_zero {n ℓ : ℕ} {a b : BitString n}
    (ha : a ≠ 0) (hb : b ≠ 0)
    {u w : Sym (BitString n) ℓ} (h : hopOp ℓ a b u w ≠ 0) :
    nonZeroOcc n ℓ u = nonZeroOcc n ℓ w := by
  rw [hopOp_apply] at h
  have hcond :
      b ∈ w ∧ (u : Multiset (BitString n)) = a ::ₘ ((w : Multiset (BitString n)).erase b) := by
    by_contra hc
    rw [ite_eq_right hc] at h
    exact h rfl
  have hf0 : fockOcc u 0 = fockOcc w 0 := by
    simp only [fockOcc, hcond.2, Multiset.count_cons, Multiset.count_erase_of_ne hb.symm,
      ite_eq_right ha.symm, add_zero]
  rw [nonZeroOcc_eq, nonZeroOcc_eq, hf0]

private theorem singleHop_mul_conProj (n ℓ r : ℕ) (y : BitString n) :
    singleHop n ℓ y * conProj n ℓ r =
      conProj n ℓ (r + 1) * singleHop n ℓ y * conProj n ℓ r := by
  ext u w
  simp only [conProj, diagonal_mul, mul_diagonal]
  by_cases hw : IsCondensate n ℓ r w
  · by_cases hu : IsCondensate n ℓ (r + 1) u
    · simp [hw, hu]
    · simp only [hw, hu, ↓reduceIte, mul_one, zero_mul]
      rw [singleHop_eq_sum]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have hsum : ∑ x : BitString n, hopOp ℓ (x + y) x u w = 0 :=
        Finset.sum_eq_zero fun x _ => by
          by_contra hne
          exact hu ((nonZeroOcc_le_of_hopOp_ne_zero hne).trans (Nat.add_le_add_right hw 1))
      rw [hsum, mul_zero]
  · simp [hw]

/-- Row-sum bound for a single off-diagonal hopping operator `hopOp ℓ a b` (`a ≠ b`) filtered by a
predicate `P`: each row `u` has at most one nonzero entry, at the configuration obtained from `u`
by replacing one `a` boson with `b`. -/
theorem sum_norm_hopOp_row_le {n ℓ : ℕ} {a b : BitString n} (hab : a ≠ b)
    (u : Sym (BitString n) ℓ) (P : Sym (BitString n) ℓ → Prop) [DecidablePred P]
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ w : Sym (BitString n) ℓ, P w → a ∈ u →
      (w : Multiset (BitString n)) = b ::ₘ ((u : Multiset (BitString n)).erase a) →
      Real.sqrt (((fockOcc u b + 1) * fockOcc u a : ℕ) : ℝ) ≤ B) :
    ∑ w : Sym (BitString n) ℓ, (if P w then ‖hopOp ℓ a b u w‖ else 0) ≤ B := by
  simp_rw [norm_hopOp_symm ℓ a b u]
  by_cases ha : a ∈ u
  · have ha_coe : a ∈ (u : Multiset (BitString n)) := Sym.mem_coe.mpr ha
    have hcard : Multiset.card (b ::ₘ ((u : Multiset (BitString n)).erase a)) = ℓ := by
      have hpos : 0 < Multiset.card (u : Multiset (BitString n)) :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨a, ha_coe⟩
      have hcu : Multiset.card (u : Multiset (BitString n)) = ℓ := u.prop
      rw [hcu] at hpos
      rw [Multiset.card_cons, Multiset.card_erase_of_mem ha_coe, hcu]
      exact Nat.succ_pred_eq_of_pos hpos
    let w₀ : Sym (BitString n) ℓ := ⟨b ::ₘ ((u : Multiset (BitString n)).erase a), hcard⟩
    rw [Finset.sum_eq_single w₀]
    · split_ifs with hw₀
      · rw [hopOp_apply, ite_eq_left ⟨ha, rfl⟩, ite_eq_right hab.symm, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact hbound w₀ hw₀ ha rfl
      · exact hB
    · intro w _ hne
      split_ifs
      · rw [hopOp_apply, ite_eq_right (fun hc => hne (Sym.coe_injective hc.2)), norm_zero]
      · rfl
    · simp
  · refine (Finset.sum_eq_zero fun w _ => ?_).le.trans hB
    split_ifs
    · rw [hopOp_apply, ite_eq_right (fun hc => ha hc.1), norm_zero]
    · rfl

private theorem singleHop_eq_zeroY_add_rest {n ℓ : ℕ} {y : BitString n} (hy : y ≠ 0) :
    singleHop n ℓ y =
      ((((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) • (hopOp ℓ y 0 + hopOp ℓ 0 y)) +
      ((((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ x ∈ (univ.erase (0 : BitString n)).erase y, hopOp ℓ (x + y) x) := by
  rw [singleHop_eq_sum, ← smul_add]
  congr 1
  have h1 := Finset.add_sum_erase univ (fun x : BitString n => hopOp ℓ (x + y) x)
    (mem_univ (0 : BitString n))
  have hy_mem : y ∈ univ.erase (0 : BitString n) := mem_erase.mpr ⟨hy, mem_univ y⟩
  have h2 := Finset.add_sum_erase (univ.erase (0 : BitString n))
    (fun x : BitString n => hopOp ℓ (x + y) x) hy_mem
  rw [← h1, ← h2, zero_add, Cslib.BitString.add_self, add_assoc]

private theorem normBound_hopZeroY_mul_conProj {n ℓ r : ℕ} {y : BitString n} (hy : y ≠ 0) :
    NormBound
      (((((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) • (hopOp ℓ y 0 + hopOp ℓ 0 y)) * conProj n ℓ r)
      (2 * Real.sqrt ((r + 1 : ℕ) : ℝ)) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have h0 : (((Real.sqrt ((0 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = 0 := by simp
    rw [h0, zero_smul, Matrix.zero_mul]
    exact normBound_zero (by positivity)
  · set My := (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) • (hopOp ℓ y 0 + hopOp ℓ 0 y)
    set A := conProj n ℓ (r + 1) * My * conProj n ℓ (r + 1)
    have hMy_eq : My * conProj n ℓ r = A * conProj n ℓ r := by
      have hshift : My * conProj n ℓ r = conProj n ℓ (r + 1) * My * conProj n ℓ r := by
        ext u w
        simp only [conProj, diagonal_mul, mul_diagonal]
        by_cases hw : IsCondensate n ℓ r w
        · by_cases hu : IsCondensate n ℓ (r + 1) u
          · simp [hw, hu]
          · simp only [hw, hu, ↓reduceIte, mul_one, zero_mul]
            simp only [My, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
            have h1 : hopOp ℓ y 0 u w = 0 := by_contra fun hne =>
              hu ((nonZeroOcc_le_of_hopOp_ne_zero hne).trans (Nat.add_le_add_right hw 1))
            have h2 : hopOp ℓ 0 y u w = 0 := by_contra fun hne =>
              hu ((nonZeroOcc_le_of_hopOp_ne_zero hne).trans (Nat.add_le_add_right hw 1))
            rw [h1, h2, add_zero, mul_zero]
        · simp [hw]
      rw [hshift, Matrix.mul_assoc (conProj n ℓ (r + 1) * My),
        conProj_mul_conProj_of_ge (Nat.le_succ r)]
    have hA_herm : A.IsHermitian := by
      unfold Matrix.IsHermitian
      have hMy_h : Myᴴ = My := by
        simp only [My, conjTranspose_smul, conjTranspose_add, hopOp_conjTranspose,
          Complex.star_def, Complex.conj_ofReal, add_comm]
      simp only [A, conjTranspose_mul, (conProj_isHermitian n ℓ (r + 1)).eq, hMy_h,
        Matrix.mul_assoc]
    have hA_bound : NormBound A (2 * Real.sqrt ((r + 1 : ℕ) : ℝ)) := by
      refine normBound_of_hermitian_rowSum_le hA_herm (by positivity) fun u => ?_
      by_cases hu : IsCondensate n ℓ (r + 1) u
      · have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hℓ)
        have h1 : ∑ w : Sym (BitString n) ℓ,
            (if IsCondensate n ℓ (r + 1) w then ‖hopOp ℓ y 0 u w‖ else 0) ≤
            Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt (ℓ : ℝ) := by
          refine sum_norm_hopOp_row_le hy u (IsCondensate n ℓ (r + 1)) (by positivity)
            fun w _ hyu _ => ?_
          have hy_occ : fockOcc u y ≤ r + 1 :=
            (Finset.single_le_sum (f := fockOcc u) (fun _ _ => Nat.zero_le _)
              (mem_erase.mpr ⟨hy, mem_univ y⟩)).trans ((sum_nonZero_fockOcc n ℓ u).le.trans hu)
          have h0_lt : fockOcc u 0 + 1 ≤ ℓ := by
            have hy_pos : 1 ≤ fockOcc u y := fockOcc_pos_iff_mem.mpr hyu
            have hle : fockOcc u 0 + fockOcc u y ≤ ∑ x : BitString n, fockOcc u x := by
              rw [← Finset.sum_pair hy.symm]
              exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            rw [sum_fockOcc] at hle
            omega
          rw [← Real.sqrt_mul (by positivity)]
          refine Real.sqrt_le_sqrt ?_
          exact_mod_cast (mul_comm (fockOcc u 0 + 1) (fockOcc u y)).le.trans
            (Nat.mul_le_mul hy_occ h0_lt)
        have h2 : ∑ w : Sym (BitString n) ℓ,
            (if IsCondensate n ℓ (r + 1) w then ‖hopOp ℓ 0 y u w‖ else 0) ≤
            Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt (ℓ : ℝ) := by
          refine sum_norm_hopOp_row_le hy.symm u (IsCondensate n ℓ (r + 1)) (by positivity)
            fun w hw _ hweq => ?_
          have hwy : fockOcc u y + 1 = fockOcc w y := by
            simp only [fockOcc, hweq, Multiset.count_cons, Multiset.count_erase_of_ne hy,
              ↓reduceIte]
          have hwy_le : fockOcc w y ≤ r + 1 :=
            (Finset.single_le_sum (f := fockOcc w) (fun _ _ => Nat.zero_le _)
              (mem_erase.mpr ⟨hy, mem_univ y⟩)).trans ((sum_nonZero_fockOcc n ℓ w).le.trans hw)
          rw [← Real.sqrt_mul (by positivity)]
          refine Real.sqrt_le_sqrt ?_
          rw [hwy]
          exact_mod_cast Nat.mul_le_mul hwy_le (fockOcc_le u 0)
        calc ∑ w : Sym (BitString n) ℓ, ‖A u w‖
            ≤ (Real.sqrt (ℓ : ℝ))⁻¹ *
                (∑ w, (if IsCondensate n ℓ (r + 1) w then ‖hopOp ℓ y 0 u w‖ else 0) +
                 ∑ w, (if IsCondensate n ℓ (r + 1) w then ‖hopOp ℓ 0 y u w‖ else 0)) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_le_sum fun w _ => ?_
              simp only [A, My, conProj, diagonal_mul, mul_diagonal, hu, ↓reduceIte, one_mul,
                Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
              by_cases hw : IsCondensate n ℓ (r + 1) w
              · simp only [hw, ↓reduceIte, mul_one]
                rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
                exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
              · simp [hw]
          _ ≤ (Real.sqrt (ℓ : ℝ))⁻¹ *
                (Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt (ℓ : ℝ) +
                 Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt (ℓ : ℝ)) :=
              mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
          _ = 2 * Real.sqrt ((r + 1 : ℕ) : ℝ) := by field_simp [hsqrt_pos.ne']; ring
      · have h0 : ∑ w : Sym (BitString n) ℓ, ‖A u w‖ = 0 :=
          Finset.sum_eq_zero fun w _ => by simp [A, conProj, diagonal_mul, mul_diagonal, hu]
        rw [h0]
        positivity
    rw [hMy_eq]
    simpa only [mul_one] using hA_bound.mul (normBound_conProj n ℓ r)

private theorem sum_hopRest_isHermitian (n ℓ : ℕ) (y : BitString n) :
    (∑ x ∈ (univ.erase (0 : BitString n)).erase y, hopOp ℓ (x + y) x).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_sum]
  simp only [hopOp_conjTranspose]
  refine Finset.sum_bij (fun x _ => x + y) ?_ ?_ ?_ ?_
  · intro x hx
    have hx0 : x ≠ 0 := (mem_erase.mp (mem_erase.mp hx).2).1
    have hxy : x ≠ y := (mem_erase.mp hx).1
    refine mem_erase.mpr ⟨fun h => hx0 (by simpa using congrArg (· + y) h),
      mem_erase.mpr ⟨fun h => hxy (by simpa using congrArg (· + y) h), mem_univ _⟩⟩
  · intro x₁ _ x₂ _ h
    simpa using congrArg (· + y) h
  · intro z hz
    have hz0 : z ≠ 0 := (mem_erase.mp (mem_erase.mp hz).2).1
    have hzy : z ≠ y := (mem_erase.mp hz).1
    refine ⟨z + y, mem_erase.mpr ⟨fun h => hz0 (by simpa using congrArg (· + y) h),
      mem_erase.mpr ⟨fun h => hzy (by simpa using congrArg (· + y) h), mem_univ _⟩⟩,
      by simp⟩
  · intro x _
    simp

private theorem normBound_hopRest_mul_conProj {n ℓ r : ℕ} {y : BitString n} (hy : y ≠ 0) :
    NormBound
      (((((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ x ∈ (univ.erase (0 : BitString n)).erase y, hopOp ℓ (x + y) x) * conProj n ℓ r)
      (2 * Real.sqrt (r : ℝ)) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have h0 : (((Real.sqrt ((0 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = 0 := by simp
    rw [h0, zero_smul, Matrix.zero_mul]
    exact normBound_zero (by positivity)
  · set S := (univ.erase (0 : BitString n)).erase y
    set M' := (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) • ∑ x ∈ S, hopOp ℓ (x + y) x
    set A := conProj n ℓ r * M' * conProj n ℓ r
    have hM'_eq : M' * conProj n ℓ r = A := by
      ext u w
      simp only [A, Matrix.mul_assoc, conProj, diagonal_mul, mul_diagonal]
      by_cases hw : IsCondensate n ℓ r w
      · rw [ite_eq_left hw, mul_one]
        by_cases hu : IsCondensate n ℓ r u
        · rw [ite_eq_left hu, one_mul]
        · rw [ite_eq_right hu, zero_mul]
          simp only [M', Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
          have hsum : ∑ x ∈ S, hopOp ℓ (x + y) x u w = 0 :=
            Finset.sum_eq_zero fun x hx => by
              have hx0 : x ≠ 0 := (mem_erase.mp (mem_erase.mp hx).2).1
              have hxy0 : x + y ≠ 0 := fun h0 => (mem_erase.mp hx).1 (by
                have := congrArg (· + y) h0
                simpa using this)
              by_contra hne
              have heq := nonZeroOcc_eq_of_hopOp_ne_zero hxy0 hx0 hne
              exact hu (show nonZeroOcc n ℓ u ≤ r by rw [heq]; exact hw)
          rw [hsum, mul_zero]
      · simp [hw]
    have hA_herm : A.IsHermitian := by
      unfold Matrix.IsHermitian
      have hM'_h : M'ᴴ = M' := by
        simp only [M', S, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (sum_hopRest_isHermitian n ℓ y).eq]
      simp only [A, conjTranspose_mul, (conProj_isHermitian n ℓ r).eq, hM'_h, Matrix.mul_assoc]
    rw [hM'_eq]
    refine normBound_of_hermitian_rowSum_le hA_herm (by positivity) fun u => ?_
    by_cases hu : IsCondensate n ℓ r u
    · have hterm (x : BitString n) (_hx : x ∈ S) :
          ∑ w : Sym (BitString n) ℓ, ‖hopOp ℓ (x + y) x u w‖ ≤
            (fockOcc u (x + y) : ℝ) + (fockOcc u x : ℝ) := by
        have hne : x + y ≠ x := fun h => hy (by
          have := congrArg (x + ·) h
          simpa [add_left_comm] using this)
        have h := sum_norm_hopOp_row_le hne u (fun _ => True)
          (B := (fockOcc u (x + y) : ℝ) + (fockOcc u x : ℝ)) (by positivity) fun w _ hmem _ => by
          have ha1 : (1 : ℝ) ≤ (fockOcc u (x + y) : ℝ) :=
            Nat.one_le_cast.mpr (fockOcc_pos_iff_mem.mpr hmem)
          rw [Real.sqrt_le_left (by positivity)]
          cast_nlinarith [ha1]
        simpa using h
      have hsum1 : ∑ x ∈ S, (fockOcc u (x + y) : ℝ) ≤ (nonZeroOcc n ℓ u : ℝ) := by
        rw [← sum_nonZero_fockOcc n ℓ u, Nat.cast_sum]
        have h1 : ∑ x ∈ S, (fockOcc u (x + y) : ℝ) =
            ∑ z ∈ S.image (· + y), (fockOcc u z : ℝ) :=
          (Finset.sum_image (f := fun z => (fockOcc u z : ℝ)) (g := (· + y))
            fun a _ b _ h => by simpa using congrArg (· + y) h).symm
        rw [h1]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
          (fun _ _ _ => Nat.cast_nonneg _)
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact mem_erase.mpr ⟨fun h0 => (mem_erase.mp hx).1 (by simpa using congrArg (· + y) h0),
          mem_univ _⟩
      have hsum2 : ∑ x ∈ S, (fockOcc u x : ℝ) ≤ (nonZeroOcc n ℓ u : ℝ) := by
        rw [← sum_nonZero_fockOcc n ℓ u, Nat.cast_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => (mem_erase.mp hx).2) (fun _ _ _ => Nat.cast_nonneg _)
      have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hℓ)
      calc ∑ w : Sym (BitString n) ℓ, ‖A u w‖
          ≤ (Real.sqrt (ℓ : ℝ))⁻¹ *
              ∑ x ∈ S, ∑ w : Sym (BitString n) ℓ, ‖hopOp ℓ (x + y) x u w‖ := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_le_sum fun w _ => ?_
            simp only [A, M', conProj, diagonal_mul, mul_diagonal, hu, ↓reduceIte, one_mul,
              Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
            by_cases hw : IsCondensate n ℓ r w
            · rw [ite_eq_left hw, mul_one, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
              exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            · simp only [hw, ↓reduceIte, mul_zero, norm_zero]
              positivity
        _ ≤ (Real.sqrt (ℓ : ℝ))⁻¹ * ∑ x ∈ S, ((fockOcc u (x + y) : ℝ) + (fockOcc u x : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ ≤ (Real.sqrt (ℓ : ℝ))⁻¹ * (2 * (nonZeroOcc n ℓ u : ℝ)) := by
            rw [Finset.sum_add_distrib]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 2 * Real.sqrt (r : ℝ) := by
            have hsq : (nonZeroOcc n ℓ u : ℝ) ≤ Real.sqrt (r : ℝ) * Real.sqrt (ℓ : ℝ) := by
              rw [← Real.mul_self_sqrt (Nat.cast_nonneg _)]
              exact mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hu))
                (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by rw [nonZeroOcc_eq]; exact Nat.sub_le _ _)))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            calc (Real.sqrt (ℓ : ℝ))⁻¹ * (2 * (nonZeroOcc n ℓ u : ℝ))
                ≤ (Real.sqrt (ℓ : ℝ))⁻¹ * (2 * (Real.sqrt (r : ℝ) * Real.sqrt (ℓ : ℝ))) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = 2 * Real.sqrt (r : ℝ) := by field_simp [hsqrt_pos.ne']
    · have h0 : ∑ w : Sym (BitString n) ℓ, ‖A u w‖ = 0 :=
        Finset.sum_eq_zero fun w _ => by simp [A, conProj, diagonal_mul, mul_diagonal, hu]
      rw [h0]
      positivity

private theorem normBound_singleHop_mul_conProj {n ℓ r : ℕ} {y : BitString n} (hy : y ≠ 0) :
    NormBound (singleHop n ℓ y * conProj n ℓ r) (4 * Real.sqrt ((r + 1 : ℕ) : ℝ)) := by
  rw [singleHop_eq_zeroY_add_rest hy, Matrix.add_mul]
  have hsum := (normBound_hopZeroY_mul_conProj (n := n) (ℓ := ℓ) (r := r) hy).add
    (normBound_hopRest_mul_conProj (n := n) (ℓ := ℓ) (r := r) hy)
  refine hsum.mono ?_
  have hle : Real.sqrt (r : ℝ) ≤ Real.sqrt ((r + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ r)
  linarith

/-- **Fact 9.2 (second part)**: for `y ≠ 0`, `G̃_y^2` is `32`-condensate-bounded
([BostanciHaferkampNirkheZhandry2026], Fact 9.2). -/
theorem condensateBounded_singleHop_sq {n ℓ : ℕ} {y : BitString n} (hy : y ≠ 0) :
    CondensateBounded n ℓ (singleHop n ℓ y * singleHop n ℓ y) 32 := by
  refine ⟨posSemidef_singleHop_sq n ℓ y, fun m => ?_, fun m => ?_⟩
  · have h1 : conProj n ℓ m * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ m =
        conProj n ℓ m * (singleHop n ℓ y * conProj n ℓ (m + 1)) *
          (singleHop n ℓ y * conProj n ℓ m) := by
      calc conProj n ℓ m * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ m
          = conProj n ℓ m * singleHop n ℓ y * (singleHop n ℓ y * conProj n ℓ m) := by
            simp only [Matrix.mul_assoc]
        _ = conProj n ℓ m * singleHop n ℓ y *
              (conProj n ℓ (m + 1) * singleHop n ℓ y * conProj n ℓ m) := by
            rw [singleHop_mul_conProj n ℓ m y]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1]
    have hb := ((normBound_conProj n ℓ m).mul
      (normBound_singleHop_mul_conProj (n := n) (ℓ := ℓ) (r := m + 1) hy)).mul
      (normBound_singleHop_mul_conProj (n := n) (ℓ := ℓ) (r := m) hy)
    refine hb.mono ?_
    have hle : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt ((m + 2 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (m + 1))
    have hsq : Real.sqrt ((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hm : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by cast_linarith
    have hprod : Real.sqrt ((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * ((m + 1 : ℕ) : ℝ) := by
      calc Real.sqrt ((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)
          ≤ Real.sqrt ((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
        _ = ((m + 2 : ℕ) : ℝ) := hsq
        _ ≤ 2 * ((m + 1 : ℕ) : ℝ) := hm
    have heq : (1 : ℝ) * (4 * Real.sqrt ((m + 1 + 1 : ℕ) : ℝ)) *
        (4 * Real.sqrt ((m + 1 : ℕ) : ℝ)) =
        16 * (Real.sqrt ((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by ring
    rw [heq]
    linarith
  · calc (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ m
        = singleHop n ℓ y * (singleHop n ℓ y * conProj n ℓ m) := by rw [Matrix.mul_assoc]
      _ = singleHop n ℓ y * (conProj n ℓ (m + 1) * singleHop n ℓ y * conProj n ℓ m) := by
          rw [singleHop_mul_conProj n ℓ m y]
      _ = (singleHop n ℓ y * conProj n ℓ (m + 1)) * (singleHop n ℓ y * conProj n ℓ m) := by
          simp only [Matrix.mul_assoc]
      _ = (conProj n ℓ (m + 2) * singleHop n ℓ y * conProj n ℓ (m + 1)) *
            (singleHop n ℓ y * conProj n ℓ m) := by
          rw [singleHop_mul_conProj n ℓ (m + 1) y]
      _ = conProj n ℓ (m + 2) * singleHop n ℓ y *
            (conProj n ℓ (m + 1) * singleHop n ℓ y * conProj n ℓ m) := by
          simp only [Matrix.mul_assoc]
      _ = conProj n ℓ (m + 2) * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ m := by
          rw [← singleHop_mul_conProj n ℓ m y]
          simp only [Matrix.mul_assoc]

/-- Sandwiching an `M`-condensate-bounded operator `W` by `Con_R` preserves `M`-condensate
boundedness. -/
theorem condensateBounded_conProj_sandwich {n ℓ R : ℕ}
    {W : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ} {M : ℝ}
    (hW : CondensateBounded n ℓ W M) :
    CondensateBounded n ℓ (conProj n ℓ R * W * conProj n ℓ R) M := by
  refine ⟨?_, fun m => ?_, fun m => ?_⟩
  · have h := hW.1.mul_mul_conjTranspose_same (conProj n ℓ R)
    rwa [(conProj_isHermitian n ℓ R).eq] at h
  · have heq : conProj n ℓ m * (conProj n ℓ R * W * conProj n ℓ R) * conProj n ℓ m =
        conProj n ℓ R * (conProj n ℓ m * W * conProj n ℓ m) * conProj n ℓ R := by
      calc conProj n ℓ m * (conProj n ℓ R * W * conProj n ℓ R) * conProj n ℓ m
          = (conProj n ℓ m * conProj n ℓ R) * W * (conProj n ℓ R * conProj n ℓ m) := by
            simp only [Matrix.mul_assoc]
        _ = (conProj n ℓ R * conProj n ℓ m) * W * (conProj n ℓ m * conProj n ℓ R) := by
            rw [conProj_mul_comm n ℓ m R]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [heq]
    simpa only [one_mul, mul_one] using
      ((normBound_conProj n ℓ R).mul (hW.2.1 m)).mul (normBound_conProj n ℓ R)
  · calc (conProj n ℓ R * W * conProj n ℓ R) * conProj n ℓ m
        = conProj n ℓ R * W * (conProj n ℓ R * conProj n ℓ m) := by simp only [Matrix.mul_assoc]
      _ = conProj n ℓ R * (W * conProj n ℓ m) * conProj n ℓ R := by
          rw [conProj_mul_comm n ℓ R m]; simp only [Matrix.mul_assoc]
      _ = conProj n ℓ R * (conProj n ℓ (m + 2) * W * conProj n ℓ m) * conProj n ℓ R := by
          rw [hW.2.2 m]
      _ = (conProj n ℓ R * conProj n ℓ (m + 2)) * W * (conProj n ℓ m * conProj n ℓ R) := by
          simp only [Matrix.mul_assoc]
      _ = (conProj n ℓ (m + 2) * conProj n ℓ R) * W * (conProj n ℓ R * conProj n ℓ m) := by
          rw [conProj_mul_comm n ℓ R (m + 2), conProj_mul_comm n ℓ m R]
      _ = conProj n ℓ (m + 2) * (conProj n ℓ R * W * conProj n ℓ R) * conProj n ℓ m := by
          simp only [Matrix.mul_assoc]

/-- Nonnegative real linear combinations of `M`-condensate-bounded operators are
`((∑ c_i) * M)`-condensate-bounded. -/
theorem condensateBounded_sum_smul {ι : Type*} (s : Finset ι) {n ℓ : ℕ}
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (W : ι → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) {M : ℝ}
    (hW : ∀ i ∈ s, CondensateBounded n ℓ (W i) M) :
    CondensateBounded n ℓ (∑ i ∈ s, (c i : ℂ) • W i) ((∑ i ∈ s, c i) * M) := by
  refine ⟨?_, fun m => ?_, fun m => ?_⟩
  · refine posSemidef_sum s fun i hi => ?_
    have hsm : (c i : ℂ) • W i = c i • W i := by
      ext u w
      simp [Complex.real_smul]
    rw [hsm]
    exact (hW i hi).1.smul (hc i hi)
  · have hsum : conProj n ℓ m * (∑ i ∈ s, (c i : ℂ) • W i) * conProj n ℓ m =
        ∑ i ∈ s, (c i : ℂ) • (conProj n ℓ m * W i * conProj n ℓ m) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsum]
    have hb := normBound_sum_smul s (fun i => (c i : ℂ))
      (fun i => conProj n ℓ m * W i * conProj n ℓ m) (fun _ => M * ((m + 1 : ℕ) : ℝ))
      (fun i hi => (hW i hi).2.1 m)
    refine hb.mono ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (hc i hi)]
    ring
  · rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, (hW i hi).2.2 m]

end Fact92

/-! ### Real polynomial matrix evaluation, `cfc` bridge, and Lemma 10.1 -/

section PolyEvalAndTaylor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite-sum pointwise `cfc` identity on finite complex matrices. -/
theorem cfc_finset_sum {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ) (A : Matrix ι ι ℂ) :
    cfc (fun x : ℝ => ∑ k ∈ s, f k x) A = ∑ k ∈ s, cfc (f k) A := by
  have hfun : (fun x : ℝ => ∑ k ∈ s, f k x) = ∑ k ∈ s, f k := by
    ext x
    simp
  rw [hfun]
  exact cfc_sum f A s fun k _ => continuousOn_spectrum_matrix A (f k)

/-- Matrix evaluation `∑_{k ≤ deg p} p_k • A^k` of a real polynomial `p : ℝ[X]` on a complex
matrix `A`. -/
@[expose] noncomputable def realPolyEval (p : ℝ[X]) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℂ) • A ^ k

/-- Monomial `ℓ₁`-norm `∑_{k ≤ deg p} |p_k|` of a real polynomial `p : ℝ[X]`. -/
@[expose] noncomputable def polyL1Norm (p : ℝ[X]) : ℝ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k|

private theorem realPolyEval_eq_sum_of_natDegree_le {p : ℝ[X]} {d : ℕ} (hd : p.natDegree ≤ d)
    (A : Matrix ι ι ℂ) :
    realPolyEval p A = ∑ k ∈ Finset.range (d + 1), (p.coeff k : ℂ) • A ^ k := by
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hd 1)) fun k _ hk => ?_
  have hgt : p.natDegree < k := by rw [mem_range] at hk; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Complex.ofReal_zero, zero_smul]

/-- `polyL1Norm p` can be summed up to any upper bound `d ≥ p.natDegree`. -/
theorem polyL1Norm_eq_sum_of_natDegree_le {p : ℝ[X]} {d : ℕ} (hd : p.natDegree ≤ d) :
    polyL1Norm p = ∑ k ∈ Finset.range (d + 1), |p.coeff k| := by
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hd 1)) fun k _ hk => ?_
  have hgt : p.natDegree < k := by rw [mem_range] at hk; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, abs_zero]

/-- Nonnegativity of `polyL1Norm`. -/
theorem polyL1Norm_nonneg (p : ℝ[X]) : 0 ≤ polyL1Norm p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem polyL1Norm_add_le (p q : ℝ[X]) :
    polyL1Norm (p + q) ≤ polyL1Norm p + polyL1Norm q := by
  let d := max p.natDegree q.natDegree
  rw [polyL1Norm_eq_sum_of_natDegree_le (p := p + q) (Polynomial.natDegree_add_le p q),
    polyL1Norm_eq_sum_of_natDegree_le (le_max_left _ _ : p.natDegree ≤ d),
    polyL1Norm_eq_sum_of_natDegree_le (le_max_right _ _ : q.natDegree ≤ d),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact abs_add_le _ _

/-- Triangle inequality for `polyL1Norm` under subtraction. -/
theorem polyL1Norm_sub_le (p q : ℝ[X]) : polyL1Norm (p - q) ≤ polyL1Norm p + polyL1Norm q := by
  let d := max p.natDegree q.natDegree
  rw [polyL1Norm_eq_sum_of_natDegree_le (p := p - q) (Polynomial.natDegree_sub_le p q),
    polyL1Norm_eq_sum_of_natDegree_le (le_max_left _ _ : p.natDegree ≤ d),
    polyL1Norm_eq_sum_of_natDegree_le (le_max_right _ _ : q.natDegree ≤ d),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_sub]; exact abs_sub _ _

private theorem polyL1Norm_smul (c : ℝ) (p : ℝ[X]) : polyL1Norm (c • p) = |c| * polyL1Norm p := by
  rw [polyL1Norm_eq_sum_of_natDegree_le (Polynomial.natDegree_smul_le c p), polyL1Norm,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [smul_eq_mul, abs_mul]

/-- Homogeneity of `polyL1Norm` under multiplication by a constant polynomial `C c`. -/
theorem polyL1Norm_C_mul (c : ℝ) (p : ℝ[X]) : polyL1Norm (C c * p) = |c| * polyL1Norm p := by
  rw [Polynomial.C_mul', polyL1Norm_smul]

/-- Multiplication by `X` preserves `polyL1Norm`. -/
theorem polyL1Norm_X_mul (p : ℝ[X]) : polyL1Norm (X * p) = polyL1Norm p := by
  have hdeg : (X * p).natDegree ≤ p.natDegree + 1 := by
    compute_degree!
    omega
  rw [polyL1Norm_eq_sum_of_natDegree_le hdeg, Finset.sum_range_succ']
  simp [polyL1Norm]

/-- Triangle inequality for `polyL1Norm` on finite sums. -/
theorem polyL1Norm_sum_le {κ : Type*} (s : Finset κ) (f : κ → ℝ[X]) :
    polyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1Norm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1Norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem realPolyEval_add (p q : ℝ[X]) (A : Matrix ι ι ℂ) :
    realPolyEval (p + q) A = realPolyEval p A + realPolyEval q A := by
  let d := max p.natDegree q.natDegree
  rw [realPolyEval_eq_sum_of_natDegree_le (Polynomial.natDegree_add_le p q),
    realPolyEval_eq_sum_of_natDegree_le (le_max_left _ _ : p.natDegree ≤ d),
    realPolyEval_eq_sum_of_natDegree_le (le_max_right _ _ : q.natDegree ≤ d),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp [add_smul]

private theorem realPolyEval_smul (c : ℝ) (p : ℝ[X]) (A : Matrix ι ι ℂ) :
    realPolyEval (c • p) A = (c : ℂ) • realPolyEval p A := by
  rw [realPolyEval_eq_sum_of_natDegree_le (Polynomial.natDegree_smul_le c p), realPolyEval,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    ext i j
    simp [smul_eq_mul, Complex.ofReal_mul, mul_assoc]

private theorem realPolyEval_C_mul (c : ℝ) (p : ℝ[X]) (A : Matrix ι ι ℂ) :
    realPolyEval (C c * p) A = (c : ℂ) • realPolyEval p A := by
  rw [Polynomial.C_mul', realPolyEval_smul]

private theorem realPolyEval_sum {κ : Type*} (s : Finset κ) (f : κ → ℝ[X]) (A : Matrix ι ι ℂ) :
    realPolyEval (∑ i ∈ s, f i) A = ∑ i ∈ s, realPolyEval (f i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realPolyEval]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, realPolyEval_add, ih]

/-- Continuous functional calculus on a real polynomial agrees with `realPolyEval`. -/
private theorem cfc_eval_eq_realPolyEval {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℝ[X]) :
    cfc (fun x : ℝ => p.eval x) A = realPolyEval p A := by
  have hfun : (fun x : ℝ => p.eval x) =
      fun x : ℝ => ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * x ^ k := by
    funext x
    rw [Polynomial.eval_eq_sum_range]
  rw [hfun, cfc_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cfc_const_mul (p.coeff k) (fun x : ℝ => x ^ k) A (continuousOn_spectrum_matrix A _),
    cfc_pow_id (R := ℝ) A k hA.isSelfAdjoint]
  ext i j
  simp [Complex.real_smul]

/-- Lagrange interpolation bridge: for any Hermitian matrix `A`, real function `f`, and finite
extra node set `S`, there exists a real polynomial `P` agreeing with `f` on `S` and satisfying
`cfc f A = realPolyEval P A`. -/
theorem exists_realPoly_cfc_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (S : Finset ℝ) :
    ∃ P : ℝ[X], (∀ x ∈ S, P.eval x = f x) ∧ cfc f A = realPolyEval P A := by
  classical
  let T : Finset ℝ := A.finite_real_spectrum.toFinset ∪ S
  let P : ℝ[X] := ∑ v ∈ T, C (f v) * ∏ w ∈ T.erase v, C ((v - w)⁻¹) * (X - C w)
  have hP_eval (x : ℝ) (hx : x ∈ T) : P.eval x = f x := by
    rw [← Polynomial.coe_evalRingHom]
    simp only [P, map_sum, map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.sum_eq_single x]
    · rw [Finset.prod_eq_one fun w hw =>
          inv_mul_cancel₀ (sub_ne_zero.mpr (mem_erase.mp hw).1.symm), mul_one]
    · intro v _ hvx
      rw [Finset.prod_eq_zero (mem_erase.mpr ⟨hvx.symm, hx⟩) (by simp), mul_zero]
    · intro h; exact (h hx).elim
  refine ⟨P, fun x hx => hP_eval x (mem_union_right _ hx), ?_⟩
  rw [← cfc_eval_eq_realPolyEval hA P]
  exact cfc_congr fun r hr =>
    (hP_eval r (mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hr))).symm

/-- Diagonal-conjugation formula for `cfc`: if `U` is Hermitian involutive (`Uᴴ = U`, `U * U = 1`),
then `cfc f (U * diagonal d * U) = U * diagonal (f ∘ d) * U`. -/
theorem cfc_conj_diagonal {U : Matrix ι ι ℂ} (hUh : U.IsHermitian) (hU2 : U * U = 1)
    (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (U * diagonal (fun s => (d s : ℂ)) * U) =
      U * diagonal (fun s => (f (d s) : ℂ)) * U := by
  let D : Matrix ι ι ℂ := diagonal fun s => (d s : ℂ)
  have hDh : D.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [D, diagonal_conjTranspose]
    congr 1; funext s; simp
  have hUmem : U ∈ unitary (Matrix ι ι ℂ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hUh.eq, hU2]
    exact ⟨rfl, rfl⟩
  let u : unitary (Matrix ι ι ℂ) := ⟨U, hUmem⟩
  have hconj : U * D * U = (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u).toStarAlgHom D := by
    simp [u, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, hUh.eq, Matrix.mul_assoc]
  have hφ_cont : Continuous (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u).toStarAlgHom := by
    have heq : (⇑(Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u).toStarAlgHom) =
        fun X : Matrix ι ι ℂ => U * X * U := by
      ext X i j
      simp [u, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, hUh.eq,
        Matrix.mul_assoc]
    rw [heq]
    fun_prop
  rw [hconj, ← StarAlgHom.map_cfc (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u).toStarAlgHom f D
    (hf := continuousOn_spectrum_matrix D f) (hφ := hφ_cont)]
  have hcfcD : cfc f D = diagonal fun s => (f (d s) : ℂ) := by
    classical
    obtain ⟨P, hP_eval, hcfcP⟩ := exists_realPoly_cfc_eq hDh f (univ.image d)
    rw [hcfcP, realPolyEval]
    ext s t
    simp only [D, diagonal_pow, Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    split_ifs with hst
    · subst hst
      rw [← hP_eval (d s) (mem_image_of_mem d (mem_univ s)), Polynomial.eval_eq_sum_range,
        Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => by simp [Complex.ofReal_mul, Complex.ofReal_pow]
    · simp
  simp [u, hcfcD, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, hUh.eq,
    Matrix.mul_assoc]

private noncomputable def taylorPoly (d : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d + 1), C (((Nat.factorial j : ℝ))⁻¹) * X ^ j

private theorem natDegree_taylorPoly_le (d : ℕ) : (taylorPoly d).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
  compute_degree!

private theorem realPolyEval_taylorPoly_comp {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (c : ℝ) (N : ℕ) :
    realPolyEval ((taylorPoly N).comp (C (-c) * X)) A =
      ∑ j ∈ Finset.range (N + 1), (((-c) ^ j / (Nat.factorial j : ℝ)) : ℂ) • A ^ j := by
  rw [← cfc_eval_eq_realPolyEval hA]
  have hfun : (fun x : ℝ => ((taylorPoly N).comp (C (-c) * X)).eval x) =
      fun x : ℝ => ∑ j ∈ Finset.range (N + 1), ((-c) ^ j / (Nat.factorial j : ℝ)) * x ^ j := by
    funext x
    rw [Polynomial.eval_comp, ← Polynomial.coe_evalRingHom]
    simp only [taylorPoly, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, div_eq_inv_mul]; ring
  rw [hfun, cfc_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cfc_const_mul _ (fun x : ℝ => x ^ j) A (continuousOn_spectrum_matrix A _),
    cfc_pow_id (R := ℝ) A j hA.isSelfAdjoint]
  ext a b
  simp [Complex.real_smul]

private theorem exists_normBound_matExp_sub_taylorPoly {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      NormBound (matExp ((-c) • A) - realPolyEval ((taylorPoly N).comp (C (-c) * X)) A) δ := by
  have hlim (i : ι) :
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        |Real.exp (-c * hA.eigenvalues i) -
          ((taylorPoly N).comp (C (-c) * X)).eval (hA.eigenvalues i)| ≤ δ := by
    have hhas : HasSum (fun j : ℕ => (-c * hA.eigenvalues i) ^ j / (Nat.factorial j : ℝ))
        (Real.exp (-c * hA.eigenvalues i)) := by
      simpa only [Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (-c * hA.eigenvalues i)
    have htend := hhas.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N₀, hN₀⟩ := htend δ hδ
    refine ⟨N₀, fun N hN => ?_⟩
    have hdist := (hN₀ (N + 1) (by omega)).le
    rw [Real.dist_eq, abs_sub_comm] at hdist
    refine hdist.trans_eq' ?_
    congr 2
    rw [Polynomial.eval_comp, ← Polynomial.coe_evalRingHom]
    simp only [taylorPoly, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun j _ => by rw [div_eq_inv_mul]
  choose N_of hN_of using hlim
  refine ⟨Finset.univ.sup N_of, fun N hN => ?_⟩
  have heq : matExp ((-c) • A) - realPolyEval ((taylorPoly N).comp (C (-c) * X)) A =
      cfc (fun x : ℝ => Real.exp (-c * x) - ((taylorPoly N).comp (C (-c) * X)).eval x) A := by
    rw [matExp_smul_eq_cfc hA (-c), ← cfc_eval_eq_realPolyEval hA,
      cfc_sub _ _ A (continuousOn_spectrum_matrix A _) (continuousOn_spectrum_matrix A _)]
  rw [heq]
  exact normBound_cfc_of_abs_le hA hδ.le fun i =>
    hN_of i N ((Finset.le_sup (mem_univ i)).trans hN)

private theorem pow_succ_mul_conProj_eq {n ℓ : ℕ}
    {W : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ} {M : ℝ}
    (hW : CondensateBounded n ℓ W M) (r k : ℕ)
    (hshift : W ^ k * conProj n ℓ r = conProj n ℓ (r + 2 * k) * W ^ k * conProj n ℓ r) :
    W ^ (k + 1) * conProj n ℓ r =
      (conProj n ℓ (r + 2 * (k + 1)) * W * conProj n ℓ (r + 2 * k)) *
        (W ^ k * conProj n ℓ r) := by
  calc W ^ (k + 1) * conProj n ℓ r
      = W * (W ^ k * conProj n ℓ r) := by rw [pow_succ', Matrix.mul_assoc]
    _ = (W * conProj n ℓ (r + 2 * k)) * (W ^ k * conProj n ℓ r) := by
        rw [hshift]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (conProj n ℓ (r + 2 * k)) (conProj n ℓ (r + 2 * k)),
          conProj_mul_self]
    _ = (conProj n ℓ (r + 2 * (k + 1)) * W * conProj n ℓ (r + 2 * k)) *
          (W ^ k * conProj n ℓ r) := by
        rw [hW.2.2 (r + 2 * k), show r + 2 * k + 2 = r + 2 * (k + 1) by omega]

/-- Iterated shift property of a condensate-bounded operator:
`W^k * Con_r = Con_{r + 2k} * W^k * Con_r`. -/
theorem pow_mul_conProj_shift {n ℓ : ℕ}
    {W : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ} {M : ℝ}
    (hW : CondensateBounded n ℓ W M) (r : ℕ) :
    ∀ k : ℕ, W ^ k * conProj n ℓ r = conProj n ℓ (r + 2 * k) * W ^ k * conProj n ℓ r
  | 0 => by simp
  | k + 1 => by
    have ih := pow_mul_conProj_shift hW r k
    rw [pow_succ_mul_conProj_eq hW r k ih]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (conProj n ℓ (r + 2 * k)), ← ih, ← Matrix.mul_assoc W, ← pow_succ']

private theorem normBound_pow_mul_conProj {n ℓ : ℕ}
    {W : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hW : CondensateBounded n ℓ W M) (r : ℕ) :
    ∀ j : ℕ, NormBound (W ^ j * conProj n ℓ r)
      ((2 * M) ^ j * (Nat.factorial j : ℝ) * (Nat.choose (r / 2 + 1 + j) j : ℝ))
  | 0 => by
    simpa only [pow_zero, Matrix.one_mul, Nat.factorial_zero, Nat.cast_one, mul_one,
      Nat.choose_zero_right] using normBound_conProj n ℓ r
  | j + 1 => by
    have heq : W ^ (j + 1) * conProj n ℓ r =
        (conProj n ℓ (r + 2 * (j + 1)) * W * conProj n ℓ (r + 2 * (j + 1))) *
          (W ^ j * conProj n ℓ r) := by
      rw [pow_succ_mul_conProj_eq hW r j (pow_mul_conProj_shift hW r j)]
      rw [← conProj_mul_conProj_of_ge (show r + 2 * j ≤ r + 2 * (j + 1) by omega)]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (conProj n ℓ (r + 2 * j)), ← pow_mul_conProj_shift hW r j]
    rw [heq]
    have hb := (hW.2.1 (r + 2 * (j + 1))).mul (normBound_pow_mul_conProj hM hW r j)
    refine hb.mono ?_
    have hlin : ((r + 2 * (j + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((r / 2 + 1 + (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show r + 2 * (j + 1) + 1 ≤ 2 * (r / 2 + 1 + (j + 1)) by omega)
    have hch : (Nat.choose (r / 2 + 1 + (j + 1)) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        ((r / 2 + 1 + (j + 1) : ℕ) : ℝ) * (Nat.choose (r / 2 + 1 + j) j : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (r / 2 + 1 + j) j).symm
    have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
      exact_mod_cast Nat.factorial_succ j
    have hnn : 0 ≤ (2 * M) ^ j * (Nat.factorial j : ℝ) * (Nat.choose (r / 2 + 1 + j) j : ℝ) := by
      positivity
    calc M * ((r + 2 * (j + 1) + 1 : ℕ) : ℝ) *
          ((2 * M) ^ j * (Nat.factorial j : ℝ) * (Nat.choose (r / 2 + 1 + j) j : ℝ))
        ≤ M * (2 * ((r / 2 + 1 + (j + 1) : ℕ) : ℝ)) *
          ((2 * M) ^ j * (Nat.factorial j : ℝ) * (Nat.choose (r / 2 + 1 + j) j : ℝ)) := by
          gcongr
      _ = (2 * M) ^ (j + 1) * (Nat.factorial j : ℝ) *
          (((r / 2 + 1 + (j + 1) : ℕ) : ℝ) * (Nat.choose (r / 2 + 1 + j) j : ℝ)) := by
          rw [pow_succ]; ring
      _ = (2 * M) ^ (j + 1) * (Nat.factorial j : ℝ) *
          ((Nat.choose (r / 2 + 1 + (j + 1)) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
          rw [hch]
      _ = (2 * M) ^ (j + 1) * (Nat.factorial (j + 1) : ℝ) *
          (Nat.choose (r / 2 + 1 + (j + 1)) (j + 1) : ℝ) := by
          rw [hfac]; ring

/-- Two condensate-bounded operators that agree on `Con_{r + 2 * deg p}` have identical polynomial
actions on `Con_r`. -/
theorem realPolyEval_eq_of_agree_on_conProj {n ℓ r R : ℕ}
    {W₁ W₂ : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ} {M : ℝ}
    (hW₁ : CondensateBounded n ℓ W₁ M) (hW₂ : CondensateBounded n ℓ W₂ M)
    (hagree : conProj n ℓ R * W₁ * conProj n ℓ R = conProj n ℓ R * W₂ * conProj n ℓ R)
    (p : ℝ[X]) (hR : r + 2 * p.natDegree ≤ R) :
    realPolyEval p W₁ * conProj n ℓ r = realPolyEval p W₂ * conProj n ℓ r := by
  have hpow : ∀ k : ℕ, k ≤ p.natDegree → W₁ ^ k * conProj n ℓ r = W₂ ^ k * conProj n ℓ r := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hstep (A : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)
          (hA : CondensateBounded n ℓ A M) :
          A ^ (k + 1) * conProj n ℓ r =
            (conProj n ℓ (r + 2 * (k + 1)) * (conProj n ℓ R * A * conProj n ℓ R) *
              conProj n ℓ (r + 2 * k)) * (A ^ k * conProj n ℓ r) := by
        rw [pow_succ_mul_conProj_eq hA r k (pow_mul_conProj_shift hA r k)]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (conProj n ℓ (r + 2 * (k + 1))) (conProj n ℓ R),
          conProj_mul_conProj_of_le (show r + 2 * (k + 1) ≤ R by omega),
          ← Matrix.mul_assoc (conProj n ℓ R) (conProj n ℓ (r + 2 * k)),
          conProj_mul_conProj_of_ge (show r + 2 * k ≤ R by omega)]
      rw [hstep W₁ hW₁, hstep W₂ hW₂, hagree, ih (Nat.le_of_succ_le hk)]
  simp only [realPolyEval, Matrix.sum_mul, Matrix.smul_mul]
  exact Finset.sum_congr rfl fun k hk => by
    rw [hpow k (by rw [mem_range] at hk; omega)]

private theorem normBound_taylorPoly_tail_mul_conProj {n ℓ r d N : ℕ} (hN : d ≤ N)
    {W : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ} {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hMc : 4 * M * c ≤ 1 / 2)
    (hW : CondensateBounded n ℓ W M) :
    NormBound
      ((realPolyEval ((taylorPoly N).comp (C (-c) * X)) W -
        realPolyEval ((taylorPoly d).comp (C (-c) * X)) W) * conProj n ℓ r)
      ((2 : ℝ) ^ (r / 2 + 1) / (2 : ℝ) ^ d) := by
  have hWh := hW.1.isHermitian
  rw [realPolyEval_taylorPoly_comp hWh c N, realPolyEval_taylorPoly_comp hWh c d]
  have hdiff :
      (∑ j ∈ Finset.range (N + 1), (((-c) ^ j / (Nat.factorial j : ℝ)) : ℂ) • W ^ j -
       ∑ j ∈ Finset.range (d + 1), (((-c) ^ j / (Nat.factorial j : ℝ)) : ℂ) • W ^ j) *
        conProj n ℓ r =
      ∑ j ∈ Finset.Ico (d + 1) (N + 1),
        (((-c) ^ j / (Nat.factorial j : ℝ) : ℝ) : ℂ) • (W ^ j * conProj n ℓ r) := by
    have hsub := Finset.sum_range_add_sum_Ico
      (fun j => (((-c) ^ j / (Nat.factorial j : ℝ) : ℝ) : ℂ) • W ^ j) (Nat.add_le_add_right hN 1)
    have hcast : ∀ M : ℕ,
        ∑ j ∈ Finset.range (M + 1), (((-c) ^ j / (Nat.factorial j : ℝ)) : ℂ) • W ^ j =
        ∑ j ∈ Finset.range (M + 1), (((-c) ^ j / (Nat.factorial j : ℝ) : ℝ) : ℂ) • W ^ j :=
      fun _ => Finset.sum_congr rfl fun j _ => by simp
    rw [hcast N, hcast d, ← hsub, add_sub_cancel_left, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Matrix.smul_mul ..
  rw [hdiff]
  intro φ
  have hvec :
      (∑ j ∈ Finset.Ico (d + 1) (N + 1),
        (((-c) ^ j / (Nat.factorial j : ℝ) : ℝ) : ℂ) •
          (W ^ j * conProj n ℓ r)).toEuclideanLin φ =
      ∑ j ∈ Finset.Ico (d + 1) (N + 1),
        (((-c) ^ j / (Nat.factorial j : ℝ) : ℝ) : ℂ) •
          (W ^ j * conProj n ℓ r).toEuclideanLin φ := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  rw [hvec]
  have hterm (j : ℕ) :
      ‖((((-c) ^ j / (Nat.factorial j : ℝ)) : ℝ) : ℂ) • (W ^ j * conProj n ℓ r).toEuclideanLin φ‖ ≤
        ((2 : ℝ) ^ (r / 2 + 1) * (1 / 2 : ℝ) ^ j) * ‖φ‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
      abs_of_nonneg hc, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (normBound_pow_mul_conProj hM hW r j φ)
      (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hfac_ne : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hchoose_le : (Nat.choose (r / 2 + 1 + j) j : ℝ) ≤ (2 : ℝ) ^ (r / 2 + 1 + j) := by
      have hnat : Nat.choose (r / 2 + 1 + j) j ≤ 2 ^ (r / 2 + 1 + j) := by
        rw [← Nat.sum_range_choose (r / 2 + 1 + j)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
      exact_mod_cast hnat
    calc c ^ j / (Nat.factorial j : ℝ) *
          ((2 * M) ^ j * (Nat.factorial j : ℝ) * (Nat.choose (r / 2 + 1 + j) j : ℝ))
        = (2 * M * c) ^ j * (Nat.choose (r / 2 + 1 + j) j : ℝ) := by
          rw [mul_pow, mul_pow]
          field_simp [hfac_ne]
          ring
      _ ≤ (2 * M * c) ^ j * (2 : ℝ) ^ (r / 2 + 1 + j) := by gcongr
      _ = (2 : ℝ) ^ (r / 2 + 1) * (4 * M * c) ^ j := by
          rw [pow_add, mul_left_comm, ← mul_pow]
          congr 2
          ring
      _ ≤ (2 : ℝ) ^ (r / 2 + 1) * (1 / 2 : ℝ) ^ j := by gcongr
  have hgeom : ∑ j ∈ Finset.Ico (d + 1) (N + 1), (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ d := by
    have hmul : ∑ j ∈ Finset.Ico (d + 1) (N + 1), (1 / 2 : ℝ) ^ j =
        (1 / 2 : ℝ) ^ (d + 1) * ∑ k ∈ Finset.range (N - d), (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - (d + 1)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [mem_Ico] at hj
        rw [mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        rw [mem_Ico] at hj₁ hj₂
        omega
      · intro k hk
        rw [mem_range] at hk
        exact ⟨d + 1 + k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [mem_Ico] at hj
        rw [← pow_add]
        congr 1
        omega
    have h2 : ∑ k ∈ Finset.range (N - d), (1 / 2 : ℝ) ^ k ≤ 2 := by
      have hg := geom_sum_mul (1 / 2 : ℝ) (N - d)
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (N - d) := by positivity
      linarith
    rw [hmul, pow_succ]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) d]
  calc ‖∑ j ∈ Finset.Ico (d + 1) (N + 1),
          ((((-c) ^ j / (Nat.factorial j : ℝ)) : ℝ) : ℂ) • (W ^ j * conProj n ℓ r).toEuclideanLin φ‖
      ≤ ∑ j ∈ Finset.Ico (d + 1) (N + 1), ((2 : ℝ) ^ (r / 2 + 1) * (1 / 2 : ℝ) ^ j) * ‖φ‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
    _ = ((2 : ℝ) ^ (r / 2 + 1) * ∑ j ∈ Finset.Ico (d + 1) (N + 1), (1 / 2 : ℝ) ^ j) * ‖φ‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ((2 : ℝ) ^ (r / 2 + 1) * (1 / 2 : ℝ) ^ d) * ‖φ‖ := by gcongr
    _ = ((2 : ℝ) ^ (r / 2 + 1) / (2 : ℝ) ^ d) * ‖φ‖ := by rw [one_div, inv_pow, div_eq_mul_inv]

private theorem normBound_matExp_sub_taylorPoly_mul_conProj {n ℓ r d : ℕ}
    {W : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ} {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hMc : 4 * M * c ≤ 1 / 2)
    (hW : CondensateBounded n ℓ W M) :
    NormBound
      ((matExp ((-c) • W) - realPolyEval ((taylorPoly d).comp (C (-c) * X)) W) * conProj n ℓ r)
      ((2 : ℝ) ^ (r / 2 + 1) / (2 : ℝ) ^ d) := by
  intro φ
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨N₀, hN₀⟩ :=
    exists_normBound_matExp_sub_taylorPoly hW.1.isHermitian c (show 0 < δ / (‖φ‖ + 1) by positivity)
  let N : ℕ := max d N₀
  have hcfc : NormBound
      ((matExp ((-c) • W) - realPolyEval ((taylorPoly N).comp (C (-c) * X)) W) * conProj n ℓ r)
      (δ / (‖φ‖ + 1)) := by
    simpa only [mul_one] using (hN₀ N (le_max_right d N₀)).mul (normBound_conProj n ℓ r)
  have htail := normBound_taylorPoly_tail_mul_conProj (le_max_left d N₀) hM hc hMc hW (r := r)
  have hsplit :
      ((matExp ((-c) • W) - realPolyEval ((taylorPoly d).comp (C (-c) * X)) W) * conProj n ℓ r) =
      ((matExp ((-c) • W) - realPolyEval ((taylorPoly N).comp (C (-c) * X)) W) * conProj n ℓ r) +
      ((realPolyEval ((taylorPoly N).comp (C (-c) * X)) W -
        realPolyEval ((taylorPoly d).comp (C (-c) * X)) W) * conProj n ℓ r) := by
    simp only [Matrix.sub_mul]
    abel
  rw [hsplit]
  have htri := (hcfc.add htail) φ
  have hδ_le : δ / (‖φ‖ + 1) * ‖φ‖ ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg φ]
  linarith

end PolyEvalAndTaylor

/-! ### Chebyshev monomial approximation (Facts 10.1–10.2) and flat exponential (Lemma 10.2) -/

section ChebyshevAndFlat

/-- Truncated degree-`d` Chebyshev expansion of `X^s` ([SachdevaVishnoi2014], Theorem 3.3). -/
private noncomputable def tCheby (s d : ℕ) : ℝ[X] :=
  ((2 : ℝ) ^ s)⁻¹ • ∑ j ∈ Finset.range (s + 1),
    if (2 * (j : ℤ) - (s : ℤ)).natAbs ≤ d then
      (Nat.choose s j : ℝ) • Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) - (s : ℤ))
    else 0

private theorem natDegree_tCheby_le (s d : ℕ) : (tCheby s d).natDegree ≤ d := by
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_sum_le _ _).trans ?_)
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun j _ => ?_⟩
  dsimp only [Function.comp_apply]
  split_ifs with h
  · exact (Polynomial.natDegree_smul_le _ _).trans
      ((Polynomial.Chebyshev.natDegree_T (R := ℝ) _).le.trans h)
  · simp

private theorem X_pow_eq_sum_chebyshevT :
    ∀ s : ℕ, (X : ℝ[X]) ^ s =
      ((2 : ℝ) ^ s)⁻¹ • ∑ j ∈ Finset.range (s + 1),
        (Nat.choose s j : ℝ) • Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) - (s : ℤ))
  | 0 => by simp
  | s + 1 => by
    rw [pow_succ', X_pow_eq_sum_chebyshevT s, mul_smul_comm, pow_succ', mul_inv]
    have h2X (k : ℤ) : (2 : ℝ) • (X * Polynomial.Chebyshev.T ℝ k) =
        Polynomial.Chebyshev.T ℝ (k + 1) + Polynomial.Chebyshev.T ℝ (k - 1) := by
      have h := Polynomial.Chebyshev.T_add_one ℝ k
      rw [show (2 : ℝ) • (X * Polynomial.Chebyshev.T ℝ k) =
        2 * X * Polynomial.Chebyshev.T ℝ k by
          rw [Algebra.smul_def, Polynomial.algebraMap_eq, map_ofNat, mul_assoc]]
      linear_combination -h
    let T := Polynomial.Chebyshev.T ℝ
    have hmul : (2 : ℝ) • (X * ∑ j ∈ Finset.range (s + 1),
          (Nat.choose s j : ℝ) • T (2 * (j : ℤ) - (s : ℤ))) =
        ∑ j ∈ Finset.range (s + 2),
          (Nat.choose (s + 1) j : ℝ) • T (2 * (j : ℤ) - ((s + 1 : ℕ) : ℤ)) := by
      rw [Finset.mul_sum, Finset.smul_sum]
      have hstep (j : ℕ) :
          (2 : ℝ) • (X * ((Nat.choose s j : ℝ) • T (2 * (j : ℤ) - (s : ℤ)))) =
          (Nat.choose s j : ℝ) • T (2 * ((j + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) +
          (Nat.choose s j : ℝ) • T (2 * (j : ℤ) - ((s + 1 : ℕ) : ℤ)) := by
        rw [mul_smul_comm, smul_comm, h2X, smul_add]
        congr 2 <;> congr 1 <;> push_cast <;> ring
      simp_rw [hstep, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (fun j =>
          (Nat.choose (s + 1) j : ℝ) • T (2 * (j : ℤ) - ((s + 1 : ℕ) : ℤ))),
        Finset.sum_range_succ (fun j =>
          (Nat.choose s j : ℝ) • T (2 * ((j + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ))),
        Finset.sum_range_succ' (fun j =>
          (Nat.choose s j : ℝ) • T (2 * (j : ℤ) - ((s + 1 : ℕ) : ℤ)))]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul, Nat.cast_zero,
        mul_zero, zero_sub]
      have hcomb :
          ∑ k ∈ Finset.range s,
            (Nat.choose s k : ℝ) • T (2 * ((k + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) +
          ∑ k ∈ Finset.range s,
            (Nat.choose s (k + 1) : ℝ) • T (2 * ((k + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) =
          ∑ k ∈ Finset.range s,
            (Nat.choose (s + 1) (k + 1) : ℝ) • T (2 * ((k + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← add_smul, ← Nat.cast_add, ← Nat.choose_succ_succ]
      have hlast : (Nat.choose (s + 1) (s + 1) : ℝ) •
          T (2 * ((s + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) =
          T (2 * ((s + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) := by simp
      rw [Finset.sum_range_succ (fun k =>
          (Nat.choose (s + 1) (k + 1) : ℝ) • T (2 * ((k + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ))),
        hlast, ← hcomb]
      abel
    rw [← smul_smul, smul_comm (2 : ℝ)⁻¹ ((2 : ℝ) ^ s)⁻¹, ← hmul, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one]

private theorem binom_cosh_identity (s : ℕ) (α : ℝ) :
    ((2 : ℝ) ^ s)⁻¹ * ∑ j ∈ Finset.range (s + 1),
        (Nat.choose s j : ℝ) * Real.exp (α * (2 * (j : ℝ) - (s : ℝ))) =
      (Real.cosh α) ^ s := by
  have hbin : ∑ j ∈ Finset.range (s + 1),
        (Nat.choose s j : ℝ) * Real.exp (α * (2 * (j : ℝ) - (s : ℝ))) =
      (Real.exp α + Real.exp (-α)) ^ s := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
      mul_comm _ (Nat.choose s j : ℝ)]
    congr 2
    rw [Nat.cast_sub hj_le]
    ring
  rw [hbin, Real.cosh_eq, div_pow, div_eq_inv_mul]

private theorem abs_pow_sub_tCheby_le {s d : ℕ} (hs : 1 ≤ s) {x : ℝ} (hx : |x| ≤ 1) :
    |x ^ s - (tCheby s d).eval x| ≤ 2 * Real.exp (-((d : ℝ) ^ 2 / (2 * (s : ℝ)))) := by
  have hT_le (k : ℤ) : |(Polynomial.Chebyshev.T ℝ k).eval x| ≤ 1 := by
    have hcos : Real.cos (Real.arccos x) = x :=
      Real.cos_arccos (neg_le_of_abs_le hx) (le_of_abs_le hx)
    rw [← hcos, Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  have hdiff : x ^ s - (tCheby s d).eval x =
      ((2 : ℝ) ^ s)⁻¹ * ∑ j ∈ Finset.range (s + 1),
        if d < (2 * (j : ℤ) - (s : ℤ)).natAbs then
          (Nat.choose s j : ℝ) * (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) - (s : ℤ))).eval x
        else 0 := by
    have hX := congrArg (Polynomial.eval x) (X_pow_eq_sum_chebyshevT s)
    rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_smul, ← Polynomial.coe_evalRingHom,
      map_sum] at hX
    rw [hX, tCheby, Polynomial.eval_smul, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (2 * (j : ℤ) - (s : ℤ)).natAbs ≤ d
    · rw [ite_eq_left h, ite_eq_right (Nat.not_lt.mpr h), sub_self]
    · rw [ite_eq_right h, ite_eq_left (Nat.lt_of_not_ge h), Polynomial.eval_zero, sub_zero,
        Polynomial.eval_smul, smul_eq_mul]
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  set t : ℝ := (d : ℝ) / (s : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have htail_le :
      ∑ j ∈ Finset.range (s + 1),
        (if d < (2 * (j : ℤ) - (s : ℤ)).natAbs then (Nat.choose s j : ℝ) else 0) ≤
      Real.exp (-((d : ℝ) ^ 2 / (s : ℝ))) *
        (∑ j ∈ Finset.range (s + 1),
            (Nat.choose s j : ℝ) * Real.exp (t * (2 * (j : ℝ) - (s : ℝ))) +
         ∑ j ∈ Finset.range (s + 1),
            (Nat.choose s j : ℝ) * Real.exp (-t * (2 * (j : ℝ) - (s : ℝ)))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hgt
    · have hge : (d : ℝ) ≤ |2 * (j : ℝ) - (s : ℝ)| := by
        have h1 : (d : ℝ) ≤ ((2 * (j : ℤ) - (s : ℤ)).natAbs : ℝ) := by exact_mod_cast hgt.le
        have h2 : ((2 * (j : ℤ) - (s : ℤ)).natAbs : ℝ) = |2 * (j : ℝ) - (s : ℝ)| := by
          rw [show (2 * (j : ℝ) - (s : ℝ)) = ((2 * (j : ℤ) - (s : ℤ) : ℤ) : ℝ) by push_cast; rfl,
            ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        linarith
      have hexp_ge : Real.exp ((d : ℝ) ^ 2 / (s : ℝ)) ≤
          Real.exp (t * (2 * (j : ℝ) - (s : ℝ))) + Real.exp (-t * (2 * (j : ℝ) - (s : ℝ))) := by
        rw [show (d : ℝ) ^ 2 / (s : ℝ) = t * (d : ℝ) by simp only [t]; ring]
        rcases le_or_gt 0 (2 * (j : ℝ) - (s : ℝ)) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hge
          have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge ht_nn)
          linarith [Real.exp_pos (-t * (2 * (j : ℝ) - (s : ℝ)))]
        · rw [abs_of_neg hneg] at hge
          have h1 := Real.exp_le_exp.mpr
            (show t * (d : ℝ) ≤ -t * (2 * (j : ℝ) - (s : ℝ)) by nlinarith)
          linarith [Real.exp_pos (t * (2 * (j : ℝ) - (s : ℝ)))]
      have hmul := mul_le_mul_of_nonneg_left hexp_ge
        (show 0 ≤ Real.exp (-((d : ℝ) ^ 2 / (s : ℝ))) * (Nat.choose s j : ℝ) by positivity)
      rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      linarith
    · positivity
  have hcosh : (Real.cosh t) ^ s ≤ Real.exp ((d : ℝ) ^ 2 / (2 * (s : ℝ))) := by
    calc (Real.cosh t) ^ s
        ≤ (Real.exp (t ^ 2 / 2)) ^ s := pow_le_pow_left₀ (Real.cosh_pos t).le
          (Real.cosh_le_exp_half_sq t) s
      _ = Real.exp ((s : ℝ) * (t ^ 2 / 2)) := (Real.exp_natCast_mul s (t ^ 2 / 2)).symm
      _ = Real.exp ((d : ℝ) ^ 2 / (2 * (s : ℝ))) := by
          congr 1; simp only [t]; field_simp [hs_pos.ne']
  calc ((2 : ℝ) ^ s)⁻¹ * |∑ j ∈ Finset.range (s + 1),
          if d < (2 * (j : ℤ) - (s : ℤ)).natAbs then
            (Nat.choose s j : ℝ) * (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) - (s : ℤ))).eval x
          else 0|
      ≤ ((2 : ℝ) ^ s)⁻¹ * ∑ j ∈ Finset.range (s + 1),
          (if d < (2 * (j : ℤ) - (s : ℤ)).natAbs then (Nat.choose s j : ℝ) else 0) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
        split_ifs
        · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hT_le _)
        · simp
    _ ≤ Real.exp (-((d : ℝ) ^ 2 / (s : ℝ))) * ((Real.cosh t) ^ s + (Real.cosh (-t)) ^ s) := by
        have h1 := mul_le_mul_of_nonneg_left htail_le (show 0 ≤ ((2 : ℝ) ^ s)⁻¹ by positivity)
        rw [mul_left_comm, mul_add, binom_cosh_identity s t, binom_cosh_identity s (-t)] at h1
        exact h1
    _ = 2 * Real.exp (-((d : ℝ) ^ 2 / (s : ℝ))) * (Real.cosh t) ^ s := by
        rw [Real.cosh_neg]; ring
    _ ≤ 2 * Real.exp (-((d : ℝ) ^ 2 / (s : ℝ))) * Real.exp ((d : ℝ) ^ 2 / (2 * (s : ℝ))) := by
        gcongr
    _ = 2 * Real.exp (-((d : ℝ) ^ 2 / (2 * (s : ℝ)))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem polyL1Norm_chebyshevT_le (k : ℤ) :
    polyL1Norm (Polynomial.Chebyshev.T ℝ k) ≤ (3 : ℝ) ^ k.natAbs := by
  rw [← Polynomial.Chebyshev.T_natAbs ℝ k]
  generalize k.natAbs = m
  suffices h : ∀ n : ℕ, polyL1Norm (Polynomial.Chebyshev.T ℝ n) ≤ (3 : ℝ) ^ n ∧
      polyL1Norm (Polynomial.Chebyshev.T ℝ (n + 1 : ℕ)) ≤ (3 : ℝ) ^ (n + 1) from (h m).1
  intro n
  induction n with
  | zero =>
    constructor
    · simp [polyL1Norm]
    · simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, polyL1Norm,
        Polynomial.natDegree_X, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Polynomial.coeff_X_zero, abs_zero, Polynomial.coeff_X_one, abs_one, pow_one]
      norm_num
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hrec : Polynomial.Chebyshev.T ℝ ((n + 1 + 1 : ℕ) : ℤ) =
        C (2 : ℝ) * (X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)) -
          Polynomial.Chebyshev.T ℝ (n : ℤ) := by
      have h := Polynomial.Chebyshev.T_add_two ℝ (n : ℤ)
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two,
        map_ofNat, mul_assoc] using h
    rw [hrec]
    calc polyL1Norm (C (2 : ℝ) * (X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)) -
            Polynomial.Chebyshev.T ℝ (n : ℤ))
        ≤ polyL1Norm (C (2 : ℝ) * (X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ))) +
            polyL1Norm (Polynomial.Chebyshev.T ℝ (n : ℤ)) := polyL1Norm_sub_le _ _
      _ = 2 * polyL1Norm (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)) +
            polyL1Norm (Polynomial.Chebyshev.T ℝ (n : ℤ)) := by
          rw [polyL1Norm_C_mul, polyL1Norm_X_mul, abs_of_nonneg (by norm_num)]
      _ ≤ 2 * (3 : ℝ) ^ (n + 1) + (3 : ℝ) ^ n := by linarith [ih.1, ih.2]
      _ ≤ (3 : ℝ) ^ (n + 2) := by
          have hnn : 0 ≤ (3 : ℝ) ^ n := by positivity
          rw [pow_succ, pow_succ, pow_succ]
          linarith

private theorem polyL1Norm_tCheby_le (s d : ℕ) : polyL1Norm (tCheby s d) ≤ (3 : ℝ) ^ d := by
  rw [tCheby, polyL1Norm_smul, abs_of_nonneg (by positivity)]
  calc ((2 : ℝ) ^ s)⁻¹ * polyL1Norm (∑ j ∈ Finset.range (s + 1),
          if (2 * (j : ℤ) - (s : ℤ)).natAbs ≤ d then
            (Nat.choose s j : ℝ) • Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) - (s : ℤ))
          else 0)
      ≤ ((2 : ℝ) ^ s)⁻¹ * ∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * (3 : ℝ) ^ d := by
        refine mul_le_mul_of_nonneg_left ((polyL1Norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
        split_ifs with h
        · rw [polyL1Norm_smul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            ((polyL1Norm_chebyshevT_le _).trans (pow_le_pow_right₀ (by norm_num) h))
            (Nat.cast_nonneg _)
        · simp [polyL1Norm]
    _ = ((2 : ℝ) ^ s)⁻¹ * ((2 : ℝ) ^ s * (3 : ℝ) ^ d) := by
        rw [← Finset.sum_mul]
        have hsum : ∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) = (2 : ℝ) ^ s := by
          exact_mod_cast Nat.sum_range_choose s
        rw [hsum]
    _ = (3 : ℝ) ^ d := by field_simp

/-- Degree parameter `L(ε) = max 1 ⌈ln(4 / ε)⌉` for `flatPoly`. -/
noncomputable def flatLogParam (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.log (4 / ε)))

/-- Antitonicity of `flatLogParam` in `ε`: smaller error requires a larger log parameter. -/
theorem flatLogParam_anti {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    flatLogParam ε₂ ≤ flatLogParam ε₁ := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le hle
  exact max_le_max_left 1 (Nat.ceil_mono (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) hε₁ hle)))

/-- Elementary logarithmic upper bound `flatLogParam ε ≤ max 1 M` whenever `4 / ε ≤ 2 ^ M`. -/
theorem flatLogParam_le_of_le_two_pow {ε : ℝ} {M : ℕ} (hε : 0 < ε)
    (h : 4 / ε ≤ (2 : ℝ) ^ M) : flatLogParam ε ≤ max 1 M := by
  have hlog2 : Real.log 2 ≤ 1 := by
    calc Real.log 2 ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      _ = 1 := Real.log_exp 1
  have hlog : Real.log (4 / ε) ≤ (M : ℝ) := by
    calc Real.log (4 / ε) ≤ Real.log ((2 : ℝ) ^ M) := Real.log_le_log (by positivity) h
      _ = (M : ℝ) * Real.log 2 := Real.log_pow 2 M
      _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg M)
      _ = (M : ℝ) := mul_one _
  exact max_le_max_left 1 (Nat.ceil_le.mpr hlog)

/-- Exponential decay bound for `flatLogParam`: `exp(-flatLogParam ε) ≤ ε / 4` for `0 < ε`. -/
theorem exp_neg_flatLogParam_le {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-(flatLogParam ε : ℝ)) ≤ ε / 4 := by
  have hlog : Real.log (4 / ε) ≤ (flatLogParam ε : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  calc Real.exp (-(flatLogParam ε : ℝ))
      ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.mpr (by linarith)
    _ = (4 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ = ε / 4 := by field_simp

/-- Base-4 decay bound for `flatLogParam`: `(4 : ℝ)⁻¹ ^ flatLogParam ε ≤ exp(-flatLogParam ε)`. -/
theorem inv_four_pow_le_exp_neg (L : ℕ) : (4 : ℝ)⁻¹ ^ L ≤ Real.exp (-(L : ℝ)) := by
  have h4e : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
  rw [Real.exp_neg, ← mul_one (L : ℝ), Real.exp_natCast_mul L 1, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((inv_le_inv₀ (by norm_num) (Real.exp_pos 1)).mpr h4e) L

/-- Degree parameter of `flatPoly M r ε`. -/
noncomputable def flatPolyDeg (M : ℝ) (r : ℕ) (ε : ℝ) : ℕ :=
  r / 2 + 1 + 32 * max 1 (Nat.ceil M) * flatLogParam ε + 2 * flatLogParam ε

/-- Definitional formula for `flatPolyDeg`. -/
theorem flatPolyDeg_eq (M : ℝ) (r : ℕ) (ε : ℝ) :
    flatPolyDeg M r ε =
      r / 2 + 1 + 32 * max 1 (Nat.ceil M) * flatLogParam ε + 2 * flatLogParam ε := by rfl

/-- Flat polynomial approximation `Flat_{ε, M, r}(z)` to `exp(-z)` on the `r`-condensate subspace
([Narayanan2024]; [BostanciHaferkampNirkheZhandry2026], Lemma 10.2). -/
noncomputable def flatPoly (M : ℝ) (r : ℕ) (ε : ℝ) : ℝ[X] :=
  let L := flatLogParam ε
  let m := max 1 (Nat.ceil M)
  let d' := 16 * m * L
  let w := 128 * m ^ 2 * L
  let d := flatPolyDeg M r ε
  ∑ k ∈ Finset.range (d' + 1),
    C ((tCheby w d').coeff k) * (taylorPoly d).comp (C (-((k : ℝ) / (w : ℝ))) * X)

/-- Degree bound for `flatPoly M r ε`. -/
theorem natDegree_flatPoly_le (M : ℝ) (r : ℕ) (ε : ℝ) :
    (flatPoly M r ε).natDegree ≤ flatPolyDeg M r ε := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k _ => ?_⟩
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_comp_le).trans
      (by
        have h1 : (C (-((k : ℝ) / ((128 * max 1 (Nat.ceil M) ^ 2 * flatLogParam ε : ℕ) : ℝ))) *
            (X : ℝ[X])).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        exact (Nat.mul_le_mul (natDegree_taylorPoly_le _) h1).trans_eq (mul_one _)))

private theorem cfc_tCheby_exp_eq_sum_matExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W.IsHermitian) (w d' : ℕ) :
    cfc (fun x : ℝ => (tCheby w d').eval (Real.exp (-x / (w : ℝ)))) W =
      ∑ k ∈ Finset.range (d' + 1),
        ((tCheby w d').coeff k : ℂ) • matExp ((-((k : ℝ) / (w : ℝ))) • W) := by
  have hfun : (fun x : ℝ => (tCheby w d').eval (Real.exp (-x / (w : ℝ)))) =
      fun x : ℝ => ∑ k ∈ Finset.range (d' + 1),
        (tCheby w d').coeff k * Real.exp (-((k : ℝ) / (w : ℝ)) * x) := by
    funext x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_tCheby_le w d'))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_natCast_mul]
    congr 2
    ring
  rw [hfun, cfc_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cfc_const_mul _ _ W (continuousOn_spectrum_matrix W _), ← matExp_smul_eq_cfc hW]
  ext a b
  simp [Complex.real_smul]

private theorem normBound_matExp_neg_sub_cfc_tCheby {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W.PosSemidef) {w d' : ℕ} (hw : 1 ≤ w) :
    NormBound
      (matExp (-W) - cfc (fun x : ℝ => (tCheby w d').eval (Real.exp (-x / (w : ℝ)))) W)
      (2 * Real.exp (-((d' : ℝ) ^ 2 / (2 * (w : ℝ))))) := by
  have hWh := hW.isHermitian
  have hmat : matExp (-W) = cfc (fun x : ℝ => (Real.exp (-x / (w : ℝ))) ^ w) W := by
    have h1 := matExp_smul_eq_cfc hWh (-1 : ℝ)
    rw [neg_one_smul] at h1
    rw [h1]
    refine cfc_congr fun x _ => ?_
    rw [← Real.exp_natCast_mul]
    have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1
    field_simp [hw_ne]
  rw [hmat, ← cfc_sub (fun x : ℝ => (Real.exp (-x / (w : ℝ))) ^ w)
    (fun x : ℝ => (tCheby w d').eval (Real.exp (-x / (w : ℝ)))) W
    (continuousOn_spectrum_matrix W _) (continuousOn_spectrum_matrix W _)]
  refine normBound_cfc_of_abs_le hWh (by positivity) fun i => ?_
  have heig_nn : 0 ≤ hWh.eigenvalues i := hW.eigenvalues_nonneg i
  have hu_mem : |Real.exp (-hWh.eigenvalues i / (w : ℝ))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  exact abs_pow_sub_tCheby_le (d := d') hw hu_mem

private theorem flatPoly_tail_le_exp_neg (r d' L : ℕ) :
    (3 : ℝ) ^ d' * ((2 : ℝ) ^ (r / 2 + 1) / (2 : ℝ) ^ ((r / 2 + 1) + 2 * d' + 2 * L)) ≤
      Real.exp (-(L : ℝ)) := by
  have hd_eq : (2 : ℝ) ^ ((r / 2 + 1) + 2 * d' + 2 * L) =
      (2 : ℝ) ^ (r / 2 + 1) * (4 : ℝ) ^ d' * (4 : ℝ) ^ L := by
    rw [pow_add, pow_add, pow_mul (2 : ℝ) 2 d', pow_mul (2 : ℝ) 2 L]; norm_num
  have h34 : (3 : ℝ) ^ d' / (4 : ℝ) ^ d' ≤ 1 := by
    rw [← div_pow]; exact pow_le_one₀ (by positivity) (by norm_num)
  rw [hd_eq]
  have hsimp : (3 : ℝ) ^ d' * ((2 : ℝ) ^ (r / 2 + 1) /
      ((2 : ℝ) ^ (r / 2 + 1) * (4 : ℝ) ^ d' * (4 : ℝ) ^ L)) =
      ((3 : ℝ) ^ d' / (4 : ℝ) ^ d') * (4 : ℝ)⁻¹ ^ L := by
    have hne : (2 : ℝ) ^ (r / 2 + 1) ≠ 0 := by positivity
    rw [inv_pow]; field_simp [hne]
  rw [hsimp]
  calc ((3 : ℝ) ^ d' / (4 : ℝ) ^ d') * (4 : ℝ)⁻¹ ^ L
      ≤ 1 * Real.exp (-(L : ℝ)) :=
        mul_le_mul h34 (inv_four_pow_le_exp_neg L) (by positivity) zero_le_one
    _ = Real.exp (-(L : ℝ)) := one_mul _

private theorem normBound_cfc_tCheby_sub_flatPoly_mul_conProj {n ℓ r : ℕ}
    {W : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ} {M ε : ℝ}
    (hM : 0 ≤ M) (hε0 : 0 < ε) (hW : CondensateBounded n ℓ W M) :
    let L := flatLogParam ε
    let m := max 1 (Nat.ceil M)
    let d' := 16 * m * L
    let w := 128 * m ^ 2 * L
    NormBound
      ((cfc (fun x : ℝ => (tCheby w d').eval (Real.exp (-x / (w : ℝ)))) W -
        realPolyEval (flatPoly M r ε) W) * conProj n ℓ r) (ε / 2) := by
  intro L m d' w
  set d := flatPolyDeg M r ε
  have hL1 : 1 ≤ L := le_max_left _ _
  have hm1 : 1 ≤ m := le_max_left _ _
  have hMm : M ≤ (m : ℝ) := (Nat.le_ceil M).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hw1 : 1 ≤ w := Nat.mul_pos (Nat.mul_pos (by norm_num) (one_le_pow₀ hm1)) hL1
  have hexp_L : Real.exp (-(L : ℝ)) ≤ ε / 4 := exp_neg_flatLogParam_le hε0
  rw [cfc_tCheby_exp_eq_sum_matExp hW.1.isHermitian w d']
  have hflat_eq : realPolyEval (flatPoly M r ε) W =
      ∑ k ∈ Finset.range (d' + 1),
        ((tCheby w d').coeff k : ℂ) •
          realPolyEval ((taylorPoly d).comp (C (-((k : ℝ) / (w : ℝ))) * X)) W := by
    dsimp only [flatPoly]
    simp only [realPolyEval_sum, realPolyEval_C_mul]
    rfl
  rw [hflat_eq, ← Finset.sum_sub_distrib, Matrix.sum_mul]
  intro φ
  have hvec :
      (∑ k ∈ Finset.range (d' + 1),
        (((tCheby w d').coeff k : ℂ) • matExp ((-((k : ℝ) / (w : ℝ))) • W) -
         ((tCheby w d').coeff k : ℂ) •
           realPolyEval ((taylorPoly d).comp (C (-((k : ℝ) / (w : ℝ))) * X)) W) *
          conProj n ℓ r).toEuclideanLin φ =
      ∑ k ∈ Finset.range (d' + 1),
        ((tCheby w d').coeff k : ℂ) •
          ((matExp ((-((k : ℝ) / (w : ℝ))) • W) -
            realPolyEval ((taylorPoly d).comp (C (-((k : ℝ) / (w : ℝ))) * X)) W) *
            conProj n ℓ r).toEuclideanLin φ := by
    simp only [← smul_sub, Matrix.smul_mul, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply]
  rw [hvec]
  have hterm (k : ℕ) (hk : k ∈ Finset.range (d' + 1)) :
      ‖((tCheby w d').coeff k : ℂ) •
        ((matExp ((-((k : ℝ) / (w : ℝ))) • W) -
          realPolyEval ((taylorPoly d).comp (C (-((k : ℝ) / (w : ℝ))) * X)) W) *
          conProj n ℓ r).toEuclideanLin φ‖ ≤
        |(tCheby w d').coeff k| * ((2 : ℝ) ^ (r / 2 + 1) / (2 : ℝ) ^ d) * ‖φ‖ := by
    have hk_le : (k : ℝ) ≤ (d' : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk))
    have hMc : 4 * M * ((k : ℝ) / (w : ℝ)) ≤ 1 / 2 := by
      have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw1
      rw [mul_div_assoc', div_le_iff₀ hw_pos]
      have h1 : 4 * M * (k : ℝ) ≤ 4 * (m : ℝ) * (d' : ℝ) := by gcongr
      have h2 : 4 * (m : ℝ) * (d' : ℝ) = (1 / 2 : ℝ) * (w : ℝ) := by
        simp only [d', w]
        push_cast
        ring
      linarith
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (normBound_matExp_sub_taylorPoly_mul_conProj hM (by positivity) hMc hW φ) (abs_nonneg _)
  calc ‖∑ k ∈ Finset.range (d' + 1), _‖
      ≤ (∑ k ∈ Finset.range (d' + 1), |(tCheby w d').coeff k|) *
          ((2 : ℝ) ^ (r / 2 + 1) / (2 : ℝ) ^ d) * ‖φ‖ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ (3 : ℝ) ^ d' * ((2 : ℝ) ^ (r / 2 + 1) / (2 : ℝ) ^ d) * ‖φ‖ := by
        have hL1 : ∑ k ∈ Finset.range (d' + 1), |(tCheby w d').coeff k| ≤ (3 : ℝ) ^ d' := by
          rw [← polyL1Norm_eq_sum_of_natDegree_le (natDegree_tCheby_le w d')]
          exact polyL1Norm_tCheby_le w d'
        gcongr
    _ ≤ (ε / 2) * ‖φ‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hd_nat : d = (r / 2 + 1) + 2 * d' + 2 * L := by
          simp only [d, flatPolyDeg, d']
          ring
        rw [hd_nat]
        exact (flatPoly_tail_le_exp_neg r d' L).trans (by linarith)

/-- Intermediate step (after [BostanciHaferkampNirkheZhandry2026], Lemma 10.2): for an
`M`-condensate-bounded operator `W` (`0 ≤ M`) and `0 < ε`, `flatPoly M r ε` approximates
`matExp (-W)` on `Con_r` within error `ε`. -/
theorem normBound_matExp_neg_sub_flatPoly_mul_conProj {n ℓ r : ℕ}
    {W : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ} {M ε : ℝ}
    (hM : 0 ≤ M) (hε0 : 0 < ε) (hW : CondensateBounded n ℓ W M) :
    NormBound ((matExp (-W) - realPolyEval (flatPoly M r ε) W) * conProj n ℓ r) ε := by
  set L := flatLogParam ε
  set m := max 1 (Nat.ceil M)
  set d' := 16 * m * L
  set w := 128 * m ^ 2 * L
  have hL1 : 1 ≤ L := le_max_left _ _
  have hm1 : 1 ≤ m := le_max_left _ _
  have hw1 : 1 ≤ w := Nat.mul_pos (Nat.mul_pos (by norm_num) (one_le_pow₀ hm1)) hL1
  have hexp_L : Real.exp (-(L : ℝ)) ≤ ε / 4 := exp_neg_flatLogParam_le hε0
  have hpart1 :
      NormBound
        ((matExp (-W) - cfc (fun x : ℝ => (tCheby w d').eval (Real.exp (-x / (w : ℝ)))) W) *
          conProj n ℓ r) (ε / 2) := by
    have hratio : ((d' : ℝ) ^ 2 / (2 * (w : ℝ))) = (L : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [d', w]
      push_cast
      field_simp [hm_ne, hL_ne]
      ring
    have hb : NormBound
        (matExp (-W) - cfc (fun x : ℝ => (tCheby w d').eval (Real.exp (-x / (w : ℝ)))) W)
        (ε / 2) :=
      (normBound_matExp_neg_sub_cfc_tCheby hW.1 (d' := d') hw1).mono (by rw [hratio]; linarith)
    simpa only [mul_one] using hb.mul (normBound_conProj n ℓ r)
  have hpart2 := normBound_cfc_tCheby_sub_flatPoly_mul_conProj (r := r) hM hε0 hW
  have hsplit : (matExp (-W) - realPolyEval (flatPoly M r ε) W) * conProj n ℓ r =
      (matExp (-W) - cfc (fun x : ℝ => (tCheby w d').eval (Real.exp (-x / (w : ℝ)))) W) *
        conProj n ℓ r +
      (cfc (fun x : ℝ => (tCheby w d').eval (Real.exp (-x / (w : ℝ)))) W -
        realPolyEval (flatPoly M r ε) W) * conProj n ℓ r := by
    simp only [Matrix.sub_mul]
    abel
  rw [hsplit]
  simpa only [add_halves] using hpart1.add hpart2

end ChebyshevAndFlat

end Cslib.Quantum.CompressedOracle.SecondQuantization
