/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Polynomial
import CslibFrontier.Foundations.Data.Polynomial.Chebyshev
import CslibFrontier.Logics.Propositional.CNF.Restrict
import CslibFrontier.Logics.Propositional.DNF.ModelCount
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Klivans–Servedio upper bound on the threshold degree of DNFs and CNFs

Every `s`-term DNF (or `s`-clause CNF) on `n` Boolean variables is a polynomial threshold function
(`BitString.IsPTF`) of degree `O(n^{1/3} log s)` [KlivansServedio2004]. Combined with the
Minsky–Papert `Ω(n^{1/3})` lower bound for DNFs [MinskyPapert1969], this pins down the worst-case
threshold degree of polynomial-size DNFs up to a logarithmic factor.

The proof follows [KlivansServedio2004] in three stages:

1. **Chebyshev amplification for narrow DNFs** (`BitString.isPTF_dnf_of_width_le`): for a
   `k`-DNF of `s` terms, counting the falsified literals `v_t(x) ∈ {0, 1, …, k}` of each term `t`
   gives a degree-`1` function on the cube. Rescaling into `[-1, 1]` on `{1, …, k}` and composing
   with the Chebyshev polynomial `T_{m · u}` of degree `m · u` where `m = ⌊√k⌋ + 1` and
   `u = ⌊log₂(2s)⌋ + 1` produces a degree-`O(√k · log s)` polynomial bounded in `[-1, 1]` whenever
   `t` is falsified and at least `2s` whenever `t` is satisfied. Subtracting the sum of these term
   polynomials from `s + 1/2` sign-represents the DNF.
2. **Asymmetric literal branching** (`BitString.isPTF_of_update`): if restricting a Boolean
   function `f` by `x_i = !b` has PTF degree at most `d₁` and restricting by `x_i = b` has PTF
   degree at most `d₂`, then `f` has PTF degree at most `max (d₁ + 1) d₂`, witnessed by
   `M · 1_{[x_i = !b]} · p₁ + p₂` for `M` larger than `max |p₂| / min |p₁|`.
3. **Heavy-literal decision tree for long terms** (`BitString.isPTF_dnf_of_card_le_cube`,
   `BitString.exists_isPTF_dnf_rpow`): after removing inconsistent terms and deduplicating
   literals, choose the threshold `k = b²` with `n ≤ b³`. Whenever any term has length `> k`,
   double counting yields a literal occurring in at least a `(k + 1) / (2n)` fraction of the long
   terms. Setting that literal to `false` drops its fraction of long terms and decrements the
   left-rank budget `R` by `1`, while setting it to `true` preserves `R` and eliminates a variable;
   once `R = 0`, no long terms remain and stage 1 finishes with degree `O(b · log s)`.

## Main results

* `Cslib.BitString.isPTF_of_update`: asymmetric literal branching, `deg ≤ max (d₁ + 1) d₂`.
* `Cslib.BitString.isPTF_dnf_of_width_le`, `Cslib.BitString.isPTF_cnf_of_width_le`: every
  `s`-term `k`-DNF (and `s`-clause `k`-CNF) has PTF degree at most
  `(⌊√k⌋ + 1) · (⌊log₂(2s)⌋ + 1)`.
* `Cslib.BitString.isPTF_dnf_of_card_le_cube`, `Cslib.BitString.isPTF_cnf_of_card_le_cube`:
  Klivans–Servedio's theorem in parametric cube form: if `1 ≤ b` and `|ι| ≤ b³`, every `s`-term
  DNF (or `s`-clause CNF) on `ι` has PTF degree at most `(3b + 1) · (⌊log₂(2s)⌋ + 1)`.
* `Cslib.BitString.exists_isPTF_dnf_rpow`, `Cslib.BitString.exists_isPTF_cnf_rpow`: the
  `O(n^{1/3} log s)` form with `Real.rpow`.

## References

* [A. R. Klivans, R. A. Servedio, *Learning DNF in Time
  `2^{\tilde{O}(n^{1/3})}`*][KlivansServedio2004]
* [M. Minsky, S. Papert, *Perceptrons*][MinskyPapert1969]
-/

public section

namespace Cslib.BitString

open Finset Logic.PL Polynomial Polynomial.Chebyshev
open Cslib.ForMathlib.Polynomial.Chebyshev (one_add_sq_mul_le_eval_T)
open scoped BigOperators

variable {ι : Type*}

/-! ### Low-degree bridge and asymmetric literal branching -/

/-- Indicator of a literal being falsified by `x`: `0` when satisfied (`x l.1 = l.2`) and `1` when
falsified (`x l.1 = !l.2`). -/
private def litViolation (l : Literal ι) (x : ι → Bool) : ℝ :=
  if l.2 then 1 - bitVal ℝ (x l.1) else bitVal ℝ (x l.1)

private theorem litViolation_mem_lowDegree (l : Literal ι) :
    litViolation l ∈ lowDegree ℝ ι 1 := by
  cases h : l.2
  · exact (show litViolation l = fun x => bitVal ℝ (x l.1) from
      funext fun x => by simp [litViolation, h]) ▸ bitVal_mem_lowDegree (R := ℝ) l.1
  · exact (show litViolation l = 1 - fun x => bitVal ℝ (x l.1) from
      funext fun x => by simp [litViolation, h]) ▸
      one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) l.1)

private theorem litViolation_eq_zero {l : Literal ι} {x : ι → Bool} (h : x l.1 = l.2) :
    litViolation l x = 0 := by
  cases hl : l.2 <;> simp [litViolation, hl, h]

private theorem litViolation_eq_one {l : Literal ι} {x : ι → Bool} (h : x l.1 ≠ l.2) :
    litViolation l x = 1 := by
  cases hx : x l.1 <;> cases hl : l.2 <;> simp_all [litViolation]

private theorem litViolation_nonneg (l : Literal ι) (x : ι → Bool) : 0 ≤ litViolation l x := by
  cases hx : x l.1 <;> cases hl : l.2 <;> simp [litViolation, hx, hl]

private theorem litViolation_le_one (l : Literal ι) (x : ι → Bool) : litViolation l x ≤ 1 := by
  cases hx : x l.1 <;> cases hl : l.2 <;> simp [litViolation, hx, hl]

section Branching

variable [Fintype ι] [DecidableEq ι]

/-- A nowhere-vanishing real function of degree at most `d` matching the signs of `f` witnesses
`IsPTF d f`. -/
private theorem isPTF_of_mem_lowDegree {d : ℕ} {f : (ι → Bool) → Bool} {p : (ι → Bool) → ℝ}
    (hpdeg : p ∈ lowDegree ℝ ι d) (hp : ∀ x, 0 < signVal (f x) * p x) : IsPTF d f :=
  isPTF_iff.2 ⟨p, fun _ hS => fourierCoeff_eq_zero_of_mem_lowDegree hpdeg hS, hp⟩

/-- Every constant Boolean function is a degree-`0` polynomial threshold function. -/
private theorem isPTF_zero_const (c : Bool) : IsPTF 0 (fun _ : ι → Bool => c) :=
  isPTF_of_mem_lowDegree (const_mem_lowDegree 0 (signVal c)) fun _ => by
    rw [signVal_mul_self]
    exact one_pos

/-- **Asymmetric literal branching for polynomial threshold functions** [KlivansServedio2004]:
if restricting `f` at coordinate `i` to `!b` has PTF degree at most `d₁` and restricting at `i` to
`b` has PTF degree at most `d₂`, then `f` has PTF degree at most `max (d₁ + 1) d₂`. -/
theorem isPTF_of_update {d₁ d₂ : ℕ} {f : (ι → Bool) → Bool} (i : ι) (b : Bool)
    (h₁ : IsPTF d₁ fun x => f (Function.update x i (!b)))
    (h₂ : IsPTF d₂ fun x => f (Function.update x i b)) :
    IsPTF (max (d₁ + 1) d₂) f := by
  obtain ⟨p₁, hp₁F, hp₁pos⟩ := isPTF_iff.1 h₁
  obtain ⟨p₂, hp₂F, hp₂pos⟩ := isPTF_iff.1 h₂
  have hne : (Finset.univ : Finset (ι → Bool)).Nonempty := univ_nonempty
  set δ : ℝ := Finset.univ.inf' hne fun x => |p₁ x|
  have hδpos : 0 < δ := (Finset.lt_inf'_iff hne).2 fun x _ =>
    signVal_mul_eq_abs (fun y => (hp₁pos y).le) x ▸ hp₁pos x
  set B : ℝ := (∑ x : ι → Bool, |p₂ x|) + 1
  have hBgt (x : ι → Bool) : |p₂ x| < B := by
    linarith [Finset.single_le_sum (fun y _ => abs_nonneg (p₂ y)) (mem_univ x)]
  set M : ℝ := B / δ
  have hMpos : 0 < M :=
    div_pos (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos) hδpos
  let p : (ι → Bool) → ℝ := M • (litViolation (i, b) * p₁) + p₂
  have hpdeg : p ∈ lowDegree ℝ ι (max (d₁ + 1) d₂) := Submodule.add_mem _
    (lowDegree_mono (le_max_left _ _) (Submodule.smul_mem _ M (Nat.add_comm 1 d₁ ▸
      mul_mem_lowDegree (litViolation_mem_lowDegree (i, b))
        (mem_lowDegree_iff_fourierCoeff_eq_zero.2 hp₁F))))
    (lowDegree_mono (le_max_right _ _) (mem_lowDegree_iff_fourierCoeff_eq_zero.2 hp₂F))
  refine isPTF_of_mem_lowDegree hpdeg fun x => ?_
  by_cases hx : x i = b
  · have hupd : Function.update x i b = x := Function.update_eq_self_iff.2 hx.symm
    simpa only [p, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      litViolation_eq_zero (l := (i, b)) hx, zero_mul, mul_zero, zero_add, hupd] using hp₂pos x
  · have hupd : Function.update x i (!b) = x :=
      Function.update_eq_self_iff.2 (by cases h' : x i <;> cases b <;> simp_all)
    have h1 : δ ≤ signVal (f x) * p₁ x := by
      have habs := signVal_mul_eq_abs (fun y => (hp₁pos y).le) x
      rw [hupd] at habs
      exact habs ▸ Finset.inf'_le (fun y => |p₁ y|) (mem_univ x)
    have h2 : -B < signVal (f x) * p₂ x := by
      have habs : |signVal (f x) * p₂ x| = |p₂ x| := by rw [abs_mul, abs_signVal, one_mul]
      linarith [(abs_le.1 habs.le).1, hBgt x]
    have hpx : p x = M * p₁ x + p₂ x := by simp [p, litViolation_eq_one (l := (i, b)) hx]
    have hmul_le : B ≤ M * (signVal (f x) * p₁ x) :=
      div_mul_cancel₀ B hδpos.ne' ▸ mul_le_mul_of_nonneg_left h1 hMpos.le
    rw [hpx, mul_add]
    linarith

end Branching

/-! ### Chebyshev amplification for bounded-width DNFs and CNFs -/

/-- For `y ≥ 2`, the Chebyshev polynomial `T_t` grows at least as fast as `2 ^ t`. -/
private theorem two_pow_le_eval_T (t : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    (2 : ℝ) ^ t ≤ (T ℝ t).eval y := by
  suffices h : ∀ k : ℕ,
      (2 : ℝ) ^ k ≤ (T ℝ k).eval y ∧ 2 * (T ℝ k).eval y ≤ (T ℝ (k + 1 : ℕ)).eval y from (h t).1
  intro k
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih
    have hpow : (2 : ℝ) ^ (k + 1) ≤ (T ℝ (k + 1 : ℕ)).eval y := by
      rw [pow_succ']
      linarith
    refine ⟨hpow, ?_⟩
    have hrec : (T ℝ (k + 2 : ℕ)).eval y =
        2 * y * (T ℝ (k + 1 : ℕ)).eval y - (T ℝ k).eval y := by
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, T_add_two]
      simp [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
    have hpos : 0 ≤ (T ℝ (k + 1 : ℕ)).eval y := (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1)).trans hpow
    nlinarith

/-- The number of literals of `t` falsified by `x`, viewed as a degree-`1` real function on the
cube. -/
private def termViolations (t : Term ι) (x : ι → Bool) : ℝ :=
  ∑ j : Fin t.length, litViolation t[j] x

private theorem termViolations_mem_lowDegree (t : Term ι) :
    termViolations t ∈ lowDegree ℝ ι 1 :=
  (show termViolations t = ∑ j : Fin t.length, litViolation t[j] from
    funext fun x => by simp [termViolations]) ▸
    sum_mem_lowDegree Finset.univ fun j _ => litViolation_mem_lowDegree t[j]

private theorem termViolations_eq_zero_of_eval {t : Term ι} {x : ι → Bool}
    (ht : t.eval x = true) : termViolations t x = 0 :=
  Finset.sum_eq_zero fun j _ =>
    litViolation_eq_zero ((Term.eval_eq_true_iff x t).1 ht t[j] (List.getElem_mem j.isLt))

private theorem one_le_termViolations_of_eval_false {t : Term ι} {x : ι → Bool}
    (ht : t.eval x = false) : 1 ≤ termViolations t x := by
  have hnot : ¬ ∀ l ∈ t, x l.1 = l.2 := fun hall =>
    Bool.false_ne_true (ht.symm.trans ((Term.eval_eq_true_iff x t).2 hall))
  push Not at hnot
  obtain ⟨l, hl, hne⟩ := hnot
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  exact (litViolation_eq_one hne).symm ▸ Finset.single_le_sum
    (f := fun i : Fin t.length => litViolation t[i] x) (fun i _ => litViolation_nonneg t[i] x)
    (mem_univ ⟨j, hj⟩)

private theorem termViolations_le_length (t : Term ι) (x : ι → Bool) :
    termViolations t x ≤ t.length :=
  (Finset.sum_le_sum fun j _ => litViolation_le_one t[j] x).trans_eq (by simp)

section WidthBounds

variable [Fintype ι] [DecidableEq ι]

/-- Combine term-wise amplifying polynomials `P t` into a PTF for `φ`: if each `P t` has degree at
most `d`, satisfies `|P t x| ≤ 1` when `t` is falsified, and satisfies `2 * φ.length ≤ P t x` when
`t` is satisfied, then `φ` has PTF degree at most `d`. -/
private theorem isPTF_dnf_of_termPoly {d : ℕ} {φ : DNF ι} (P : Term ι → (ι → Bool) → ℝ)
    (hdeg : ∀ t ∈ φ, P t ∈ lowDegree ℝ ι d)
    (hfalse : ∀ t ∈ φ, ∀ x, t.eval x = false → |P t x| ≤ 1)
    (htrue : ∀ t ∈ φ, ∀ x, t.eval x = true → 2 * (φ.length : ℝ) ≤ P t x) :
    IsPTF d fun x => φ.eval x := by
  let Q : (ι → Bool) → ℝ :=
    (fun _ => (φ.length : ℝ) + 1 / 2) - ∑ j : Fin φ.length, P φ[j]
  have hQdeg : Q ∈ lowDegree ℝ ι d :=
    Submodule.sub_mem _ (const_mem_lowDegree d _)
      (sum_mem_lowDegree Finset.univ fun j _ => hdeg φ[j] (List.getElem_mem j.isLt))
  refine isPTF_of_mem_lowDegree hQdeg fun x => ?_
  have hQx : Q x = (φ.length : ℝ) + 1 / 2 - ∑ j : Fin φ.length, P φ[j] x := by
    simp only [Q, Pi.sub_apply, Finset.sum_apply]
  cases hφ : φ.eval x
  · have hsum : ∑ j : Fin φ.length, P φ[j] x ≤ φ.length :=
      (Finset.sum_le_sum fun (j : Fin φ.length) _ =>
        (abs_le.1 (hfalse φ[j] (List.getElem_mem j.isLt) x
        (Bool.eq_false_iff.2 fun ht1 => Bool.false_ne_true (hφ.symm.trans
          ((DNF.eval_eq_true_iff x φ).2 ⟨φ[j], List.getElem_mem j.isLt, ht1⟩))))).2).trans_eq
        (by simp)
    rw [signVal_false, one_mul, hQx]
    linarith
  · obtain ⟨t, ht, htx⟩ := (DNF.eval_eq_true_iff x φ).1 hφ
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht
    let i₀ : Fin φ.length := ⟨idx, hidx⟩
    have hlo (j : Fin φ.length) : (-1 : ℝ) ≤ P φ[j] x := by
      cases htj : φ[j].eval x
      · exact (abs_le.1 (hfalse φ[j] (List.getElem_mem j.isLt) x htj)).1
      · linarith [htrue φ[j] (List.getElem_mem j.isLt) x htj, Nat.cast_nonneg (α := ℝ) φ.length]
    have hsum_neg : (-1 : ℝ) + ∑ _j ∈ Finset.univ.erase i₀, (-1 : ℝ) = -(φ.length : ℝ) := by
      rw [Finset.add_sum_erase Finset.univ (fun _ : Fin φ.length => (-1 : ℝ)) (mem_univ i₀),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin φ.length => P φ[j] x) (mem_univ i₀)
    have herase := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i₀) => hlo j
    have hhi := htrue φ[i₀] (List.getElem_mem hidx) x htx
    rw [signVal_true, neg_one_mul, hQx]
    linarith

/-- Chebyshev composition step of `isPTF_dnf_of_width_le` for width `k ≥ 2`. -/
private theorem isPTF_dnf_of_width_ge_two {k : ℕ} {φ : DNF ι} (hk2 : 2 ≤ k)
    (hw : ∀ t ∈ φ, t.length ≤ k) :
    IsPTF ((Nat.sqrt k + 1) * (Nat.log 2 (2 * φ.length) + 1)) fun x => φ.eval x := by
  set m : ℕ := Nat.sqrt k + 1
  set u : ℕ := Nat.log 2 (2 * φ.length) + 1
  have hksub : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  let aff : Term ι → (ι → Bool) → ℝ :=
    fun t x => ((k : ℝ) + 1 - 2 * termViolations t x) / ((k : ℝ) - 1)
  have haff_deg (t : Term ι) : aff t ∈ lowDegree ℝ ι 1 := by
    rw [show aff t = ((k : ℝ) - 1)⁻¹ •
        ((fun _ : ι → Bool => (k : ℝ) + 1) - (2 : ℝ) • termViolations t) from
      funext fun x => by simp only [aff, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (const_mem_lowDegree 1 _)
      (Submodule.smul_mem _ _ (termViolations_mem_lowDegree t)))
  refine isPTF_dnf_of_termPoly (P := fun t x => (T ℝ (m * u : ℕ)).eval (aff t x))
    (fun t _ => by
      simpa only [mul_one] using polynomial_eval_mem_lowDegree (haff_deg t)
        (by rw [natDegree_T, Int.natAbs_natCast])) ?_ ?_
  · intro t ht x htf
    have hv1 := one_le_termViolations_of_eval_false htf
    have hvk : termViolations t x ≤ k :=
      (termViolations_le_length t x).trans (Nat.cast_le.mpr (hw t ht))
    refine abs_eval_T_real_le_one (m * u : ℕ) ?_
    rw [abs_le, le_div_iff₀ hksub, div_le_iff₀ hksub]
    constructor <;> linarith
  · intro t _ x htt
    have haff0 : aff t x = 1 + 2 / ((k : ℝ) - 1) := by
      simp only [aff, termViolations_eq_zero_of_eval htt, mul_zero, sub_zero]
      field_simp
      ring
    have hkm : (k : ℝ) < (m : ℝ) ^ 2 := by
      exact_mod_cast (by simpa only [pow_two] using Nat.lt_succ_sqrt k : k < m ^ 2)
    have hTm : (2 : ℝ) ≤ (T ℝ m).eval (1 + 2 / ((k : ℝ) - 1)) := by
      have h1 := one_add_sq_mul_le_eval_T m (μ := 2 / ((k : ℝ) - 1)) (by positivity)
      have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (2 / ((k : ℝ) - 1)) := by
        rw [mul_div_assoc', le_div_iff₀ hksub]
        nlinarith
      linarith
    have h2u : 2 * (φ.length : ℝ) ≤ (2 : ℝ) ^ u := by
      exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two (2 * φ.length)).le
    rw [haff0, Nat.cast_mul, mul_comm (m : ℤ), T_mul, eval_comp]
    exact h2u.trans (two_pow_le_eval_T u hTm)

/-- **Chebyshev PTF upper bound for narrow DNFs** [KlivansServedio2004]: every `s`-term
`k`-DNF is a polynomial threshold function of degree at most `(⌊√k⌋ + 1) · (⌊log₂(2s)⌋ + 1)`. -/
theorem isPTF_dnf_of_width_le {k : ℕ} {φ : DNF ι} (hw : ∀ t ∈ φ, t.length ≤ k) :
    IsPTF ((Nat.sqrt k + 1) * (Nat.log 2 (2 * φ.length) + 1)) fun x => φ.eval x := by
  rcases eq_or_ne φ.length 0 with hφ0 | hφpos
  · exact List.eq_nil_of_length_eq_zero hφ0 ▸ (isPTF_zero_const false).mono (Nat.zero_le _)
  rcases lt_or_ge k 2 with hk2 | hk2
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hφpos)
      have htnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hw t ht))
      exact (show (fun x : ι → Bool => φ.eval x) = fun _ => true from
        funext fun x => (DNF.eval_eq_true_iff x φ).2 ⟨t, ht, htnil ▸ Term.eval_nil x⟩) ▸
        (isPTF_zero_const true).mono (Nat.zero_le _)
    · obtain rfl : k = 1 := by omega
      refine IsPTF.mono (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (isPTF_dnf_of_termPoly
        (P := fun t x => (2 * (φ.length : ℝ)) * (1 - termViolations t x))
        (fun t _ => Submodule.smul_mem _ (2 * (φ.length : ℝ))
          (one_sub_mem_lowDegree (termViolations_mem_lowDegree t))) ?_ fun t _ x htt => by
            rw [termViolations_eq_zero_of_eval htt, sub_zero, mul_one])
      intro t ht x htf
      have hv : termViolations t x = 1 := le_antisymm
        ((termViolations_le_length t x).trans (by exact_mod_cast hw t ht))
        (one_le_termViolations_of_eval_false htf)
      rw [hv, sub_self, mul_zero, abs_zero]
      exact zero_le_one
  · exact isPTF_dnf_of_width_ge_two hk2 hw

/-- Transfer a PTF bound across De Morgan duality from `φ.negate` (a DNF) to `φ` (a CNF). -/
private theorem isPTF_cnf_of_negate {d : ℕ} {φ : CNF ι}
    (h : IsPTF d fun x => φ.negate.eval x) : IsPTF d fun x => φ.eval x :=
  (show (fun x : ι → Bool => φ.eval x) = fun x => !φ.negate.eval x from
    funext fun x => by rw [CNF.eval_negate, Bool.not_not]) ▸ h.not

/-- **Chebyshev PTF upper bound for narrow CNFs** [KlivansServedio2004]: by De Morgan
duality, every `s`-clause `k`-CNF is a polynomial threshold function of degree at most
`(⌊√k⌋ + 1) · (⌊log₂(2s)⌋ + 1)`. -/
theorem isPTF_cnf_of_width_le {k : ℕ} {φ : CNF ι} (hw : ∀ c ∈ φ, c.length ≤ k) :
    IsPTF ((Nat.sqrt k + 1) * (Nat.log 2 (2 * φ.length) + 1)) fun x => φ.eval x :=
  isPTF_cnf_of_negate <| by
    simpa only [CNF.negate, List.length_map] using isPTF_dnf_of_width_le (k := k) (φ := φ.negate)
      fun _ ht => let ⟨c, hc, hct⟩ := List.mem_map.1 ht
        hct ▸ Clause.length_negate c ▸ hw c hc

end WidthBounds

/-! ### DNF simplification, variable restriction, and heavy literals -/

/-- The number of terms of `φ` with strictly more than `k` literals. -/
private def longCount (k : ℕ) (φ : DNF ι) : ℕ :=
  (φ.filter fun t => decide (k < t.length)).length

private theorem longCount_le_length (k : ℕ) (φ : DNF ι) : longCount k φ ≤ φ.length :=
  List.length_filter_le _ _

private theorem length_le_card_of_nodup_map_fst [Fintype ι] {t : Term ι}
    (hnd : (t.map Prod.fst).Nodup) : t.length ≤ Fintype.card ι := by
  classical
  rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_univ _

section Restrict

variable [DecidableEq ι]

/-- Restrict a DNF by setting variable `i` to `b`, via De Morgan duality with `CNF.restrict`. -/
private def dnfRestrict (i : ι) (b : Bool) (φ : DNF ι) : DNF ι :=
  (φ.negate.restrict i b).negate

private theorem dnfRestrict_eval (i : ι) (b : Bool) (φ : DNF ι) (x : ι → Bool) :
    (dnfRestrict i b φ).eval x = φ.eval (Function.update x i b) := by
  simp only [dnfRestrict, CNF.eval_negate, CNF.eval_restrict, DNF.eval_negate, Bool.not_not]

private theorem dnfRestrict_length_le (i : ι) (b : Bool) (φ : DNF ι) :
    (dnfRestrict i b φ).length ≤ φ.length := by
  simpa only [dnfRestrict, CNF.negate, DNF.negate, List.length_map] using
    CNF.length_restrict_le φ.negate i b

private theorem dnfRestrict_nodup_map_fst {i : ι} {b : Bool} {φ : DNF ι}
    (hnd : ∀ t ∈ φ, (t.map Prod.fst).Nodup) :
    ∀ t' ∈ dnfRestrict i b φ, (t'.map Prod.fst).Nodup := by
  intro t' ht'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht'
  obtain ⟨d, hd, -, rfl⟩ := CNF.mem_restrict.1 hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
  rw [Clause.map_fst_negate]
  exact ((show t.negate.map Prod.fst = t.map Prod.fst by
    simp [Term.negate, Function.comp_def]) ▸ hnd t ht).sublist (List.filter_sublist.map Prod.fst)

/-- The number of terms of `φ` with strictly more than `k` literals that contain literal `l`. -/
private def litCount (k : ℕ) (l : Literal ι) (φ : DNF ι) : ℕ :=
  (φ.filter fun t => decide (k < t.length ∧ l ∈ t)).length

private theorem longCount_dnfRestrict_not_add_litCount_le (k : ℕ) (i : ι) (val : Bool)
    (φ : DNF ι) :
    longCount k (dnfRestrict i (!val) φ) + litCount k (i, val) φ ≤ longCount k φ := by
  induction φ with
  | nil =>
    simp [dnfRestrict, DNF.negate, CNF.restrict, CNF.negate, longCount, litCount]
  | cons t φ ih =>
    have hcons : dnfRestrict i (!val) (t :: φ) =
        if (i, !val) ∈ t.negate then dnfRestrict i (!val) φ
        else Clause.negate (t.negate.filter (· ≠ (i, !!val))) :: dnfRestrict i (!val) φ := by
      simp only [dnfRestrict, DNF.negate, CNF.restrict, CNF.negate, List.map_cons,
        List.filter_cons, decide_not]
      split_ifs <;> simp_all
    have hmem_iff : (i, !val) ∈ t.negate ↔ (i, val) ∈ t := by
      simp only [Term.negate, List.mem_map, Prod.mk.injEq]
      exact ⟨fun ⟨l, hl, h1, h2⟩ => by rwa [← h1, ← Bool.not_inj h2],
        fun h => ⟨(i, val), h, rfl, rfl⟩⟩
    rw [hcons]
    by_cases hmem : (i, val) ∈ t
    · simp only [hmem_iff.2 hmem, ↓reduceIte, litCount, longCount, List.filter_cons, hmem,
        and_true] at ih ⊢
      split_ifs
      · simp only [List.length_cons]
        omega
      · exact ih
    · have hlen : (Clause.negate (t.negate.filter (· ≠ (i, !!val)))).length ≤ t.length :=
        (Clause.length_negate _).trans_le
          ((List.length_filter_le _ _).trans_eq (Term.length_negate t))
      simp only [mt hmem_iff.1 hmem, ↓reduceIte, litCount, longCount, List.filter_cons, hmem,
        and_false, decide_false, Bool.false_eq_true] at ih ⊢
      split_ifs <;> simp_all <;> omega

private theorem longCount_dnfRestrict_le (k : ℕ) (i : ι) (b : Bool) (φ : DNF ι) :
    longCount k (dnfRestrict i b φ) ≤ longCount k φ := by
  have h := longCount_dnfRestrict_not_add_litCount_le k i (!b) φ
  rw [Bool.not_not] at h
  omega

private theorem numVars_dnfRestrict_lt {i : ι} {b : Bool} {φ : DNF ι} (hi : i ∈ CNF.vars φ) :
    CNF.numVars (dnfRestrict i b φ) < CNF.numVars φ := by
  have hvars_dnf : CNF.vars φ.negate = CNF.vars φ := by
    simp [DNF.negate, CNF.vars, Term.negate, Function.comp_def]
  have hvars_cnf : CNF.vars (φ.negate.restrict i b).negate = CNF.vars (φ.negate.restrict i b) := by
    simp [CNF.negate, CNF.vars, Clause.negate, Function.comp_def]
  rw [dnfRestrict, CNF.numVars, hvars_cnf, CNF.numVars, ← hvars_dnf]
  exact CNF.numVars_restrict_lt (b := b) (hvars_dnf ▸ hi)

end Restrict

section MainKlivansServedio

variable [Fintype ι] [DecidableEq ι]

private theorem sum_litCount_eq (k : ℕ) {φ : DNF ι} (hnd : ∀ t ∈ φ, t.Nodup) :
    ∑ l : Literal ι, litCount k l φ =
      ((φ.filter fun t => decide (k < t.length)).map List.length).sum := by
  induction φ with
  | nil => simp [litCount]
  | cons t φ ih =>
    have ih' := ih fun s hs => hnd s (List.mem_cons_of_mem t hs)
    by_cases hlen : k < t.length
    · have hstep (l : Literal ι) :
          litCount k l (t :: φ) = (if l ∈ t then 1 else 0) + litCount k l φ := by
        by_cases hl : l ∈ t <;> simp [litCount, hlen, hl, Nat.add_comm]
      have hcard : (∑ l : Literal ι, if l ∈ t then 1 else 0) = t.length := by
        rw [← Finset.card_filter, ← List.toFinset_card_of_nodup (hnd t List.mem_cons_self)]
        exact congrArg Finset.card (Finset.ext fun _ => by simp)
      simp [hstep, Finset.sum_add_distrib, ih', hcard, hlen]
    · have hstep (l : Literal ι) : litCount k l (t :: φ) = litCount k l φ := by
        simp [litCount, hlen]
      simp [hstep, ih', hlen]

/-- **Heavy literal pigeonhole**: if every term of `φ` has no duplicate literals and at least one
term has length strictly greater than `k`, then some literal `(i, val)` occurs in at least a
`(k + 1) / (2 |ι|)` fraction of the long terms of `φ` (and in particular `i ∈ CNF.vars φ`). -/
private theorem exists_heavy_literal (k : ℕ) {φ : DNF ι} (hnd : ∀ t ∈ φ, t.Nodup)
    (hpos : 0 < longCount k φ) :
    ∃ l : Literal ι, l.1 ∈ CNF.vars φ ∧
      (k + 1) * longCount k φ ≤ 2 * Fintype.card ι * litCount k l φ := by
  have hsum_lb : (k + 1) * longCount k φ ≤ ∑ l : Literal ι, litCount k l φ := by
    rw [sum_litCount_eq k hnd]
    have hmul : ∀ ls : List (Term ι), (∀ t ∈ ls, k + 1 ≤ t.length) →
        (k + 1) * ls.length ≤ (ls.map List.length).sum := fun ls => by
      induction ls with
      | nil => simp
      | cons t ts ih =>
        intro hls
        have h1 := hls t List.mem_cons_self
        have h2 := ih fun s hs => hls s (List.mem_cons_of_mem t hs)
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add, mul_one]
        omega
    exact hmul _ fun t ht => of_decide_eq_true (List.mem_filter.1 ht).2
  have hsum_pos : 0 < ∑ l : Literal ι, litCount k l φ :=
    (Nat.mul_pos (Nat.succ_pos k) hpos).trans_le hsum_lb
  have hne : (Finset.univ : Finset (Literal ι)).Nonempty :=
    Finset.nonempty_of_ne_empty fun h => by simp [h] at hsum_pos
  obtain ⟨l₀, _, hl₀max⟩ := Finset.exists_max_image Finset.univ (fun l => litCount k l φ) hne
  have hbound : (k + 1) * longCount k φ ≤ 2 * Fintype.card ι * litCount k l₀ φ :=
    hsum_lb.trans <| (Finset.sum_le_sum fun l _ => hl₀max l (mem_univ l)).trans_eq <| by
      simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_bool]
      ring
  have hl₀pos : 0 < litCount k l₀ φ := Nat.pos_of_ne_zero fun h0 =>
    (Nat.mul_pos (Nat.succ_pos k) hpos).not_ge (by simpa only [h0, mul_zero] using hbound)
  obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos hl₀pos
  obtain ⟨htφ, hcond⟩ := List.mem_filter.1 ht
  exact ⟨l₀, CNF.mem_vars.2 ⟨t, htφ, l₀.2, (of_decide_eq_true hcond).2⟩, hbound⟩

/-! ### Klivans–Servedio main recursion and `O(n^{1/3} log s)` theorems -/

/-- Base case of the Klivans–Servedio recursion: if no term of `φ` has length `> k` and
`φ.length ≤ s`, then Chebyshev amplification gives degree at most `R + D`. -/
private theorem isPTF_dnf_of_longCount_eq_zero {k s R : ℕ} {φ : DNF ι}
    (hlen : φ.length ≤ s) (hL0 : longCount k φ = 0) :
    IsPTF (R + (Nat.sqrt k + 1) * (Nat.log 2 (2 * s) + 1)) fun x => φ.eval x := by
  have hw : ∀ t ∈ φ, t.length ≤ k := fun t ht => by
    by_contra hgt
    have := List.length_pos_of_mem (List.mem_filter (p := fun t : Term ι => decide (k < t.length)).2
      ⟨ht, decide_eq_true (Nat.lt_of_not_ge hgt)⟩)
    exact absurd hL0 this.ne'
  exact (isPTF_dnf_of_width_le hw).mono <|
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)).trans
      (Nat.le_add_left _ _)

/-- Left-branch invariant update: falsifying a heavy literal decrements the left-rank budget `R`
while preserving `(2 n - (k + 1)) ^ R * longCount k φ < (2 n) ^ R`. -/
private theorem longCount_dnfRestrict_not_inv {k R : ℕ} {i : ι} {val : Bool} {φ : DNF ι}
    (hkn : k < Fintype.card ι) (hRpos : 1 ≤ R)
    (hheavy : (k + 1) * longCount k φ ≤ 2 * Fintype.card ι * litCount k (i, val) φ)
    (hinv : (2 * Fintype.card ι - (k + 1)) ^ R * longCount k φ < (2 * Fintype.card ι) ^ R) :
    (2 * Fintype.card ι - (k + 1)) ^ (R - 1) * longCount k (dnfRestrict i (!val) φ) <
      (2 * Fintype.card ι) ^ (R - 1) := by
  set n := Fintype.card ι
  have hstep :
      2 * n * longCount k (dnfRestrict i (!val) φ) ≤ (2 * n - (k + 1)) * longCount k φ := by
    have hdrop := longCount_dnfRestrict_not_add_litCount_le k i val φ
    zify [show k + 1 ≤ 2 * n by omega] at hheavy hdrop ⊢
    nlinarith
  have hR : R = (R - 1) + 1 := by omega
  refine Nat.lt_of_mul_lt_mul_left (a := 2 * n) ?_
  calc 2 * n * ((2 * n - (k + 1)) ^ (R - 1) * longCount k (dnfRestrict i (!val) φ))
      = (2 * n - (k + 1)) ^ (R - 1) * (2 * n * longCount k (dnfRestrict i (!val) φ)) := by ring
    _ ≤ (2 * n - (k + 1)) ^ (R - 1) * ((2 * n - (k + 1)) * longCount k φ) :=
        Nat.mul_le_mul_left _ hstep
    _ = (2 * n - (k + 1)) ^ R * longCount k φ := by rw [← Nat.mul_assoc, ← pow_succ, ← hR]
    _ < (2 * n) ^ R := hinv
    _ = 2 * n * (2 * n) ^ (R - 1) := by conv_lhs => rw [hR, pow_succ']

/-- Recursive PTF bound driven by the left-rank invariant
`(2 n - (k + 1)) ^ R * longCount k φ < (2 n) ^ R`. -/
private theorem isPTF_dnf_of_longCount_lt {k s : ℕ} (hkn : k < Fintype.card ι) :
    ∀ m : ℕ, ∀ {φ : DNF ι} {R : ℕ},
      CNF.numVars φ ≤ m →
      φ.length ≤ s →
      (∀ t ∈ φ, (t.map Prod.fst).Nodup) →
      (2 * Fintype.card ι - (k + 1)) ^ R * longCount k φ < (2 * Fintype.card ι) ^ R →
      IsPTF (R + (Nat.sqrt k + 1) * (Nat.log 2 (2 * s) + 1)) fun x => φ.eval x := by
  set n := Fintype.card ι
  set D := (Nat.sqrt k + 1) * (Nat.log 2 (2 * s) + 1)
  intro m
  induction m with
  | zero =>
    intro φ R hvars hlen _ _
    refine isPTF_dnf_of_longCount_eq_zero hlen (by_contra fun hne => ?_)
    obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hne)
    obtain ⟨htφ, hgt⟩ := List.mem_filter.1 ht
    obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt (of_decide_eq_true hgt))
    have hcardpos : 0 < CNF.numVars φ :=
      Finset.card_pos.2 ⟨l.1, List.mem_toFinset.2 (CNF.mem_vars.2 ⟨t, htφ, l.2, hl⟩)⟩
    omega
  | succ m ih =>
    intro φ R hvars hlen hnd hinv
    rcases Nat.eq_zero_or_pos (longCount k φ) with hL0 | hLpos
    · exact isPTF_dnf_of_longCount_eq_zero hlen hL0
    · have hRpos : 1 ≤ R := Nat.pos_of_ne_zero fun hRz => by
        simp only [hRz, pow_zero, one_mul] at hinv
        omega
      obtain ⟨⟨i, val⟩, hi, hheavy⟩ :=
        exists_heavy_literal k (fun t ht => (hnd t ht).of_map) hLpos
      have step (b : Bool) {R' : ℕ}
          (hinv' : (2 * n - (k + 1)) ^ R' * longCount k (dnfRestrict i b φ) < (2 * n) ^ R') :
          IsPTF (R' + D) fun x => φ.eval (Function.update x i b) := by
        simpa only [dnfRestrict_eval] using ih
          (Nat.le_of_lt_succ ((numVars_dnfRestrict_lt hi).trans_le hvars))
          ((dnfRestrict_length_le i b φ).trans hlen) (dnfRestrict_nodup_map_fst hnd) hinv'
      rw [show R + D = max (((R - 1) + D) + 1) (R + D) by omega]
      exact isPTF_of_update i val
        (step (!val) (longCount_dnfRestrict_not_inv hkn hRpos hheavy hinv))
        (step val ((Nat.mul_le_mul_left _ (longCount_dnfRestrict_le k i val φ)).trans_lt hinv))

/-- Bernoulli-inequality step for `isPTF_dnf_of_card_le_cube`: when `b² < n ≤ b³`, `2 b` left
steps halve the long-term budget. -/
private theorem two_mul_sub_pow_le_pow {b n : ℕ} (hb : 1 ≤ b) (hkn : b ^ 2 < n) (hn : n ≤ b ^ 3) :
    2 * (2 * n - (b ^ 2 + 1)) ^ (2 * b) ≤ (2 * n) ^ (2 * b) := by
  set k := b ^ 2
  have ha_pos : (0 : ℝ) < ((2 * n - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast_sub : ((2 * n - (k + 1) : ℕ) : ℝ) = (2 * n : ℝ) - ((k : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega : k + 1 ≤ 2 * n)]
    push_cast
    ring
  set a : ℝ := ((k : ℝ) + 1) / ((2 * n - (k + 1) : ℕ) : ℝ)
  have hratio : (2 * n : ℝ) / ((2 * n - (k + 1) : ℕ) : ℝ) = 1 + a := by
    rw [one_add_div ha_pos.ne', hcast_sub]
    ring
  have hmul : (1 : ℝ) ≤ ((2 * b : ℕ) : ℝ) * a := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc', one_le_div ha_pos, hcast_sub]
    have : (k : ℝ) = (b : ℝ) ^ 2 := by simp [k]
    rw [this]
    cast_nlinarith [sq_nonneg (b : ℝ)]
  have hbern : (2 : ℝ) ≤ ((2 * n : ℝ) / ((2 * n - (k + 1) : ℕ) : ℝ)) ^ (2 * b) := by
    rw [hratio]
    have : (0 : ℝ) ≤ a := by positivity
    linarith [one_add_mul_le_pow (a := a) (by linarith : (-2 : ℝ) ≤ a) (2 * b)]
  rw [div_pow, le_div_iff₀ (pow_pos ha_pos (2 * b))] at hbern
  exact_mod_cast hbern

/-- **Klivans–Servedio theorem in parametric cube form** [KlivansServedio2004]: if
`1 ≤ b` and `|ι| ≤ b ^ 3`, then every `s`-term DNF on `ι` is a polynomial threshold function of
degree at most `(3 * b + 1) * (Nat.log 2 (2 * s) + 1)`. -/
theorem isPTF_dnf_of_card_le_cube {b : ℕ} (hb : 1 ≤ b) (hn : Fintype.card ι ≤ b ^ 3)
    (φ : DNF ι) :
    IsPTF ((3 * b + 1) * (Nat.log 2 (2 * φ.length) + 1)) fun x => φ.eval x := by
  set n := Fintype.card ι
  set φ' := DNF.clean φ
  rw [show (fun x : ι → Bool => φ.eval x) = fun x => φ'.eval x from
    funext fun x => (DNF.eval_clean x φ).symm]
  have hlen' : φ'.length ≤ φ.length := DNF.length_clean_le φ
  have hnd' : ∀ t ∈ φ', (t.map Prod.fst).Nodup := fun _ ht => DNF.nodup_map_fst_of_mem_clean ht
  set k := b ^ 2
  have hsqrtk : Nat.sqrt k = b := Nat.sqrt_eq' b
  rcases le_or_gt n k with hnk | hkn
  · refine (isPTF_dnf_of_width_le fun t ht =>
      (length_le_card_of_nodup_map_fst (hnd' t ht)).trans hnk).mono ?_
    rw [hsqrtk]
    exact Nat.mul_le_mul (by omega)
      (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
  · set q : ℕ := Nat.log 2 φ.length + 1
    set R : ℕ := 2 * b * q
    have hpow : 2 ^ q * (2 * n - (k + 1)) ^ R ≤ (2 * n) ^ R := by
      simpa only [mul_pow, ← pow_mul, R] using
        Nat.pow_le_pow_left (two_mul_sub_pow_le_pow hb hkn hn) q
    have hLlt : longCount k φ' < 2 ^ q :=
      ((longCount_le_length k φ').trans hlen').trans_lt
        (Nat.lt_pow_succ_log_self one_lt_two φ.length)
    have hinv : (2 * n - (k + 1)) ^ R * longCount k φ' < (2 * n) ^ R :=
      ((Nat.mul_lt_mul_of_pos_left hLlt (pow_pos (by omega) R)).trans_eq
        (Nat.mul_comm _ _)).trans_le hpow
    refine (isPTF_dnf_of_longCount_lt (k := k) (s := φ.length) hkn (CNF.numVars φ')
      le_rfl hlen' hnd' hinv).mono ?_
    have hR_le : R ≤ 2 * b * (Nat.log 2 (2 * φ.length) + 1) :=
      Nat.mul_le_mul_left (2 * b) (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
    rw [hsqrtk]
    nlinarith

/-- **Klivans–Servedio theorem for CNFs in parametric cube form** [KlivansServedio2004]:
by De Morgan duality, if `1 ≤ b` and `|ι| ≤ b ^ 3`, every `s`-clause CNF on `ι` is a polynomial
threshold function of degree at most `(3 * b + 1) * (Nat.log 2 (2 * s) + 1)`. -/
theorem isPTF_cnf_of_card_le_cube {b : ℕ} (hb : 1 ≤ b) (hn : Fintype.card ι ≤ b ^ 3)
    (φ : CNF ι) :
    IsPTF ((3 * b + 1) * (Nat.log 2 (2 * φ.length) + 1)) fun x => φ.eval x :=
  isPTF_cnf_of_negate <| by
    simpa only [CNF.negate, List.length_map] using isPTF_dnf_of_card_le_cube hb hn φ.negate

/-- **Klivans–Servedio `O(n^{1/3} log s)` theorem for DNFs** [KlivansServedio2004]:
every `s`-term DNF on `n = |ι|` variables is a polynomial threshold function of degree at most
`(3 · n^{1/3} + 4) · (⌊log₂(2s)⌋ + 1)`. -/
theorem exists_isPTF_dnf_rpow (φ : DNF ι) :
    ∃ d : ℕ,
      (d : ℝ) ≤ (3 * (Fintype.card ι : ℝ) ^ ((3 : ℝ)⁻¹) + 4) *
        (Nat.log 2 (2 * φ.length) + 1 : ℕ) ∧
      IsPTF d fun x => φ.eval x := by
  set r : ℝ := (Fintype.card ι : ℝ) ^ ((3 : ℝ)⁻¹)
  set b : ℕ := ⌊r⌋₊ + 1
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb_ge : r ≤ (b : ℝ) := by
    push_cast [b]
    exact (Nat.lt_floor_add_one r).le
  have hn_cube : Fintype.card ι ≤ b ^ 3 := by
    have hreal : (Fintype.card ι : ℝ) ≤ (b : ℝ) ^ (3 : ℕ) := by
      calc (Fintype.card ι : ℝ) = r ^ (3 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
            norm_num
        _ ≤ (b : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hr_nonneg hb_ge 3
    exact_mod_cast hreal
  refine ⟨(3 * b + 1) * (Nat.log 2 (2 * φ.length) + 1), ?_,
    isPTF_dnf_of_card_le_cube (Nat.succ_pos _) hn_cube φ⟩
  have hb_le : (b : ℝ) ≤ r + 1 := by
    have := Nat.floor_le hr_nonneg
    dsimp only [b]
    cast_linarith
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by cast_linarith) (by positivity)

/-- **Klivans–Servedio `O(n^{1/3} log s)` theorem for CNFs** [KlivansServedio2004]:
by De Morgan duality, every `s`-clause CNF on `n = |ι|` variables is a polynomial threshold
function of degree at most `(3 · n^{1/3} + 4) · (⌊log₂(2s)⌋ + 1)`. -/
theorem exists_isPTF_cnf_rpow (φ : CNF ι) :
    ∃ d : ℕ,
      (d : ℝ) ≤ (3 * (Fintype.card ι : ℝ) ^ ((3 : ℝ)⁻¹) + 4) *
        (Nat.log 2 (2 * φ.length) + 1 : ℕ) ∧
      IsPTF d fun x => φ.eval x := by
  obtain ⟨d, hd, hptf⟩ := exists_isPTF_dnf_rpow φ.negate
  exact ⟨d, by simpa only [CNF.negate, List.length_map] using hd, isPTF_cnf_of_negate hptf⟩

end MainKlivansServedio

end Cslib.BitString
