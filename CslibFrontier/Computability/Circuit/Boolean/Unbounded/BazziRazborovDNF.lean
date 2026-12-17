/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.DNF.ModelCount
public import CslibFrontier.Probability.Fooling.Sandwiching
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Boolean.LMN
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import Mathlib.Algebra.Order.Chebyshev

/-!
# Mansour's DNF Fourier tail and Bazzi–Razborov DNF/CNF gap sandwiches

This module establishes a size-independent high-degree Fourier tail bound for bounded-width DNF
formulas (after Y. Mansour, *An `O(n^{log log n})` learning algorithm for DNF under the uniform
distribution*, 1995; via Håstad's switching lemma [Hastad1986] and the subsampling method of
[Linial, Mansour, and Nisan][LinialMansourNisan1993]) and uses it to construct explicit low-degree
gap-sandwiching polynomials for bounded-width DNFs, general `M`-term DNFs, and general `M`-clause
CNFs (after L. M. J. Bazzi, *Polylogarithmic Independence Can Fool DNF Formulas*, SIAM J. Comput.
38(6), 2220–2272, 2009, and A. A. Razborov, *A simple proof of Bazzi's theorem*, 2009).

1. **Size-independent width-`w` DNF Fourier tail** (`Unbounded.sum_fourierCoeff_sq_dnf_le`):
   every term of length at most `w` has decision tree complexity at most `w < w + 1`, so it is
   `(w + 1)`-shallow under the empty restriction. Applying the single-gate switching bound
   `Unbounded.two_pow_mul_card_filter_not_shallow_le_of_ne_not` with parameter `k = w` (fraction
   `1 / (16 * w + 1)`) and the shared LMN subsampling lemma
   `Unbounded.sum_fourierCoeff_sq_le_of_not_shallow` bounds the Fourier weight of `signVal ∘ φ.eval`
   above degree `t` by `2 / 2 ^ s` whenever `2 * max 8 (2 * s) * (16 * w + 1) ≤ t + 1`,
   independently of the number of terms of `φ`.
2. **Width-`w` DNF gap sandwich** (`Unbounded.razborovWidthDeg`,
   `Unbounded.isGapSandwiched_dnf_of_width_le`): cleaning `φ` via `DNF.clean` and partitioning its
   satisfying assignments by the first satisfied term expresses `bitVal ℝ ∘ ψ.eval` as
   `∑ j, C_j * (1 - E_j)` where `E_j = ψ.take j`. Truncating each `1 - E_j` at degree
   `d₁ = 68 * w * s - 1` (`s = max 4 ⌈log₂(M³ / ε)⌉`) produces zero-energy `L²` approximants `g_ψ`
   (for `ψ`) and `g_j` (for `E_j`), yielding `L = 1 - (1 - g_ψ) ^ 2` and
   `U = ∑ j, C_j * (1 - g_j) ^ 2` of degree at most `3 * w + 2 * d₁ ≤ razborovWidthDeg M w ε` with
   expected gap at most `ε`.
3. **General `M`-term DNF and `M`-clause CNF gap sandwiches** (`Unbounded.razborovDeg`,
   `Unbounded.isGapSandwiched_dnf`, `Unbounded.isGapSandwiched_cnf`): splitting cleaned terms at
   width `w = max 1 ⌊log₂(2 * M / ε)⌋₊`, sandwiching the narrow terms at error `ε / 2`, and
   upper-bounding each wide term by its length-`(w + 1)` prefix gives a degree-`razborovDeg M ε`
   (`O(log²(M / ε))`) gap sandwich for any `M`-term DNF, and `IsGapSandwiched.not_bool` dualizes
   the result via `CNF.eval_negate` to any `M`-clause CNF.

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.razborovWidthDeg`: explicit degree
  `(136 * max 4 ⌈log₂(M³ / ε)⌉ + 3) * w` for width-`w`, `M`-term DNF gap sandwiches.
* `Cslib.Circuits.Boolean.Unbounded.razborovDeg`: explicit `O(log²(M / ε))` degree for general
  `M`-term DNF and `M`-clause CNF gap sandwiches.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_dnf_le`: size-independent high-degree
  Fourier tail `≤ 2 / 2 ^ s` for width-`w` DNFs above degree `2 * max 8 (2 * s) * (16 * w + 1) - 1`.
* `Cslib.Circuits.Boolean.Unbounded.isGapSandwiched_dnf_of_width_le`: degree-`razborovWidthDeg`
  `ε`-gap sandwich for `M`-term DNFs of consistent deduplicated width at most `w`.
* `Cslib.Circuits.Boolean.Unbounded.isGapSandwiched_dnf`: degree-`razborovDeg` `ε`-gap sandwich
  for general `M`-term DNFs.
* `Cslib.Circuits.Boolean.Unbounded.isGapSandwiched_cnf`: degree-`razborovDeg` `ε`-gap sandwich
  for general `M`-clause CNFs.

## References

* L. M. J. Bazzi, *Polylogarithmic Independence Can Fool DNF Formulas*, SIAM J. Comput. 38(6),
  2220–2272, 2009.
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* Y. Mansour, *An `O(n^{log log n})` learning algorithm for DNF under the uniform distribution*,
  1995.
* A. A. Razborov, *A simple proof of Bazzi's theorem*, 2009.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.BitString Cslib.Logic.PL Finset
open scoped BigOperators

variable {n M w s t : ℕ} {ε : ℝ}

/-! ### Mansour's size-independent width-`w` DNF Fourier tail -/

/-- Every DNF term `c` is computed by a decision tree of depth at most `c.length`. -/
private theorem exists_decisionTree_term (c : Term (Fin n)) :
    ∃ T : Cslib.DecisionTree (Fin n) Bool,
      (∀ x : BitString n, T.eval x = Term.eval x c) ∧ T.depth ≤ c.length := by
  induction c with
  | nil =>
    exact ⟨.leaf true, fun _ => rfl, le_rfl⟩
  | cons l c ih =>
    obtain ⟨T, hTeval, hTdepth⟩ := ih
    refine ⟨.node l.fst (if l.snd then .leaf false else T) (if l.snd then T else .leaf false),
      fun x => ?_, ?_⟩
    · simp only [Cslib.DecisionTree.eval, Term.eval_cons, Literal.eval]
      cases hx : x l.fst <;> cases hb : l.snd
      · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, hTeval, beq_self_eq_true,
          Bool.true_and]
      · rfl
      · rfl
      · simp only [Bool.cond_true, ↓reduceIte, hTeval, beq_self_eq_true, Bool.true_and]
    · simp only [Cslib.DecisionTree.depth, List.length_cons]
      cases l.snd <;> simp only [Bool.false_eq_true, ↓reduceIte,
        Cslib.DecisionTree.depth, Nat.zero_max, Nat.max_zero] <;> omega

/-- A term of length at most `w` is `(w + 1)`-shallow under the empty restriction. -/
private theorem shallow_term_eval (c : Term (Fin n)) (hc : c.length ≤ w) :
    Shallow (w + 1) PartialAssignment.empty (fun x : BitString n => Term.eval x c) := by
  obtain ⟨T, hTeval, hTdepth⟩ := exists_decisionTree_term c
  have hcomp : Cslib.DecisionTree.complexity
      (fun x : BitString n => Term.eval (PartialAssignment.empty.fill x) c) ≤ w := by
    rw [Cslib.DecisionTree.complexity_le_iff]
    refine ⟨T, fun x => ?_, hTdepth.trans hc⟩
    dsimp only
    rw [PartialAssignment.fill_empty, hTeval x]
  exact Nat.lt_succ_of_le hcomp

/-- Single-stage switching fraction for a width-`w` DNF, independent of its number of terms. -/
private theorem two_pow_mul_card_filter_not_shallow_dnf_le (φ : DNF (Fin n))
    (hlen : ∀ c ∈ φ, c.length ≤ w) {ℓ : ℕ} (hsℓ : s ≤ ℓ) (hℓ : (16 * w + 1) * ℓ ≤ n) :
    2 ^ s * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ | ¬ Shallow s ρ fun x => DNF.eval x φ} ≤
      #(PartialAssignment.withFree (Fin n) ℓ) := by
  have hop : (Op.or φ.length : Op) ≠ .not := fun h => Op.noConfusion h
  have hargs : ∀ j : Fin φ.length,
      Shallow (w + 1) PartialAssignment.empty (fun x : BitString n => Term.eval x φ[j]) :=
    fun j => shallow_term_eval φ[j] (hlen φ[j] (List.getElem_mem j.isLt))
  have hfree : (16 * w + 1) * ℓ ≤ #(PartialAssignment.empty : PartialAssignment (Fin n)).free := by
    simpa only [PartialAssignment.free_empty, card_univ, Fintype.card_fin] using hℓ
  have hfun : (fun x : BitString n =>
      interpretation (Op.or φ.length) fun j : Fin φ.length => Term.eval x φ[j]) =
      fun x => DNF.eval x φ := by
    funext x
    rw [interpretation_or, Bool.eq_iff_iff, decide_eq_true_iff, DNF.eval_eq_true_iff]
    exact ⟨fun ⟨j, hj⟩ => ⟨φ[j], List.getElem_mem j.isLt, hj⟩, fun ⟨c, hc, hcx⟩ => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      exact ⟨⟨j, hj⟩, hcx⟩⟩
  simpa only [PartialAssignment.withFree, hfun] using
    two_pow_mul_card_filter_not_shallow_le_of_ne_not (s := s) hop hargs hsℓ hfree

/-- **Size-independent width-`w` DNF high-degree Fourier tail** (after Y. Mansour, 1995; via
Håstad's switching lemma [Hastad1986] and LMN subsampling [LinialMansourNisan1993]): for any DNF
`φ` whose terms have length at most `w`, and any `s, t : ℕ`, the Fourier weight of
`signVal ∘ φ.eval` on sets of more than `t` coordinates is at most `2 / 2 ^ s` whenever
`2 * max 8 (2 * s) * (16 * w + 1) ≤ t + 1`. -/
theorem sum_fourierCoeff_sq_dnf_le (φ : DNF (Fin n)) (hlen : ∀ c ∈ φ, c.length ≤ w)
    (ht : 2 * max 8 (2 * s) * (16 * w + 1) ≤ t + 1) :
    ∑ U with t < #U, fourierCoeff (fun x : BitString n => signVal (φ.eval x)) U ^ 2 ≤
      2 / (2 : ℝ) ^ s := by
  simpa only [Nat.cast_one, mul_one] using
    sum_fourierCoeff_sq_le_of_not_shallow (f := fun x => φ.eval x) (G := 1)
      (Nat.succ_pos _) ht fun hsℓ => by
        simpa only [one_mul] using
          two_pow_mul_card_filter_not_shallow_dnf_le φ hlen hsℓ (Nat.mul_div_le n _)

/-! ### Razborov's degree schedules and DNF/CNF gap-sandwiching polynomials -/

/-- Explicit degree `(136 * max 4 ⌈log₂(M³ / ε)⌉ + 3) * w` for Bazzi–Razborov gap-sandwiching
polynomials of `M`-term DNFs of consistent deduplicated width at most `w`. -/
@[expose] noncomputable def razborovWidthDeg (M w : ℕ) (ε : ℝ) : ℕ :=
  (136 * max 4 (Nat.ceil (Real.logb 2 ((M : ℝ) ^ 3 / ε))) + 3) * w

/-- Explicit `O(log²(M / ε))` degree for Bazzi–Razborov gap-sandwiching polynomials of general
`M`-term DNFs and `M`-clause CNFs. -/
@[expose] noncomputable def razborovDeg (M : ℕ) (ε : ℝ) : ℕ :=
  razborovWidthDeg M (max 1 (Nat.floor (Real.logb 2 (2 * (M : ℝ) / ε)))) (ε / 2)

/-- The `0/1` indicator of a term `c` has degree at most `c.length`. -/
private theorem bitVal_term_eval_mem_lowDegree (c : Term (Fin n)) :
    (fun x : BitString n => bitVal ℝ (Term.eval x c)) ∈ lowDegree ℝ (Fin n) c.length := by
  induction c with
  | nil =>
    simpa only [Term.eval_nil, bitVal_true, List.length_nil] using
      (const_mem_lowDegree (R := ℝ) (ι := Fin n) 0 1)
  | cons l c ih =>
    have hlit : (fun x : BitString n => bitVal ℝ (Literal.eval x l)) ∈ lowDegree ℝ (Fin n) 1 := by
      cases hb : l.snd
      · have hfun : (fun x : BitString n => bitVal ℝ (Literal.eval x l)) =
            1 - fun x : BitString n => bitVal ℝ (x l.fst) := by
          funext x
          simp only [Literal.eval, hb, Pi.sub_apply, Pi.one_apply]
          cases x l.fst <;> norm_num
        rw [hfun]
        exact one_sub_mem_lowDegree (bitVal_mem_lowDegree l.fst)
      · have hfun : (fun x : BitString n => bitVal ℝ (Literal.eval x l)) =
            fun x : BitString n => bitVal ℝ (x l.fst) := by
          funext x
          simp only [Literal.eval, hb]
          cases x l.fst <;> rfl
        rw [hfun]
        exact bitVal_mem_lowDegree l.fst
    have hprod : (fun x : BitString n => bitVal ℝ (Term.eval x (l :: c))) =
        (fun x : BitString n => bitVal ℝ (Literal.eval x l)) *
          (fun x : BitString n => bitVal ℝ (Term.eval x c)) := by
      funext x
      simp only [Term.eval_cons, Pi.mul_apply]
      cases Literal.eval x l <;> cases Term.eval x c <;> norm_num
    rw [hprod, List.length_cons, Nat.add_comm]
    exact mul_mem_lowDegree hlit ih

/-- Pointwise partition of a DNF by its first satisfied term. -/
private theorem bitVal_dnf_eval_eq_sum_first (ψ : DNF (Fin n)) (x : BitString n) :
    bitVal ℝ (DNF.eval x ψ) =
      ∑ j : Fin ψ.length, bitVal ℝ (Term.eval x ψ[j]) * bitVal ℝ (!DNF.eval x (ψ.take j.val)) := by
  induction ψ with
  | nil =>
    simp only [DNF.eval_nil, bitVal_false, List.length_nil, Finset.univ_eq_empty, sum_empty]
  | cons c ψ ih =>
    change bitVal ℝ (DNF.eval x (c :: ψ)) =
      ∑ j : Fin (ψ.length + 1),
        bitVal ℝ (Term.eval x (c :: ψ)[j]) * bitVal ℝ (!DNF.eval x ((c :: ψ).take j.val))
    rw [Fin.sum_univ_succ]
    have hhead :
        bitVal ℝ (Term.eval x (c :: ψ)[(0 : Fin (ψ.length + 1))]) *
            bitVal ℝ (!DNF.eval x ((c :: ψ).take (0 : Fin (ψ.length + 1)).val)) =
          bitVal ℝ (Term.eval x c) := by
      simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, List.take_zero,
        DNF.eval_nil, Bool.not_false, bitVal_true, mul_one]
    have htail :
        (∑ j : Fin ψ.length,
            bitVal ℝ (Term.eval x (c :: ψ)[j.succ]) *
              bitVal ℝ (!DNF.eval x ((c :: ψ).take j.succ.val))) =
          bitVal ℝ (!Term.eval x c) * bitVal ℝ (DNF.eval x ψ) := by
      rw [ih, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hnot : bitVal ℝ (!DNF.eval x ((c :: ψ).take (j.val + 1))) =
          bitVal ℝ (!Term.eval x c) * bitVal ℝ (!DNF.eval x (ψ.take j.val)) := by
        simp only [List.take_succ_cons, DNF.eval_cons, Bool.not_or]
        cases Term.eval x c <;> cases DNF.eval x (ψ.take j.val) <;> norm_num
      simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, hnot]
      ring
    rw [hhead, htail, DNF.eval_cons]
    cases Term.eval x c <;> cases DNF.eval x ψ <;> norm_num

/-- Low-degree `L²` approximant to the negation of a width-`w` DNF via Fourier truncation. -/
private theorem exists_lowDegree_approx_not_dnf (E : DNF (Fin n)) (hlen : ∀ c ∈ E, c.length ≤ w)
    {d₁ : ℕ} (hd₁ : 2 * max 8 (2 * s) * (16 * w + 1) ≤ d₁ + 1) :
    ∃ f ∈ lowDegree ℝ (Fin n) d₁,
      𝔼 x : BitString n, (bitVal ℝ (!DNF.eval x E) - f x) ^ 2 ≤ 1 / (2 : ℝ) ^ (s + 1) := by
  obtain ⟨f, hfdeg, hfl2⟩ :=
    exists_mem_lowDegree_expect_sq_bitVal_sub_eq (fun x : BitString n => !DNF.eval x E) d₁
  refine ⟨f, hfdeg, ?_⟩
  rw [hfl2]
  have hneg_eq :
      ∑ U with d₁ < #U, fourierCoeff (fun x : BitString n => signVal (!DNF.eval x E)) U ^ 2 =
      ∑ U with d₁ < #U, fourierCoeff (fun x : BitString n => signVal (DNF.eval x E)) U ^ 2 := by
    refine sum_congr rfl fun U _ => ?_
    have hfn : (fun x : BitString n => signVal (!DNF.eval x E)) =
        fun x => (-1 : ℝ) * signVal (DNF.eval x E) := funext fun x => by
      rw [signVal_not]
      ring
    rw [hfn, fourierCoeff_const_mul]
    ring
  rw [hneg_eq]
  calc (∑ U with d₁ < #U,
          fourierCoeff (fun x : BitString n => signVal (DNF.eval x E)) U ^ 2) / 4
      ≤ (2 / (2 : ℝ) ^ s) / 4 := div_le_div_of_nonneg_right (sum_fourierCoeff_sq_dnf_le E hlen hd₁)
        (by norm_num)
    _ = 1 / (2 : ℝ) ^ (s + 1) := by rw [pow_succ]; ring

/-- Pointwise Cauchy–Schwarz bound comparing `bitVal ℝ ∘ ψ.eval` to its partitioned approximant. -/
private theorem sq_bitVal_dnf_sub_sum_le (ψ : DNF (Fin n)) (f : Fin ψ.length → BitString n → ℝ)
    (x : BitString n) :
    (bitVal ℝ (DNF.eval x ψ) - ∑ k : Fin ψ.length, bitVal ℝ (Term.eval x ψ[k]) * f k x) ^ 2 ≤
      (ψ.length : ℝ) *
        ∑ k : Fin ψ.length, (bitVal ℝ (!DNF.eval x (ψ.take k.val)) - f k x) ^ 2 := by
  have hdiff :
      bitVal ℝ (DNF.eval x ψ) - ∑ k : Fin ψ.length, bitVal ℝ (Term.eval x ψ[k]) * f k x =
      ∑ k : Fin ψ.length,
        bitVal ℝ (Term.eval x ψ[k]) * (bitVal ℝ (!DNF.eval x (ψ.take k.val)) - f k x) := by
    rw [bitVal_dnf_eval_eq_sum_first ψ x, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [hdiff]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin ψ.length)))
    (f := fun k =>
      bitVal ℝ (Term.eval x ψ[k]) * (bitVal ℝ (!DNF.eval x (ψ.take k.val)) - f k x))
  rw [card_univ, Fintype.card_fin] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _))
  rw [mul_pow]
  have hbv : bitVal ℝ (Term.eval x ψ[k]) ^ 2 ≤ 1 := by
    cases Term.eval x ψ[k] <;> norm_num
  exact mul_le_of_le_one_left (sq_nonneg _) hbv

/-- Zero-energy low-degree `L²` approximant for a width-`w` DNF `ψ`: vanishes wherever `ψ` is
`false`, has degree at most `w + (68 * w * s - 1)`, and satisfies
`𝔼[(bitVal ℝ ∘ ψ.eval - g)^2] ≤ ψ.length^2 / 2^(s + 1)`. -/
private theorem exists_zeroEnergy_approx_dnf (ψ : DNF (Fin n)) (hw : 1 ≤ w) (hs : 4 ≤ s)
    (hlen : ∀ c ∈ ψ, c.length ≤ w) :
    ∃ g ∈ lowDegree ℝ (Fin n) (w + (68 * w * s - 1)),
      (∀ x : BitString n, DNF.eval x ψ = false → g x = 0) ∧
      𝔼 x : BitString n, (bitVal ℝ (DNF.eval x ψ) - g x) ^ 2 ≤
        (ψ.length : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1) := by
  set d₁ := 68 * w * s - 1
  have hd₁ : 2 * max 8 (2 * s) * (16 * w + 1) ≤ d₁ + 1 := by
    rw [max_eq_right (by omega : 8 ≤ 2 * s), Nat.sub_add_cancel (by nlinarith : 1 ≤ 68 * w * s)]
    nlinarith
  have hex (k : Fin ψ.length) :=
    exists_lowDegree_approx_not_dnf (ψ.take k.val)
      (fun c hc => hlen c (List.mem_of_mem_take hc)) hd₁
  choose f hfdeg hfl2 using hex
  let g : BitString n → ℝ := fun x => ∑ k : Fin ψ.length, bitVal ℝ (Term.eval x ψ[k]) * f k x
  have hg_mem : g ∈ lowDegree ℝ (Fin n) (w + d₁) := by
    have hgeq : g = ∑ k : Fin ψ.length,
        (fun x : BitString n => bitVal ℝ (Term.eval x ψ[k])) * f k := funext fun x => by
      simp only [g, Finset.sum_apply, Pi.mul_apply]
    rw [hgeq]
    exact sum_mem_lowDegree univ fun k _ =>
      mul_mem_lowDegree
        (lowDegree_mono (hlen ψ[k] (List.getElem_mem k.isLt))
          (bitVal_term_eval_mem_lowDegree ψ[k]))
        (hfdeg k)
  have hg0 : ∀ x : BitString n, DNF.eval x ψ = false → g x = 0 := fun x hx => by
    refine sum_eq_zero fun k _ => ?_
    have hk : Term.eval x ψ[k] = false := by
      cases hval : Term.eval x ψ[k] with
      | false => rfl
      | true =>
        have ht : DNF.eval x ψ = true :=
          (DNF.eval_eq_true_iff x ψ).mpr ⟨ψ[k], List.getElem_mem k.isLt, hval⟩
        rw [ht] at hx
        exact Bool.noConfusion hx
    simp only [hk, bitVal_false, zero_mul]
  refine ⟨g, hg_mem, hg0, ?_⟩
  calc 𝔼 x : BitString n, (bitVal ℝ (DNF.eval x ψ) - g x) ^ 2
      ≤ 𝔼 x : BitString n,
          (ψ.length : ℝ) *
            ∑ k : Fin ψ.length, (bitVal ℝ (!DNF.eval x (ψ.take k.val)) - f k x) ^ 2 :=
        expect_le_expect fun x _ => sq_bitVal_dnf_sub_sum_le ψ f x
    _ = (ψ.length : ℝ) *
          ∑ k : Fin ψ.length,
            𝔼 x : BitString n, (bitVal ℝ (!DNF.eval x (ψ.take k.val)) - f k x) ^ 2 := by
        rw [← mul_expect, expect_sum_comm]
    _ ≤ (ψ.length : ℝ) * ∑ _k : Fin ψ.length, (1 / (2 : ℝ) ^ (s + 1)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hfl2 k) (Nat.cast_nonneg _)
    _ = (ψ.length : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Replacing a DNF by `DNF.clean φ` preserves gap sandwiching since cleaning preserves
evaluation. -/
private theorem isGapSandwiched_of_clean {D : ℕ} (φ : DNF (Fin n))
    (h : IsGapSandwiched D ε fun x : BitString n => bitVal ℝ (DNF.eval x (DNF.clean φ))) :
    IsGapSandwiched D ε fun x : BitString n => bitVal ℝ (φ.eval x) := by
  have heq : (fun x : BitString n => bitVal ℝ (DNF.eval x (DNF.clean φ))) =
      fun x => bitVal ℝ (φ.eval x) := funext fun x => by rw [DNF.eval_clean]
  rwa [heq] at h

/-- Pointwise dominance and exact excess formula for Razborov's upper DNF polynomial. -/
private theorem razborovWidth_upper_pointwise (ψ : DNF (Fin n))
    (gj : Fin ψ.length → BitString n → ℝ)
    (hgj0 : ∀ j : Fin ψ.length, ∀ x : BitString n, DNF.eval x (ψ.take j.val) = false → gj j x = 0)
    (x : BitString n) :
    bitVal ℝ (DNF.eval x ψ) ≤
      (∑ j : Fin ψ.length, bitVal ℝ (Term.eval x ψ[j]) * (1 - gj j x) ^ 2) ∧
    (∑ j : Fin ψ.length, bitVal ℝ (Term.eval x ψ[j]) * (1 - gj j x) ^ 2) -
        bitVal ℝ (DNF.eval x ψ) =
      ∑ j : Fin ψ.length,
        bitVal ℝ (Term.eval x ψ[j]) * (bitVal ℝ (DNF.eval x (ψ.take j.val)) - gj j x) ^ 2 := by
  have hterm (j : Fin ψ.length) :
      bitVal ℝ (!DNF.eval x (ψ.take j.val)) ≤ (1 - gj j x) ^ 2 ∧
      (1 - gj j x) ^ 2 - bitVal ℝ (!DNF.eval x (ψ.take j.val)) =
        (bitVal ℝ (DNF.eval x (ψ.take j.val)) - gj j x) ^ 2 := by
    cases hx : DNF.eval x (ψ.take j.val)
    · rw [hgj0 j x hx]
      norm_num
    · simp only [Bool.not_true, bitVal_false, bitVal_true]
      exact ⟨sq_nonneg _, by ring⟩
  constructor
  · rw [bitVal_dnf_eval_eq_sum_first ψ x]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j).left ?_
    cases Term.eval x ψ[j] <;> norm_num
  · rw [bitVal_dnf_eval_eq_sum_first ψ x, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sub, (hterm j).right]

/-- Expected excess bound for Razborov's upper DNF polynomial. -/
private theorem razborovWidth_upper_expect (ψ : DNF (Fin n)) (hψ_len : ψ.length ≤ M)
    (gj : Fin ψ.length → BitString n → ℝ)
    (hgj0 : ∀ j : Fin ψ.length, ∀ x : BitString n, DNF.eval x (ψ.take j.val) = false → gj j x = 0)
    (hgj_l2 : ∀ j : Fin ψ.length,
      𝔼 x : BitString n, (bitVal ℝ (DNF.eval x (ψ.take j.val)) - gj j x) ^ 2 ≤
        ((ψ.take j.val).length : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1)) :
    𝔼 x : BitString n,
      ((∑ j : Fin ψ.length, bitVal ℝ (Term.eval x ψ[j]) * (1 - gj j x) ^ 2) -
        bitVal ℝ (DNF.eval x ψ)) ≤
      (M : ℝ) ^ 3 / (2 : ℝ) ^ (s + 1) := by
  have hcongr :
      (fun x : BitString n =>
        (∑ j : Fin ψ.length, bitVal ℝ (Term.eval x ψ[j]) * (1 - gj j x) ^ 2) -
          bitVal ℝ (DNF.eval x ψ)) =
      fun x => ∑ j : Fin ψ.length,
        bitVal ℝ (Term.eval x ψ[j]) * (bitVal ℝ (DNF.eval x (ψ.take j.val)) - gj j x) ^ 2 :=
    funext fun x => (razborovWidth_upper_pointwise ψ gj hgj0 x).right
  rw [hcongr]
  have hle_sum :
      𝔼 x : BitString n,
          (∑ j : Fin ψ.length,
            bitVal ℝ (Term.eval x ψ[j]) * (bitVal ℝ (DNF.eval x (ψ.take j.val)) - gj j x) ^ 2) ≤
        ∑ j : Fin ψ.length,
          𝔼 x : BitString n, (bitVal ℝ (DNF.eval x (ψ.take j.val)) - gj j x) ^ 2 := by
    rw [← expect_sum_comm]
    refine expect_le_expect fun x _ => sum_le_sum fun j _ => ?_
    have hbv : bitVal ℝ (Term.eval x ψ[j]) ≤ 1 := by cases Term.eval x ψ[j] <;> norm_num
    exact mul_le_of_le_one_left (sq_nonneg _) hbv
  refine hle_sum.trans ?_
  have hterm_le (j : Fin ψ.length) :
      𝔼 x : BitString n, (bitVal ℝ (DNF.eval x (ψ.take j.val)) - gj j x) ^ 2 ≤
        (M : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1) := by
    refine (hgj_l2 j).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hjM : ((ψ.take j.val).length : ℝ) ≤ M :=
      Nat.cast_le.mpr ((List.length_take_le j.val ψ).trans (j.isLt.le.trans hψ_len))
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hjM 2
  calc ∑ j : Fin ψ.length,
          𝔼 x : BitString n, (bitVal ℝ (DNF.eval x (ψ.take j.val)) - gj j x) ^ 2
      ≤ ∑ _j : Fin ψ.length, ((M : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1)) := sum_le_sum fun j _ => hterm_le j
    _ = (ψ.length : ℝ) * ((M : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (M : ℝ) * ((M : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hψ_len) (by positivity)
    _ = (M : ℝ) ^ 3 / (2 : ℝ) ^ (s + 1) := by ring

/-- Choosing `s ≥ ⌈log₂(M³ / ε)⌉` makes `M³ / 2 ^ s ≤ ε`. -/
private theorem cube_div_two_pow_le (hM1 : 1 ≤ M) (hε : 0 < ε)
    (hs : Nat.ceil (Real.logb 2 ((M : ℝ) ^ 3 / ε)) ≤ s) :
    (M : ℝ) ^ 3 / (2 : ℝ) ^ s ≤ ε := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hMpos : (0 : ℝ) < (M : ℝ) ^ 3 / ε := by positivity
  have hlog_le : Real.logb 2 ((M : ℝ) ^ 3 / ε) ≤ (s : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hs)
  have hrpow : (M : ℝ) ^ 3 / ε ≤ (2 : ℝ) ^ s :=
    calc (M : ℝ) ^ 3 / ε = (2 : ℝ) ^ Real.logb 2 ((M : ℝ) ^ 3 / ε) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hMpos).symm
      _ ≤ (2 : ℝ) ^ (s : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
      _ = (2 : ℝ) ^ s := Real.rpow_natCast 2 s
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ s)]
  have hmul := (div_le_iff₀ hε).mp hrpow
  linarith

/-- Pointwise lower bound and expected deficit for Razborov's lower DNF polynomial `1 - (1 - g)^2`.
-/
private theorem razborovWidth_lower_bounds (ψ : DNF (Fin n)) (hψ_len : ψ.length ≤ M)
    (hM1 : 1 ≤ M) {gψ : BitString n → ℝ}
    (hgψ0 : ∀ x : BitString n, DNF.eval x ψ = false → gψ x = 0)
    (hgψ_l2 : 𝔼 x : BitString n, (bitVal ℝ (DNF.eval x ψ) - gψ x) ^ 2 ≤
      (ψ.length : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1)) :
    (∀ x : BitString n, (1 - (1 - gψ x) ^ 2) ≤ bitVal ℝ (DNF.eval x ψ)) ∧
    𝔼 x : BitString n, (bitVal ℝ (DNF.eval x ψ) - (1 - (1 - gψ x) ^ 2)) ≤
      (M : ℝ) ^ 3 / (2 : ℝ) ^ (s + 1) := by
  have hpt (x : BitString n) :
      1 - (1 - gψ x) ^ 2 ≤ bitVal ℝ (DNF.eval x ψ) ∧
      bitVal ℝ (DNF.eval x ψ) - (1 - (1 - gψ x) ^ 2) = (bitVal ℝ (DNF.eval x ψ) - gψ x) ^ 2 := by
    cases hx : DNF.eval x ψ
    · rw [hgψ0 x hx]
      norm_num
    · simp only [bitVal_true]
      exact ⟨by nlinarith [sq_nonneg (1 - gψ x)], by ring⟩
  refine ⟨fun x => (hpt x).left, ?_⟩
  rw [show (fun x : BitString n => bitVal ℝ (DNF.eval x ψ) - (1 - (1 - gψ x) ^ 2)) =
      fun x => (bitVal ℝ (DNF.eval x ψ) - gψ x) ^ 2 from funext fun x => (hpt x).right]
  refine hgψ_l2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hψR : (ψ.length : ℝ) ≤ M := Nat.cast_le.mpr hψ_len
  have hM1R : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM1
  calc (ψ.length : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr
    _ = (M : ℝ) ^ 2 * 1 := (mul_one _).symm
    _ ≤ (M : ℝ) ^ 2 * M := by gcongr
    _ = (M : ℝ) ^ 3 := by ring

/-- **Bazzi–Razborov gap sandwich for bounded-width DNFs** (after L. M. J. Bazzi, 2009, and
A. A. Razborov, 2009): every `M`-term DNF `φ` (`1 ≤ M`) whose consistent terms have deduplicated
length at most `w` (`1 ≤ w`) is `(razborovWidthDeg M w ε, ε)`-gap-sandwiched for every
`ε > 0`. -/
theorem isGapSandwiched_dnf_of_width_le (φ : DNF (Fin n)) (hM : φ.length ≤ M) (hM1 : 1 ≤ M)
    (hw : 1 ≤ w) (hε : 0 < ε) (hwidth : ∀ c ∈ φ, c.consistent = true → c.dedup.length ≤ w) :
    IsGapSandwiched (razborovWidthDeg M w ε) ε (fun x : BitString n => bitVal ℝ (φ.eval x)) := by
  refine isGapSandwiched_of_clean φ ?_
  set ψ : DNF (Fin n) := DNF.clean φ
  have hψ_len : ψ.length ≤ M := (DNF.length_clean_le φ).trans hM
  have hψ_w : ∀ c ∈ ψ, c.length ≤ w := fun c hc => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    obtain ⟨htφ, htcons⟩ := List.mem_filter.mp ht
    exact hwidth t htφ htcons
  set s := max 4 (Nat.ceil (Real.logb 2 ((M : ℝ) ^ 3 / ε)))
  set d₁ := 68 * w * s - 1
  have hs4 : 4 ≤ s := le_max_left 4 _
  have hdeg_le : 3 * w + 2 * d₁ ≤ razborovWidthDeg M w ε := by
    have hd₁_le : d₁ ≤ 68 * w * s := Nat.sub_le _ 1
    change 3 * w + 2 * d₁ ≤ (136 * s + 3) * w
    nlinarith
  obtain ⟨gψ, hgψ_deg, hgψ0, hgψ_l2⟩ := exists_zeroEnergy_approx_dnf ψ hw hs4 hψ_w
  have hex_j (j : Fin ψ.length) :=
    exists_zeroEnergy_approx_dnf (ψ.take j.val) hw hs4
      (fun c hc => hψ_w c (List.mem_of_mem_take hc))
  choose gj hgj_deg hgj0 hgj_l2 using hex_j
  let L : BitString n → ℝ := 1 - (1 - gψ) ^ 2
  let U : BitString n → ℝ :=
    fun x => ∑ j : Fin ψ.length, bitVal ℝ (Term.eval x ψ[j]) * (1 - gj j x) ^ 2
  have hL_mem : L ∈ lowDegree ℝ (Fin n) (razborovWidthDeg M w ε) :=
    lowDegree_mono (by omega : 2 * (w + d₁) ≤ razborovWidthDeg M w ε)
      (one_sub_mem_lowDegree (pow_mem_lowDegree (one_sub_mem_lowDegree hgψ_deg) 2))
  have hU_mem : U ∈ lowDegree ℝ (Fin n) (razborovWidthDeg M w ε) := by
    have hUeq : U = ∑ j : Fin ψ.length,
        (fun x : BitString n => bitVal ℝ (Term.eval x ψ[j])) * (1 - gj j) ^ 2 := funext fun x => by
      simp only [U, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply]
    rw [hUeq]
    refine lowDegree_mono hdeg_le (sum_mem_lowDegree univ fun j _ => ?_)
    have hprod := mul_mem_lowDegree
      (lowDegree_mono (hψ_w ψ[j] (List.getElem_mem j.isLt))
        (bitVal_term_eval_mem_lowDegree ψ[j]))
      (pow_mem_lowDegree (one_sub_mem_lowDegree (hgj_deg j)) 2)
    exact lowDegree_mono (by omega : w + 2 * (w + d₁) ≤ 3 * w + 2 * d₁) hprod
  obtain ⟨hL_pt, hL_exp⟩ := razborovWidth_lower_bounds ψ hψ_len hM1 hgψ0 hgψ_l2
  have hU_exp : 𝔼 x : BitString n, (U x - bitVal ℝ (DNF.eval x ψ)) ≤
      (M : ℝ) ^ 3 / (2 : ℝ) ^ (s + 1) :=
    razborovWidth_upper_expect ψ hψ_len gj hgj0 hgj_l2
  have hM3_le : (M : ℝ) ^ 3 / (2 : ℝ) ^ s ≤ ε := cube_div_two_pow_le hM1 hε (le_max_right 4 _)
  refine ⟨L, hL_mem, U, hU_mem,
    fun x => ⟨hL_pt x, (razborovWidth_upper_pointwise ψ gj hgj0 x).left⟩, ?_⟩
  have hsplit : (fun x : BitString n => U x - L x) =
      fun x => (U x - bitVal ℝ (DNF.eval x ψ)) + (bitVal ℝ (DNF.eval x ψ) - L x) :=
    funext fun x => by ring
  rw [hsplit, expect_add_distrib]
  dsimp only [L, Pi.sub_apply, Pi.one_apply, Pi.pow_apply]
  have hsum_eq : (M : ℝ) ^ 3 / (2 : ℝ) ^ (s + 1) + (M : ℝ) ^ 3 / (2 : ℝ) ^ (s + 1) =
      (M : ℝ) ^ 3 / (2 : ℝ) ^ s := by
    rw [pow_succ]
    ring
  linarith

/-- A term with duplicate-free variables has uniform acceptance probability at most
`1 / 2 ^ c.length`. -/
private theorem expect_bitVal_term_eval_le (c : Term (Fin n)) (hnd : (c.map Prod.fst).Nodup) :
    𝔼 x : BitString n, bitVal ℝ (Term.eval x c) ≤ 1 / (2 : ℝ) ^ c.length := by
  have hwidth : c.varWidth = c.length := by
    rw [Term.varWidth, List.toFinset_card_of_nodup hnd, List.length_map]
  have hlen_le : c.length ≤ n := by
    rw [← hwidth, Term.varWidth]
    exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hexp : 𝔼 x : BitString n, bitVal ℝ (Term.eval x c) =
      (#{x : BitString n | Term.eval x c = true} : ℝ) / (2 : ℝ) ^ n := by
    rw [expect_eq_sum_div_card]
    have hsum : (∑ x : BitString n, bitVal ℝ (Term.eval x c)) =
        (#{x : BitString n | Term.eval x c = true} : ℝ) := by
      have hite (x : BitString n) :
          bitVal ℝ (Term.eval x c) = if Term.eval x c = true then (1 : ℝ) else 0 := by
        cases Term.eval x c <;> norm_num
      simp only [hite, sum_boole]
    rw [hsum, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hexp]
  have hcard : (#{x : BitString n | Term.eval x c = true} : ℝ) ≤ (2 : ℝ) ^ (n - c.length) := by
    have hnat := Term.card_filter_eval_le c
    rw [Fintype.card_fin, hwidth] at hnat
    exact_mod_cast hnat
  calc (#{x : BitString n | Term.eval x c = true} : ℝ) / (2 : ℝ) ^ n
      ≤ (2 : ℝ) ^ (n - c.length) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hcard (by positivity)
    _ = 1 / (2 : ℝ) ^ c.length := by
        have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - c.length) * (2 : ℝ) ^ c.length := by
          rw [← pow_add, Nat.sub_add_cancel hlen_le]
        rw [hpow, div_mul_eq_div_div, div_self (by positivity)]

/-- Choosing `w ≥ ⌊log₂(2 * M / ε)⌋₊` ensures `1 / 2 ^ (w + 1) ≤ ε / (2 * M)`. -/
private theorem one_div_two_pow_succ_le_of_floor_logb (hM1 : 1 ≤ M) (hε : 0 < ε)
    (hw : Nat.floor (Real.logb 2 (2 * (M : ℝ) / ε)) ≤ w) :
    (1 : ℝ) / (2 : ℝ) ^ (w + 1) ≤ ε / (2 * (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have harg_pos : (0 : ℝ) < 2 * (M : ℝ) / ε := by positivity
  have hlt : Real.logb 2 (2 * (M : ℝ) / ε) < ((w + 1 : ℕ) : ℝ) := by
    have hfl : (Nat.floor (Real.logb 2 (2 * (M : ℝ) / ε)) : ℝ) ≤ (w : ℝ) := Nat.cast_le.mpr hw
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).trans_le (add_le_add hfl le_rfl)
  have hrpow : 2 * (M : ℝ) / ε ≤ (2 : ℝ) ^ (w + 1) :=
    calc 2 * (M : ℝ) / ε = (2 : ℝ) ^ Real.logb 2 (2 * (M : ℝ) / ε) :=
          (Real.rpow_logb (by norm_num) (by norm_num) harg_pos).symm
      _ ≤ (2 : ℝ) ^ ((w + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
      _ = (2 : ℝ) ^ (w + 1) := Real.rpow_natCast 2 (w + 1)
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (w + 1)) (by positivity : (0 : ℝ) < 2 * M)]
  have hmul := (div_le_iff₀ hε).mp hrpow
  linarith

/-- Expected sum of length-`(w + 1)` prefixes of wide duplicate-free terms is at most `ε / 2`. -/
private theorem expect_wideCap_le (ψWide : DNF (Fin n)) (hM1 : 1 ≤ M) (hε : 0 < ε)
    (hwide_len : ψWide.length ≤ M)
    (hwide_nd : ∀ c ∈ ψWide, (c.map Prod.fst).Nodup)
    (hwide_gt : ∀ c ∈ ψWide, w < c.length)
    (hwide_bound : (1 : ℝ) / (2 : ℝ) ^ (w + 1) ≤ ε / (2 * (M : ℝ))) :
    𝔼 x : BitString n,
      (∑ j : Fin ψWide.length, bitVal ℝ (Term.eval x ((ψWide[j]).take (w + 1)))) ≤ ε / 2 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hterm_exp (j : Fin ψWide.length) :
      𝔼 x : BitString n, bitVal ℝ (Term.eval x ((ψWide[j]).take (w + 1))) ≤
        ε / (2 * (M : ℝ)) := by
    have hj_mem : ψWide[j] ∈ ψWide := List.getElem_mem j.isLt
    have hj_gt : w < (ψWide[j]).length := hwide_gt ψWide[j] hj_mem
    have hnd_take : (((ψWide[j]).take (w + 1)).map Prod.fst).Nodup :=
      ((List.take_sublist (w + 1) ψWide[j]).map Prod.fst).nodup (hwide_nd ψWide[j] hj_mem)
    have hlen_take : ((ψWide[j]).take (w + 1)).length = w + 1 := by
      rw [List.length_take, min_eq_left (by omega)]
    refine (expect_bitVal_term_eval_le _ hnd_take).trans ?_
    rw [hlen_take]
    exact hwide_bound
  calc 𝔼 x : BitString n,
        (∑ j : Fin ψWide.length, bitVal ℝ (Term.eval x ((ψWide[j]).take (w + 1))))
      = ∑ j : Fin ψWide.length,
          𝔼 x : BitString n, bitVal ℝ (Term.eval x ((ψWide[j]).take (w + 1))) :=
        expect_sum_comm (s := (univ : Finset (BitString n)))
          (t := (univ : Finset (Fin ψWide.length)))
          (f := fun x j => bitVal ℝ (Term.eval x ((ψWide[j]).take (w + 1))))
    _ ≤ ∑ _j : Fin ψWide.length, (ε / (2 * (M : ℝ))) := sum_le_sum fun j _ => hterm_exp j
    _ = (ψWide.length : ℝ) * (ε / (2 * (M : ℝ))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (M : ℝ) * (ε / (2 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwide_len) (by positivity)
    _ = ε / 2 := by
        have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
        field_simp

/-- Pointwise bracketing of `ψ` by a narrow-part sandwich `(L₀, U₀)` plus the wide-prefix cap. -/
private theorem wideCap_pointwise (ψ : DNF (Fin n)) (w : ℕ) {L₀ U₀ : BitString n → ℝ}
    (hLU₀ : ∀ x : BitString n,
      L₀ x ≤ bitVal ℝ (DNF.eval x (ψ.filter fun c => decide (c.length ≤ w))) ∧
      bitVal ℝ (DNF.eval x (ψ.filter fun c => decide (c.length ≤ w))) ≤ U₀ x)
    (x : BitString n) :
    L₀ x ≤ bitVal ℝ (DNF.eval x ψ) ∧
    bitVal ℝ (DNF.eval x ψ) ≤
      U₀ x + ∑ j : Fin (ψ.filter fun c => decide (w < c.length)).length,
        bitVal ℝ (Term.eval x (((ψ.filter fun c => decide (w < c.length))[j]).take (w + 1))) := by
  set ψNarrow : DNF (Fin n) := ψ.filter fun c => decide (c.length ≤ w)
  set ψWide : DNF (Fin n) := ψ.filter fun c => decide (w < c.length)
  have hcap_nonneg : 0 ≤ ∑ j : Fin ψWide.length, bitVal ℝ (Term.eval x ((ψWide[j]).take (w + 1))) :=
    sum_nonneg fun j _ => by cases Term.eval x ((ψWide[j]).take (w + 1)) <;> norm_num
  constructor
  · refine (hLU₀ x).left.trans ?_
    cases hnx : DNF.eval x ψNarrow with
    | false => cases DNF.eval x ψ <;> norm_num
    | true =>
      obtain ⟨c, hc, hcx⟩ := (DNF.eval_eq_true_iff x ψNarrow).mp hnx
      rw [(DNF.eval_eq_true_iff x ψ).mpr ⟨c, (List.mem_filter.mp hc).left, hcx⟩]
  · have hU₀_nonneg : 0 ≤ U₀ x := le_trans (by cases DNF.eval x ψNarrow <;> norm_num) (hLU₀ x).right
    cases hψx : DNF.eval x ψ with
    | false =>
      simp only [bitVal_false]
      linarith
    | true =>
      simp only [bitVal_true]
      obtain ⟨c, hc, hcx⟩ := (DNF.eval_eq_true_iff x ψ).mp hψx
      by_cases hcw : c.length ≤ w
      · have hnt : DNF.eval x ψNarrow = true :=
          (DNF.eval_eq_true_iff x ψNarrow).mpr
            ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hcw⟩, hcx⟩
        have h1 : (1 : ℝ) ≤ U₀ x := by
          have hr : bitVal ℝ (DNF.eval x ψNarrow) ≤ U₀ x := (hLU₀ x).right
          rwa [hnt, bitVal_true] at hr
        linarith
      · have hcwide : c ∈ ψWide := List.mem_filter.mpr ⟨hc, decide_eq_true (Nat.lt_of_not_ge hcw)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcwide
        have htake : Term.eval x ((ψWide[j]).take (w + 1)) = true :=
          (Term.eval_eq_true_iff x _).mpr fun l hl =>
            (Term.eval_eq_true_iff x _).mp hcx l (List.mem_of_mem_take hl)
        have h1_cap :
            (1 : ℝ) ≤ ∑ i : Fin ψWide.length, bitVal ℝ (Term.eval x ((ψWide[i]).take (w + 1))) := by
          have hsingle := single_le_sum
            (f := fun i : Fin ψWide.length => bitVal ℝ (Term.eval x ((ψWide[i]).take (w + 1))))
            (fun i _ => by cases Term.eval x ((ψWide[i]).take (w + 1)) <;> norm_num)
            (mem_univ ⟨j, hj⟩)
          rwa [Fin.getElem_fin, htake, bitVal_true] at hsingle
        linarith

/-- **Bazzi–Razborov `O(log²(M / ε))` gap sandwich for general `M`-term DNFs** (after L. M. J.
Bazzi, 2009, and A. A. Razborov, 2009): every `M`-term DNF `φ` (`1 ≤ M`) is
`(razborovDeg M ε, ε)`-gap-sandwiched for every `ε > 0`. -/
theorem isGapSandwiched_dnf (φ : DNF (Fin n)) (hM : φ.length ≤ M) (hM1 : 1 ≤ M) (hε : 0 < ε) :
    IsGapSandwiched (razborovDeg M ε) ε (fun x : BitString n => bitVal ℝ (φ.eval x)) := by
  refine isGapSandwiched_of_clean φ ?_
  set ψ : DNF (Fin n) := DNF.clean φ
  have hψ_len : ψ.length ≤ M := (DNF.length_clean_le φ).trans hM
  set w := max 1 (Nat.floor (Real.logb 2 (2 * (M : ℝ) / ε)))
  have hw1 : 1 ≤ w := le_max_left 1 _
  set ψNarrow : DNF (Fin n) := ψ.filter fun c => decide (c.length ≤ w)
  set ψWide : DNF (Fin n) := ψ.filter fun c => decide (w < c.length)
  have hnarrow_w : ∀ c ∈ ψNarrow, c.consistent = true → c.dedup.length ≤ w := fun c hc _ =>
    (List.Sublist.length_le (List.dedup_sublist c)).trans
      (of_decide_eq_true (List.mem_filter.mp hc).right)
  obtain ⟨L₀, hL₀_deg, U₀, hU₀_deg, hLU₀, hexp₀⟩ :=
    isGapSandwiched_dnf_of_width_le ψNarrow ((List.length_filter_le _ _).trans hψ_len)
      hM1 hw1 (half_pos hε) hnarrow_w
  have hw1_le_deg : w + 1 ≤ razborovDeg M ε := by
    have h4 : 4 ≤ max 4 (Nat.ceil (Real.logb 2 ((M : ℝ) ^ 3 / (ε / 2)))) := le_max_left 4 _
    change w + 1 ≤ (136 * max 4 (Nat.ceil (Real.logb 2 ((M : ℝ) ^ 3 / (ε / 2)))) + 3) * w
    nlinarith
  let cap : BitString n → ℝ :=
    fun x => ∑ j : Fin ψWide.length, bitVal ℝ (Term.eval x ((ψWide[j]).take (w + 1)))
  have hcap_deg : cap ∈ lowDegree ℝ (Fin n) (razborovDeg M ε) := by
    have hcapeq : cap = ∑ j : Fin ψWide.length,
        fun x : BitString n => bitVal ℝ (Term.eval x ((ψWide[j]).take (w + 1))) :=
      funext fun x => by simp only [cap, Finset.sum_apply]
    rw [hcapeq]
    exact sum_mem_lowDegree univ fun j _ =>
      lowDegree_mono ((List.length_take_le (w + 1) _).trans hw1_le_deg)
        (bitVal_term_eval_mem_lowDegree ((ψWide[j]).take (w + 1)))
  have hcap_exp : 𝔼 x : BitString n, cap x ≤ ε / 2 :=
    expect_wideCap_le ψWide hM1 hε ((List.length_filter_le _ _).trans hψ_len)
      (fun _ hc => DNF.nodup_map_fst_of_mem_clean (List.mem_filter.mp hc).left)
      (fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).right)
      (one_div_two_pow_succ_le_of_floor_logb hM1 hε (le_max_right 1 _))
  refine ⟨L₀, hL₀_deg, U₀ + cap, Submodule.add_mem _ hU₀_deg hcap_deg,
    fun x => wideCap_pointwise ψ w hLU₀ x, ?_⟩
  have hsplit : (fun x : BitString n => (U₀ + cap) x - L₀ x) = fun x => (U₀ x - L₀ x) + cap x :=
    funext fun x => by simp only [Pi.add_apply]; ring
  rw [hsplit, expect_add_distrib]
  linarith

/-- **Bazzi–Razborov `O(log²(M / ε))` gap sandwich for general `M`-clause CNFs** (dual to
`isGapSandwiched_dnf` via `CNF.eval_negate` and `IsGapSandwiched.not_bool`): every `M`-clause CNF
`ψ` (`1 ≤ M`) is `(razborovDeg M ε, ε)`-gap-sandwiched for every `ε > 0`. -/
theorem isGapSandwiched_cnf (ψ : CNF (Fin n)) (hM : ψ.length ≤ M) (hM1 : 1 ≤ M) (hε : 0 < ε) :
    IsGapSandwiched (razborovDeg M ε) ε (fun x : BitString n => bitVal ℝ (ψ.eval x)) := by
  have hneg_len : ψ.negate.length ≤ M := by
    simpa only [CNF.negate, List.length_map] using hM
  have hdnf := (isGapSandwiched_dnf ψ.negate hneg_len hM1 hε).not_bool
  have hcongr : (fun x : BitString n => bitVal ℝ (!ψ.negate.eval x)) =
      fun x => bitVal ℝ (ψ.eval x) := funext fun x => by
    rw [CNF.eval_negate, Bool.not_not]
  rwa [hcongr] at hdnf

end Cslib.Circuits.Boolean.Unbounded

end
