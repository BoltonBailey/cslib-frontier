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

/-- **Size-independent width-`w` DNF high-degree Fourier tail** (after Y. Mansour, 1995; via
Håstad's switching lemma [Hastad1986] and LMN subsampling [LinialMansourNisan1993]): for any DNF
`φ` whose terms have length at most `w`, and any `s, t : ℕ`, the Fourier weight of
`signVal ∘ φ.eval` on sets of more than `t` coordinates is at most `2 / 2 ^ s` whenever
`2 * max 8 (2 * s) * (16 * w + 1) ≤ t + 1`. -/
theorem sum_fourierCoeff_sq_dnf_le (φ : DNF (Fin n)) (hlen : ∀ c ∈ φ, c.length ≤ w)
    (ht : 2 * max 8 (2 * s) * (16 * w + 1) ≤ t + 1) :
    ∑ U with t < #U, fourierCoeff (fun x : BitString n => signVal (φ.eval x)) U ^ 2 ≤
      2 / (2 : ℝ) ^ s := by
  have hclean : ∀ c ∈ DNF.clean φ, c.length ≤ w := fun c hc => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hc
    exact (List.dedup_sublist u).length_le.trans (hlen u (List.mem_filter.1 hu).1)
  simpa only [Nat.cast_one, mul_one] using
    sum_fourierCoeff_sq_le_of_not_shallow (f := fun x => φ.eval x) (G := 1)
      (Nat.succ_pos _) ht fun hsℓ => by
        rw [one_mul]
        have hcard := DNF.card_switching_le hclean (fun _ => DNF.nodup_map_fst_of_mem_clean)
          PartialAssignment.empty (n / (16 * w + 1)) s
        convert PartialAssignment.two_pow_mul_le_card_extensions hcard hsℓ
          (by simpa only [PartialAssignment.free_empty, card_univ, Fintype.card_fin] using
            Nat.mul_div_le n (16 * w + 1)) using 3
        ext ρ
        simp only [mem_filter, PartialAssignment.withFree, Shallow, not_lt, DNF.eval_clean]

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
  | nil => exact const_mem_lowDegree 0 1
  | cons l c ih =>
    have hlit : (fun x : BitString n => bitVal ℝ (Literal.eval x l)) ∈ lowDegree ℝ (Fin n) 1 := by
      cases hb : l.snd
      · convert one_sub_mem_lowDegree (bitVal_mem_lowDegree l.fst) using 1
        exact funext fun x => by cases hx : x l.fst <;> simp [Literal.eval, hb, hx]
      · convert bitVal_mem_lowDegree l.fst using 1
        exact funext fun x => by cases hx : x l.fst <;> simp [Literal.eval, hb, hx]
    convert mul_mem_lowDegree hlit ih using 1
    · rw [List.length_cons, Nat.add_comm]
    · refine funext fun x => ?_
      rw [Term.eval_cons, Pi.mul_apply]
      cases Literal.eval x l <;> cases Term.eval x c <;> norm_num

/-- Pointwise partition of a DNF by its first satisfied term. -/
private theorem bitVal_dnf_eval_eq_sum_first (ψ : DNF (Fin n)) (x : BitString n) :
    bitVal ℝ (DNF.eval x ψ) =
      ∑ j : Fin ψ.length, bitVal ℝ (Term.eval x ψ[j]) * bitVal ℝ (!DNF.eval x (ψ.take j.val)) := by
  induction ψ with
  | nil => simp
  | cons c ψ ih =>
    have hnot (b₁ b₂ : Bool) : bitVal ℝ (!(b₁ || b₂)) = bitVal ℝ (!b₁) * bitVal ℝ (!b₂) := by
      cases b₁ <;> cases b₂ <;> norm_num
    change bitVal ℝ (DNF.eval x (c :: ψ)) =
      ∑ j : Fin (ψ.length + 1),
        bitVal ℝ (Term.eval x (c :: ψ)[j]) * bitVal ℝ (!DNF.eval x ((c :: ψ).take j.val))
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin] at ih ⊢
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      List.take_zero, List.take_succ_cons, DNF.eval_nil, DNF.eval_cons, Bool.not_false,
      bitVal_true, mul_one]
    simp_rw [hnot, mul_left_comm (bitVal ℝ (Term.eval x _)), ← mul_sum, ← ih]
    cases Term.eval x c <;> cases DNF.eval x ψ <;> norm_num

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
    rw [max_eq_right (by omega), Nat.sub_add_cancel (by nlinarith)]
    nlinarith
  choose f hfdeg hfl2 using fun k : Fin ψ.length =>
    exists_mem_lowDegree_expect_sq_bitVal_sub_eq
      (fun x : BitString n => DNF.eval x (ψ.take k.val)) d₁
  let g : BitString n → ℝ :=
    ∑ k : Fin ψ.length, (fun x : BitString n => bitVal ℝ (Term.eval x ψ[k])) * (1 - f k)
  refine ⟨g, sum_mem_lowDegree univ fun k _ => mul_mem_lowDegree
      (lowDegree_mono (hlen _ (List.getElem_mem k.isLt)) (bitVal_term_eval_mem_lowDegree _))
      (one_sub_mem_lowDegree (hfdeg k)),
    fun x hx => by
      simp only [g, Finset.sum_apply, Pi.mul_apply]
      refine sum_eq_zero fun k _ => ?_
      have hk : Term.eval x ψ[k] = false := Bool.eq_false_iff.2 fun ht =>
        Bool.noConfusion (hx.symm.trans
          ((DNF.eval_eq_true_iff x ψ).2 ⟨ψ[k], List.getElem_mem k.isLt, ht⟩))
      rw [hk, bitVal_false, zero_mul], ?_⟩
  calc 𝔼 x : BitString n, (bitVal ℝ (DNF.eval x ψ) - g x) ^ 2
      ≤ 𝔼 x : BitString n, (ψ.length : ℝ) *
          ∑ k : Fin ψ.length, (bitVal ℝ (DNF.eval x (ψ.take k.val)) - f k x) ^ 2 :=
        expect_le_expect fun x _ => by
          have hdiff : bitVal ℝ (DNF.eval x ψ) - g x = ∑ k : Fin ψ.length,
              bitVal ℝ (Term.eval x ψ[k]) * (f k x - bitVal ℝ (DNF.eval x (ψ.take k.val))) := by
            simp only [g, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
            rw [bitVal_dnf_eval_eq_sum_first ψ x, ← sum_sub_distrib]
            exact sum_congr rfl fun k _ => by rw [bitVal_not, ← mul_sub, sub_sub_sub_cancel_left]
          rw [hdiff]
          have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin ψ.length)))
            (f := fun k =>
              bitVal ℝ (Term.eval x ψ[k]) * (f k x - bitVal ℝ (DNF.eval x (ψ.take k.val))))
          rw [card_univ, Fintype.card_fin] at hcs
          refine hcs.trans
            (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _))
          rw [mul_pow, sub_sq_comm]
          exact mul_le_of_le_one_left (sq_nonneg _) (by cases Term.eval x ψ[k] <;> norm_num)
    _ = (ψ.length : ℝ) * ∑ k : Fin ψ.length,
          𝔼 x : BitString n, (bitVal ℝ (DNF.eval x (ψ.take k.val)) - f k x) ^ 2 := by
        rw [← mul_expect, expect_sum_comm]
    _ ≤ (ψ.length : ℝ) * ∑ _k : Fin ψ.length, (1 / (2 : ℝ) ^ (s + 1)) := by
        gcongr with k
        rw [hfl2 k]
        refine (div_le_div_of_nonneg_right (sum_fourierCoeff_sq_dnf_le (ψ.take k.val)
          (fun c hc => hlen c (List.mem_of_mem_take hc)) hd₁) (by norm_num)).trans_eq ?_
        rw [pow_succ]
        ring
    _ = (ψ.length : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Replacing a DNF by `DNF.clean φ` preserves gap sandwiching since cleaning preserves
evaluation. -/
private theorem isGapSandwiched_of_clean {D : ℕ} (φ : DNF (Fin n))
    (h : IsGapSandwiched D ε fun x : BitString n => bitVal ℝ (DNF.eval x (DNF.clean φ))) :
    IsGapSandwiched D ε fun x : BitString n => bitVal ℝ (φ.eval x) := by
  simpa only [DNF.eval_clean] using h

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
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
    exact hwidth t (List.mem_filter.1 ht).1 (List.mem_filter.1 ht).2
  set s := max 4 (Nat.ceil (Real.logb 2 ((M : ℝ) ^ 3 / ε)))
  set d₁ := 68 * w * s - 1
  have hs4 : 4 ≤ s := le_max_left 4 _
  have hdeg_le : 3 * w + 2 * d₁ ≤ razborovWidthDeg M w ε := by
    change 3 * w + 2 * d₁ ≤ (136 * s + 3) * w
    nlinarith [Nat.sub_le (68 * w * s) 1]
  obtain ⟨gψ, hgψ_deg, hgψ0, hgψ_l2⟩ := exists_zeroEnergy_approx_dnf ψ hw hs4 hψ_w
  choose gj hgj_deg hgj0 hgj_l2 using fun j : Fin ψ.length =>
    exists_zeroEnergy_approx_dnf (ψ.take j.val) hw hs4
      (fun c hc => hψ_w c (List.mem_of_mem_take hc))
  let L : BitString n → ℝ := 1 - (1 - gψ) ^ 2
  let U : BitString n → ℝ :=
    ∑ j : Fin ψ.length, (fun x : BitString n => bitVal ℝ (Term.eval x ψ[j])) * (1 - gj j) ^ 2
  have hsq {b : Bool} {y : ℝ} (h0 : b = false → y = 0) :
      bitVal ℝ (!b) ≤ (1 - y) ^ 2 ∧ (1 - y) ^ 2 - bitVal ℝ (!b) = (bitVal ℝ b - y) ^ 2 := by
    cases b
    · simp [h0 rfl]
    · simp only [Bool.not_true, bitVal_false, bitVal_true]
      exact ⟨sq_nonneg _, by ring⟩
  refine ⟨L, lowDegree_mono (by omega : 2 * (w + d₁) ≤ razborovWidthDeg M w ε)
      (one_sub_mem_lowDegree (pow_mem_lowDegree (one_sub_mem_lowDegree hgψ_deg) 2)),
    U, lowDegree_mono hdeg_le (sum_mem_lowDegree univ fun j _ =>
      lowDegree_mono (by omega : w + 2 * (w + d₁) ≤ 3 * w + 2 * d₁) (mul_mem_lowDegree
        (lowDegree_mono (hψ_w _ (List.getElem_mem j.isLt)) (bitVal_term_eval_mem_lowDegree _))
        (pow_mem_lowDegree (one_sub_mem_lowDegree (hgj_deg j)) 2))),
    fun x => ⟨?_, ?_⟩, ?_⟩
  · dsimp only [L, Pi.sub_apply, Pi.one_apply, Pi.pow_apply]
    linarith [(hsq (hgψ0 x)).1, bitVal_not (R := ℝ) (DNF.eval x ψ)]
  · dsimp only
    rw [bitVal_dnf_eval_eq_sum_first ψ x]
    simp only [U, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply]
    exact sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hsq (hgj0 j x)).1 (by cases Term.eval x ψ[j] <;> norm_num)
  · have hψM : (ψ.length : ℝ) ≤ M := Nat.cast_le.2 hψ_len
    have hM1R : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM1
    have hM0 : (0 : ℝ) < M := by linarith
    calc 𝔼 x : BitString n, (U x - L x)
        ≤ 𝔼 x : BitString n,
            ((∑ j : Fin ψ.length, (bitVal ℝ (DNF.eval x (ψ.take j.val)) - gj j x) ^ 2) +
              (bitVal ℝ (DNF.eval x ψ) - gψ x) ^ 2) := expect_le_expect fun x _ => by
          have hU : U x - bitVal ℝ (DNF.eval x ψ) = ∑ j : Fin ψ.length,
              bitVal ℝ (Term.eval x ψ[j]) *
                (bitVal ℝ (DNF.eval x (ψ.take j.val)) - gj j x) ^ 2 := by
            rw [bitVal_dnf_eval_eq_sum_first ψ x]
            simp only [U, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply,
              ← sum_sub_distrib]
            exact sum_congr rfl fun j _ => by rw [← mul_sub, (hsq (hgj0 j x)).2]
          have hL : bitVal ℝ (DNF.eval x ψ) - L x = (bitVal ℝ (DNF.eval x ψ) - gψ x) ^ 2 := by
            dsimp only [L, Pi.sub_apply, Pi.one_apply, Pi.pow_apply]
            linarith [(hsq (hgψ0 x)).2, bitVal_not (R := ℝ) (DNF.eval x ψ)]
          rw [← sub_add_sub_cancel (U x) (bitVal ℝ (DNF.eval x ψ)) (L x), hU, hL]
          gcongr with j
          exact mul_le_of_le_one_left (sq_nonneg _) (by cases Term.eval x ψ[j] <;> norm_num)
      _ = (∑ j : Fin ψ.length,
            𝔼 x : BitString n, (bitVal ℝ (DNF.eval x (ψ.take j.val)) - gj j x) ^ 2) +
            𝔼 x : BitString n, (bitVal ℝ (DNF.eval x ψ) - gψ x) ^ 2 := by
          rw [expect_add_distrib, expect_sum_comm]
      _ ≤ (∑ _j : Fin ψ.length, ((M : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1))) +
            (M : ℝ) ^ 3 / (2 : ℝ) ^ (s + 1) :=
          add_le_add
            (sum_le_sum fun j _ => (hgj_l2 j).trans <| by
              gcongr
              exact_mod_cast (List.length_take_le j.val ψ).trans (j.isLt.le.trans hψ_len))
            (hgψ_l2.trans
              (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (M : ℝ)]) (by positivity)))
      _ ≤ (M : ℝ) * ((M : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1)) + (M : ℝ) ^ 3 / (2 : ℝ) ^ (s + 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr
      _ = (M : ℝ) ^ 3 / (2 : ℝ) ^ s := by
          rw [pow_succ]
          ring
      _ ≤ ε := by
          rw [div_le_comm₀ (by positivity) hε,
            ← Real.rpow_logb (b := 2) (x := (M : ℝ) ^ 3 / ε) (by norm_num) (by norm_num)
              (by positivity), ← Real.rpow_natCast 2 s]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
            ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 4 _)))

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
  obtain ⟨L₀, hL₀_deg, U₀, hU₀_deg, hLU₀, hexp₀⟩ :=
    isGapSandwiched_dnf_of_width_le ψNarrow ((List.length_filter_le _ _).trans hψ_len)
      hM1 hw1 (half_pos hε) fun c hc _ =>
        (List.dedup_sublist c).length_le.trans (of_decide_eq_true (List.mem_filter.1 hc).2)
  dsimp only at hLU₀
  have hw1_le_deg : w + 1 ≤ razborovDeg M ε := by
    change w + 1 ≤ (136 * max 4 (Nat.ceil (Real.logb 2 ((M : ℝ) ^ 3 / (ε / 2)))) + 3) * w
    nlinarith [le_max_left 4 (Nat.ceil (Real.logb 2 ((M : ℝ) ^ 3 / (ε / 2))))]
  let cap : BitString n → ℝ :=
    ∑ j : Fin ψWide.length, fun x : BitString n => bitVal ℝ (Term.eval x ((ψWide[j]).take (w + 1)))
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hwide_bound : (1 : ℝ) / (2 : ℝ) ^ (w + 1) ≤ ε / (2 * (M : ℝ)) := by
    rw [one_div, ← inv_div, inv_le_inv₀ (by positivity) (by positivity),
      ← Real.rpow_logb (b := 2) (x := 2 * (M : ℝ) / ε) (by norm_num) (by norm_num) (by positivity),
      ← Real.rpow_natCast 2 (w + 1)]
    have hw' : (⌊Real.logb 2 (2 * (M : ℝ) / ε)⌋₊ : ℝ) ≤ w := Nat.cast_le.2 (le_max_right 1 _)
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    linarith [Nat.lt_floor_add_one (Real.logb 2 (2 * (M : ℝ) / ε))]
  refine ⟨L₀, hL₀_deg, U₀ + cap, Submodule.add_mem _ hU₀_deg
      (sum_mem_lowDegree univ fun j _ =>
        lowDegree_mono ((List.length_take_le (w + 1) _).trans hw1_le_deg)
          (bitVal_term_eval_mem_lowDegree _)),
    fun x => ⟨?_, ?_⟩, ?_⟩
  · refine (hLU₀ x).1.trans ?_
    dsimp only
    cases hnx : DNF.eval x ψNarrow
    · cases DNF.eval x ψ <;> norm_num
    · obtain ⟨c, hc, hcx⟩ := (DNF.eval_eq_true_iff x ψNarrow).1 hnx
      rw [(DNF.eval_eq_true_iff x ψ).2 ⟨c, (List.mem_filter.1 hc).1, hcx⟩]
  · have hcap0 : 0 ≤ cap x := by
      simp only [cap, Finset.sum_apply]
      exact sum_nonneg fun j _ => by cases Term.eval x _ <;> norm_num
    have hU0 : 0 ≤ U₀ x := le_trans (by cases DNF.eval x ψNarrow <;> norm_num) (hLU₀ x).2
    dsimp only [Pi.add_apply]
    cases hψx : DNF.eval x ψ
    · exact add_nonneg hU0 hcap0
    · obtain ⟨c, hc, hcx⟩ := (DNF.eval_eq_true_iff x ψ).1 hψx
      simp only [bitVal_true]
      by_cases hcw : c.length ≤ w
      · have hnt : DNF.eval x ψNarrow = true :=
          (DNF.eval_eq_true_iff x ψNarrow).2 ⟨c, List.mem_filter.2 ⟨hc, decide_eq_true hcw⟩, hcx⟩
        exact le_add_of_le_of_nonneg (by simpa only [hnt, bitVal_true] using (hLU₀ x).2) hcap0
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1
          (List.mem_filter.2 ⟨hc, decide_eq_true (Nat.lt_of_not_ge hcw)⟩ : c ∈ ψWide)
        have htake : Term.eval x ((ψWide[j]).take (w + 1)) = true :=
          (Term.eval_eq_true_iff x _).2 fun l hl =>
            (Term.eval_eq_true_iff x _).1 hcx l (List.mem_of_mem_take hl)
        refine le_add_of_nonneg_of_le hU0 ?_
        simp only [cap, Finset.sum_apply]
        simpa only [Fin.getElem_fin, htake, bitVal_true] using single_le_sum
          (f := fun i : Fin ψWide.length => bitVal ℝ (Term.eval x ((ψWide[i]).take (w + 1))))
          (fun i _ => by cases Term.eval x _ <;> norm_num) (mem_univ ⟨j, hj⟩)
  · simp only [Pi.add_apply]
    rw [expect_congr rfl fun x _ => add_sub_right_comm (U₀ x) (cap x) (L₀ x), expect_add_distrib]
    refine (add_le_add hexp₀ ?_).trans_eq (add_halves ε)
    simp only [cap, Finset.sum_apply]
    rw [expect_sum_comm]
    calc ∑ j : Fin ψWide.length,
            𝔼 x : BitString n, bitVal ℝ (Term.eval x ((ψWide[j]).take (w + 1)))
        ≤ ∑ _j : Fin ψWide.length, (ε / (2 * (M : ℝ))) := sum_le_sum fun j _ => by
          let c : Term (Fin n) := (ψWide[j]).take (w + 1)
          have hj := List.getElem_mem j.isLt
          have hwidth : c.varWidth = w + 1 := by
            have hnd : (c.map Prod.fst).Nodup :=
              ((List.take_sublist (w + 1) ψWide[j]).map Prod.fst).nodup
                (DNF.nodup_map_fst_of_mem_clean (List.mem_filter.1 hj).1)
            rw [Term.varWidth, List.toFinset_card_of_nodup hnd, List.length_map]
            exact List.length_take_of_le (of_decide_eq_true (List.mem_filter.1 hj).2)
          have hwn : w + 1 ≤ n := hwidth ▸ (card_le_univ _).trans_eq (Fintype.card_fin n)
          have hcard : (#{x : BitString n | Term.eval x c = true} : ℝ) ≤
              (2 : ℝ) ^ (n - (w + 1)) := by
            simpa only [Fintype.card_fin, hwidth, Nat.cast_pow, Nat.cast_ofNat] using
              (Nat.cast_le (α := ℝ)).2 (Term.card_filter_eval_le c)
          refine le_trans ?_ hwide_bound
          rw [expect_eq_sum_div_card,
            show (∑ x : BitString n, bitVal ℝ (Term.eval x c)) =
                (#{x : BitString n | Term.eval x c = true} : ℝ) by simp [bitVal, sum_boole],
            card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
            Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
            (by rw [← pow_add, Nat.sub_add_cancel hwn])
      _ = (ψWide.length : ℝ) * (ε / (2 * (M : ℝ))) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (ε / (2 * (M : ℝ))) := by
          gcongr
          exact_mod_cast (List.length_filter_le _ _).trans hψ_len
      _ = ε / 2 := by
          rw [mul_div_assoc', mul_comm (M : ℝ), mul_div_mul_right _ _ hM0.ne']

/-- **Bazzi–Razborov `O(log²(M / ε))` gap sandwich for general `M`-clause CNFs** (dual to
`isGapSandwiched_dnf` via `CNF.eval_negate` and `IsGapSandwiched.not_bool`): every `M`-clause CNF
`ψ` (`1 ≤ M`) is `(razborovDeg M ε, ε)`-gap-sandwiched for every `ε > 0`. -/
theorem isGapSandwiched_cnf (ψ : CNF (Fin n)) (hM : ψ.length ≤ M) (hM1 : 1 ≤ M) (hε : 0 < ε) :
    IsGapSandwiched (razborovDeg M ε) ε (fun x : BitString n => bitVal ℝ (ψ.eval x)) := by
  simpa only [CNF.eval_negate, Bool.not_not] using
    (isGapSandwiched_dnf ψ.negate (by simpa [CNF.negate] using hM) hM1 hε).not_bool

end Cslib.Circuits.Boolean.Unbounded

end
