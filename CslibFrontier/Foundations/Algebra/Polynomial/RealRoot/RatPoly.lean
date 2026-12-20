/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.RootBound
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.Sturm
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.DivMod
public import Mathlib.Data.List.SignVariations
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.List.GetD

/-!
# Computable Rational Sturm Evaluation, Cauchy Bounds, and Mignotte Depth

Building on the general coefficient-list polynomial arithmetic and Euclidean division in
`Polynomial.CoeffList`, this module provides computable Sturm sequences (`sturmSeqList`), rational
sign-variation counting (`sturmVariationsList`), Cauchy root bounds (`cauchyBoundNat`), integer
denominator clearing (`clearDenomsList`), and Mignotte bisection-depth computation
(`mignotteBisectionDepth`) on `List ℚ`, and proves their correspondence with Mathlib's `Polynomial`
and `Polynomial.sturmVariations` over `ℝ`.

## Main definitions

* `Cslib.RealRoot.sturmSeqList`, `Cslib.RealRoot.sturmVariationsList`: computable Sturm sequence
  and rational sign-variation evaluation over `ℚ`.
* `Cslib.RealRoot.cauchyBoundNat`, `Cslib.RealRoot.lcmDens`, `Cslib.RealRoot.clearDenomsList`,
  `Cslib.RealRoot.sqNormList`, `Cslib.RealRoot.mignotteSepSqInv`,
  `Cslib.RealRoot.mignotteBisectionDepth`: computable Cauchy root bound, integer clearing,
  Mignotte separation denominator, and bisection-depth bound.

## Main results

* `Cslib.RealRoot.sturmSeqList_map_ofCoeffList`: `sturmSeqList` computes `Polynomial.sturmSeq`
  elementwise under `Polynomial.ofCoeffList`.
* `Cslib.RealRoot.sturmVariationsList_eq_sturmVariations`:
  `sturmVariationsList (sturmSeqList cs) x` equals
  `sturmVariations ((ofCoeffList cs).map (algebraMap ℚ ℝ)) x`.
* `Cslib.RealRoot.abs_lt_cauchyBoundNat_of_isRoot`, `Cslib.RealRoot.dyadic_width_lt_root_sep`,
  and `Cslib.RealRoot.mignotteBisectionDepth_le`: verified Cauchy root enclosure, Mignotte
  bisection separation guarantee, and logarithmic depth bound.

## References

* [BasuPollackRoy2006] (locator unverified)
* [Mahler1964] (originator of the Mahler-measure root-separation inequality; locator unverified)
* [Mignotte1982] (locator unverified)
-/

public section

namespace Cslib.RealRoot

open Polynomial

/-- Fuel-bounded computable Sturm sequence on trimmed lists. -/
@[expose] def sturmSeqAux : ℕ → List ℚ → List ℚ → List (List ℚ)
  | 0, p, _ => [p]
  | n + 1, p, q =>
    if q.isEmpty then [p]
    else p :: sturmSeqAux n q (CoeffList.negMod p q)

/-- Computable Sturm sequence of a rational coefficient list `cs`. -/
@[expose] def sturmSeqList (cs : List ℚ) : List (List ℚ) :=
  let p := CoeffList.trim cs
  if p.isEmpty then []
  else
    let dp := CoeffList.deriv p
    sturmSeqAux dp.length p dp

private theorem sturmSeqAux_spec : ∀ (n : ℕ) (p q : List ℚ),
    CoeffList.IsTrimmed p → p ≠ [] → CoeffList.IsTrimmed q → q.length ≤ n →
    (sturmSeqAux n p q).map ofCoeffList = Polynomial.sturmSeq (ofCoeffList p) (ofCoeffList q) ∧
      (sturmSeqAux n p q).length ≤ n + 1 ∧
      ∀ f ∈ sturmSeqAux n p q, f.length ≤ max p.length q.length
  | 0, p, q, hp, hp0, _, hqn => by
    obtain rfl : q = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hqn)
    simp [sturmSeqAux, sturmSeq_zero_right, hp.ofCoeffList_ne_zero hp0]
  | n + 1, p, [], hp, hp0, _, _ => by
    simp [sturmSeqAux, sturmSeq_zero_right, hp.ofCoeffList_ne_zero hp0]
  | n + 1, p, a :: as, hp, hp0, hq, hqn => by
    have hr := (CoeffList.length_negMod_lt (a := p)
      (hq.ofCoeffList_ne_zero (List.cons_ne_nil a as))).trans_le (CoeffList.length_trim_le _)
    obtain ⟨ih_map, ih_len, ih_mem⟩ := sturmSeqAux_spec n (a :: as)
      (CoeffList.negMod p (a :: as)) hq (List.cons_ne_nil a as) (CoeffList.isTrimmed_negMod _ _)
      (by omega)
    simp only [sturmSeqAux, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.length_cons, List.mem_cons]
    exact ⟨by rw [sturmSeq_cons (hp.ofCoeffList_ne_zero hp0), ih_map, CoeffList.ofCoeffList_negMod],
      by omega, fun f hf => hf.elim (fun h => h ▸ le_max_left _ _)
        fun hf => (ih_mem f hf).trans (max_le (le_max_right _ _) (hr.le.trans (le_max_right _ _)))⟩

private theorem sturmSeqList_spec (cs : List ℚ) :
    (sturmSeqList cs).map ofCoeffList =
        Polynomial.sturmSeq (ofCoeffList cs) (derivative (ofCoeffList cs)) ∧
      (sturmSeqList cs).length ≤ (ofCoeffList cs).natDegree + 1 ∧
      ∀ f ∈ sturmSeqList cs, f.length ≤ (CoeffList.trim cs).length := by
  by_cases hne : CoeffList.trim cs = []
  · simp [sturmSeqList, hne, (CoeffList.trim_eq_nil_iff cs).mp hne]
  · obtain ⟨hmap, hlen, hmem⟩ := sturmSeqAux_spec (CoeffList.deriv (CoeffList.trim cs)).length
      (CoeffList.trim cs) (CoeffList.deriv (CoeffList.trim cs))
      (CoeffList.isTrimmed_trim cs) hne (CoeffList.isTrimmed_deriv _) le_rfl
    have := CoeffList.length_deriv_le (CoeffList.trim cs)
    have := CoeffList.length_trim_eq_natDegree_add_one (mt (CoeffList.trim_eq_nil_iff cs).mpr hne)
    simp only [sturmSeqList, List.isEmpty_eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by simpa only [CoeffList.ofCoeffList_deriv, CoeffList.ofCoeffList_trim] using hmap,
      by omega, fun f hf => (hmem f hf).trans (by omega)⟩

/-- `sturmSeqList cs` represents
`Polynomial.sturmSeq (ofCoeffList cs) (derivative (ofCoeffList cs))` elementwise under
`ofCoeffList`. -/
theorem sturmSeqList_map_ofCoeffList (cs : List ℚ) :
    (sturmSeqList cs).map ofCoeffList =
      Polynomial.sturmSeq (ofCoeffList cs) (derivative (ofCoeffList cs)) :=
  (sturmSeqList_spec cs).1

/-- Length bound `(sturmSeqList cs).length ≤ (ofCoeffList cs).natDegree + 1`. -/
theorem sturmSeqList_length_le (cs : List ℚ) :
    (sturmSeqList cs).length ≤ (ofCoeffList cs).natDegree + 1 :=
  (sturmSeqList_spec cs).2.1

/-- Entry length bound: every list in `sturmSeqList cs` has length at most
`(CoeffList.trim cs).length`. -/
theorem sturmSeqList_entry_length_le (cs : List ℚ) {f : List ℚ} (hf : f ∈ sturmSeqList cs) :
    f.length ≤ (CoeffList.trim cs).length :=
  (sturmSeqList_spec cs).2.2 f hf

/-- Rational Sturm sign variations of a precomputed Sturm sequence at `x : ℚ`. -/
@[expose] def sturmVariationsList (seq : List (List ℚ)) (x : ℚ) : ℕ :=
  (seq.map (evalCoeffList x)).signVariations

/-- `sturmVariationsList (sturmSeqList cs) x` equals the real Sturm sign-variation count
`Polynomial.sturmVariations ((ofCoeffList cs).map (algebraMap ℚ ℝ)) (x : ℝ)`. -/
theorem sturmVariationsList_eq_sturmVariations (cs : List ℚ) (x : ℚ) :
    sturmVariationsList (sturmSeqList cs) x =
      Polynomial.sturmVariations ((ofCoeffList cs).map (algebraMap ℚ ℝ)) (x : ℝ) := by
  rw [sturmVariationsList, Polynomial.sturmVariations, Polynomial.derivative_map,
    Cslib.ForMathlib.Polynomial.sturmSeq_map (algebraMap ℚ ℝ), ← sturmSeqList_map_ofCoeffList cs,
    ← List.signVariations_map (f := algebraMap ℚ ℝ) fun q => by
      rcases lt_trichotomy q 0 with h | rfl | h <;> simp [eq_ratCast, sign_neg, sign_pos, *]]
  simp only [List.map_map]
  exact congrArg List.signVariations (List.map_congr_left fun g _ => by
    simpa only [Function.comp_apply, eval_map, eval_ofCoeffList, eq_ratCast] using
      (eval₂_hom (p := ofCoeffList g) (algebraMap ℚ ℝ) x).symm)

/-- Maximum absolute value among a list of rational numbers (`0` on `[]`). -/
@[expose] def maxAbsList : List ℚ → ℚ
  | [] => 0
  | a :: as => max |a| (maxAbsList as)

/-- The recursive absolute maximum is the maximum fold over the mapped entries. -/
theorem maxAbsList_eq_foldl (l : List ℚ) :
    maxAbsList l = (l.map fun a => |a|).foldl max 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [maxAbsList, ih, List.map_cons, List.foldl_cons, max_comm 0 |a|, List.foldl_assoc]

/-- Nonnegativity of `maxAbsList l`. -/
theorem maxAbsList_nonneg (l : List ℚ) : 0 ≤ maxAbsList l :=
  maxAbsList_eq_foldl l ▸ List.le_foldl_max_self _ _

/-- Every indexed entry `l.getD i 0` has absolute value at most `maxAbsList l`. -/
theorem abs_getD_le_maxAbsList (l : List ℚ) (i : ℕ) : |l.getD i 0| ≤ maxAbsList l := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi, maxAbsList_eq_foldl]
    exact List.mem_le_foldl_max (List.mem_map_of_mem (f := fun a => |a|) (List.getElem_mem hi))
  · simpa only [List.getD_eq_default _ _ (Nat.le_of_not_lt hi), abs_zero] using maxAbsList_nonneg l

/-- Computable positive integer upper bound strictly greater than the absolute value of every
real root of `ofCoeffList cs`. -/
@[expose] def cauchyBoundNat (cs : List ℚ) : ℕ :=
  let t := CoeffList.trim cs
  if t.length ≤ 1 then 1
  else
    let lc := Option.getD t.getLast? 1
    let m := maxAbsList t.dropLast
    let b := m / |lc| + 1
    Int.natAbs b.num / b.den + 1

/-- `cauchyBoundNat cs` is always at least `1`. -/
theorem one_le_cauchyBoundNat (cs : List ℚ) : 1 ≤ cauchyBoundNat cs := by
  simp only [cauchyBoundNat]
  split_ifs <;> exact Nat.succ_pos _

/-- Every real root `r` of `(ofCoeffList cs).map (algebraMap ℚ ℝ)` (when nonzero) satisfies
`|r| < cauchyBoundNat cs`. -/
theorem abs_lt_cauchyBoundNat_of_isRoot {cs : List ℚ} (hcs : ofCoeffList cs ≠ 0) {r : ℝ}
    (hr : ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot r) :
    |r| < (cauchyBoundNat cs : ℝ) := by
  let t := CoeffList.trim cs
  have ht : CoeffList.IsTrimmed t := CoeffList.isTrimmed_trim cs
  have hdeg : t.length = (ofCoeffList t).natDegree + 1 :=
    CoeffList.ofCoeffList_trim cs ▸ CoeffList.length_trim_eq_natDegree_add_one hcs
  have ht0 : ofCoeffList t ≠ 0 := (CoeffList.ofCoeffList_trim cs).symm ▸ hcs
  have hr' : ((ofCoeffList t).map (algebraMap ℚ ℝ)).IsRoot r :=
    (CoeffList.ofCoeffList_trim cs).symm ▸ hr
  dsimp only [cauchyBoundNat]
  split_ifs with hlen
  · change t.length ≤ 1 at hlen
    have hc := eq_C_of_natDegree_eq_zero (by omega : (ofCoeffList t).natDegree = 0)
    rw [hc, Polynomial.map_C, IsRoot.def, eval_C, eq_ratCast, Rat.cast_eq_zero] at hr'
    exact absurd (by rw [hc, hr', C_0]) ht0
  · obtain ⟨l, lc, _, hteq⟩ := ht.exists_append_singleton (mt (CoeffList.trim_eq_nil_iff cs).mp hcs)
    have hcb := (ht.leadingCoeff_ofCoeffList.trans (by rw [hteq, List.getLastD_concat])) ▸
      abs_lt_cauchyBound_of_forall_coeff_le ht0 (maxAbsList_nonneg _) (fun i hi => by
        rw [coeff_ofCoeffList, List.getD_eq_getElem _ _ (by omega),
          ← List.getElem_dropLast (i := i) (by simp only [List.length_dropLast]; omega),
          ← List.getD_eq_getElem]
        exact abs_getD_le_maxAbsList t.dropLast i) hr'
    rw [show t.getLast? = some lc by simp [hteq], Option.getD_some]
    let b := maxAbsList t.dropLast / |lc| + 1
    have hrat_lt : b < ((b.num.natAbs / b.den + 1 : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den b]
      rw [div_lt_iff₀ (Nat.cast_pos.mpr b.den_pos), ← Nat.cast_mul, ← Int.cast_natCast]
      exact Int.cast_lt.mpr (Int.le_natAbs.trans_lt (Int.ofNat_lt.mpr
        ((Nat.lt_div_mul_add b.den_pos).trans_eq (Nat.add_one_mul ..).symm)))
    exact hcb.trans (by exact_mod_cast hrat_lt)

/-- Lowest common multiple of all denominators in a rational coefficient list. -/
@[expose] def lcmDens : List ℚ → ℕ
  | [] => 1
  | q :: qs => Nat.lcm q.den (lcmDens qs)

/-- `lcmDens cs` is always positive (`1 ≤ lcmDens cs`). -/
theorem one_le_lcmDens (cs : List ℚ) : 1 ≤ lcmDens cs := by
  induction cs with
  | nil => simp only [lcmDens, le_refl]
  | cons q qs ih => exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Rat.den_nz q) (by omega))

/-- Every element's denominator divides `lcmDens cs`. -/
theorem dvd_lcmDens {cs : List ℚ} {q : ℚ} (hq : q ∈ cs) : q.den ∣ lcmDens cs := by
  induction cs with
  | nil => cases hq
  | cons a as ih =>
    exact (List.mem_cons.mp hq).elim (fun h => h ▸ Nat.dvd_lcm_left _ _)
      fun h => (ih h).trans (Nat.dvd_lcm_right _ _)

/-- Clear denominators of `cs : List ℚ`, returning `(D, ns)` with `1 ≤ D` and
`ns.map (↑) = cs.map (D * ·)`. -/
@[expose] def clearDenomsList (cs : List ℚ) : ℕ × List ℤ :=
  let D := lcmDens cs
  (D, cs.map fun q => q.num * ((D / q.den : ℕ) : ℤ))

/-- `(clearDenomsList cs).2` represents `(clearDenomsList cs).1 * ofCoeffList cs` over `ℚ[X]`. -/
theorem ofCoeffList_clearDenomsList (cs : List ℚ) :
    (ofCoeffList (clearDenomsList cs).2).map (algebraMap ℤ ℚ) =
      C ((clearDenomsList cs).1 : ℚ) * ofCoeffList cs := by
  ext n
  simp only [clearDenomsList, coeff_map, coeff_ofCoeffList, coeff_C_mul, eq_intCast]
  by_cases hn : n < cs.length
  · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hn), List.getElem_map,
      List.getD_eq_getElem _ _ hn, Int.cast_mul, Int.cast_natCast,
      Nat.cast_div (dvd_lcmDens (List.getElem_mem hn)) (Nat.cast_ne_zero.mpr (Rat.den_nz _)),
      mul_div_assoc', mul_comm _ (lcmDens cs : ℚ), mul_div_assoc, Rat.num_div_den]
  · simp [Nat.le_of_not_lt hn]

/-- The clearing multiplier `(clearDenomsList cs).1` is always at least `1`. -/
theorem one_le_clearDenomsList_fst (cs : List ℚ) : 1 ≤ (clearDenomsList cs).1 :=
  one_le_lcmDens cs

/-- Sum of squares of an integer coefficient list. -/
@[expose] def sqNormList (ns : List ℤ) : ℕ :=
  ns.foldl (fun acc a => acc + Int.natAbs a ^ 2) 0

/-- `coeffSqNorm (ofCoeffList ns)` is bounded above by `sqNormList ns`. -/
theorem coeffSqNorm_ofCoeffList_le (ns : List ℤ) :
    coeffSqNorm (ofCoeffList ns) ≤ sqNormList ns := by
  rw [sqNormList, ← List.foldl_map, ← List.sum_eq_foldl,
    ← List.sum_range_getD_eq_sum_map ns 0, coeffSqNorm]
  exact (Finset.sum_le_sum_of_subset fun i hi => Finset.mem_range.mpr (by_contra fun h =>
    mem_support_iff.mp hi
      (by rw [coeff_ofCoeffList, List.getD_eq_default _ _ (not_lt.mp h)]))).trans_eq
    (Finset.sum_congr rfl fun i _ => by rw [coeff_ofCoeffList])

/-- Mignotte squared-separation denominator `d ^ (d + 2) * sqNormList ns ^ (d - 1)`. -/
@[expose] def mignotteSepSqInv (cs : List ℚ) : ℕ :=
  let t := CoeffList.trim cs
  let d := t.length - 1
  let ns := Prod.snd (clearDenomsList t)
  d ^ (d + 2) * (sqNormList ns) ^ (d - 1)

/-- Computable Mignotte bisection depth `K` ensuring dyadic width `2 * B / 2 ^ K` is strictly
smaller than any root gap when `2 ≤ deg p` (`0` when `deg p ≤ 1`). -/
@[expose] def mignotteBisectionDepth (cs : List ℚ) : ℕ :=
  let t := CoeffList.trim cs
  if t.length ≤ 2 then 0
  else
    let b := cauchyBoundNat cs
    let s := mignotteSepSqInv cs
    Nat.clog 4 (4 * b ^ 2 * s / 3 + 1)

/-- `mignotteBisectionDepth cs` vanishes whenever `(ofCoeffList cs).natDegree ≤ 1`. -/
theorem mignotteBisectionDepth_eq_zero_of_natDegree_le_one {cs : List ℚ}
    (hd : (ofCoeffList cs).natDegree ≤ 1) : mignotteBisectionDepth cs = 0 := by
  refine ite_eq_left ?_
  by_cases h0 : CoeffList.trim cs = []
  · simp [h0]
  · have := CoeffList.length_trim_eq_natDegree_add_one (mt (CoeffList.trim_eq_nil_iff cs).mpr h0)
    omega

/-- For nonzero `ofCoeffList cs`, the cleared-denominator integer coefficient squared norm is
at least `1`. -/
theorem one_le_sqNormList_clearDenoms_trim {cs : List ℚ} (hcs : ofCoeffList cs ≠ 0) :
    1 ≤ sqNormList (Prod.snd (clearDenomsList (CoeffList.trim cs))) := by
  have hp0 : ofCoeffList (clearDenomsList (CoeffList.trim cs)).2 ≠ 0 := fun h0 => by
    have hmap := ofCoeffList_clearDenomsList (CoeffList.trim cs)
    rw [h0, Polynomial.map_zero, CoeffList.ofCoeffList_trim] at hmap
    exact mul_ne_zero (C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_lcmDens _))))
      hcs hmap.symm
  exact Nat.le_trans (Nat.le_trans (Nat.pow_pos (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp0)))
    (Finset.single_le_sum (f := fun i => Int.natAbs ((ofCoeffList _).coeff i) ^ 2)
      (fun _ _ => Nat.zero_le _) (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hp0))))
    (coeffSqNorm_ofCoeffList_le _)

private theorem mignotteBisectionDepth_of_two_le {cs : List ℚ}
    (hd : 2 ≤ (ofCoeffList cs).natDegree) :
    mignotteSepSqInv cs = (ofCoeffList cs).natDegree ^ ((ofCoeffList cs).natDegree + 2) *
        sqNormList (clearDenomsList (CoeffList.trim cs)).2 ^ ((ofCoeffList cs).natDegree - 1) ∧
      mignotteBisectionDepth cs =
        Nat.clog 4 (4 * cauchyBoundNat cs ^ 2 * mignotteSepSqInv cs / 3 + 1) := by
  have hdeg := CoeffList.length_trim_eq_natDegree_add_one
    (ne_zero_of_natDegree_gt (n := 0) (p := ofCoeffList cs) (by omega))
  exact ⟨by simp only [mignotteSepSqInv, hdeg, Nat.add_sub_cancel], ite_eq_right (by omega)⟩

/-- Dyadic bisection at depth `mignotteBisectionDepth cs` shrinks the interval width
`2 * cauchyBoundNat cs / 2 ^ K` strictly below the Mignotte separation between any two distinct
real roots of separable `ofCoeffList cs` (`2 ≤ natDegree`). -/
theorem dyadic_width_lt_root_sep {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    (hd : 2 ≤ (ofCoeffList cs).natDegree) {α β : ℝ}
    (hα : ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot α)
    (hβ : ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot β) (hne : α ≠ β) :
    2 * (cauchyBoundNat cs : ℝ) / (2 : ℝ) ^ mignotteBisectionDepth cs < |α - β| := by
  obtain ⟨hs_eq, hk_eq⟩ := mignotteBisectionDepth_of_two_le hd
  have hmignotte_s : (3 : ℝ) ≤ |α - β| ^ 2 * (mignotteSepSqInv cs : ℝ) :=
    (mignotte_sep_sqNorm_rat hd hsep
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_clearDenomsList_fst _)))
      (CoeffList.ofCoeffList_trim cs ▸ ofCoeffList_clearDenomsList (CoeffList.trim cs))
      hα hβ hne).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs_eq.symm ▸
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (coeffSqNorm_ofCoeffList_le _) _))) (sq_nonneg _))
  have hwidth_sq : (2 * (cauchyBoundNat cs : ℝ) / (2 : ℝ) ^ mignotteBisectionDepth cs) ^ 2 *
      (mignotteSepSqInv cs : ℝ) < 3 := by
    rw [div_pow, mul_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), ← pow_mul, mul_comm _ 2,
      pow_mul]
    norm_num only
    exact_mod_cast (show 4 * cauchyBoundNat cs ^ 2 * mignotteSepSqInv cs <
        3 * 4 ^ mignotteBisectionDepth cs by
      have := hk_eq ▸ Nat.le_pow_clog (by decide : 1 < 4)
        (4 * cauchyBoundNat cs ^ 2 * mignotteSepSqInv cs / 3 + 1)
      omega)
  exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
    ((mul_lt_mul_iff_left₀ (pos_of_mul_pos_right (by linarith) (sq_nonneg |α - β|))).mp
      (hwidth_sq.trans_le hmignotte_s))

/-- Logarithmic upper bound on `mignotteBisectionDepth cs` in terms of `cauchyBoundNat cs`,
`natDegree`, and cleared-denominator `sqNormList`. -/
theorem mignotteBisectionDepth_le (cs : List ℚ) (hd : 2 ≤ (ofCoeffList cs).natDegree) :
    mignotteBisectionDepth cs ≤
      1 + 2 * Nat.clog 4 (cauchyBoundNat cs) +
        ((ofCoeffList cs).natDegree + 2) * Nat.clog 4 (ofCoeffList cs).natDegree +
        ((ofCoeffList cs).natDegree - 1) *
          Nat.clog 4 (sqNormList (Prod.snd (clearDenomsList (CoeffList.trim cs)))) := by
  obtain ⟨hs_eq, hk_eq⟩ := mignotteBisectionDepth_of_two_le hd
  have hx : 1 ≤ cauchyBoundNat cs ^ 2 * mignotteSepSqInv cs :=
    Nat.mul_pos (Nat.pow_pos (one_le_cauchyBoundNat cs))
      (hs_eq ▸ Nat.mul_pos (Nat.pow_pos (by omega))
        (Nat.pow_pos (one_le_sqNormList_clearDenoms_trim
          (ne_zero_of_natDegree_gt (n := 0) (p := ofCoeffList cs) (by omega)))))
  rw [hk_eq]
  refine Nat.clog_le_of_le_pow ((show 4 * cauchyBoundNat cs ^ 2 * mignotteSepSqInv cs / 3 + 1 ≤
      4 * cauchyBoundNat cs ^ 2 * mignotteSepSqInv cs by
    rw [mul_assoc]
    omega).trans ?_)
  rw [hs_eq, mul_comm 2, mul_comm ((ofCoeffList cs).natDegree + 2),
    mul_comm ((ofCoeffList cs).natDegree - 1)]
  nat_log

end Cslib.RealRoot
