/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixOR

import CslibFrontier.Computability.Circuit.Boolean.Mod6.Internal
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Small
import CslibFrontier.Foundations.Data.MvPolynomial.ConsecutiveLayers
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductSpan
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.FieldTheory.Finite.Basic

/-!
# Walsh and rank obstructions for weak OR modulo six

Original results on the binary zero indicator of a weak representation of `OR` over `ZMod 6`,
complementing the degree bounds in
`CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixOR`.

Vanishing Walsh coefficients force vanishing moments of a low-degree ternary
indicator, so every coordinate restriction has a nonzero Walsh coefficient of small
weight. A separate argument uses the rank of ternary evaluations across cuts in a fixed
order. Selecting a basis of actual rows lets each block preserve every prefix
value without carrying the equations from earlier blocks.

## Main results

* `exists_walsh_ne_zero_of_weakOR_mod6` bounds the covering radius of the
  Walsh spectrum of the binary zero indicator on each coordinate restriction.
* `exists_quadratic_of_walsh_radius_two` exhibits a binary quadratic passing
  the Walsh covering condition in every dimension and on every restriction.
* `exists_even_inter_of_weakOR_mod6` bounds the dual covering radius of any
  subspace of binary zeros. `card_le_of_weakOR_mod6_of_pairwise_zeros` bounds
  the size of any family whose pairwise differences are binary zeros.
* `card_lt_of_weakOR_mod6_of_ternary_rank` gives a bound of order r times d²
  when centered ternary evaluation matrices have rank at most r in one variable order.

## Implementation notes

The restriction-method helpers shared with `ModSixOR` (`pt`, `Ternary`, `test`, `Joint`,
`reduce`, `components`, `indicator_bound` and `pivot`) come from
`CslibFrontier.Computability.Circuit.Boolean.Mod6.Internal`, which this module imports privately.
-/

public section

namespace Cslib.Circuits.Boolean.Mod6

open Finset MvPolynomial Cslib.BitString Internal
open Cslib.ForMathlib.MvPolynomial (eval_esymm_indicator totalDegree_esymm_le)

variable {ι : Type*} [DecidableEq ι]

variable {S : Finset ι} {q : MvPolynomial ι (ZMod 2)}

/-- Vanishing Walsh coefficients on all subsets of T imply a vanishing
moment against the Boolean monomial indexed by T. -/
private lemma moment_zero (T : Finset ι) (g : Finset ι → ZMod 3)
    (h : ∀ B ⊆ T, ∑ V ∈ S.powerset, g V * (-1) ^ (B ∩ V).card = 0) :
    ∑ V ∈ S.powerset, g V * (if T ⊆ V then 1 else 0) = 0 := by
  induction T using Finset.induction_on generalizing g with
  | empty => simpa using h ∅ Subset.rfl
  | @insert i T hi ih =>
    let f (V : Finset ι) := if i ∈ V then g V else 0
    have hh (B) (hb : B ⊆ T) :
        ∑ V ∈ S.powerset, f V * (-1) ^ (B ∩ V).card = 0 := by
      apply mul_left_cancel₀ (by decide : (2 : ZMod 3) ≠ 0)
      rw [mul_zero, ← sub_self (0 : ZMod 3)]
      refine Eq.trans ?_ (congrArg₂ (· - ·) (h B (hb.trans (subset_insert _ _)))
        (h (insert i B) (insert_subset_insert i hb)))
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun V _ => ?_
      by_cases hv : i ∈ V
      · have hn : i ∉ B ∩ V := fun he => hi (hb (mem_inter.mp he).1)
        rw [insert_inter_of_mem hv, card_insert_of_notMem hn, pow_succ,
          show f V = g V by simp [f, hv]]
        ring
      · rw [insert_inter_of_notMem hv, show f V = 0 by simp [f, hv], zero_mul, mul_zero, sub_self]
    refine Eq.trans (sum_congr rfl fun V _ => ?_) (ih f hh)
    by_cases hv : i ∈ V <;> simp [f, insert_subset_iff, hv]

private lemma moments_lowDegree {D : ℕ} {f : (ι → Bool) → ZMod 3}
    (hf : f ∈ lowDegree (ZMod 3) ι D) (g : Finset ι → ZMod 3)
    (hg : ∀ B ⊆ S, B.card ≤ D → ∑ V ∈ S.powerset, g V * (-1) ^ (B ∩ V).card = 0) :
    ∑ V ∈ S.powerset, g V * f (fun i => decide (i ∈ V)) = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨T, ht, rfl⟩ := hf
    change T.card ≤ D at ht
    simp only [Cslib.BitString.monomial_apply, decide_eq_true_eq, ← subset_iff]
    by_cases h : T ⊆ S
    · exact moment_zero T g fun B hb => hg B (hb.trans h) ((card_le_card hb).trans ht)
    refine sum_eq_zero fun V hv => ?_
    rw [ite_eq_right (fun he : T ⊆ V => h (he.trans (mem_powerset.mp hv))), mul_zero]
  | zero => simp
  | add _ _ _ _ ha hb => simp only [Pi.add_apply, mul_add, sum_add_distrib, ha, hb, add_zero]
  | smul c f _ h =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, h, mul_zero]

open scoped symmDiff in
private lemma walsh_mul (A B V : Finset ι) :
    (-1 : ZMod 3) ^ (A ∩ V).card * (-1) ^ (B ∩ V).card = (-1) ^ ((A ∆ B) ∩ V).card := by
  have he : (A ∩ V).card + (B ∩ V).card =
      ((A ∆ B) ∩ V).card + 2 * (A ∩ B ∩ V).card := by
    rw [Finset.symmDiff_def]
    finset_card
  rw [← pow_add, he, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

open scoped symmDiff in
/-- A translate of the ternary indicator reads one coefficient of any
weight supported on the corresponding translate of the binary zero set. -/
private lemma detect_weight {d : ℕ} (P : MvPolynomial ι (ZMod 6))
    (hd : P.totalDegree ≤ d) (hw : WeaklyRepresentsOR P) {S W : Finset ι}
    (hws : W ⊆ S) (g : Finset ι → ZMod 3) (hg : g W ≠ 0)
    (hs : ∀ V ⊆ S, g V ≠ 0 → (ZMod.cast (eval (pt (V ∆ W)) P) : ZMod 2) =
      ZMod.cast (eval (fun _ => 0) P)) :
    ∃ B ⊆ S, B.card ≤ 2 * d ∧ ∑ V ∈ S.powerset, g V * (-1) ^ (B ∩ V).card ≠ 0 := by
  obtain ⟨q, F, h, _, hf, he, _⟩ := components P hd hw S
  let Z := test F
  have hz : Z.totalDegree ≤ 2 * d := by simpa using test_degree F (fun _ => d) hf
  let Y := aeval (fun i => if i ∈ W then 1 - X i else X i : ι → Ternary ι) Z
  have hy : Y.totalDegree ≤ 2 * d := by
    refine (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le ?_ Z).trans hz
    intro i
    split <;> total_degree
  have hev (V : Finset ι) : eval (pt V) Y = eval (pt (V ∆ W)) Z := flip_eval W V Z
  by_contra! hn
  have ht : ∑ V ∈ S.powerset, g V * eval (pt V) Y = 0 :=
    moments_lowDegree (eval_mem_lowDegree _ hy) g hn
  rw [sum_eq_single_of_mem W (mem_powerset.mpr hws), hev, symmDiff_self] at ht
  · exact hg (by rwa [show eval (pt (⊥ : Finset ι)) Z = 1 from h.isolates.2.1, mul_one] at ht)
  intro V hv hn'
  by_cases hgv : g V = 0
  · rw [hgv, zero_mul]
  have hv' := mem_powerset.mp hv
  have hsub := symmDiff_subset_union.trans (union_subset hv' hws)
  rw [hev, show eval (pt (V ∆ W)) Z = 0 from h.isolates.2.2 _ hsub
    (symmDiff_nonempty.mpr hn') (by rw [he, sub_eq_zero]; exact hs V hv' hgv), mul_zero]

open scoped symmDiff in
/-- On every coordinate restriction, the Walsh spectrum modulo three of the
binary zero indicator covers the cube within Hamming radius 2d. The binary
zero set here is the fiber of the value at the origin modulo two. -/
theorem exists_walsh_ne_zero_of_weakOR_mod6 {d : ℕ} (P : MvPolynomial ι (ZMod 6))
    (hdeg : P.totalDegree ≤ d) (hW : WeaklyRepresentsOR P) (S A : Finset ι) :
    ∃ B ⊆ S, B.card ≤ 2 * d ∧
      ∑ V ∈ S.powerset, (if (ZMod.cast (eval (fun i => if i ∈ V then 1 else 0) P) : ZMod 2) =
        ZMod.cast (eval (fun _ => 0) P) then (-1 : ZMod 3) ^ ((A ∆ B) ∩ V).card else 0) ≠ 0 := by
  let g (V : Finset ι) : ZMod 3 := if (ZMod.cast (eval (pt V) P) : ZMod 2) =
      ZMod.cast (eval (fun _ => 0) P) then (-1) ^ (A ∩ V).card else 0
  have hs (V) (_ : V ⊆ S) (hg : g V ≠ 0) :
      (ZMod.cast (eval (pt (V ∆ ∅)) P) : ZMod 2) = ZMod.cast (eval (fun _ => 0) P) := by
    by_contra h
    simp only [Finset.symmDiff_def, sdiff_empty, empty_sdiff, union_empty] at h
    exact hg (ite_eq_right h)
  simpa only [g, pt_eq, ite_mul, walsh_mul, zero_mul] using
    detect_weight P hdeg hW (empty_subset S) g (by simp [g, pt_empty]) hs

/-! ### A quadratic obstruction to Walsh support bounds -/

private def weightWalsh (S A : Finset ι) (f : ℕ → ZMod 3) : ZMod 3 :=
  ∑ V ∈ S.powerset, f V.card * (-1) ^ (A ∩ V).card

private lemma weightWalsh_insert {i : ι} (hi : i ∉ S) (A : Finset ι) (f : ℕ → ZMod 3) :
    weightWalsh (insert i S) A f = weightWalsh S A f +
      (if i ∈ A then -1 else 1) * weightWalsh S A (fun k => f (k + 1)) := by
  unfold weightWalsh
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  refine sum_congr rfl fun V hv => ?_
  have hn := notMem_mono (mem_powerset.mp hv) hi
  rw [card_insert_of_notMem hn, inter_comm A (insert i V)]
  by_cases ha : i ∈ A
  · rw [insert_inter_of_mem ha, card_insert_of_notMem (fun h => hn (mem_inter.mp h).1),
      pow_succ, inter_comm, ite_eq_left ha]
    ring
  rw [insert_inter_of_notMem ha, inter_comm, ite_eq_right ha, one_mul]

open scoped symmDiff in
/-- Adjacent vanishing coefficients force both slices to vanish. -/
private lemma zero_slices {i : ι} (hi : i ∉ S) {A : Finset ι} {f : ℕ → ZMod 3}
    (h : weightWalsh (insert i S) A f = 0)
    (h' : weightWalsh (insert i S) (A ∆ {i}) f = 0) :
    weightWalsh S A f = 0 ∧ weightWalsh S A (fun k => f (k + 1)) = 0 := by
  have he (g : ℕ → ZMod 3) : weightWalsh S (A ∆ {i}) g = weightWalsh S A g := by
    refine sum_congr rfl fun V hv => ?_
    have hn := notMem_mono (mem_powerset.mp hv) hi
    simp [← walsh_mul, singleton_inter_of_notMem hn]
  rw [weightWalsh_insert hi] at h
  rw [weightWalsh_insert hi, he, he] at h'
  have hz : ∀ x y : ZMod 3, x - y = 0 → x + y = 0 → x = 0 ∧ y = 0 := by decide
  by_cases ha : i ∈ A
  · exact hz _ _ (by simpa [ha, ← sub_eq_add_neg] using h)
      (by simpa [mem_symmDiff, ha] using h')
  exact hz _ _ (by simpa [mem_symmDiff, ha, ← sub_eq_add_neg] using h')
    (by simpa [ha] using h)

/-- Each coordinate acts on two consecutive signed sums by a matrix of
determinant two. Hence the two sums cannot vanish together. -/
private lemma walsh_pair (f : ℕ → ZMod 3) (hf : ∀ k, f (k + 2) = -f k) (h0 : f 0 ≠ 0)
    (S A : Finset ι) :
    ¬ (weightWalsh S A f = 0 ∧ weightWalsh S A (fun k => f (k + 1)) = 0) := by
  induction S using Finset.induction_on with
  | empty => simp [weightWalsh, h0]
  | @insert i S hi ih =>
    have he : weightWalsh S A (fun k => f (k + 1 + 1)) = -weightWalsh S A f := by
      simp only [weightWalsh, show ∀ k, f (k + 1 + 1) = -f k from hf, neg_mul, sum_neg_distrib]
    rw [weightWalsh_insert hi, weightWalsh_insert hi, he]
    have hz : ∀ x y c : ZMod 3, x + c * y = 0 ∧ y + c * -x = 0 → x = 0 ∧ y = 0 := by decide
    exact fun h => ih (hz _ _ _ h)

private def quadraticZero (n : ℕ) : ZMod 3 := if (n.choose 2 : ZMod 2) = 0 then 1 else 0

private lemma quadraticZero_add (n : ℕ) : quadraticZero (n + 2) = 1 - quadraticZero n := by
  have he : ((n + 2).choose 2 : ZMod 2) = (n.choose 2 : ZMod 2) + 1 := by
    rw [Nat.choose_succ_succ (n+1) 1, Nat.choose_succ_succ n 1, Nat.choose_one_right,
      Nat.choose_one_right, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    exact (by decide : ∀ x y : ZMod 2, x + 1 + (x + y) = y + 1) _ _
  rw [quadraticZero, quadraticZero, he]
  exact (by decide : ∀ x : ZMod 2, (if x + 1 = 0 then (1 : ZMod 3) else 0) =
    1 - (if x = 0 then 1 else 0)) _

private lemma three_slices (S A : Finset ι) (h0 : weightWalsh S A quadraticZero = 0)
    (h1 : weightWalsh S A (fun k => quadraticZero (k + 1)) = 0)
    (h2 : weightWalsh S A (fun k => quadraticZero (k + 2)) = 0) : False := by
  let f k := 2 * quadraticZero k - 1
  have hf (k) : f (k + 2) = -f k := by
    unfold f
    rw [quadraticZero_add]
    ring
  have hz : weightWalsh S A (fun _ => 1) = 0 := by
    simp only [weightWalsh, quadraticZero_add, sub_mul, sum_sub_distrib] at h2
    unfold weightWalsh at h0 ⊢
    rwa [h0, sub_zero] at h2
  apply walsh_pair f hf (by decide) S A
  unfold weightWalsh at *
  simp only [f, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, h0, h1, hz, mul_zero, sub_zero,
    and_self]

open scoped symmDiff in
private lemma quadratic_cover (S A : Finset ι) :
    ∃ B ⊆ S, B.card ≤ 2 ∧ weightWalsh S (A ∆ B) quadraticZero ≠ 0 := by
  by_contra! h
  have h0 : weightWalsh S A quadraticZero = 0 := by
    simpa [Finset.symmDiff_def] using h ∅ (by simp) (by simp)
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp [weightWalsh, quadraticZero] at h0
  have h1 := h {i} (singleton_subset_iff.mpr hi) (by simp)
  let T := S.erase i
  have he : insert i T = S := insert_erase hi
  have hn : i ∉ T := notMem_erase _ _
  rw [← he] at h0 h1
  obtain ⟨hz, hs⟩ := zero_slices hn h0 h1
  rcases T.eq_empty_or_nonempty with ht | ⟨j, hj⟩
  · simp [ht, weightWalsh, quadraticZero] at hz
  have hij : j ≠ i := (mem_erase.mp hj).1
  have h2 := h {j} (singleton_subset_iff.mpr (mem_erase.mp hj).2) (by simp)
  have h3 := h {j, i} (insert_subset_iff.mpr ⟨(mem_erase.mp hj).2,
    singleton_subset_iff.mpr hi⟩) (by simp [hij])
  have hp : ({j} : Finset ι) ∆ {i} = {j, i} := by
    rw [Finset.symmDiff_eq_union (by simp [hij]), singleton_union]
  rw [← hp, ← symmDiff_assoc, ← he] at h3
  rw [← he] at h2
  obtain ⟨hz', hs'⟩ := zero_slices hn h2 h3
  rw [← insert_erase hj] at hz hs hz' hs'
  obtain ⟨h00, h01⟩ := zero_slices (notMem_erase j T) hz hz'
  exact three_slices _ _ h00 h01 (zero_slices (notMem_erase j T) hs hs').2

open scoped symmDiff in
/-- Walsh covering alone gives no arity bound. The binary quadratic
e₂ has covering radius at most two for the ternary Walsh support of
its zero indicator on every coordinate restriction, in every dimension. -/
theorem exists_quadratic_of_walsh_radius_two (ι : Type*) [DecidableEq ι] [Finite ι] :
    ∃ q : MvPolynomial ι (ZMod 2), q.totalDegree ≤ 2 ∧ eval (fun _ => 0) q = 0 ∧
      ∀ S A : Finset ι, ∃ B ⊆ S, B.card ≤ 2 ∧
        ∑ V ∈ S.powerset, (if eval (fun i => if i ∈ V then 1 else 0) q = 0 then
          (-1 : ZMod 3) ^ ((A ∆ B) ∩ V).card else 0) ≠ 0 := by
  let := Fintype.ofFinite ι
  refine ⟨esymm ι _ 2, totalDegree_esymm_le _ _ 2, ?_, fun S A => ?_⟩
  · simpa using eval_esymm_indicator (R := ZMod 2) (∅ : Finset ι) 2
  simpa only [eval_esymm_indicator, weightWalsh, quadraticZero, ite_mul, one_mul, zero_mul]
    using quadratic_cover S A

open scoped symmDiff in
/-- Every binary-zero subspace has dual covering radius at most 2d.
This applies to arbitrary linear subspaces in the original coordinates,
including ones with dense, overlapping generators. -/
theorem exists_even_inter_of_weakOR_mod6 {d : ℕ} (P : MvPolynomial ι (ZMod 6))
    (hd : P.totalDegree ≤ d) (hw : WeaklyRepresentsOR P) (S A : Finset ι)
    (C : Finset (Finset ι)) (hS : ∀ V ∈ C, V ⊆ S)
    (hadd : ∀ V ∈ C, ∀ W ∈ C, V ∆ W ∈ C)
    (hz : ∀ V ∈ C, (ZMod.cast (eval (fun i => if i ∈ V then 1 else 0) P) : ZMod 2) =
      ZMod.cast (eval (fun _ => 0) P)) :
    ∃ B ⊆ S, B.card ≤ 2 * d ∧ ∀ V ∈ C, Even ((A ∆ B) ∩ V).card := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨V₀, hV₀⟩
  · exact ⟨∅, empty_subset S, by simp, by simp⟩
  have h0 : ∅ ∈ C := by simpa using hadd V₀ hV₀ V₀ hV₀
  let g (V : Finset ι) : ZMod 3 := if V ∈ C then (-1) ^ (A ∩ V).card else 0
  have hs (V) (_ : V ⊆ S) (hg : g V ≠ 0) :
      (ZMod.cast (eval (pt (V ∆ ∅)) P) : ZMod 2) = ZMod.cast (eval (fun _ => 0) P) := by
    have hv : V ∈ C := by by_contra hv; simp [g, hv] at hg
    simpa [pt_eq, Finset.symmDiff_def] using hz V hv
  obtain ⟨B, hb, hc, hn⟩ := detect_weight P hd hw (empty_subset S) g (by simp [g, h0]) hs
  let f (V : Finset ι) := (-1 : ZMod 3) ^ ((A ∆ B) ∩ V).card
  have he : ∑ V ∈ C, f V ≠ 0 := by
    have hf : S.powerset.filter (· ∈ C) = C := by
      ext V
      exact mem_filter.trans (and_iff_right_of_imp fun hv => mem_powerset.mpr (hS V hv))
    simpa only [g, ite_mul, zero_mul, walsh_mul, ← sum_filter, hf, f] using hn
  refine ⟨B, hb, hc, fun W hW => ?_⟩
  have ht : (∑ V ∈ C, f V) * f W = ∑ V ∈ C, f V := by
    rw [sum_mul]
    refine sum_bij' (fun V _ => V ∆ W) (fun V _ => V ∆ W)
      (fun V hv => hadd V hv W hW) (fun V hv => hadd V hv W hW)
      (fun _ _ => symmDiff_symmDiff_cancel_right _ _)
      (fun _ _ => symmDiff_symmDiff_cancel_right _ _) ?_
    intro V _
    unfold f
    rw [inter_comm _ V, inter_comm _ W, walsh_mul, inter_comm]
  have h1 := mul_left_cancel₀ he (ht.trans (mul_one _).symm)
  exact (neg_one_pow_eq_one_iff_even (by decide : (-1 : ZMod 3) ≠ 1)).mp h1

open scoped symmDiff in
/-- A global dimension bound. On a family of inputs whose pairwise
differences are binary zeros, the Walsh moments through weight 2d recover
every ternary weight vector. The family need not be a subspace. -/
theorem card_le_of_weakOR_mod6_of_pairwise_zeros {d : ℕ}
    (P : MvPolynomial ι (ZMod 6)) (hd : P.totalDegree ≤ d) (hw : WeaklyRepresentsOR P)
    (S : Finset ι) (C : Finset (Finset ι)) (hS : ∀ V ∈ C, V ⊆ S)
    (hz : ∀ V ∈ C, ∀ W ∈ C,
      (ZMod.cast (eval (fun i => if i ∈ V ∆ W then 1 else 0) P) : ZMod 2) =
        ZMod.cast (eval (fun _ => 0) P)) :
    C.card ≤ (S.powerset.filter fun B => B.card ≤ 2 * d).card := by
  let L := S.powerset.filter fun B => B.card ≤ 2 * d
  let w (f : C → ZMod 3) (V : Finset ι) := if h : V ∈ C then f ⟨V, h⟩ else 0
  let M (f : C → ZMod 3) (B : L) :=
    ∑ V ∈ S.powerset, w f V * (-1) ^ (B.val ∩ V).card
  have hi : Function.Injective M := by
    intro f g he
    funext W
    by_contra hne
    let a (V) := w f V - w g V
    have ha : a W.val ≠ 0 := by simpa [a, w, W.property, sub_eq_zero] using hne
    have hs (V : Finset ι) (_ : V ⊆ S) (hn : a V ≠ 0) :
        (ZMod.cast (eval (pt (V ∆ W.val)) P) : ZMod 2) = ZMod.cast (eval (fun _ => 0) P) := by
      have hv : V ∈ C := by by_contra hv; simp [a, w, hv] at hn
      rw [pt_eq]
      exact hz V hv W.val W.property
    obtain ⟨B, hb, hc, hn⟩ := detect_weight P hd hw (hS _ W.property) a ha hs
    let b : L := ⟨B, mem_filter.mpr ⟨mem_powerset.mpr hb, hc⟩⟩
    apply hn
    simp only [a, sub_mul, sum_sub_distrib, sub_eq_zero]
    exact congrFun he b
  have hm := Fintype.card_le_of_injective M hi
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe] at hm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hm

/-- At a cut, call a suffix point neutral if it preserves the value at every prefix. -/
private def Neutral (P : Ternary ι) (U V : Finset ι) : Prop :=
  ∀ A ⊆ U, eval (pt (A ∪ V)) P = eval (pt A) P

private lemma row_span {α : Type*} {r : ℕ} (a : α → Fin r → ZMod 3)
    {β : Type*} (f : β → α)
    (hs : Submodule.span (ZMod 3) (Set.range (a ∘ f)) =
      Submodule.span (ZMod 3) (Set.range a)) (b : Fin r → ZMod 3)
    (hb : ∀ i, a (f i) ⬝ᵥ b = 0) (x : α) : a x ⬝ᵥ b = 0 := by
  have hx : a x ∈ Submodule.span (ZMod 3) (Set.range (a ∘ f)) := by
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self _)
  exact ForMathlib.dotProduct_eq_zero_of_mem_span_left (Set.forall_mem_range.2 hb) hx

/-- We select actual rows, so a rank factorization need not have polynomial factors. -/
private lemma neutral_point {r d : ℕ} {P : Ternary ι} (hd : P.totalDegree ≤ d)
    {U B : Finset ι} (hdis : Disjoint U B) (hsize : 2 * d * r < B.card)
    (a b : Finset ι → Fin r → ZMod 3)
    (he : ∀ A ⊆ U, ∀ V ⊆ B, eval (pt (A ∪ V)) P - eval (pt A) P = a A ⬝ᵥ b V) :
    ∃ V ⊆ B, V.Nonempty ∧ Neutral P U V := by
  let v : U.powerset → Fin r → ZMod 3 := fun A => a A.val
  obtain ⟨β, f, hf, hs, hi⟩ := exists_linearIndependent' (ZMod 3) v
  let := Fintype.ofInjective f hf
  have hc : Fintype.card β ≤ r := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using hi.fintype_card_le_finrank
  let F : β → Ternary ι := fun i => shift (pt (f i).val) P - C (eval (pt (f i).val) P)
  have hdeg (i) : (F i).totalDegree ≤ d := by
    have ht : (shift (pt (f i).val) P - P).totalDegree ≤ d :=
      (totalDegree_shift_sub_le _ P).trans (by omega)
    unfold F
    rw [← sub_add_cancel (shift _ P) P]
    total_degree
  have htest : (test F).totalDegree ≤ 2 * d * r := by
    refine (test_degree F (fun _ => d) hdeg).trans ?_
    simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (2 * d) hc
  have hrow (i) (V : Finset ι) (hv : V ⊆ B) : eval (pt V) (F i) = v (f i) ⬝ᵥ b V := by
    have ha := mem_powerset.mp (f i).property
    unfold F
    rw [eval_sub, eval_shift, eval_C, ← pt_disjoint_add (hdis.mono ha hv)]
    exact he _ ha _ hv
  have h0 : eval (pt (∅ : Finset ι)) (test F) = 1 := by
    refine (eval_test F _).mpr fun i => ?_
    rw [hrow i _ (empty_subset B), show v (f i) = a (f i).val from rfl,
      ← he _ (mem_powerset.mp (f i).property) _ (empty_subset B), union_empty, sub_self]
  by_contra hn
  refine hsize.not_ge (indicator_bound htest h0 fun V hv hne => eval_test_zero F V ?_)
  intro hz
  refine hn ⟨V, hv, hne, fun A ha => sub_eq_zero.mp ?_⟩
  rw [he A ha V hv]
  exact row_span v f hs (b V) (fun i => (hrow i V hv).symm.trans (hz i))
    ⟨A, mem_powerset.mpr ha⟩

/-- A neutral pivot can be frozen together with any unused coordinates of the block. -/
private lemma neutral_step {U W B : Finset ι} {P : Ternary ι}
    (hw : U ⊆ W) (hb : B ⊆ W) (hbu : Disjoint U B) (hne : B.Nonempty)
    (hn : Neutral P U B)
    (h : ∀ V, Disjoint U V → Neutral P U V → (eval (pt V) q = 0 ↔ V = ∅)) :
    ∀ V, Disjoint W V → Neutral P W V → (eval (pt V) (reduce B q) = 0 ↔ V = ∅) := by
  intro V hv ht
  have hv' := hv.mono_left hw
  have hjoin : Neutral P U (B ∪ V) := by
    intro A ha
    rw [← union_assoc, ht _ (union_subset (ha.trans hw) hb), hn A ha]
  have hone := ZMod.eq_one_of_ne_zero (fun hz =>
    (hne.mono (subset_union_left (s₂ := V))).ne_empty
      ((h _ (disjoint_union_right.mpr ⟨hbu, hv'⟩) hjoin).mp hz))
  unfold reduce
  rw [eval_sub, eval_diff (hv.mono_left hb), map_one, hone,
    show (1 : ZMod 2) - eval (pt V) q - 1 = -eval (pt V) q by ring, neg_eq_zero]
  exact h _ hv' (fun A ha => ht _ (ha.trans hw))

private lemma neutral_bound {n k : ℕ} {P : Ternary ι} (C : ℕ → Finset ι)
    (hc : Monotone C)
    (hp : ∀ m, m + k ≤ n → ∃ B ⊆ C (m + k) \ C m, B.Nonempty ∧ Neutral P (C m) B)
    {e m : ℕ} (hq : q.totalDegree ≤ e)
    (h : ∀ V, Disjoint (C m) V → Neutral P (C m) V → (eval (pt V) q = 0 ↔ V = ∅)) :
    n < m + (e + 1) * k := by
  induction e generalizing q m with
  | zero =>
    rw [zero_add, one_mul]
    by_contra! hle
    obtain ⟨B, hb, hne, hn⟩ := hp m hle
    have h0 := (h ∅ (disjoint_empty_right _) (fun A _ => by rw [union_empty])).mpr rfl
    exact hne.ne_empty ((h _ (disjoint_sdiff.mono_right hb) hn).mp ((eval_const hq B).trans h0))
  | succ e ih =>
    rw [Nat.succ_mul, add_comm _ k, ← add_assoc]
    by_cases hle : m + k ≤ n
    · obtain ⟨B, hb, hne, hn⟩ := hp m hle
      exact ih (reduce_degree B hq) (neutral_step (hc (Nat.le_add_right _ _))
        (hb.trans sdiff_subset) (disjoint_sdiff.mono_right hb) hne hn h)
    omega

/-- A rank bound at the cuts of just one variable order suffices. The rows are
indexed by prefix inputs and centered by subtracting their value on the empty suffix.
The column inputs need only use the next 2dr+1 coordinates. -/
theorem card_lt_of_weakOR_mod6_of_ternary_rank [Fintype ι] {d r : ℕ}
    (P : MvPolynomial ι (ZMod 6)) (hd : P.totalDegree ≤ d) (hW : WeaklyRepresentsOR P)
    (e : ι ≃ Fin (Fintype.card ι))
    (hr : ∀ m : ℕ, ∃ a b : Finset ι → Fin r → ZMod 3, ∀ A V : Finset ι,
      (∀ i ∈ A, (e i).val < m) → (∀ i ∈ V, m ≤ (e i).val ∧ (e i).val < m + (2 * d * r + 1)) →
      (ZMod.cast (eval (fun i => if i ∈ A ∪ V then 1 else 0) P) : ZMod 3) -
        ZMod.cast (eval (fun i => if i ∈ A then 1 else 0) P) = ∑ j, a A j * b V j) :
    Fintype.card ι < (d + 1) * (2 * d * r + 1) := by
  obtain ⟨q, F, h, hq, hf, _, he⟩ := components P hd hW univ
  let C (m : ℕ) := univ.filter fun i => (e i).val < m
  have hc : Monotone C := by
    intro m n h i hi
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hi).2 h⟩
  have hcard {m : ℕ} (hm : m ≤ Fintype.card ι) : (C m).card = m := by
    rw [card_equiv e (t := univ.filter fun i : Fin _ => i.val < m) (by simp [C]),
      Fin.card_filter_val_lt, min_eq_right hm]
  have hp (m : ℕ) (hm : m + (2 * d * r + 1) ≤ Fintype.card ι) :
      ∃ B ⊆ C (m + (2 * d * r + 1)) \ C m, B.Nonempty ∧ Neutral (F ()) (C m) B := by
    obtain ⟨a, b, hab⟩ := hr m
    refine neutral_point (r := r) (hf ()) disjoint_sdiff ?_ a b ?_
    · rw [card_sdiff_of_subset (hc (Nat.le_add_right _ _)), hcard hm,
        hcard (show m ≤ Fintype.card ι by omega)]
      omega
    intro A ha V hv
    rw [he, he, sub_sub_sub_cancel_right, pt_eq, pt_eq]
    refine hab A V (fun i hi => (mem_filter.mp (ha hi)).2) fun i hi => ?_
    obtain ⟨hi', hn⟩ := mem_sdiff.mp (hv hi)
    exact ⟨le_of_not_gt fun ht => hn (mem_filter.mpr ⟨mem_univ _, ht⟩), (mem_filter.mp hi').2⟩
  rw [← zero_add ((d + 1) * _)]
  refine neutral_bound C hc hp hq fun V _ hn => ?_
  have hz : eval (pt V) (F ()) = 0 := by
    simpa using (hn ∅ (empty_subset _)).trans (((h ∅ (empty_subset _)).mpr rfl).2 ())
  exact ⟨fun hq' => (h V (subset_univ _)).mp ⟨hq', fun | () => hz⟩,
    fun hv => ((h V (subset_univ _)).mpr hv).1⟩

end Cslib.Circuits.Boolean.Mod6
