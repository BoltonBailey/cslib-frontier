/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.Huang
public import CslibFrontier.Computability.QueryComplexity.Relations
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# The Nisan–Szegedy bounds

Block sensitivity is at most quadratic in the degree and in the approximate degree:
`bs(f) ≤ 2 deg(f)²` and `bs(f) ≤ 6 adeg(f)²` with `adeg = adeg_{1/3}` [NisanSzegedy1994].

Both follow from one argument (`QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le`). Let a
real function `p` of degree at most `D` be within `ε < 1/2` of `f`, and let `x` have `b = bs(f)`
pairwise disjoint sensitive blocks `B₁, …, B_b`. Normalizing so that `f(x)` reads as `0`, the
function `g(y) = p(x ⊕ ⋃_{yⱼ = 1} Bⱼ)` on `{0,1}ᵇ` still has degree at most `D`
(`BitString.comp_mem_lowDegree`), lies in `[-ε, 1 + ε]`, is at most `ε` at `0` and at least
`1 - ε` at each unit vector. Its Minsky–Papert symmetrization `q`
(`BitString.exists_natDegree_le_eval_eq_layerAverage`) is a univariate polynomial of degree at
most `D` with the same bounds at the integers `0, …, b`, and the mean value theorem gives a point
of `[0, 1]` where `q' ≥ 1 - 2ε`. The Nisan–Szegedy lemma, a consequence of Markov's inequality
(`Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative`), then gives
`(1 - 2ε) b ≤ D² (1 - 2ε + 1 + 2ε) = 2 D²`. If `p` takes values in `[-δ, 1 + δ]`, the same
argument gives `(1 - 2ε) b ≤ (2 - 2ε + 2δ) D²`
(`QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_of_mem_Icc`). The case `δ = 0`, of a
polynomial that is a probability, is the step in the proof of Theorem 4.13 of
[BealsBuhrmanCleveMoscaDeWolf2001] (arXiv:quant-ph/9802049v3) that gives `bs(f) ≤ 16 T²` for
`T`-query quantum algorithms (`Cslib.Quantum.blockSensitivity_le_sixteen_mul_sq`).

With Huang's theorem `deg(f) ≤ s(f)²` this gives `bs(f) ≤ 2 s(f)⁴`, and with
`D(f) ≤ bs(f)³` [BealsBuhrmanCleveMoscaDeWolf2001] it gives `D(f) ≤ 216 adeg(f)⁶`.
The sharper exact-degree bound `D(f) ≤ 2 deg(f)³` is proved in
`CslibFrontier.Computability.QueryComplexity.Midrijanis`.

## Main results

* `Cslib.QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree`: a real
  function of degree at most `D` within `ε` of `f` gives `(1 - 2ε) bs(f) ≤ 2 D²`.
* `Cslib.QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_of_mem_Icc`: if it also takes
  values in `[-δ, 1 + δ]` and `ε < 1/2`, then `(1 - 2ε) bs(f) ≤ (2 - 2ε + 2δ) D²`.
* `Cslib.QueryComplexity.blockSensitivity_le_two_mul_degree_sq`: `bs(f) ≤ 2 deg(f)²`.
* `Cslib.QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le`:
  `(1 - 2ε) bs(f) ≤ 2 adeg_ε(f)²`.
* `Cslib.QueryComplexity.blockSensitivity_le_six_mul_approxDegree_sq`:
  `bs(f) ≤ 6 adeg_{1/3}(f)²`.
* `Cslib.QueryComplexity.blockSensitivity_le_two_mul_sensitivity_pow_four`: `bs(f) ≤ 2 s(f)⁴`.
* `Cslib.DecisionTree.complexity_le_mul_approxDegree_pow_six`: `D(f) ≤ 216 adeg_{1/3}(f)⁶`.

## References

* [N. Nisan, M. Szegedy, *On the degree of Boolean functions as real polynomials*][NisanSzegedy1994]
* [R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum lower bounds by
  polynomials*][BealsBuhrmanCleveMoscaDeWolf2001]
* [H. Buhrman, R. de Wolf, *Complexity measures and decision tree complexity:
  a survey*][BuhrmanDeWolf2002]
-/

public section

open scoped NNReal

namespace Cslib

open Finset BitString Polynomial

namespace QueryComplexity

variable {n : ℕ} {f : BooleanFunction n}

/-- Flip in `x` the blocks `B j` of the coordinates `j` set in `y`. -/
private def flipBlocks {m : ℕ} (B : Fin m → Block n) (x : BitString n) (y : BitString m) :
    BitString n :=
  flipBlock (({j | y j = true} : Finset (Fin m)).biUnion B) x

/-- With pairwise disjoint blocks, each bit of `flipBlocks B x y` is a bit of `x`, or that bit
flipped by one bit of `y`, so it has degree at most `1` as a function of `y`. -/
private theorem bitVal_flipBlocks_mem_lowDegree {m : ℕ} {B : Fin m → Block n}
    (hB : Pairwise fun j j' => Disjoint (B j) (B j')) (x : BitString n) (i : Fin n) :
    (fun y => bitVal ℝ (flipBlocks B x y i)) ∈ lowDegree ℝ (Fin m) 1 := by
  by_cases hi : ∃ j, i ∈ B j
  · obtain ⟨j, hj⟩ := hi
    have hmem (y : BitString m) :
        i ∈ ({j | y j = true} : Finset (Fin m)).biUnion B ↔ y j = true := by
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨j', hj', hij'⟩ => hB.eq (Finset.not_disjoint_iff.2 ⟨i, hij', hj⟩) ▸ hj',
        fun h => ⟨j, h, hj⟩⟩
    have h : (fun y => bitVal ℝ (flipBlocks B x y i)) =
        if x i then 1 - fun y => bitVal ℝ (y j) else fun y => bitVal ℝ (y j) :=
      funext fun y => by
        cases hx : x i <;> cases hy : y j <;> simp [flipBlocks, flipBlock, hmem, hx, hy]
    rw [h]
    split_ifs
    · exact one_sub_mem_lowDegree (bitVal_mem_lowDegree j)
    · exact bitVal_mem_lowDegree j
  · have h : (fun y => bitVal ℝ (flipBlocks B x y i)) = fun _ => bitVal ℝ (x i) :=
      funext fun y => by
        rw [flipBlocks, flipBlock_apply_of_notMem (by simpa using fun j _ => not_exists.1 hi j)]
    exact h ▸ const_mem_lowDegree 1 _

/-- **The Nisan–Szegedy argument with a range**: if a real function of degree at most `D` is within
`ε < 1/2` of `f` at every input and takes values in `[-δ, 1 + δ]`, then
`(1 - 2ε) bs(f) ≤ (2 - 2ε + 2δ) D²`. A function within `ε` of `f` takes values in `[-ε, 1 + ε]`,
which gives `2 D²`; a probability, with values in `[0, 1]`, gives `(2 - 2ε) D²`. -/
theorem one_sub_two_mul_mul_blockSensitivity_le_of_mem_Icc {p : BitString n → ℝ} {D : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) {ε δ : ℝ} (hpf : ∀ x, |p x - bitVal ℝ (f x)| ≤ ε)
    (hpI : ∀ x, p x ∈ Set.Icc (-δ) (1 + δ)) (hε2 : 2 * ε < 1) :
    (1 - 2 * ε) * blockSensitivity f ≤ (2 - 2 * ε + 2 * δ) * D ^ 2 := by
  have hδ : 0 ≤ 2 - 2 * ε + 2 * δ := by linarith [(hpI fun _ => false).1, (hpI fun _ => false).2]
  -- an input and a family of pairwise disjoint sensitive blocks attaining `bs(f)`
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (blockSensitivityAt f)
  rw [blockSensitivity, hx]
  clear hx
  wlog hfx : f x = false generalizing f p
  · rw [← blockSensitivityAt_not]
    exact this (f := fun z => !f z) (one_sub_mem_lowDegree hp)
      (fun z => by
        simpa only [Pi.sub_apply, Pi.one_apply, bitVal_not, sub_sub_sub_cancel_left] using
          abs_sub_comm (p z) _ ▸ hpf z)
      (fun z => ⟨show -δ ≤ 1 - p z by linarith [(hpI z).2],
        show 1 - p z ≤ 1 + δ by linarith [(hpI z).1]⟩)
      (by grind)
  obtain ⟨F, hF, hFcard⟩ := exists_mem_eq_sup (sensitiveFamilies f x)
    ⟨∅, by simp [IsSensitiveFamily]⟩ card
  rw [mem_sensitiveFamilies] at hF
  rw [blockSensitivityAt, hFcard]
  set m := #F
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [hm, Nat.cast_zero, mul_zero]
    positivity
  let B : Fin m → Block n := fun j => F.equivFin.symm j
  have hB : Pairwise fun j j' => Disjoint (B j) (B j') := fun j j' hjj =>
    hF.2 (F.equivFin.symm j).property (F.equivFin.symm j').property fun h =>
      hjj (F.equivFin.symm.injective (Subtype.ext h))
  -- restrict to the subcube spanned by the blocks and symmetrize
  obtain ⟨q, hqdeg, hq⟩ := exists_natDegree_le_eval_eq_layerAverage
    (comp_mem_lowDegree (bitVal_flipBlocks_mem_lowDegree hB x) hp)
  have hqI (k : ℕ) (hk : k ≤ m) : q.eval (k : ℝ) ∈ Set.Icc (-δ) (1 + δ) := by
    rw [hq k (by simpa using hk), layerAverage]
    exact ⟨le_expect (weightLayer_nonempty hk) fun y _ => (hpI _).1,
      expect_le (weightLayer_nonempty hk) fun y _ => (hpI _).2⟩
  have hq₀ : q.eval 0 ≤ ε := by
    simpa only [Nat.cast_zero, layerAverage] using (hq 0 (Nat.zero_le _)).trans_le <|
      expect_le (weightLayer_nonempty (Nat.zero_le m)) fun y hy => by
        simpa [flipBlocks, card_eq_zero.1 (mem_filter.1 hy).2, hfx] using (abs_le.1 (hpf x)).2
  have hq₁ : 1 - ε ≤ q.eval 1 := by
    simpa only [Nat.cast_one, layerAverage] using
      (le_expect (weightLayer_nonempty hm) fun y hy => by
        obtain ⟨j, hj⟩ := card_eq_one.1 (mem_filter.1 hy).2
        have hft : f (flipBlock (B j) x) = true := by
          simpa [IsSensitiveBlock, hfx] using hF.1 _ (F.equivFin.symm j).property
        have := (abs_le.1 (hpf (flipBlock (B j) x))).1
        simp only [flipBlocks, hj, singleton_biUnion, hft, bitVal_true] at this ⊢
        linarith).trans_eq (hq 1 (by simpa using Nat.one_le_of_lt hm)).symm
  -- the mean value theorem on `[0, 1]`
  obtain ⟨ξ, hξ, hξq⟩ := exists_hasDerivAt_eq_slope (fun t => q.eval t)
    (fun t => (derivative q).eval t) zero_lt_one q.continuous.continuousOn fun t _ => q.hasDerivAt t
  rw [sub_zero, div_one] at hξq
  have := mul_le_sq_mul_of_le_abs_eval_derivative hqdeg hm hqI
    (ξ := ξ) (c := 1 - 2 * ε) ⟨hξ.1.le, hξ.2.le.trans (by exact_mod_cast hm)⟩ (by linarith)
    (hξq ▸ (by linarith : 1 - 2 * ε ≤ q.eval 1 - q.eval 0).trans (le_abs_self _))
  linarith

/-- **The Nisan–Szegedy argument**: if a real function of degree at most `D` is within `ε` of `f`
at every input, then `(1 - 2ε) bs(f) ≤ 2 D²`. -/
theorem one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree {p : BitString n → ℝ} {D : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) {ε : ℝ} (hpf : ∀ x, |p x - bitVal ℝ (f x)| ≤ ε) :
    (1 - 2 * ε) * blockSensitivity f ≤ 2 * D ^ 2 := by
  rcases le_or_gt (1 - 2 * ε) 0 with hε | hε
  · exact (mul_nonpos_of_nonpos_of_nonneg hε (Nat.cast_nonneg _)).trans (by positivity)
  have := one_sub_two_mul_mul_blockSensitivity_le_of_mem_Icc hp hpf (δ := ε) (fun x => by
    have := abs_le.1 (hpf x)
    cases hfx : f x <;> simp only [hfx, bitVal_false, bitVal_true] at this <;>
      exact ⟨by linarith, by linarith⟩) (by linarith)
  linarith

/-- **Nisan–Szegedy**: `bs(f) ≤ 2 deg(f)²`. -/
theorem blockSensitivity_le_two_mul_degree_sq (f : BooleanFunction n) :
    blockSensitivity f ≤ 2 * degree f ^ 2 := by
  have := one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree (f := f)
    (p := fun x => bitVal ℝ (f x)) ((degree_le_iff_mem_lowDegree (f := f)).1 le_rfl) (ε := 0)
    fun x => by simp
  exact_mod_cast (by linarith : (blockSensitivity f : ℝ) ≤ 2 * degree f ^ 2)

/-- **Nisan–Szegedy for approximate degree**: `(1 - 2ε) bs(f) ≤ 2 adeg_ε(f)²` for `ε ≥ 0`. -/
theorem one_sub_two_mul_mul_blockSensitivity_le {ε : ℝ≥0} (f : BooleanFunction n) :
    (1 - 2 * (ε : ℝ)) * blockSensitivity f ≤ 2 * approxDegree ε f ^ 2 := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  exact one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree hp hpf

/-- **Nisan–Szegedy**: `bs(f) ≤ 6 adeg(f)²`, for the approximate degree `adeg = adeg_{1/3}`. -/
theorem blockSensitivity_le_six_mul_approxDegree_sq (f : BooleanFunction n) :
    blockSensitivity f ≤ 6 * approxDegree (1 / 3) f ^ 2 := by
  have := one_sub_two_mul_mul_blockSensitivity_le (ε := 1 / 3) f
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at this
  exact_mod_cast (by linarith : (blockSensitivity f : ℝ) ≤ 6 * approxDegree (1 / 3) f ^ 2)

/-- `bs(f) ≤ 2 s(f)⁴`, from Nisan–Szegedy and Huang's theorem `deg(f) ≤ s(f)²`. -/
theorem blockSensitivity_le_two_mul_sensitivity_pow_four (f : BooleanFunction n) :
    blockSensitivity f ≤ 2 * sensitivity f ^ 4 := by
  grw [blockSensitivity_le_two_mul_degree_sq, degree_le_sensitivity_sq, ← pow_mul]

end QueryComplexity

namespace DecisionTree

open QueryComplexity

variable {n : ℕ}

/-- `D(f) ≤ 216 adeg(f)⁶` for the approximate degree `adeg = adeg_{1/3}`, from `D(f) ≤ bs(f)³` and
`bs(f) ≤ 6 adeg(f)²`. -/
theorem complexity_le_mul_approxDegree_pow_six (f : BooleanFunction n) :
    complexity f ≤ 216 * approxDegree (1 / 3) f ^ 6 :=
  (complexity_le_blockSensitivity_pow_three f).trans
    ((Nat.pow_le_pow_left (blockSensitivity_le_six_mul_approxDegree_sq f) 3).trans_eq (by ring))

end DecisionTree

end Cslib
