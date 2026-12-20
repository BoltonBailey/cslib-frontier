/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.FourierLevelL1
public import CslibFrontier.Foundations.BooleanAnalysis.RealMultilinear
import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Restriction
import CslibFrontier.Computability.DecisionTree.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.RestrictionDegree
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Level-2 Fourier `ℓ₁` bounds and shifted Hessian bounds for `AC⁰`

This module proves explicit upper bounds on the level-`k` Fourier `ℓ₁` weight of decision trees,
the level-2 Fourier `ℓ₁` weight of unbounded fan-in constant-depth Boolean circuits (`AC⁰`), and
the shifted multilinear-extension Hessian `ℓ₁` norm on the box `[-1/2, 1/2]^M`, following the
random-restriction framework of [Hastad1986], [LinialMansourNisan1993], and [Tal2017].

## Main definitions

* `Cslib.BitString.shiftedCoeff`: the Taylor/shifted multilinear coefficients around a base point
  `z : ι → ℝ`.
* `Cslib.Circuits.Boolean.Unbounded.ac0L1TwoBound`: explicit level-2 Fourier `ℓ₁` upper bound
  formula for unbounded fan-in circuits (with exponent `2 * d`, inheriting `Hastad.lean`'s depth-`d`
  switching bound rather than [Tal2017]'s tighter `2 * (d - 1)`).

## Main results

* `Cslib.DecisionTree.fourierLevelL1_le_choose`: for any `g : β → ℝ` with `∀ b, |g b| ≤ 1` and any
  decision tree `t`, `L_{1,k}(g ∘ t.eval) ≤ Nat.choose t.depth k`.
* `Cslib.DecisionTree.fourierLevelL1_signVal_le_choose`: specialization to `signVal ∘ t.eval`.
* `Cslib.Circuits.Boolean.Unbounded.fourierLevelL1_two_le_of_computes`: explicit level-2 Fourier
  `ℓ₁` upper bound for unbounded fan-in circuits of bounded depth and size.
* `Cslib.Circuits.Boolean.Unbounded.ac0L1TwoBound_le_simplified`: simplified polynomial upper
  bound `8 * (16 * s + 1) ^ (2 * d) * (s ^ 2 + (S / 2 ^ s) * M ^ 2)` on `ac0L1TwoBound`.
* `Cslib.Circuits.Boolean.Unbounded.fourierLevelL1_two_restrict_le`: restriction-closed version
  using `Unbounded.restrictCircuit`.
* `Cslib.BitString.multilinearExt_add`: exact shift identity
  `multilinearExt f (z + w) = ∑ S, shiftedCoeff f z S * ∏ i ∈ S, w i`.
* `Cslib.BitString.abs_shiftedCoeff_le_two_pow`: pointwise bound `|shiftedCoeff f z S| ≤ 2 ^ #S`
  inside `[-1/2, 1/2]^ι`.
* `Cslib.Circuits.Boolean.Unbounded.sum_abs_shiftedCoeff_two_le_of_computes`: explicit level-2
  shifted Hessian `ℓ₁` bound on `[-1/2, 1/2]^M` for `AC⁰` circuits.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.DecisionTree

open Finset BitString
open scoped BigOperators

section LevelL1

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- **Decision-tree level-`k` Fourier `ℓ₁` bound**: for any bounded leaf valuation `|g b| ≤ 1` and
any decision tree `t`, the level-`k` Fourier `ℓ₁` weight of `g ∘ t.eval` is at most
`Nat.choose t.depth k`. -/
theorem fourierLevelL1_le_choose (g : β → ℝ) (hg : ∀ b, |g b| ≤ 1)
    (t : DecisionTree ι β) (k : ℕ) :
    fourierLevelL1 (fun x => g (t.eval x)) k ≤ Nat.choose t.depth k := by
  induction hd : t.depth using Nat.strong_induction_on generalizing t k with
  | ind d ih =>
    cases k with
    | zero =>
      simpa only [Nat.choose_zero_right] using
        fourierLevelL1_le_choose_card (fun x => hg (t.eval x)) 0
    | succ k' =>
      cases t with
      | leaf v =>
        exact (fourierLevelL1_const (g v) (Nat.succ_pos k')).trans_le (Nat.cast_nonneg _)
      | node i t₀ t₁ =>
        simp only [depth_node] at hd
        set m := max t₀.depth t₁.depth
        let ρ : Bool → PartialAssignment ι := fun b => Function.update (fun _ => none) i (some b)
        have hfill (b : Bool) (x : ι → Bool) : (ρ b).fill x = Function.update x i b :=
          funext fun j => by by_cases hj : j = i <;> simp [ρ, PartialAssignment.fill, hj]
        set t₀' := t₀.restrict (ρ false)
        set t₁' := t₁.restrict (ρ true)
        set f₀ : (ι → Bool) → ℝ := fun x => g (t₀'.eval x)
        set f₁ : (ι → Bool) → ℝ := fun x => g (t₁'.eval x)
        have heq : (fun x => g ((node i t₀ t₁).eval x)) = fun x => g ((node i t₀' t₁').eval x) :=
          funext fun x => congrArg g <| by
            cases hx : x i <;> simp only [eval_node, hx, Bool.cond_false, Bool.cond_true, t₀', t₁',
              eval_restrict, hfill] <;> rw [← hx, Function.update_eq_self]
        have hign (b : Bool) (t' : DecisionTree ι β) {S : Finset ι} (hS : i ∈ S) :=
          fourierCoeff_eq_zero_of_update_eq (f := fun x => g ((t'.restrict (ρ b)).eval x))
            (fun x c => congrArg g (by simp [eval_restrict, hfill])) hS
        have hb (b : Bool) (t' : DecisionTree ι β) (ht' : t'.depth ≤ m) (r : ℕ) :=
          (ih _ (by linarith [depth_restrict_le (ρ b) t']) (t'.restrict (ρ b)) r rfl).trans
            (Nat.cast_le.2 (Nat.choose_le_choose r ((depth_restrict_le (ρ b) t').trans ht')))
        have hhalf (a b : ℝ) : |(a + b) / 2| ≤ (|a| + |b|) / 2 := by
          rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact div_le_div_of_nonneg_right (abs_add_le a b) (by norm_num)
        have h1 : ∑ S : Finset ι with #S = k' + 1, |(fourierCoeff f₀ S + fourierCoeff f₁ S) / 2| ≤
            (fourierLevelL1 f₀ (k' + 1) + fourierLevelL1 f₁ (k' + 1)) / 2 :=
          (sum_le_sum fun _ _ => hhalf _ _).trans_eq
            (by rw [← sum_div, sum_add_distrib, fourierLevelL1, fourierLevelL1])
        have h2 : ∑ S : Finset ι with #S = k' + 1,
            |(fourierCoeff f₀ (symmDiff {i} S) - fourierCoeff f₁ (symmDiff {i} S)) / 2| ≤
            (fourierLevelL1 f₀ k' + fourierLevelL1 f₁ k') / 2 := by
          rw [fourierLevelL1, fourierLevelL1, ← sum_add_distrib, sum_div,
            ← sum_filter_of_ne (p := (i ∈ ·)) fun S _ hne => by_contra fun hi => hne <| by
              simp [f₀, f₁, t₀', t₁',
                hign _ _ (mem_symmDiff.2 (Or.inl ⟨mem_singleton_self i, hi⟩))]]
          refine (sum_le_sum fun _ _ => by
              simpa only [sub_eq_add_neg, abs_neg] using hhalf (fourierCoeff f₀ _) (-_)).trans <|
            (sum_image (f := fun T => (|fourierCoeff f₀ T| + |fourierCoeff f₁ T|) / 2)
              (g := symmDiff {i}) (symmDiff_right_injective {i}).injOn).symm.trans_le <|
            sum_le_sum_of_subset_of_nonneg (fun T hT => by
              rcases mem_image.1 hT with ⟨S, hS, rfl⟩
              have he : S.erase i = symmDiff {i} S := ext fun j => by grind [mem_symmDiff]
              exact mem_filter.2 ⟨mem_univ _, he ▸ (card_erase_of_mem (mem_filter.1 hS).2).trans
                (congrArg (· - 1) (mem_filter.1 (mem_filter.1 hS).1).2)⟩)
              fun _ _ _ => by positivity
        rw [heq, fourierLevelL1, show d = m + 1 by omega, Nat.choose_succ_succ, Nat.cast_add]
        simp_rw [fourierCoeff_eval_node]
        refine (sum_le_sum fun _ _ => abs_add_le _ _).trans ?_
        rw [sum_add_distrib]
        linarith [hb false t₀ (le_max_left _ _) (k' + 1), hb true t₁ (le_max_right _ _) (k' + 1),
          hb false t₀ (le_max_left _ _) k', hb true t₁ (le_max_right _ _) k']

/-- Specialization of `fourierLevelL1_le_choose` to `signVal ∘ t.eval` for Boolean decision
trees. -/
theorem fourierLevelL1_signVal_le_choose (t : DecisionTree ι Bool) (k : ℕ) :
    fourierLevelL1 (fun x => signVal (t.eval x)) k ≤ Nat.choose t.depth k :=
  fourierLevelL1_le_choose signVal (fun b => (abs_signVal b).le) t k

end LevelL1

end Cslib.DecisionTree

namespace Cslib.BitString

open Finset
open scoped BigOperators

section RestrictionAveraging

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Random-restriction averaging inequality for level-`k` Fourier `ℓ₁` weight**:
for `k ≤ ℓ ≤ M`, `fourierLevelL1 f k` is at most `(M.choose k / ℓ.choose k)` times the average of
`fourierLevelL1 (f ∘ ρ.fill) k` over `ρ ∈ withFree (Fin M) ℓ`. -/
private theorem fourierLevelL1_le_expect_withFree {M ℓ k : ℕ} (hkℓ : k ≤ ℓ) (hℓM : ℓ ≤ M)
    (f : BitString M → ℝ) :
    fourierLevelL1 f k ≤
      ((M.choose k : ℝ) / (ℓ.choose k : ℝ)) *
        𝔼 ρ ∈ PartialAssignment.withFree (Fin M) ℓ, fourierLevelL1 (fun x => f (ρ.fill x)) k := by
  set Φ : PartialAssignment (Fin M) → ℝ := fun ρ => fourierLevelL1 (fun x => f (ρ.fill x)) k
  set P := (univ : Finset (Fin M)).powersetCard ℓ
  have hstep1 : ((M - k).choose (ℓ - k) : ℝ) * fourierLevelL1 f k ≤
      ∑ J ∈ P, 𝔼 z : BitString M, Φ (PartialAssignment.outside J z) := by
    rw [fourierLevelL1, mul_sum]
    calc ∑ S : Finset (Fin M) with #S = k, ((M - k).choose (ℓ - k) : ℝ) * |fourierCoeff f S|
        ≤ ∑ S : Finset (Fin M) with #S = k, ∑ J ∈ P,
            𝔼 z : BitString M, |fourierCoeff (fun x => f (J.piecewise x z)) S| :=
          sum_le_sum fun S hS => by
            have hc := card_filter_powersetCard_subset S (univ : Finset (Fin M)) ℓ (subset_univ S)
              ((mem_filter.1 hS).2 ▸ hkℓ)
            simp only [card_univ, Fintype.card_fin, (mem_filter.1 hS).2] at hc
            rw [← hc, ← nsmul_eq_mul, ← sum_const]
            refine (sum_le_sum fun J hJ => ?_).trans
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                fun _ _ _ => expect_nonneg fun _ _ => abs_nonneg _)
            have h := fourierCoeff_expect_piecewise f J S
            simp only [(mem_filter.1 hJ).2, ↓reduceIte] at h
            rw [← h]
            simp only [fourierCoeff, expect_mul]
            rw [expect_comm]
            exact abs_expect_le _ _
      _ = _ := (sum_comm ..).trans <| sum_congr rfl fun J _ =>
          (expect_sum_comm ..).symm.trans <| expect_congr rfl fun z _ => by
            simp only [Φ, fourierLevelL1, PartialAssignment.fill_outside]
  have hout : ∑ J ∈ P, ∑ z : BitString M, Φ (PartialAssignment.outside J z) =
      (2 : ℝ) ^ ℓ * ∑ ρ ∈ PartialAssignment.withFree (Fin M) ℓ, Φ ρ := by
    rw [sum_congr rfl fun J hJ => by
        rw [← sum_fiberwise_of_maps_to (g := PartialAssignment.outside J)
          (t := PartialAssignment.withFree (Fin M) ℓ) fun z _ =>
          PartialAssignment.mem_withFree.2 <|
            (congrArg card (PartialAssignment.free_outside J z)).trans (mem_powersetCard.1 hJ).2],
      sum_comm, mul_sum]
    refine sum_congr rfl fun ρ hρ => ?_
    have hfree : #ρ.free = ℓ := PartialAssignment.mem_withFree.1 hρ
    rw [sum_eq_single_of_mem ρ.free (mem_powersetCard.2 ⟨subset_univ _, hfree⟩)]
    · rw [sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2], sum_const,
        PartialAssignment.card_filter_outside_eq, hfree, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    · exact fun J _ hne => sum_eq_zero fun z hz =>
        absurd ((mem_filter.1 hz).2 ▸ (PartialAssignment.free_outside J z).symm) hne
  have hstep2 : ∑ J ∈ P, 𝔼 z : BitString M, Φ (PartialAssignment.outside J z) =
      (M.choose ℓ : ℝ) * 𝔼 ρ ∈ PartialAssignment.withFree (Fin M) ℓ, Φ ρ := by
    simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, PartialAssignment.card_withFree, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← sum_div, hout, show (2 : ℝ) ^ M = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (M - ℓ) by
      rw [← pow_add, Nat.add_sub_of_le hℓM]]
    have hMℓ : (0 : ℝ) < (M.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓM
    field_simp
  have hch : (M.choose ℓ : ℝ) * (ℓ.choose k : ℝ) =
      (M.choose k : ℝ) * ((M - k).choose (ℓ - k) : ℝ) := by exact_mod_cast Nat.choose_mul hkℓ
  have hps : (0 : ℝ) < ((M - k).choose (ℓ - k) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hℓM k)
  have hpl : (0 : ℝ) < (ℓ.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkℓ
  rw [hstep2] at hstep1
  rw [div_mul_eq_mul_div, le_div_iff₀ hpl]
  have hmul := mul_le_mul_of_nonneg_left hstep1 hpl.le
  simp_rw [← mul_assoc] at hmul
  rw [mul_comm (ℓ.choose k : ℝ) (M.choose ℓ : ℝ), hch] at hmul
  exact le_of_mul_le_mul_left (by linarith) hps

end RestrictionAveraging

/-! ### Shifted multilinear coefficients -/

section ShiftedCoeff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The shifted multilinear (Taylor) coefficients of `f` centered at `z : ι → ℝ`. -/
@[expose] noncomputable def shiftedCoeff (f : (ι → Bool) → ℝ) (z : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ T : Finset ι with S ⊆ T, fourierCoeff f T * ∏ i ∈ T \ S, z i

/-- The shifted coefficient at `∅` is `multilinearExt f z`. -/
theorem shiftedCoeff_empty (f : (ι → Bool) → ℝ) (z : ι → ℝ) :
    shiftedCoeff f z ∅ = multilinearExt f z := by
  simp only [shiftedCoeff, multilinearExt, empty_subset, filter_true, sdiff_empty]

/-- **Exact shift identity for the multilinear extension**:
`multilinearExt f (z + w) = ∑ S, shiftedCoeff f z S * ∏ i ∈ S, w i`. -/
theorem multilinearExt_add (f : (ι → Bool) → ℝ) (z w : ι → ℝ) :
    multilinearExt f (z + w) = ∑ S : Finset ι, shiftedCoeff f z S * ∏ i ∈ S, w i := by
  have h : multilinearExt f (z + w) = ∑ T : Finset ι, ∑ S : Finset ι,
      if S ⊆ T then fourierCoeff f T * ((∏ i ∈ S, w i) * (∏ i ∈ T \ S, z i)) else 0 :=
    sum_congr rfl fun T _ => by
      simp only [Pi.add_apply]
      rw [prod_congr rfl fun i _ => add_comm (z i) (w i), prod_add, mul_sum, ← sum_filter]
      exact sum_congr (by ext S; simp) fun _ _ => rfl
  rw [h, sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter, shiftedCoeff, sum_mul]
  exact sum_congr rfl fun T _ => by ring

/-- Single-coordinate random-restriction probability weight for a base point `u ∈ [-1/2, 1/2]`:
keeps the coordinate free with weight `1/2`, fixes it to `false` with `(1 + 2 u) / 4`, and fixes
it to `true` with `(1 - 2 u) / 4`. -/
private noncomputable def restrWeight (u : ℝ) : Option Bool → ℝ
  | none => 1 / 2
  | some b => (1 + 2 * signVal b * u) / 4

private theorem restrWeight_nonneg {u : ℝ} (hu : |u| ≤ 1 / 2) :
    ∀ o : Option Bool, 0 ≤ restrWeight u o
  | none => by norm_num [restrWeight]
  | some b => by
    rw [abs_le] at hu
    cases b <;> simp only [restrWeight, signVal_false, signVal_true] <;> linarith

private theorem sum_restrWeight (u : ℝ) : ∑ o : Option Bool, restrWeight u o = 1 := by
  simp only [Fintype.sum_option, Fintype.sum_bool, restrWeight, signVal_false, signVal_true]
  ring

/-- Product random-restriction weight on `PartialAssignment ι` matching `z : ι → ℝ`. -/
private noncomputable def restrProdWeight (z : ι → ℝ) (ρ : PartialAssignment ι) : ℝ :=
  ∏ i : ι, restrWeight (z i) (ρ i)

omit [DecidableEq ι] in
private theorem restrProdWeight_nonneg {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1 / 2)
    (ρ : PartialAssignment ι) : 0 ≤ restrProdWeight z ρ :=
  prod_nonneg fun i _ => restrWeight_nonneg (hz i) (ρ i)

private theorem sum_restrProdWeight (z : ι → ℝ) :
    ∑ ρ : PartialAssignment ι, restrProdWeight z ρ = 1 := by
  simp only [restrProdWeight]
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => sum_restrWeight (z i)

/-- **Exact random-restriction representation of shifted coefficients**:
averaging `fourierCoeff (fun x => f (ρ.fill x)) S` under `restrProdWeight z` equals
`(1 / 2) ^ #S * shiftedCoeff f z S`. -/
private theorem sum_restrProdWeight_mul_fourierCoeff (f : (ι → Bool) → ℝ) (z : ι → ℝ)
    (S : Finset ι) :
    ∑ ρ : PartialAssignment ι, restrProdWeight z ρ * fourierCoeff (fun x => f (ρ.fill x)) S =
      (1 / 2 : ℝ) ^ #S * shiftedCoeff f z S := by
  have hm (x : ι → Bool) : ∑ ρ : PartialAssignment ι, restrProdWeight z ρ * f (ρ.fill x) =
      multilinearExt f (z + fun i => (1 / 2 : ℝ) * signVal (x i)) := by
    simp_rw [← multilinearExt_signVal f, multilinearExt, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    have hcoord (i : ι) : (∑ o : Option Bool, restrWeight (z i) o *
          if i ∈ T then signVal (o.getD (x i)) else 1) =
        if i ∈ T then z i + (1 / 2 : ℝ) * signVal (x i) else 1 := by
      by_cases hi : i ∈ T
      · simp only [hi, ↓reduceIte, Fintype.sum_option, Fintype.sum_bool, Option.getD_none,
          Option.getD_some, restrWeight, signVal_false, signVal_true]
        cases x i <;> simp only [signVal_false, signVal_true] <;> ring
      · simp only [hi, ↓reduceIte, mul_one, sum_restrWeight]
    rw [show ∏ i ∈ T, (z + fun i => (1 / 2 : ℝ) * signVal (x i)) i =
        ∏ i : ι, ∑ o : Option Bool, restrWeight (z i) o *
          if i ∈ T then signVal (o.getD (x i)) else 1 by
      simp only [hcoord, prod_ite_mem, univ_inter, Pi.add_apply], Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun ρ _ => ?_
    rw [restrProdWeight, mul_left_comm, prod_mul_distrib, prod_ite_mem, univ_inter]
    rfl
  calc ∑ ρ : PartialAssignment ι, restrProdWeight z ρ * fourierCoeff (fun x => f (ρ.fill x)) S
      = fourierCoeff
          (fun x => ∑ ρ : PartialAssignment ι, restrProdWeight z ρ * f (ρ.fill x)) S := by
        simp only [fourierCoeff, sum_mul, expect_sum_comm, mul_assoc, ← mul_expect]
    _ = fourierCoeff (fun x => ∑ U : Finset ι,
          ((1 / 2 : ℝ) ^ #U * shiftedCoeff f z U) * chi ℝ U x) S :=
        congrArg (fourierCoeff · S) <| funext fun x => (hm x).trans <|
          (multilinearExt_add ..).trans <| sum_congr rfl fun U _ => by
            rw [prod_mul_distrib, prod_const, ← chi_eq_prod_signVal]
            ring
    _ = (1 / 2 : ℝ) ^ #S * shiftedCoeff f z S := by
        simp only [fourierCoeff, sum_mul, expect_sum_comm, mul_assoc, ← mul_expect,
          expect_chi_mul_chi, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

private theorem abs_shiftedCoeff_le_sum_restrProdWeight (f : (ι → Bool) → ℝ)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1 / 2) (S : Finset ι) :
    |shiftedCoeff f z S| ≤ (2 : ℝ) ^ #S * ∑ ρ : PartialAssignment ι,
      restrProdWeight z ρ * |fourierCoeff (fun x => f (ρ.fill x)) S| := by
  rw [← inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ #S), ← inv_pow, ← one_div,
    ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ #S), ← abs_mul,
    ← sum_restrProdWeight_mul_fourierCoeff]
  exact (abs_sum_le_sum_abs _ _).trans_eq <|
    sum_congr rfl fun ρ _ => by rw [abs_mul, abs_of_nonneg (restrProdWeight_nonneg hz ρ)]

/-- **Pointwise bound on shifted coefficients inside `[-1/2, 1/2]^ι`**:
when `∀ x, |f x| ≤ 1` and `∀ i, |z i| ≤ 1 / 2`, every shifted coefficient satisfies
`|shiftedCoeff f z S| ≤ 2 ^ #S`. -/
theorem abs_shiftedCoeff_le_two_pow {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1 / 2) (S : Finset ι) :
    |shiftedCoeff f z S| ≤ (2 : ℝ) ^ #S :=
  (abs_shiftedCoeff_le_sum_restrProdWeight f hz S).trans <|
    (mul_le_mul_of_nonneg_left ((sum_le_sum fun ρ _ => mul_le_of_le_one_right
      (restrProdWeight_nonneg hz ρ) (abs_fourierCoeff_le_one_of_abs_le_one
        (fun x => hf (ρ.fill x)) S)).trans_eq (sum_restrProdWeight z)) (by positivity)).trans_eq
      (mul_one _)

end ShiftedCoeff

end Cslib.BitString

/-! ### Unbounded fan-in `AC⁰` level-2 Fourier `ℓ₁` bounds -/

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.BitString Cslib.DecisionTree Finset
open scoped BigOperators

/-- Explicit level-2 Fourier `ℓ₁` upper bound formula for an `M`-input depth-`d` size-`S` circuit
at switching parameter `s` (carrying exponent `2 * d` from `Hastad.lean`'s depth-`d` switching
bound, vs [Tal2017]'s tighter `2 * (d - 1)`). -/
@[expose] noncomputable def ac0L1TwoBound (M d S s : ℕ) : ℝ :=
  ((M.choose 2 : ℝ) / ((M / (16 * s + 1) ^ d).choose 2 : ℝ)) *
    ((s.choose 2 : ℝ) + ((S : ℝ) / (2 : ℝ) ^ s) * (M.choose 2 : ℝ))

/-- **Level-2 Fourier `ℓ₁` bound for `AC⁰` circuits**: if an unbounded fan-in circuit `C` of depth
at most `d` and size at most `S` computes `f : BooleanFunction M`, then for every `s ≥ 2` with
`2 ≤ M / (16 * s + 1) ^ d`,
`fourierLevelL1 (fun x => signVal (f x)) 2 ≤ ac0L1TwoBound M d S s`. -/
theorem fourierLevelL1_two_le_of_computes {M d S s : ℕ} {f : BooleanFunction M}
    {C : Circuit signature M 1} (hC : C.Computes interpretation (single f))
    (hd : C.depth ≤ d) (hS : C.size ≤ S) (hs : 2 ≤ s)
    (hℓ2 : 2 ≤ M / (16 * s + 1) ^ d) :
    fourierLevelL1 (fun x => signVal (f x)) 2 ≤ ac0L1TwoBound M d S s := by
  set ℓ := M / (16 * s + 1) ^ d
  have hℓM : ℓ ≤ M := Nat.div_le_self M _
  have hℓpos : (0 : ℝ) < (ℓ.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hℓ2
  have htriv (g : BitString M → Bool) :
      fourierLevelL1 (fun x => signVal (g x)) 2 ≤ (M.choose 2 : ℝ) := by
    simpa only [Fintype.card_fin] using
      fourierLevelL1_le_choose_card (fun x => (abs_signVal (g x)).le) 2
  by_cases hsℓ : s ≤ ℓ
  · have hM : s * (16 * s + 1) ^ d ≤ M :=
      (Nat.mul_le_mul_right _ hsℓ).trans (Nat.div_mul_le_self M _)
    have hsw := two_pow_mul_card_filter_exists_not_shallow_le (p := C.program) hs hM d le_rfl
    set W := PartialAssignment.withFree (Fin M) ℓ
    set Bad := W.filter fun ρ =>
      ∃ k, C.program.depths k ≤ d ∧ ¬ Shallow s ρ fun x => C.program.eval interpretation x k
    have hWpos : 0 < #W := by
      rw [PartialAssignment.card_withFree, Fintype.card_fin]
      exact Nat.mul_pos (Nat.choose_pos hℓM) (by positivity)
    have hBad : (#Bad : ℝ) ≤ ((S : ℝ) / (2 : ℝ) ^ s) * (#W : ℝ) := by
      have hG : #{k | C.program.depths k ≤ d} ≤ S :=
        (card_filter_le _ _).trans (by simpa only [card_univ, Fintype.card_fin] using hS)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      cast_linarith [hsw.trans (Nat.mul_le_mul_right _ hG)]
    have hgood : ∀ ρ ∈ W, ρ ∉ Bad →
        fourierLevelL1 (fun x => signVal (f (ρ.fill x))) 2 ≤ (s.choose 2 : ℝ) := fun ρ hρW hnb => by
      obtain ⟨t, ht, htd⟩ := ((show (fun x => C.program.trace interpretation x (C.outputs 0)) = f
        from funext fun x => congrFun (hC x) 0) ▸
        shallow_output hs fun k hk => by_contra fun hd' =>
          hnb (mem_filter.2 ⟨hρW, k, hk.trans hd, hd'⟩)).exists_tree
      rw [show (fun x => signVal (f (ρ.fill x))) = fun x => signVal (t.eval x) from
        funext fun x => congrArg signVal (ht x).symm]
      exact (DecisionTree.fourierLevelL1_signVal_le_choose t 2).trans
        (by exact_mod_cast Nat.choose_le_choose 2 htd.le)
    have hexp_le : 𝔼 ρ ∈ W, fourierLevelL1 (fun x => signVal (f (ρ.fill x))) 2 ≤
        (s.choose 2 : ℝ) + ((S : ℝ) / (2 : ℝ) ^ s) * (M.choose 2 : ℝ) := by
      have hBW : Bad ⊆ W := filter_subset _ W
      rw [expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast hWpos), ← sum_sdiff hBW]
      have h1 : ∑ ρ ∈ W \ Bad, fourierLevelL1 (fun x => signVal (f (ρ.fill x))) 2 ≤
          (#W : ℝ) * (s.choose 2 : ℝ) :=
        (sum_le_card_nsmul _ _ _ fun ρ hρ => hgood ρ (mem_sdiff.1 hρ).1 (mem_sdiff.1 hρ).2).trans <|
          by rw [nsmul_eq_mul]; gcongr; exact sdiff_subset
      have h2 := (sum_le_card_nsmul Bad _ _ fun ρ _ =>
        htriv (fun x => f (ρ.fill x))).trans_eq (nsmul_eq_mul ..)
      nlinarith [hBad, Nat.cast_nonneg (α := ℝ) (M.choose 2)]
    exact (fourierLevelL1_le_expect_withFree hℓ2 hℓM (fun x => signVal (f x))).trans
      (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  · have hch : (ℓ.choose 2 : ℝ) ≤ (s.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 (by omega)
    rw [ac0L1TwoBound]
    refine (htriv f).trans <|
      (show (M.choose 2 : ℝ) ≤ ((M.choose 2 : ℝ) / (ℓ.choose 2 : ℝ)) * (s.choose 2 : ℝ) by
        rw [div_mul_eq_mul_div, le_div_iff₀ hℓpos]
        nlinarith [Nat.cast_nonneg (α := ℝ) (M.choose 2)]).trans ?_
    gcongr
    linarith [show (0 : ℝ) ≤ ((S : ℝ) / (2 : ℝ) ^ s) * (M.choose 2 : ℝ) by positivity]

/-- Simplified polynomial upper bound on `ac0L1TwoBound M d S s`:
`ac0L1TwoBound M d S s ≤ 8 * (16 * s + 1) ^ (2 * d) * (s ^ 2 + (S / 2 ^ s) * M ^ 2)`. -/
theorem ac0L1TwoBound_le_simplified {M d S s : ℕ} (hℓ2 : 2 ≤ M / (16 * s + 1) ^ d) :
    ac0L1TwoBound M d S s ≤
      8 * ((16 * s + 1 : ℝ) ^ (2 * d)) *
        ((s : ℝ) ^ 2 + ((S : ℝ) / (2 : ℝ) ^ s) * (M : ℝ) ^ 2) := by
  set K := (16 * s + 1) ^ d
  set ℓ := M / K
  have hch_eq (n : ℕ) : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * n.choose 2 = n * (n - 1) by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd)
  have hch_le (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    nlinarith [hch_eq n]
  have hchℓ : (ℓ : ℝ) ^ 2 / 4 ≤ (ℓ.choose 2 : ℝ) := by
    have : (ℓ : ℝ) ≤ 2 * ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 2 * (ℓ - 1))
    nlinarith [hch_eq ℓ]
  have hMle2 : (M : ℝ) ≤ 2 * (ℓ : ℝ) * (K : ℝ) := by
    exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.pow_pos (by omega))).le.trans
      (Nat.mul_le_mul_right K (by omega : ℓ + 1 ≤ 2 * ℓ))
  have hratio : (M.choose 2 : ℝ) / (ℓ.choose 2 : ℝ) ≤ 8 * ((16 * s + 1 : ℝ) ^ (2 * d)) := by
    rw [div_le_iff₀ (by exact_mod_cast Nat.choose_pos hℓ2)]
    have hKsq : (K : ℝ) ^ 2 = (16 * s + 1 : ℝ) ^ (2 * d) := by
      simp only [K, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        ← pow_mul, mul_comm d 2]
    nlinarith [hch_le M, hchℓ, hKsq, sq_nonneg (K : ℝ), hMle2]
  rw [ac0L1TwoBound]
  gcongr
  · nlinarith [hch_le s, sq_nonneg (s : ℝ)]
  · nlinarith [hch_le M, sq_nonneg (M : ℝ)]

/-- **Restriction-closed level-2 Fourier `ℓ₁` bound for `AC⁰` circuits**:
restricting `C` by any partial assignment `ρ` via `Unbounded.restrictCircuit ρ` increases depth by
at most `1` and size by `2`, yielding the level-2 Fourier `ℓ₁` bound at `(d + 1, S + 2)`. -/
theorem fourierLevelL1_two_restrict_le {M d S s : ℕ} {f : BooleanFunction M}
    {C : Circuit signature M 1} (hC : C.Computes interpretation (single f))
    (hd : C.depth ≤ d) (hS : C.size ≤ S) (hs : 2 ≤ s)
    (hℓ2 : 2 ≤ M / (16 * s + 1) ^ (d + 1)) (ρ : PartialAssignment (Fin M)) :
    fourierLevelL1 (fun x => signVal (f (ρ.fill x))) 2 ≤ ac0L1TwoBound M (d + 1) (S + 2) s := by
  let C' : Circuit signature M 1 := C.comp (restrictCircuit ρ)
  have hρd := depth_restrictCircuit_le ρ
  refine fourierLevelL1_two_le_of_computes (C := C') (fun x => funext fun j => by
      simp only [C', Circuit.eval_comp, eval_restrictCircuit, single]
      exact congrFun (hC (ρ.fill x)) j)
    (by circuit_bound [C'])
    (by circuit_bound [C', size_restrictCircuit])
    hs hℓ2

/-- **Shifted Hessian `ℓ₁` bound on `[-1/2, 1/2]^M` for `AC⁰` circuits**:
for any `z : Fin M → ℝ` with `∀ i, |z i| ≤ 1 / 2`, the sum of absolute level-2 shifted
coefficients of `signVal ∘ f` is at most `4 * ac0L1TwoBound M (d + 1) (S + 2) s`. -/
theorem sum_abs_shiftedCoeff_two_le_of_computes {M d S s : ℕ} {f : BooleanFunction M}
    {C : Circuit signature M 1} (hC : C.Computes interpretation (single f))
    (hd : C.depth ≤ d) (hS : C.size ≤ S) (hs : 2 ≤ s)
    (hℓ2 : 2 ≤ M / (16 * s + 1) ^ (d + 1))
    {z : Fin M → ℝ} (hz : ∀ i, |z i| ≤ 1 / 2) :
    ∑ T : Finset (Fin M) with #T = 2, |shiftedCoeff (fun x => signVal (f x)) z T| ≤
      4 * ac0L1TwoBound M (d + 1) (S + 2) s := by
  calc ∑ T : Finset (Fin M) with #T = 2, |shiftedCoeff (fun x => signVal (f x)) z T|
      ≤ ∑ T : Finset (Fin M) with #T = 2, 4 * ∑ ρ : PartialAssignment (Fin M),
          restrProdWeight z ρ * |fourierCoeff (fun x => signVal (f (ρ.fill x))) T| :=
        sum_le_sum fun T hT => by
          simpa only [(mem_filter.1 hT).2, show (2 : ℝ) ^ 2 = 4 by norm_num] using
            abs_shiftedCoeff_le_sum_restrProdWeight (fun x => signVal (f x)) hz T
    _ = 4 * ∑ ρ : PartialAssignment (Fin M),
          restrProdWeight z ρ * fourierLevelL1 (fun x => signVal (f (ρ.fill x))) 2 := by
        rw [← mul_sum, sum_comm]
        exact congrArg (4 * ·) <| sum_congr rfl fun ρ _ => by rw [fourierLevelL1, mul_sum]
    _ ≤ 4 * ac0L1TwoBound M (d + 1) (S + 2) s :=
        mul_le_mul_of_nonneg_left ((sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left
          (fourierLevelL1_two_restrict_le hC hd hS hs hℓ2 ρ) (restrProdWeight_nonneg hz ρ)).trans_eq
          (by rw [← sum_mul, sum_restrProdWeight, one_mul])) (by norm_num)

end Cslib.Circuits.Boolean.Unbounded
