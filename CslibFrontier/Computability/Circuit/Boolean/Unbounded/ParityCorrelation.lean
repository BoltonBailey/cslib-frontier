/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential parity correlation bounds for `AC⁰` and bounded-width DNFs

This module lifts Håstad's switching lemma (`Hastad.Sharp`) from worst-case lower bounds to
average-case exponential parity correlation bounds for bounded-depth unbounded fan-in Boolean
circuits (`AC⁰`), formulas, and bounded-width DNFs and CNFs [Hastad1986],
[Jukna][Jukna2012], [Arora and Barak][AroraBarak09].

1. **Subcube parity orthogonality and random-restriction correlation ceiling**
   (`Unbounded.decisionTree_subcube_parity_sum_eq_zero`,
   `Unbounded.shallow_subcube_parity_sum_eq_zero`,
   `Unbounded.abs_expect_signVal_mul_parity_le_of_withFree`): any decision tree of depth strictly
   below `#ρ.free` — hence any function `f` that is `s`-shallow under `ρ` with `s ≤ #ρ.free` — has
   exact zero correlation with `parity n` on the subcube `ρ`. Averaging the Fourier-restriction
   identity over all restrictions leaving `ℓ` bits free (`s ≤ ℓ ≤ n`) bounds
   `|𝔼 x, signVal (f x) * signVal (parity n x)|` by the fraction of `ρ ∈ withFree (Fin n) ℓ` that
   leave `f` `s`-deep.
2. **Bounded-width DNF and CNF parity correlation**
   (`Unbounded.abs_expect_signVal_dnf_mul_parity_le`,
   `Unbounded.abs_expect_signVal_cnf_mul_parity_le`): one application of the switching lemma shows
   that every `w`-DNF and every `w`-CNF (`1 ≤ w`) has parity correlation at most
   `1 / 2 ^ (n / (16 * w + 1))` (`2 ^ (-Ω(n / w))`).
3. **Håstad exponential parity correlation bounds for `AC⁰` circuits and formulas**
   (`Unbounded.abs_expect_signVal_mul_parity_le_card_andOr_of_depthWith_le`,
   `Unbounded.abs_expect_signVal_mul_parity_le_of_depthWith_le`,
   `Unbounded.abs_dens_agree_parity_sub_half_le_of_depthWith_le`,
   `Unbounded.abs_expect_signVal_mul_parity_le_add_of_depthWith_le`,
   `Unbounded.abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le`,
   `Unbounded.abs_expect_signVal_mul_parity_le_rpow_of_formula`,
   `Unbounded.eventually_abs_expect_signVal_mul_parity_le_of_polySize`):
   - Switching all `d ≥ 1` AND/OR layers under `17 * s * (16 * s + 1) ^ (d - 1) ≤ n` gives
     `|𝔼[signVal (C x) * signVal (parity n x)]| ≤ #{k | op ≠ .not} / 2 ^ s ≤ C.size / 2 ^ s`,
     yielding `≤ 2 * C.size / 2 ^ (n ^ (1 / d) / 17)` for `n ≥ 34 ^ d`, and
     `≤ 2 ^ (-n ^ (1 / d) / 34)` eventually for every polynomial-size depth-`d` `AC⁰` family
     (agreement probability within `1 / 2 ± 2 ^ (-n ^ (1 / d) / 34) / 2`).
   - Switching `d - 1` layers (`e = d - 2` stages after the literal stage, under
     `17 * s * (16 * s + 1) ^ (d - 2) ≤ n`) plus a single top-gate switching stage yields the
     two-parameter bound
     `|corr| ≤ #{k | op ≠ .not} / 2 ^ s + 1 / 2 ^ ℓ'` where
     `ℓ' = n / 17 / (16 * s + 1) ^ (d - 2) / (16 * (s - 1) + 1)`.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.decisionTree_subcube_parity_sum_eq_zero`,
  `Cslib.Circuits.Boolean.Unbounded.shallow_subcube_parity_sum_eq_zero`: shallow functions have
  zero parity correlation on every subcube with at least `s` free coordinates.
* `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_of_withFree`: random
  restriction ceiling on parity correlation.
* `Cslib.Circuits.Boolean.Unbounded.abs_dens_agree_parity_sub_half_eq`: agreement bias with
  `parity n` equals half the absolute sign correlation.
* `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_dnf_mul_parity_le`,
  `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_cnf_mul_parity_le`: `2 ^ (-Ω(n / w))`
  parity correlation bound for `w`-DNFs and `w`-CNFs.
* `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_card_andOr_of_depthWith_le`,
  `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_of_depthWith_le`,
  `Cslib.Circuits.Boolean.Unbounded.abs_dens_agree_parity_sub_half_le_of_depthWith_le`,
  `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le`:
  Håstad exponential parity correlation bounds by AND/OR depth.
* `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_add_of_depthWith_le`:
  two-parameter `d - 2` plus top-gate parity correlation bound.
* `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_rpow_of_formula`:
  counterpart for `Formula`.
* `Cslib.Circuits.Boolean.Unbounded.eventually_abs_expect_signVal_mul_parity_le_of_polySize`:
  asymptotic `2 ^ (-n ^ (1 / d) / 34)` parity inapproximability for polynomial-size depth-`d`
  `AC⁰` circuits.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL Finset Function
open scoped BigOperators

/-! ### Part 1: Subcube orthogonality and random-restriction correlation ceiling -/

/-- **Subcube parity orthogonality for decision trees**: a decision tree of depth strictly less
than `#ρ.free` has zero correlation with `parity n` over the inputs agreeing with `ρ`. -/
theorem decisionTree_subcube_parity_sum_eq_zero {n : ℕ} (T : DecisionTree (Fin n) Bool)
    {ρ : PartialAssignment (Fin n)} (hT : T.depth < #ρ.free) :
    ∑ x : BitString n,
        (if ρ.Agrees x then signVal (T.eval x) * signVal (parity n x) else 0) = 0 := by
  induction T generalizing ρ with
  | leaf b =>
    obtain ⟨i, hi⟩ := card_pos.1 (Nat.zero_lt_of_lt hT)
    have hnone : ρ i = none := PartialAssignment.mem_free.1 hi
    let flip := Function.Involutive.toPerm (fun x : BitString n => update x i (!x i))
      fun x => by simp [update_idem]
    have hflip (x : BitString n) : flip x = update x i (!x i) := rfl
    simp only [DecisionTree.eval]
    refine self_eq_neg.mp ?_
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv flip _ _ fun x => ?_
    have hag : ρ.Agrees (update x i (!x i)) ↔ ρ.Agrees x := by
      refine forall₂_congr fun j c => imp_congr_right fun hj => ?_
      have hji : j ≠ i := fun h => Option.some_ne_none c (hj.symm.trans (h ▸ hnone))
      simp [update_of_ne hji]
    by_cases hx : ρ.Agrees x <;> simp [hflip, hag, hx, parity_update_not]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.depth] at hT
    cases hρi : ρ i with
    | none =>
      have hfree (b : Bool) : #(PartialAssignment.free (update ρ i (some b))) = #ρ.free - 1 := by
        rw [PartialAssignment.free_update, card_erase_of_mem (PartialAssignment.mem_free.2 hρi)]
      refine (sum_congr rfl fun x _ => ?_).trans <| (sum_add_distrib ..).trans <|
        (congrArg₂ (· + ·) (ih₀ (ρ := update ρ i (some false)) (by rw [hfree]; omega))
          (ih₁ (ρ := update ρ i (some true)) (by rw [hfree]; omega))).trans (add_zero 0)
      simp only [PartialAssignment.agrees_update_iff_of_eq_none hρi, DecisionTree.eval]
      by_cases hx : ρ.Agrees x
      · cases x i <;> simp [hx]
      · simp [hx]
    | some b =>
      cases b
      · exact (sum_congr rfl fun x _ => ite_congr rfl (fun hx => by
          simp [DecisionTree.eval, hx i false hρi]) fun _ => rfl).trans (ih₀ (by omega))
      · exact (sum_congr rfl fun x _ => ite_congr rfl (fun hx => by
          simp [DecisionTree.eval, hx i true hρi]) fun _ => rfl).trans (ih₁ (by omega))

/-- **Subcube parity orthogonality for shallow functions**: if `f` is `s`-shallow under `ρ` and
`s ≤ #ρ.free`, then `f` has zero correlation with `parity n` on the subcube `ρ`. -/
theorem shallow_subcube_parity_sum_eq_zero {n s : ℕ} {f : BooleanFunction n}
    {ρ : PartialAssignment (Fin n)} (hf : Shallow s ρ f) (hfree : s ≤ #ρ.free) :
    ∑ x : BitString n,
        (if ρ.Agrees x then signVal (f x) * signVal (parity n x) else 0) = 0 := by
  obtain ⟨T, hT, hTd⟩ := hf.exists_tree
  refine (sum_congr rfl fun x _ => ?_).trans
    (decisionTree_subcube_parity_sum_eq_zero T (hTd.trans_le hfree))
  split_ifs with hx
  · rw [hT x, PartialAssignment.agrees_iff_fill_eq.1 hx]
  · rfl

/-- Agreement probability bias with `parity n` equals half the absolute sign correlation. -/
theorem abs_dens_agree_parity_sub_half_eq {n : ℕ} (f : BooleanFunction n) :
    |((#{x : BitString n | f x = parity n x} : ℝ) / 2 ^ n) - 1 / 2| =
      |𝔼 x : BitString n, signVal (f x) * signVal (parity n x)| / 2 := by
  have hpt (x : BitString n) :
      signVal (f x) * signVal (parity n x) = 2 * (if f x = parity n x then (1 : ℝ) else 0) - 1 := by
    cases f x <;> cases parity n x <;> norm_num
  simp_rw [hpt, expect_sub_distrib, ← mul_expect, expect_const univ_nonempty,
    expect_eq_sum_div_card, sum_boole, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← abs_two, ← abs_div]
  congr 1
  ring

/-- **Random-restriction ceiling on parity correlation**: for `s ≤ ℓ ≤ n`, the correlation of `f`
with `parity n` is at most the fraction of restrictions `ρ ∈ PartialAssignment.withFree (Fin n) ℓ`
that leave `f` `s`-deep. -/
theorem abs_expect_signVal_mul_parity_le_of_withFree {n s ℓ : ℕ} (f : BooleanFunction n)
    (hsℓ : s ≤ ℓ) (hℓn : ℓ ≤ n) :
    |𝔼 x : BitString n, signVal (f x) * signVal (parity n x)| ≤
      (#{ρ ∈ PartialAssignment.withFree (Fin n) ℓ | ¬ Shallow s ρ f} : ℝ) /
        #(PartialAssignment.withFree (Fin n) ℓ) := by
  set W := PartialAssignment.withFree (Fin n) ℓ
  have hag_iff (ρ : PartialAssignment (Fin n)) (x : BitString n) :
      ρ.Agrees x ↔ PartialAssignment.outside ρ.free x = ρ :=
    ⟨fun h => funext fun i => by
        rcases hi : ρ i with _ | b
        · simp [PartialAssignment.outside, hi]
        · simp [PartialAssignment.outside, hi, h i b hi],
      fun h i b hi => by simpa [PartialAssignment.outside, hi] using congrFun h i⟩
  have hcard_x (x : BitString n) : #{ρ ∈ W | ρ.Agrees x} = n.choose ℓ := by
    rw [show {ρ ∈ W | ρ.Agrees x} =
        ((univ : Finset (Fin n)).powersetCard ℓ).image (fun J => PartialAssignment.outside J x) by
      ext ρ
      simp only [W, mem_filter, PartialAssignment.mem_withFree, mem_image, mem_powersetCard,
        subset_univ, true_and, hag_iff]
      exact ⟨fun ⟨hℓ, h⟩ => ⟨ρ.free, hℓ, h⟩, fun ⟨J, hJ, hρ⟩ => hρ ▸ ⟨by simpa using hJ, by simp⟩⟩,
      card_image_of_injective _ fun J₁ J₂ h => by
        simpa only [PartialAssignment.free_outside] using congrArg PartialAssignment.free h,
      card_powersetCard, card_univ, Fintype.card_fin]
  have hle : (n.choose ℓ : ℝ) * |∑ x : BitString n, signVal (f x) * signVal (parity n x)| ≤
      #{ρ ∈ W | ¬ Shallow s ρ f} * (2 : ℝ) ^ ℓ := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose ℓ)), ← abs_mul, mul_sum]
    calc |∑ x : BitString n, (n.choose ℓ : ℝ) * (signVal (f x) * signVal (parity n x))|
        = |∑ ρ ∈ W, ∑ x : BitString n,
            if ρ.Agrees x then signVal (f x) * signVal (parity n x) else 0| := by
          rw [sum_comm]
          exact congrArg abs <| sum_congr rfl fun x _ => by
            rw [← sum_filter, sum_const, nsmul_eq_mul, hcard_x x]
      _ ≤ ∑ ρ ∈ W, |∑ x : BitString n,
            if ρ.Agrees x then signVal (f x) * signVal (parity n x) else 0| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ ∈ W, if Shallow s ρ f then (0 : ℝ) else (2 : ℝ) ^ ℓ := sum_le_sum fun ρ hρ => by
          have hfree : #ρ.free = ℓ := PartialAssignment.mem_withFree.1 hρ
          split_ifs with hsh
          · rw [shallow_subcube_parity_sum_eq_zero hsh (hfree ▸ hsℓ), abs_zero]
          · refine (abs_sum_le_sum_abs _ _).trans_eq ?_
            simp [apply_ite abs, sum_boole, hag_iff, PartialAssignment.card_filter_outside_eq,
              hfree]
      _ = #{ρ ∈ W | ¬ Shallow s ρ f} * (2 : ℝ) ^ ℓ := by simp [sum_ite]
  have hW : (#W : ℝ) = (n.choose ℓ : ℝ) * (2 : ℝ) ^ (n - ℓ) := by
    simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (Nat.cast (R := ℝ)) (PartialAssignment.card_withFree (ι := Fin n) ℓ)
  have hch : (0 : ℝ) < n.choose ℓ := by exact_mod_cast Nat.choose_pos hℓn
  rw [expect_eq_sum_div_card, abs_div, Nat.abs_cast, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, hW,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h2n : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (n - ℓ) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hℓn]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n - ℓ)]

/-- Lifting a natural-number random-restriction fraction bound `c * #bad ≤ G * #withFree` to the
real parity correlation bound `|corr| ≤ G / c`. -/
private theorem abs_expect_signVal_mul_parity_le_of_mul_card_le {n s ℓ c G : ℕ}
    (f : BooleanFunction n) (hsℓ : s ≤ ℓ) (hℓn : ℓ ≤ n) (hc : 0 < c)
    (h : c * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ | ¬ Shallow s ρ f} ≤
      G * #(PartialAssignment.withFree (Fin n) ℓ)) :
    |𝔼 x : BitString n, signVal (f x) * signVal (parity n x)| ≤ (G : ℝ) / c := by
  have hWpos : (0 : ℝ) < #(PartialAssignment.withFree (Fin n) ℓ) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓn) (by positivity)
  refine (abs_expect_signVal_mul_parity_le_of_withFree f hsℓ hℓn).trans ?_
  rw [div_le_div_iff₀ hWpos (by exact_mod_cast hc), mul_comm]
  exact_mod_cast h

/-! ### Part 2: Bounded-width DNF and CNF parity correlation -/

/-- **Bounded-width DNF parity correlation**: every `w`-DNF (with no repeated variables in any
term) has parity correlation at most `1 / 2 ^ (n / (16 * w + 1))`. -/
theorem abs_expect_signVal_dnf_mul_parity_le {n w : ℕ} (D : DNF (Fin n))
    (hw : ∀ t ∈ D, t.length ≤ w ∧ (t.map Prod.fst).Nodup) :
    |𝔼 x : BitString n, signVal (D.eval x) * signVal (parity n x)| ≤
      1 / (2 : ℝ) ^ (n / (16 * w + 1)) := by
  set ℓ := n / (16 * w + 1)
  have hcard := DNF.card_switching_le (F := D) (fun t ht => (hw t ht).1)
    (fun t ht => (hw t ht).2) PartialAssignment.empty ℓ ℓ
  refine (abs_expect_signVal_mul_parity_le_of_mul_card_le (s := ℓ) (ℓ := ℓ) (c := 2 ^ ℓ) (G := 1)
    (fun x => D.eval x) le_rfl (Nat.div_le_self n _) (by positivity) ?_).trans_eq
    (by push_cast; rfl)
  rw [one_mul]
  convert PartialAssignment.two_pow_mul_le_card_extensions hcard le_rfl
    (by simpa only [PartialAssignment.free_empty, card_univ, Fintype.card_fin] using
      Nat.mul_div_le n (16 * w + 1)) using 3
  ext ρ
  simp only [mem_filter, PartialAssignment.withFree, Shallow, not_lt]

/-- **Dual bounded-width CNF parity correlation**: every `w`-CNF (with no repeated variables in
any clause) has parity correlation at most `1 / 2 ^ (n / (16 * w + 1))`. -/
theorem abs_expect_signVal_cnf_mul_parity_le {n w : ℕ} (C : CNF (Fin n))
    (hw : ∀ c ∈ C, c.length ≤ w ∧ (c.map Prod.fst).Nodup) :
    |𝔼 x : BitString n, signVal (C.eval x) * signVal (parity n x)| ≤
      1 / (2 : ℝ) ^ (n / (16 * w + 1)) := by
  have hneg :
      (𝔼 x : BitString n, signVal (C.eval x) * signVal (parity n x)) =
      -(𝔼 x : BitString n, signVal (C.negate.eval x) * signVal (parity n x)) := by
    rw [← expect_neg_distrib]
    exact expect_congr rfl fun x _ => by simp [CNF.eval_negate]
  rw [hneg, abs_neg]
  refine abs_expect_signVal_dnf_mul_parity_le C.negate fun t ht => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
  simpa only [Clause.length_negate, Clause.map_fst_negate] using hw c hc

/-! ### Part 3: Håstad exponential parity correlation bounds for `AC⁰` circuits and formulas -/

/-- Helper packaging the `e`-stage restriction bound against the total AND/OR gate count. -/
private theorem two_pow_mul_card_filter_exists_not_shallow_le_card_andOr {n g s e : ℕ}
    {p : Program signature n g} (hs : 2 ≤ s) (hn : 17 * s * (16 * s + 1) ^ e ≤ n) :
    let ℓ := n / 17 / (16 * s + 1) ^ e
    s ≤ ℓ ∧ ℓ ≤ n ∧
      2 ^ s * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ |
          ∃ k, p.depthsWith andOrCost k ≤ e + 1 ∧
            ¬ Shallow s ρ fun x => p.eval interpretation x k} ≤
        #{k | (p.lines k).op ≠ .not} * #(PartialAssignment.withFree (Fin n) ℓ) := by
  have hm : s * (16 * s + 1) ^ e ≤ n / 17 :=
    (Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith)
  refine ⟨Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hm,
    (Nat.div_le_self _ _).trans (Nat.div_le_self _ _),
    (two_pow_mul_card_filter_exists_not_shallow_le_depthWith (p := p) hs hm e le_rfl).trans
      (Nat.mul_le_mul_right _
        (card_le_card fun k hk => mem_filter.2 ⟨mem_univ k, (mem_filter.1 hk).2.1⟩))⟩

/-- Output-wire version of the `e`-stage parity correlation bound. -/
private theorem abs_expect_signVal_mul_parity_le_card_andOr_of_wireDepth_le {n s e : ℕ}
    {C : Circuit signature n 1} (hs : 2 ≤ s)
    (hw : C.program.wireDepthsWith andOrCost (C.outputs 0) ≤ e + 1)
    (hn : 17 * s * (16 * s + 1) ^ e ≤ n) :
    |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| ≤
      (#{k | (C.program.lines k).op ≠ .not} : ℝ) / (2 : ℝ) ^ s := by
  obtain ⟨hsℓ, hℓn, hsw⟩ :=
    two_pow_mul_card_filter_exists_not_shallow_le_card_andOr (p := C.program) hs hn
  refine (abs_expect_signVal_mul_parity_le_of_mul_card_le _ hsℓ hℓn (by positivity) <|
    (Nat.mul_le_mul_left _
      (card_le_card (monotone_filter_right _ fun ρ _ hdeep => ?_))).trans hsw).trans_eq
    (by push_cast; rfl)
  by_contra! hall
  exact hdeep (shallow_trace_of_forall_ne_not hs (fun k _ hk => hall k hk) (C.outputs 0) hw)

/-- **Håstad parity correlation bound by AND/OR depth (counting AND/OR gates)**: for `d ≥ 1`,
`s ≥ 2`, and `17 * s * (16 * s + 1) ^ (d - 1) ≤ n`, every circuit of AND/OR depth at most `d` has
parity correlation at most `#{k | op ≠ .not} / 2 ^ s`. -/
theorem abs_expect_signVal_mul_parity_le_card_andOr_of_depthWith_le {n s d : ℕ}
    {C : Circuit signature n 1} (hs : 2 ≤ s) (hd1 : 1 ≤ d)
    (hCd : C.depthWith andOrCost ≤ d) (hn : 17 * s * (16 * s + 1) ^ (d - 1) ≤ n) :
    |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| ≤
      (#{k | (C.program.lines k).op ≠ .not} : ℝ) / (2 : ℝ) ^ s :=
  abs_expect_signVal_mul_parity_le_card_andOr_of_wireDepth_le hs
    ((C.wireDepthsWith_outputs_le_depthWith andOrCost 0).trans (by omega)) hn

/-- **Håstad parity correlation bound by AND/OR depth (counting all gates)**:
`|𝔼[signVal (C x) * signVal (parity n x)]| ≤ C.size / 2 ^ s`. -/
theorem abs_expect_signVal_mul_parity_le_of_depthWith_le {n s d : ℕ}
    {C : Circuit signature n 1} (hs : 2 ≤ s) (hd1 : 1 ≤ d)
    (hCd : C.depthWith andOrCost ≤ d) (hn : 17 * s * (16 * s + 1) ^ (d - 1) ≤ n) :
    |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| ≤
      (C.size : ℝ) / (2 : ℝ) ^ s := by
  refine (abs_expect_signVal_mul_parity_le_card_andOr_of_depthWith_le hs hd1 hCd hn).trans ?_
  gcongr
  exact (card_filter_le _ _).trans_eq (by simp)

/-- **Håstad parity agreement bias bound by AND/OR depth**:
`|Pr[C x = parity n x] - 1 / 2| ≤ C.size / 2 ^ (s + 1)`. -/
theorem abs_dens_agree_parity_sub_half_le_of_depthWith_le {n s d : ℕ}
    {C : Circuit signature n 1} (hs : 2 ≤ s) (hd1 : 1 ≤ d)
    (hCd : C.depthWith andOrCost ≤ d) (hn : 17 * s * (16 * s + 1) ^ (d - 1) ≤ n) :
    |((#{x : BitString n | C.eval interpretation x 0 = parity n x} : ℝ) / 2 ^ n) - 1 / 2| ≤
      (C.size : ℝ) / (2 : ℝ) ^ (s + 1) := by
  rw [abs_dens_agree_parity_sub_half_eq, pow_succ, ← div_div]
  exact div_le_div_of_nonneg_right
    (abs_expect_signVal_mul_parity_le_of_depthWith_le hs hd1 hCd hn) zero_le_two

/-- **Two-parameter sharp Håstad parity correlation bound (`d - 2` stages plus one top-gate
stage)**: for `d ≥ 2`, `s ≥ 2`, `C.depthWith andOrCost ≤ d`, and
`17 * s * (16 * s + 1) ^ (d - 2) ≤ n`,
`|𝔼[signVal (C x) * signVal (parity n x)]| ≤ #{k | op ≠ .not} / 2 ^ s + 1 / 2 ^ ℓ'` where
`ℓ' = n / 17 / (16 * s + 1) ^ (d - 2) / (16 * (s - 1) + 1)`. -/
theorem abs_expect_signVal_mul_parity_le_add_of_depthWith_le {n s d : ℕ}
    {C : Circuit signature n 1} (hs : 2 ≤ s) (hd2 : 2 ≤ d)
    (hCd : C.depthWith andOrCost ≤ d) (hn : 17 * s * (16 * s + 1) ^ (d - 2) ≤ n) :
    |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| ≤
      (#{k | (C.program.lines k).op ≠ .not} : ℝ) / (2 : ℝ) ^ s +
        1 / (2 : ℝ) ^ (n / 17 / (16 * s + 1) ^ (d - 2) / (16 * (s - 1) + 1)) := by
  set e := d - 2
  set ℓ := n / 17 / (16 * s + 1) ^ e
  set ℓ' := ℓ / (16 * (s - 1) + 1)
  set G := #{k | (C.program.lines k).op ≠ .not}
  obtain ⟨_, hℓn, hB⟩ :=
    two_pow_mul_card_filter_exists_not_shallow_le_card_andOr (p := C.program) hs hn
  have hℓ'ℓ : ℓ' ≤ ℓ := Nat.div_le_self _ _
  have hw_le : C.program.wireDepthsWith andOrCost (C.outputs 0) ≤ e + 2 :=
    (C.wireDepthsWith_outputs_le_depthWith andOrCost 0).trans (by omega)
  by_cases hlow : C.program.wireDepthsWith andOrCost (C.outputs 0) ≤ e + 1
  · exact (abs_expect_signVal_mul_parity_le_card_andOr_of_wireDepth_le hs hlow hn).trans
      (le_add_of_nonneg_right (by positivity))
  · refine (abs_expect_signVal_mul_parity_le_of_mul_card_le (c := 2 ^ s * 2 ^ ℓ')
      (G := G * 2 ^ ℓ' + 2 ^ s) _ le_rfl (hℓ'ℓ.trans hℓn) (by positivity)
      (PartialAssignment.mul_card_filter_withFree_le hℓ'ℓ hℓn
        (by simpa only [mul_right_comm _ _ (2 ^ ℓ')] using Nat.mul_le_mul_right (2 ^ ℓ') hB)
        (fun ρ hρ hnb => mul_assoc (2 ^ s) (2 ^ ℓ') _ ▸ Nat.mul_le_mul_left (2 ^ s) ?_)
        le_rfl)).trans_eq ?_
    · push_cast
      rw [add_div, mul_div_mul_right _ _ (by positivity), div_mul_eq_div_div,
        div_self (by positivity)]
    · refine C.program.wire_induction (P := fun w => C.program.wireDepthsWith andOrCost w = e + 2 →
          2 ^ ℓ' * #{ρ' ∈ ρ.extensions ℓ' |
            ¬ Shallow ℓ' ρ' fun x => C.program.trace interpretation x w} ≤ #(ρ.extensions ℓ'))
        (fun _ h => absurd h (Nat.succ_ne_zero _).symm) (fun k ih hk => ?_) (C.outputs 0) (by omega)
      by_cases hop : (C.program.lines k).op = .not
      · have hchild : C.program.wireDepthsWith andOrCost
            ((C.program.lines k).wires ⟨0, by simp [hop]⟩) = e + 2 := by
          have hcost : andOrCost (C.program.lines k).op = 0 := congrArg andOrCost hop
          refine le_antisymm (by simpa only [hcost, add_zero] using
            (C.program.wireDepthsWith_lines_add_le andOrCost k ⟨0, by simp [hop]⟩).trans hk.le) ?_
          rw [← hk, Program.wireDepthsWith_gateWire, Program.depthsWith_eq_depthWith_lines,
            Line.depthWith_eq_sup, hcost, add_zero]
          exact Finset.sup_le fun a _ =>
            (Fin.ext (Nat.lt_one_iff.1 (by simpa [hop] using a.isLt)) :
              a = ⟨0, by simp [hop]⟩) ▸ le_rfl
        simp_rw [Program.trace_gate, interpretation_of_op_eq_not hop]
        exact (Nat.mul_le_mul_left _
          (card_le_card (monotone_filter_right _ fun _ _ h hsh => h hsh.not))).trans (ih _ hchild)
      · simp_rw [Program.trace_gate]
        refine two_pow_mul_card_filter_not_shallow_le_of_ne_not hop (fun a => ?_) le_rfl
          ((Nat.mul_div_le ℓ _).trans_eq (PartialAssignment.mem_withFree.1 hρ).symm)
        rw [Nat.sub_add_cancel (by omega)]
        refine shallow_trace_of_forall_ne_not hs
          (fun k' _ hk' => by_contra fun hd => hnb ⟨k', hk', hd⟩) _ ?_
        have := C.program.wireDepthsWith_lines_add_le andOrCost k a
        rw [andOrCost_eq_one_of_ne_not hop] at this
        change C.program.depthsWith andOrCost k = e + 2 at hk
        omega

/-- **Håstad exponential parity correlation bound (real exponent `1 / d`)**: for `d ≥ 1` and
`n ≥ 34 ^ d`, every circuit of AND/OR depth at most `d` has
`|𝔼[signVal (C x) * signVal (parity n x)]| ≤ 2 * C.size / 2 ^ (n ^ (1 / d) / 17)`. -/
theorem abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le {n d : ℕ}
    {C : Circuit signature n 1} (hd1 : 1 ≤ d) (hCd : C.depthWith andOrCost ≤ d)
    (hn : 34 ^ d ≤ n) :
    |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| ≤
      2 * (C.size : ℝ) / (2 : ℝ) ^ ((n : ℝ) ^ (((d : ℕ) : ℝ)⁻¹) / 17) := by
  set r := (n : ℝ) ^ (((d : ℕ) : ℝ)⁻¹)
  have hr : r ^ d = n := Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by omega)
  have hr0 : 0 ≤ r := by positivity
  set s := ⌊r / 17⌋₊
  have hs : 2 ≤ s := Nat.le_floor <| by
    have : (34 : ℝ) ≤ r := le_of_pow_le_pow_left₀ (n := d) (by omega) hr0
      (by rw [hr]; exact_mod_cast hn)
    linarith
  have hsn : (17 * s) ^ d ≤ n := by
    have hsr : ((17 * s : ℕ) : ℝ) ≤ r := by
      push_cast
      linarith [Nat.floor_le (div_nonneg hr0 (by norm_num : (0 : ℝ) ≤ 17))]
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) hsr d).trans_eq hr
  have hmul : 17 * s * (16 * s + 1) ^ (d - 1) ≤ n := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    exact (Nat.mul_le_mul_left (17 * s) (Nat.pow_le_pow_left (by omega) e)).trans
      (pow_succ' (17 * s) e ▸ hsn)
  refine (abs_expect_signVal_mul_parity_le_of_depthWith_le hs hd1 hCd hmul).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : (2 : ℝ) ^ (r / 17) ≤ 2 * (2 : ℝ) ^ s := by
    rw [← pow_succ', ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by push_cast; exact (Nat.lt_floor_add_one _).le)
  nlinarith [Nat.cast_nonneg (α := ℝ) C.size]

/-- **Håstad exponential parity correlation bound for formulas**: every unbounded fan-in formula
of AND/OR depth at most `d ≥ 1` on `n ≥ 34 ^ d` bits has
`|𝔼[signVal (F.eval x) * signVal (parity n x)]| ≤ 2 * F.size / 2 ^ (n ^ (1 / d) / 17)`. -/
theorem abs_expect_signVal_mul_parity_le_rpow_of_formula {n d : ℕ}
    {F : Formula signature n} (hd1 : 1 ≤ d) (hFd : F.depthWith andOrCost ≤ d)
    (hn : 34 ^ d ≤ n) :
    |𝔼 x : BitString n, signVal (F.eval interpretation x) * signVal (parity n x)| ≤
      2 * (F.size : ℝ) / (2 : ℝ) ^ ((n : ℝ) ^ (((d : ℕ) : ℝ)⁻¹) / 17) := by
  simpa only [Formula.eval_toCircuit, Formula.size_toCircuit] using
    abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le hd1
      ((F.depthWith_toCircuit_le andOrCost).trans hFd) hn

/-- **Asymptotic exponential parity inapproximability for `AC⁰`**: for every depth `d ≥ 1` and
every polynomially bounded circuit-size function `size`, eventually every `n`-input circuit of
AND/OR depth at most `d` and size at most `size n` has parity correlation at most
`2 ^ (-n ^ (1 / d) / 34)`. -/
theorem eventually_abs_expect_signVal_mul_parity_le_of_polySize {d : ℕ} (hd1 : 1 ≤ d)
    {size : ℕ → ℕ} (hsize : PolynomiallyBounded size) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ C : Circuit signature n 1,
      C.depthWith andOrCost ≤ d → C.size ≤ size n →
      |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| ≤
        (2 : ℝ) ^ (-((n : ℝ) ^ (((d : ℕ) : ℝ)⁻¹) / 34)) := by
  obtain ⟨m_size, hm_size⟩ := hsize
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hm_size
  have hpoly : PolynomiallyBounded (fun m : ℕ => 2 * ((34 * (m + 1)) ^ d) ^ m_size) := by fun_prop
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 hpoly.eventually_lt_two_pow
  refine Filter.eventually_atTop.2
    ⟨max (34 ^ d) (max N₁ ((34 * (M₀ + 1)) ^ d)), fun n hn C hCd hCs => ?_⟩
  set r := (n : ℝ) ^ (((d : ℕ) : ℝ)⁻¹)
  have hr : r ^ d = n := Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by omega)
  have hr0 : 0 ≤ r := by positivity
  set m := ⌊r / 34⌋₊
  have hm_ge : M₀ + 1 ≤ m := Nat.le_floor <| by
    have : ((34 * (M₀ + 1) : ℕ) : ℝ) ≤ r := le_of_pow_le_pow_left₀ (n := d) (by omega) hr0 <| by
      rw [hr]
      exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    rw [le_div_iff₀ (by norm_num)]
    push_cast at this ⊢
    linarith
  have hn_le_m : n ≤ (34 * (m + 1)) ^ d := by
    have hrm : r ≤ ((34 * (m + 1) : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.lt_floor_add_one (r / 34)]
    exact_mod_cast hr ▸ pow_le_pow_left₀ hr0 hrm d
  have hsz_le : 2 * (C.size : ℝ) ≤ (2 : ℝ) ^ (r / 34) := by
    have h3 : 2 * (C.size : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (Nat.mul_le_mul_left 2 <| (hCs.trans (hN₁ n <| (le_max_left _ _).trans <|
        (le_max_right _ _).trans hn)).trans (Nat.pow_le_pow_left hn_le_m _)).trans
        (hM₀ m (by omega)).le
    exact (h3.trans_eq (Real.rpow_natCast 2 m).symm).trans <|
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
  refine (abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le hd1 hCd
    ((le_max_left _ _).trans hn)).trans ?_
  rw [div_le_iff₀ (by positivity), ← Real.rpow_add two_pos]
  exact hsz_le.trans_eq (by congr 1; ring)

end Cslib.Circuits.Boolean.Unbounded
