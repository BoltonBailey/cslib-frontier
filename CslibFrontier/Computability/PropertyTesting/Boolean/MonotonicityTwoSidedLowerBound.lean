/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.LocalTest
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.Basic
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Computability.PropertyTesting.Boolean.MonotonicityAndHypergrid
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import CslibFrontier.Foundations.Data.BitString.Balanced
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Foundations.Probability.CoordinateExpectation
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-sided non-adaptive `Ω(n ^ (1 / 4))` and adaptive `Ω(log n)` monotonicity lower bounds

This module proves unconditional two-sided monotonicity testing lower bounds on the Boolean
hypercube `{0, 1} ^ n`, complementing the one-sided lower bounds in
`CslibFrontier.Computability.PropertyTesting.Monotonicity.LowerBound`:

* **Non-adaptive two-sided `Ω(n ^ (1 / 4))` lower bound
  (`Cslib.BitString.twoSided_nonadaptive_mono_lower`)**: any non-adaptive `PCP.LocalTest` accepting
  every monotone function with probability at least `2 / 3` and every `(1 / 192)`-far function with
  probability at most `1 / 3` satisfies `n ≤ 2 ^ 62 * |Q| ^ 4`. This establishes a polynomial
  two-sided non-adaptive lower bound (strengthening the `Ω̃(n ^ (1 / 5))` breakthrough of Chen,
  Servedio, and Tan [ChenServedioTan2014] via truncated random unique-term Talagrand DNFs; later
  pushed to `Ω(n ^ (1 / 2 - c))` by Chen, De, Servedio, and Tan [ChenDeServedioTan2015]).
* **Adaptive two-sided `Ω(log n)` lower bound
  (`Cslib.BitString.twoSided_adaptive_mono_lower`)**: any adaptive `RandomizedDecisionTree`
  distinguishing monotone from `(1 / 192)`-far functions with two-sided error at most `1 / 3`
  satisfies `Nat.log 2 n ≤ 4 * μ.depth + 61`. This follows via the standard `2 ^ d` union-of-queries
  simulation from the polynomial non-adaptive bound (improving the `Ω(log log n)` adaptive
  consequence of [FischerLehmanNewmanRaskhodnikovaRubinfeldSamorodnitsky2002]; later improved to
  polynomial `Ω̃(n ^ (1 / 4))` adaptive by Belovs and Blais [BelovsBlais2016]).

## Proof architecture

1. **Truncated unique-term Talagrand DNF (`TermFamily`, `truncUniqueTermDNF`)**: on `BitString n`,
   outputs `true` above weight `n / 2 + 2√n`, `false` below `n / 2 - 2√n`, and inside the middle
   band evaluates the unique firing `r`-width monotone term's leader coordinate `x (ω.leaders k₀)`
   (`anti = false`, always monotone: `monotone_truncUniqueTermDNF_false`) or its negation
   `!x (ω.leaders k₀)` (`anti = true`).
2. **NO-distribution distance**: for `r = ⌊√n⌋ / 8`, combining the second moment of centered weight
   (`BitString.expect_sq_sum_mul_signVal`, `BitString.sum_signVal_eq_card_sub_two_mul_weight`),
   the middle binomial bound (`Cslib.choose_half_sq_mul_le`), and the violated-pair matching
   characterization (`PosetMonotonicity.IsViolatedMatching.card_le_distMonotonePoset`) shows that at
   least a `1 / 47` fraction of `anti = true` instances are `(1 / 192)`-far from monotone.
3. **Total-variation indistinguishability**: after `121`-trial majority amplification (via
   elementary exponential Markov), on any query set `S` of size `q' = O(n ^ (1 / 4))`, far pairs in
   the middle band rarely share a firing term (`≤ 1 / 256`), and on collision-free term families a
   hybrid argument resampling one leader coordinate per query cluster bounds the distinguishing
   advantage by `1 / 200`, giving total advantage `≤ 1 / 100`.

## Main definitions

* `Cslib.BitString.TermFamily`: `2 ^ r` monotone `r`-width terms and their leader coordinates.
* `Cslib.BitString.truncUniqueTermDNF`: truncated unique-term DNF family (`anti = false` monotone
  YES; `anti = true` NO).

## Main results

* `Cslib.BitString.monotone_truncUniqueTermDNF_false`: every YES instance is monotone.
* `Cslib.BitString.twoSided_nonadaptive_mono_lower`: `n ≤ 2 ^ 62 * |Q| ^ 4` for two-sided
  non-adaptive monotonicity testers.
* `Cslib.BitString.twoSided_adaptive_mono_lower`: `Nat.log 2 n ≤ 4 * μ.depth + 61` for two-sided
  adaptive monotonicity testers.

## References

* [A. Belovs and E. Blais, *A Polynomial Lower Bound for Testing Monotonicity*][BelovsBlais2016]
* [X. Chen, A. De, R. A. Servedio, and L.-Y. Tan, *Boolean Function Monotonicity Testing Requires
  (Almost) `n ^ (1 / 2)` Non-Adaptive Queries*][ChenDeServedioTan2015]
* [X. Chen, R. A. Servedio, and L.-Y. Tan, *New Algorithms and Lower Bounds for Monotonicity
  Testing*][ChenServedioTan2014]
* [E. Fischer, E. Lehman, I. Newman, S. Raskhodnikova, R. Rubinfeld, and A. Samorodnitsky,
  *Monotonicity Testing over General Poset
  Domains*][FischerLehmanNewmanRaskhodnikovaRubinfeldSamorodnitsky2002]
-/

public section

namespace Cslib.BitString

open Finset Function
open Cslib.ForMathlib.Fintype (prod_expect)
open scoped BigOperators

/-- Parameter family encoding `2 ^ r` monotone `r`-width terms and their leader coordinates for
`truncUniqueTermDNF`. -/
structure TermFamily (n r : ℕ) where
  /-- For each term index `k`, the `r` coordinates forming the `k`-th conjunction. -/
  terms : Fin (2 ^ r) → Fin r → Fin n
  /-- For each term index `k`, the leader coordinate read (or negated) when only term `k` fires. -/
  leaders : Fin (2 ^ r) → Fin n

/-- Truncated unique-term DNF family (`anti = false` monotone YES; `anti = true` far NO). -/
@[expose] def truncUniqueTermDNF {n r : ℕ} (anti : Bool) (ω : TermFamily n r)
    (x : BitString n) : Bool :=
  if n / 2 + 2 * Nat.sqrt n < weight x then true
  else if weight x < n / 2 - 2 * Nat.sqrt n then false
  else
    let fired : Finset (Fin (2 ^ r)) := univ.filter fun k => ∀ j : Fin r, x (ω.terms k j) = true
    if h0 : #fired = 0 then false
    else if h1 : #fired = 1 then
      let k₀ := fired.min' (card_pos.1 (by omega))
      if anti then !x (ω.leaders k₀) else x (ω.leaders k₀)
    else true

/-- Terms of `T` whose `r` coordinates are all `true` on `x`. -/
private def firedTerms {n r : ℕ} (T : Fin (2 ^ r) → Fin r → Fin n) (x : BitString n) :
    Finset (Fin (2 ^ r)) :=
  univ.filter fun k => ∀ j : Fin r, x (T k j) = true

private theorem mem_firedTerms {n r : ℕ} {T : Fin (2 ^ r) → Fin r → Fin n}
    {x : BitString n} {k : Fin (2 ^ r)} :
    k ∈ firedTerms T x ↔ ∀ j : Fin r, x (T k j) = true := by
  simp [firedTerms]

/-- Common truncated unique-term middle-layer evaluator shared by `truncUniqueTermDNF` and
`hybridDNF`: outputs `true` above `n / 2 + 2√n`, `false` below `n / 2 - 2√n`, and inside the
middle band evaluates `leaf k₀` when `k₀` is the unique firing term in `firedTerms T x`. -/
private def truncMiddleDNF {n r : ℕ} (T : Fin (2 ^ r) → Fin r → Fin n)
    (leaf : Fin (2 ^ r) → Bool) (x : BitString n) : Bool :=
  if n / 2 + 2 * Nat.sqrt n < weight x then true
  else if weight x < n / 2 - 2 * Nat.sqrt n then false
  else
    let fired := firedTerms T x
    if h0 : #fired = 0 then false
    else if h1 : #fired = 1 then
      leaf (fired.min' (card_pos.1 (by omega)))
    else true

private theorem truncUniqueTermDNF_eq_truncMiddleDNF {n r : ℕ} (anti : Bool)
    (ω : TermFamily n r) (x : BitString n) :
    truncUniqueTermDNF anti ω x =
      truncMiddleDNF ω.terms
        (fun k₀ => if anti then !x (ω.leaders k₀) else x (ω.leaders k₀)) x :=
  rfl

private theorem truncMiddleDNF_congr {n r : ℕ} (T : Fin (2 ^ r) → Fin r → Fin n)
    {leaf₁ leaf₂ : Fin (2 ^ r) → Bool} (x : BitString n)
    (h : n / 2 - 2 * Nat.sqrt n ≤ weight x → weight x ≤ n / 2 + 2 * Nat.sqrt n →
      ∀ k₀, firedTerms T x = {k₀} → leaf₁ k₀ = leaf₂ k₀) :
    truncMiddleDNF T leaf₁ x = truncMiddleDNF T leaf₂ x :=
  ite_congr rfl (fun _ => rfl) fun h1 =>
    ite_congr rfl (fun _ => rfl) fun h2 =>
      dite_congr rfl (fun _ => rfl) fun _ =>
        dite_congr rfl (fun hcard1 =>
          h (by omega) (by omega) _ (Finset.eq_singleton_iff_unique_mem.2
            ⟨min'_mem _ _, fun j hj => Finset.card_le_one.1 hcard1.le j hj _ (min'_mem _ _)⟩))
          fun _ => rfl

private theorem truncMiddleDNF_eq_of_fired_singleton {n r : ℕ}
    (T : Fin (2 ^ r) → Fin r → Fin n) (leaf : Fin (2 ^ r) → Bool) (x : BitString n)
    (k₀ : Fin (2 ^ r)) (hlo : n / 2 - 2 * Nat.sqrt n ≤ weight x)
    (hhi : weight x ≤ n / 2 + 2 * Nat.sqrt n) (hfx : firedTerms T x = {k₀}) :
    truncMiddleDNF T leaf x = leaf k₀ := by
  have hcard : #(firedTerms T x) = 1 := by rw [hfx, card_singleton]
  dsimp only [truncMiddleDNF]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left hcard]
  simp [hfx]

/-- Every YES instance `truncUniqueTermDNF false ω` is monotone on `BitString n`. -/
theorem monotone_truncUniqueTermDNF_false {n r : ℕ} (ω : TermFamily n r) :
    Monotone (truncUniqueTermDNF false ω) := by
  intro x y hxy
  rw [Bool.le_iff_imp, truncUniqueTermDNF_eq_truncMiddleDNF, truncUniqueTermDNF_eq_truncMiddleDNF]
  have hw : weight x ≤ weight y := monotone_weight hxy
  have hsub : firedTerms ω.terms x ⊆ firedTerms ω.terms y := fun k hk =>
    mem_firedTerms.2 fun j => le_antisymm (Bool.le_true _) ((mem_firedTerms.1 hk) j ▸ hxy _)
  have hcard : #(firedTerms ω.terms x) ≤ #(firedTerms ω.terms y) := Finset.card_le_card hsub
  dsimp only [truncMiddleDNF]
  by_cases hy1 : n / 2 + 2 * Nat.sqrt n < weight y
  · simp [hy1]
  · by_cases hx2 : weight x < n / 2 - 2 * Nat.sqrt n
    · simp [show ¬ n / 2 + 2 * Nat.sqrt n < weight x by omega, hx2]
    · rw [ite_eq_right (by omega), ite_eq_right hx2, ite_eq_right hy1, ite_eq_right (by omega)]
      by_cases hx0 : #(firedTerms ω.terms x) = 0
      · simp [hx0]
      · have hy0 : #(firedTerms ω.terms y) ≠ 0 := by omega
        rw [dite_eq_right hx0, dite_eq_right hy0]
        by_cases hy1' : #(firedTerms ω.terms y) = 1
        · have hx1' : #(firedTerms ω.terms x) = 1 := by omega
          have heq : firedTerms ω.terms x = firedTerms ω.terms y :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          rw [dite_eq_left hx1', dite_eq_left hy1']
          simp only [Bool.false_eq_true, ↓reduceIte, heq]
          intro hx
          exact le_antisymm (Bool.le_true _) (hx ▸ hxy _)
        · simp [hy1']

/-! ### Helper 1: `TermFamily` finiteness, product expectations, and majority amplification -/

private def termFamilyEquiv (n r : ℕ) :
    TermFamily n r ≃ (Fin (2 ^ r) → Fin r → Fin n) × (Fin (2 ^ r) → Fin n) where
  toFun ω := (ω.terms, ω.leaders)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeTermFamily (n r : ℕ) : Fintype (TermFamily n r) :=
  Fintype.ofEquiv _ (termFamilyEquiv n r).symm

private instance instNonemptyTermFamily {n r : ℕ} [Nonempty (Fin n)] :
    Nonempty (TermFamily n r) :=
  ⟨⟨fun _ _ => Classical.arbitrary _, fun _ => Classical.arbitrary _⟩⟩

private theorem expect_termFamily {n r : ℕ} (f : TermFamily n r → ℝ) :
    (𝔼 ω : TermFamily n r, f ω) =
      𝔼 T : Fin (2 ^ r) → Fin r → Fin n, 𝔼 L : Fin (2 ^ r) → Fin n, f ⟨T, L⟩ := by
  rw [Fintype.expect_equiv (termFamilyEquiv n r) f (fun p => f ⟨p.1, p.2⟩) (fun _ => rfl),
    Fintype.expect_prod_type]

private theorem expect_forall_fin_bool {n r : ℕ} (hn : 0 < n) (P : Fin n → Prop)
    [DecidablePred P] :
    (𝔼 v : Fin r → Fin n, if ∀ j : Fin r, P (v j) then (1 : ℝ) else 0) =
      ((#{i : Fin n | P i} : ℝ) / n) ^ r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hind (v : Fin r → Fin n) :
      (if ∀ j : Fin r, P (v j) then (1 : ℝ) else 0) =
        ∏ j : Fin r, if P (v j) then (1 : ℝ) else 0 := by
    simp [Finset.prod_boole]
  simp_rw [hind]
  rw [← prod_expect (g := fun (_ : Fin r) (a : Fin n) => if P a then (1 : ℝ) else 0),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fin]

/-! ### Helper 2: Middle-layer bound and lower-band density -/

private theorem middle_choose_le_div_64 {n : ℕ} (hn : 2 ^ 62 ≤ n) :
    64 * n.choose (n / 2) ≤ 2 ^ n ∧ 64 * n.choose (n / 2 + 1) ≤ 2 ^ n := by
  have h4 : 4 ^ n = (2 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hmid : 64 * n.choose (n / 2) ≤ 2 ^ n :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp <| calc
      (64 * n.choose (n / 2)) ^ 2 = n.choose (n / 2) ^ 2 * 4096 := by ring
      _ ≤ n.choose (n / 2) ^ 2 * (n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (2 ^ n) ^ 2 := by simpa only [h4] using Cslib.choose_half_sq_mul_le n
  exact ⟨hmid, (Nat.mul_le_mul_left 64 (Nat.choose_le_middle (n / 2 + 1) n)).trans hmid⟩

private theorem card_bad_weight_le {n : ℕ} (hn : 2 ^ 62 ≤ n) :
    32 * #{x : BitString n |
      4 * (Nat.sqrt n : ℝ) ^ 2 ≤ ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2} ≤ 9 * 2 ^ n := by
  set t := Nat.sqrt n
  have ht : 2 ^ 31 ≤ t := Nat.le_sqrt.2 (by omega)
  have hn_lt : n < (t + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  have hvar : 𝔼 x : BitString n, ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 = (n : ℝ) := by
    simpa [sum_signVal_eq_card_sub_two_mul_weight] using
      expect_sq_sum_mul_signVal (fun _ : Fin n => (1 : ℝ))
  have hmarkov := Fintype.mul_dens_filter_le_expect
    (f := fun x : BitString n => ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2)
    (fun _ => sq_nonneg _) (4 * (t : ℝ) ^ 2)
  rw [hvar, Finset.nnratCast_dens, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    mul_div_assoc', div_le_iff₀ (by positivity)] at hmarkov
  have h9 : 32 * (n : ℝ) ≤ 9 * (4 * (t : ℝ) ^ 2) := by
    exact_mod_cast (by nlinarith only [ht, hn_lt] : 32 * n ≤ 9 * (4 * t ^ 2))
  have hmul : 4 * (t : ℝ) ^ 2 *
      (32 * (#{x : BitString n | 4 * (t : ℝ) ^ 2 ≤ ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2} : ℝ)) ≤
      4 * (t : ℝ) ^ 2 * (9 * (2 : ℝ) ^ n) := by
    calc 4 * (t : ℝ) ^ 2 *
          (32 * (#{x : BitString n | 4 * (t : ℝ) ^ 2 ≤ ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2} : ℝ))
        = 32 * (4 * (t : ℝ) ^ 2 *
            (#{x : BitString n | 4 * (t : ℝ) ^ 2 ≤ ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2} : ℝ)) := by
          ring
      _ ≤ 32 * ((n : ℝ) * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (by simpa [Nat.cast_pow, Nat.cast_ofNat] using hmarkov)
            (by norm_num)
      _ = (32 * (n : ℝ)) * (2 : ℝ) ^ n := by ring
      _ ≤ (9 * (4 * (t : ℝ) ^ 2)) * (2 : ℝ) ^ n := by gcongr
      _ = 4 * (t : ℝ) ^ 2 * (9 * (2 : ℝ) ^ n) := by ring
  exact_mod_cast le_of_mul_le_mul_left hmul (by positivity)

private theorem mid_subset_union_good {n : ℕ} :
    let t := Nat.sqrt n
    let Good : Finset (BitString n) :=
      univ.filter fun x => n / 2 - t ≤ weight x ∧ weight x ≤ n / 2 - 1
    let Mid : Finset (BitString n) :=
      univ.filter fun x => ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 < 4 * (t : ℝ) ^ 2
    Mid ⊆ Good ∪ Good.image (fun x i => !x i) ∪ weightLayer n (n / 2) ∪
      weightLayer n (n / 2 + 1) := by
  intro t Good Mid x hx
  have hsq : ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 < (2 * (t : ℝ)) ^ 2 := by
    linarith [(mem_filter.1 hx).2]
  have habs : |(n : ℝ) - 2 * (weight x : ℝ)| < 2 * (t : ℝ) := by
    have hpos : (0 : ℝ) ≤ 2 * (t : ℝ) := by positivity
    nlinarith only [hsq, hpos, sq_abs ((n : ℝ) - 2 * (weight x : ℝ)),
      abs_nonneg ((n : ℝ) - 2 * (weight x : ℝ))]
  have ⟨hlo, hhi⟩ := abs_lt.1 habs
  have hlo_nat : n < 2 * weight x + 2 * t := by cast_linarith
  have hhi_nat : 2 * weight x < n + 2 * t := by cast_linarith
  simp only [Good, weightLayer, mem_union, mem_filter, mem_univ, true_and, mem_image]
  by_cases hw1 : weight x ≤ n / 2 - 1
  · exact Or.inl (Or.inl (Or.inl ⟨by omega, hw1⟩))
  · by_cases hw2 : weight x = n / 2
    · exact Or.inl (Or.inr hw2)
    · by_cases hw3 : weight x = n / 2 + 1
      · exact Or.inr hw3
      · refine Or.inl (Or.inl (Or.inr ⟨fun i => !x i, ?_, funext fun i => Bool.not_not (x i)⟩))
        have hwnot : weight (fun i => !x i) = n - weight x := by
          simpa [Fintype.card_fin] using weight_not x
        omega

private theorem card_lower_band_ge {n : ℕ} (hn : 2 ^ 62 ≤ n) :
    5 * 2 ^ n ≤ 16 * #{x : BitString n | n / 2 - Nat.sqrt n ≤ weight x ∧ weight x ≤ n / 2 - 1} := by
  set t := Nat.sqrt n
  let Good : Finset (BitString n) :=
    univ.filter fun x => n / 2 - t ≤ weight x ∧ weight x ≤ n / 2 - 1
  let Mid : Finset (BitString n) :=
    univ.filter fun x => ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 < 4 * (t : ℝ) ^ 2
  let Bad : Finset (BitString n) :=
    univ.filter fun x => 4 * (t : ℝ) ^ 2 ≤ ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2
  have hpart : #Bad + #Mid = 2 ^ n := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
      (fun x => 4 * (t : ℝ) ^ 2 ≤ ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2)
    simp only [not_le] at h
    simpa [Bad, Mid, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  have hbad_frac : 32 * #Bad ≤ 9 * 2 ^ n := card_bad_weight_le hn
  have hcomp_card : #(Good.image (fun x i => !x i)) = #Good :=
    Finset.card_image_of_injective Good fun _ _ h => funext fun i => Bool.not_inj (congrFun h i)
  have hmid_le : #Mid ≤ 2 * #Good + n.choose (n / 2) + n.choose (n / 2 + 1) := by
    let GoodComp := Good.image (fun x i => !x i)
    calc #Mid ≤ #(Good ∪ GoodComp ∪ weightLayer n (n / 2) ∪ weightLayer n (n / 2 + 1)) :=
          Finset.card_le_card mid_subset_union_good
      _ ≤ #(Good ∪ GoodComp ∪ weightLayer n (n / 2)) + #(weightLayer n (n / 2 + 1)) :=
          Finset.card_union_le _ _
      _ ≤ #(Good ∪ GoodComp) + #(weightLayer n (n / 2)) + #(weightLayer n (n / 2 + 1)) :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ #Good + #GoodComp + #(weightLayer n (n / 2)) + #(weightLayer n (n / 2 + 1)) :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ = 2 * #Good + n.choose (n / 2) + n.choose (n / 2 + 1) := by
          rw [show #GoodComp = #Good from hcomp_card, card_weightLayer, card_weightLayer]
          ring
  obtain ⟨hc1, hc2⟩ := middle_choose_le_div_64 hn
  change 5 * 2 ^ n ≤ 16 * #Good
  omega

/-! ### Helper 3: Expected distance of `truncUniqueTermDNF true ω` from monotone -/

private def lowerBand (n : ℕ) : Finset (BitString n) :=
  univ.filter fun x => n / 2 - Nat.sqrt n ≤ weight x ∧ weight x ≤ n / 2 - 1

private def GoodMatchedPoint {n r : ℕ} (ω : TermFamily n r) (x : BitString n)
    (k₀ : Fin (2 ^ r)) : Prop :=
  x ∈ lowerBand n ∧ firedTerms ω.terms x = {k₀} ∧ x (ω.leaders k₀) = false ∧
    firedTerms ω.terms (update x (ω.leaders k₀) true) = {k₀}

private theorem goodMatchedPoint_pair_violated {n r : ℕ} (ω : TermFamily n r) (x : BitString n)
    (k₀ : Fin (2 ^ r)) (hk₀ : GoodMatchedPoint ω x k₀) :
    x < update x (ω.leaders k₀) true ∧
      truncUniqueTermDNF true ω x = true ∧
      truncUniqueTermDNF true ω (update x (ω.leaders k₀) true) = false := by
  obtain ⟨hxGood, hfx, hxfalse, hfy⟩ := hk₀
  obtain ⟨hlo, hhi⟩ := (mem_filter.1 hxGood).2
  have hlt : x < update x (ω.leaders k₀) true :=
    lt_of_le_of_ne (fun i => by by_cases hi : i = ω.leaders k₀ <;> simp [hi])
      (fun heq => by simpa [hxfalse] using congrFun heq (ω.leaders k₀))
  have hwy : weight (update x (ω.leaders k₀) true) = weight x + 1 := weight_update_true hxfalse
  have hn_pos : 0 < n := Nat.zero_lt_of_lt (ω.leaders k₀).isLt
  have hsqrt_pos : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  refine ⟨hlt, ?_, ?_⟩
  · rw [truncUniqueTermDNF_eq_truncMiddleDNF,
      truncMiddleDNF_eq_of_fired_singleton _ _ _ _ (by omega) (by omega) hfx]
    simp [hxfalse]
  · rw [truncUniqueTermDNF_eq_truncMiddleDNF,
      truncMiddleDNF_eq_of_fired_singleton _ _ _ _ (by omega) (by omega) hfy]
    simp

open scoped Classical in
private theorem card_matched_le_distMonotone {n r : ℕ} (ω : TermFamily n r) :
    #((lowerBand n).filter fun x => ∃ k₀ : Fin (2 ^ r), GoodMatchedPoint ω x k₀) ≤
      distMonotone (truncUniqueTermDNF true ω) := by
  let matchedX : Finset (BitString n) :=
    (lowerBand n).filter fun x => ∃ k₀ : Fin (2 ^ r), GoodMatchedPoint ω x k₀
  let partner : BitString n → BitString n := fun x =>
    if h : ∃ k₀, GoodMatchedPoint ω x k₀ then update x (ω.leaders (Classical.choose h)) true else x
  let M : Finset (BitString n × BitString n) := matchedX.image fun x => (x, partner x)
  have hM_card : #M = #matchedX :=
    Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  have hM_valid : PosetMonotonicity.IsViolatedMatching (truncUniqueTermDNF true ω) M := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      have hex : ∃ k₀, GoodMatchedPoint ω x k₀ := (mem_filter.1 hx).2
      rw [show partner x = update x (ω.leaders (Classical.choose hex)) true from dite_eq_left hex]
      exact goodMatchedPoint_pair_violated ω x _ (Classical.choose_spec hex)
    · rintro _ hp _ hq h
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.1 (mem_coe.1 hp)
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.1 (mem_coe.1 hq)
      cases h
      rfl
    · rintro _ hp _ hq h
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 (mem_coe.1 hp)
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 (mem_coe.1 hq)
      have hex₁ : ∃ k₀, GoodMatchedPoint ω x₁ k₀ := (mem_filter.1 hx₁).2
      have hex₂ : ∃ k₀, GoodMatchedPoint ω x₂ k₀ := (mem_filter.1 hx₂).2
      have hk₁ := Classical.choose_spec hex₁
      have hk₂ := Classical.choose_spec hex₂
      dsimp only [partner] at h
      rw [dite_eq_left hex₁, dite_eq_left hex₂] at h
      have hkeq : Classical.choose hex₁ = Classical.choose hex₂ :=
        Finset.singleton_injective (by rw [← hk₁.2.2.2, h, hk₂.2.2.2])
      have hx12 : x₁ = x₂ := funext fun i => by
        by_cases hi : i = ω.leaders (Classical.choose hex₂)
        · rw [hi, ← hkeq, hk₁.2.2.1, hkeq, hk₂.2.2.1]
        · simpa [hkeq, hi] using congrFun h i
      subst hx12
      rfl
  simpa [PosetMonotonicity.distMonotonePoset_eq_distMonotone, hM_card] using
    hM_valid.card_le_distMonotonePoset.2

private theorem goodMatchedPoint_iff {n r : ℕ} (T : Fin (2 ^ r) → Fin r → Fin n)
    (L : Fin (2 ^ r) → Fin n) (x : BitString n) (k₀ : Fin (2 ^ r))
    (hxGood : x ∈ lowerBand n) (hL : x (L k₀) = false) :
    GoodMatchedPoint ⟨T, L⟩ x k₀ ↔
      (∀ j : Fin r, x (T k₀ j) = true) ∧
      (∀ k : Fin (2 ^ r), k ≠ k₀ → ¬ ∀ j : Fin r, update x (L k₀) true (T k j) = true) := by
  let y := update x (L k₀) true
  have hxy : ∀ i, x i = true → y i = true := fun i hi => by
    by_cases h : i = L k₀ <;> simp [y, h, hi]
  constructor
  · rintro ⟨_, hfx, _, hfy⟩
    refine ⟨mem_firedTerms.1 (hfx ▸ mem_singleton_self k₀), fun k hkne hky => ?_⟩
    exact hkne (mem_singleton.1 (hfy ▸ mem_firedTerms.2 hky))
  · rintro ⟨h1, h2⟩
    refine ⟨hxGood, ?_, hL, ?_⟩
    · ext k
      simp only [mem_firedTerms, mem_singleton]
      exact ⟨fun hk => by_contra fun hne => h2 k hne fun j => hxy _ (hk j), fun hk => hk ▸ h1⟩
    · ext k
      simp only [mem_firedTerms, mem_singleton]
      exact ⟨fun hk => by_contra fun hne => h2 k hne hk, fun hk j => hxy _ (hk ▸ h1 j)⟩

open scoped Classical in
private theorem goodMatchedPoint_indicator_eq_prod {n r : ℕ}
    (T : Fin (2 ^ r) → Fin r → Fin n) (L : Fin (2 ^ r) → Fin n)
    (x : BitString n) (hxGood : x ∈ lowerBand n) (k₀ : Fin (2 ^ r)) (hL : x (L k₀) = false) :
    (if GoodMatchedPoint ⟨T, L⟩ x k₀ then (1 : ℝ) else 0) =
      ∏ k : Fin (2 ^ r),
        if k = k₀ then (if ∀ j : Fin r, x (T k j) = true then (1 : ℝ) else 0)
        else (if ¬ ∀ j : Fin r, update x (L k₀) true (T k j) = true then (1 : ℝ) else 0) := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ k₀), ite_eq_left rfl,
    Finset.prod_congr rfl fun k hk => ite_eq_right (Finset.mem_erase.1 hk).1, Finset.prod_boole]
  have hiff : GoodMatchedPoint ⟨T, L⟩ x k₀ ↔
      (∀ j : Fin r, x (T k₀ j) = true) ∧
        ∀ k ∈ (univ : Finset (Fin (2 ^ r))).erase k₀,
          ¬ ∀ j : Fin r, update x (L k₀) true (T k j) = true := by
    rw [goodMatchedPoint_iff T L x k₀ hxGood hL]
    simp only [Finset.mem_erase, mem_univ, and_true]
  by_cases h1 : ∀ j : Fin r, x (T k₀ j) = true
  · by_cases h2 : ∀ k ∈ (univ : Finset (Fin (2 ^ r))).erase k₀,
        ¬ ∀ j : Fin r, update x (L k₀) true (T k j) = true
    · rw [ite_eq_left (hiff.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
    · rw [ite_eq_right (fun h => h2 (hiff.1 h).2), ite_eq_left h1, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h => h1 (hiff.1 h).1), ite_eq_right h1, zero_mul]

open scoped Classical in
private theorem expect_goodMatchedPoint_given_leader {n r : ℕ} (hn_pos : 0 < n)
    (x : BitString n) (hxGood : x ∈ lowerBand n) (k₀ : Fin (2 ^ r))
    (L : Fin (2 ^ r) → Fin n) (hL : x (L k₀) = false) :
    (𝔼 T : Fin (2 ^ r) → Fin r → Fin n,
      if GoodMatchedPoint ⟨T, L⟩ x k₀ then (1 : ℝ) else 0) =
      ((weight x : ℝ) / n) ^ r * (1 - ((weight x + 1 : ℝ) / n) ^ r) ^ (2 ^ r - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let y := update x (L k₀) true
  have hwy : (#{i : Fin n | y i = true} : ℝ) = (weight x : ℝ) + 1 := by
    change (weight y : ℝ) = (weight x : ℝ) + 1
    exact_mod_cast weight_update_true hL
  simp_rw [goodMatchedPoint_indicator_eq_prod _ L x hxGood k₀ hL]
  rw [← prod_expect (g := fun (k : Fin (2 ^ r)) (v : Fin r → Fin n) =>
      if k = k₀ then (if ∀ j : Fin r, x (v j) = true then (1 : ℝ) else 0)
      else (if ¬ ∀ j : Fin r, y (v j) = true then (1 : ℝ) else 0)),
    ← Finset.mul_prod_erase _ _ (mem_univ k₀)]
  have hterm_k0 :
      (𝔼 v : Fin r → Fin n, if ∀ j : Fin r, x (v j) = true then (1 : ℝ) else 0) =
        ((weight x : ℝ) / n) ^ r := by
    simpa [weight] using expect_forall_fin_bool (r := r) hn_pos (fun i => x i = true)
  have hterm_other :
      (𝔼 v : Fin r → Fin n, if ¬ ∀ j : Fin r, y (v j) = true then (1 : ℝ) else 0) =
        1 - ((weight x + 1 : ℝ) / n) ^ r := by
    have hcomp (v : Fin r → Fin n) :
        (if ¬ ∀ j : Fin r, y (v j) = true then (1 : ℝ) else 0) =
          1 - (if ∀ j : Fin r, y (v j) = true then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    simp_rw [hcomp]
    rw [Finset.expect_sub_distrib, Fintype.expect_const,
      expect_forall_fin_bool (r := r) hn_pos (fun i => y i = true), hwy]
  simp only [↓reduceIte, hterm_k0]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ => 1 - ((weight x + 1 : ℝ) / n) ^ r) fun k hk => by
        simp only [(Finset.mem_erase.1 hk).1, ↓reduceIte, hterm_other],
    Finset.prod_const, Finset.card_erase_of_mem (mem_univ k₀), Finset.card_univ, Fintype.card_fin]

open scoped Classical in
private theorem expect_goodMatchedPoint_eq {n r : ℕ} (hn_pos : 0 < n) (x : BitString n)
    (hxGood : x ∈ lowerBand n) (k₀ : Fin (2 ^ r)) :
    (𝔼 ω : TermFamily n r, if GoodMatchedPoint ω x k₀ then (1 : ℝ) else 0) =
      ((weight x : ℝ) / n) ^ r * ((n - weight x : ℝ) / n) *
        (1 - ((weight x + 1 : ℝ) / n) ^ r) ^ (2 ^ r - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  rw [expect_termFamily, Finset.expect_comm]
  have hterm_for_L (L : Fin (2 ^ r) → Fin n) :
      (𝔼 T : Fin (2 ^ r) → Fin r → Fin n, if GoodMatchedPoint ⟨T, L⟩ x k₀ then (1 : ℝ) else 0) =
        (if x (L k₀) = false then (1 : ℝ) else 0) *
          (((weight x : ℝ) / n) ^ r * (1 - ((weight x + 1 : ℝ) / n) ^ r) ^ (2 ^ r - 1)) := by
    by_cases hL : x (L k₀) = false
    · rw [ite_eq_left hL, one_mul]
      exact expect_goodMatchedPoint_given_leader hn_pos x hxGood k₀ L hL
    · rw [ite_eq_right hL, zero_mul]
      exact Finset.expect_eq_zero fun T _ => ite_eq_right fun h => hL h.2.2.1
  simp_rw [hterm_for_L]
  rw [← Finset.expect_mul,
    Finset.expect_pi_eval k₀ (fun a : Fin n => if x a = false then (1 : ℝ) else 0),
    Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fin]
  have hfalse : #{i : Fin n | x i = false} = n - weight x := by
    simpa [Fintype.card_fin] using card_filter_eq_false_eq_card_sub_weight x
  rw [hfalse, Nat.cast_sub (weight_le_length x)]
  ring

private theorem lower_band_term_prob_ge {n : ℕ} (hn : 2 ^ 62 ≤ n) (x : BitString n)
    (hxGood : x ∈ lowerBand n) :
    (11 / 16 : ℝ) ≤ (2 * (weight x : ℝ) / n) ^ (Nat.sqrt n / 8) := by
  set t := Nat.sqrt n
  set r := t / 8
  have ht : 2 ^ 31 ≤ t := Nat.le_sqrt.2 (by omega)
  have ht2 : t ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hlo, _⟩ := (mem_filter.1 hxGood).2
  have h2w : (1 : ℝ) - (2 * (t : ℝ) + 1) / n ≤ 2 * (weight x : ℝ) / n := by
    rw [sub_div' hn_rpos.ne', div_le_div_iff_of_pos_right hn_rpos]
    have hnat : n ≤ 2 * weight x + (2 * t + 1) := by omega
    cast_linarith
  have hle1 : (2 * (t : ℝ) + 1) / n ≤ 1 := by
    rw [div_le_one hn_rpos]
    exact_mod_cast (by nlinarith only [ht, ht2] : 2 * t + 1 ≤ n)
  have hbern := one_add_mul_le_pow (a := -((2 * (t : ℝ) + 1) / n)) (by linarith) r
  have hdiv : (r : ℝ) * ((2 * (t : ℝ) + 1) / n) ≤ 5 / 16 := by
    rw [mul_div_assoc', div_le_iff₀ hn_rpos]
    have hr8 : 8 * r ≤ t := by omega
    have hnat : 16 * r * (2 * t + 1) ≤ 5 * n := by nlinarith only [ht, ht2, hr8]
    cast_linarith
  calc (11 / 16 : ℝ) ≤ 1 + (r : ℝ) * -((2 * (t : ℝ) + 1) / n) := by linarith
    _ ≤ (1 + -((2 * (t : ℝ) + 1) / n)) ^ r := hbern
    _ = (1 - (2 * (t : ℝ) + 1) / n) ^ r := by ring
    _ ≤ (2 * (weight x : ℝ) / n) ^ r := pow_le_pow_left₀ (by linarith) h2w r

private theorem lower_band_other_terms_avoid_ge {n : ℕ} (hn : 2 ^ 62 ≤ n) (x : BitString n)
    (hxGood : x ∈ lowerBand n) :
    let r := Nat.sqrt n / 8
    (1 / 4 : ℝ) ≤ (1 - ((weight x + 1 : ℝ) / n) ^ r) ^ (2 ^ r - 1) := by
  dsimp only
  set t := Nat.sqrt n
  set r := t / 8
  have ht : 2 ^ 31 ≤ t := Nat.le_sqrt.2 (by omega)
  have hr_pos : 1 ≤ r := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨_, hhi⟩ := (mem_filter.1 hxGood).2
  set v := ((weight x + 1 : ℝ) / n) ^ r
  have hv_nn : 0 ≤ v := by positivity
  have hv_le : v ≤ 1 / (2 : ℝ) ^ r := by
    have hhalf : (weight x + 1 : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_rpos (by norm_num)]
      have hnat : 2 * (weight x + 1) ≤ n := by omega
      cast_linarith
    simpa only [one_div_pow] using pow_le_pow_left₀ (by positivity) hhalf r
  have hv1 : v ≤ 1 := hv_le.trans ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num)))
  have h2eq : 2 ^ r = 2 ^ (r - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hr_pos]
  have hhalf_block : (1 / 2 : ℝ) ≤ (1 - v) ^ (2 ^ (r - 1)) := by
    have hbern := one_add_mul_le_pow (a := -v) (by linarith) (2 ^ (r - 1))
    have hmv : ((2 ^ (r - 1) : ℕ) : ℝ) * v ≤ 1 / 2 := by
      have h2r : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 1) * 2 := by exact_mod_cast h2eq
      push_cast
      calc (2 : ℝ) ^ (r - 1) * v ≤ (2 : ℝ) ^ (r - 1) * (1 / (2 : ℝ) ^ r) := by gcongr
        _ = 1 / 2 := by
            rw [h2r, mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]
            ring
    have h1 : (1 / 2 : ℝ) ≤ 1 + ((2 ^ (r - 1) : ℕ) : ℝ) * (-v) := by linarith
    simpa [sub_eq_add_neg] using h1.trans hbern
  calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    _ ≤ ((1 - v) ^ (2 ^ (r - 1))) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf_block 2
    _ = (1 - v) ^ (2 ^ r) := by rw [← pow_mul, h2eq]
    _ ≤ (1 - v) ^ (2 ^ r - 1) := pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ 1)

private theorem lower_band_factor_ge {n : ℕ} (hn : 2 ^ 62 ≤ n) (x : BitString n)
    (hxGood : x ∈ lowerBand n) :
    let r := Nat.sqrt n / 8
    (11 / 128 : ℝ) ≤
      (2 : ℝ) ^ r * (((weight x : ℝ) / n) ^ r * ((n - weight x : ℝ) / n) *
        (1 - ((weight x + 1 : ℝ) / n) ^ r) ^ (2 ^ r - 1)) := by
  dsimp only
  set r := Nat.sqrt n / 8
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨_, hhi⟩ := (mem_filter.1 hxGood).2
  have hfac1 := lower_band_term_prob_ge hn x hxGood
  have hfac2 : (1 / 2 : ℝ) ≤ (n - weight x : ℝ) / n := by
    rw [div_le_div_iff₀ (by norm_num) hn_rpos]
    have hnat : 2 * weight x ≤ n := by omega
    cast_linarith
  have hfac3 := lower_band_other_terms_avoid_ge hn x hxGood
  have hmul_eq :
      (2 : ℝ) ^ r * (((weight x : ℝ) / n) ^ r * ((n - weight x : ℝ) / n) *
        (1 - ((weight x + 1 : ℝ) / n) ^ r) ^ (2 ^ r - 1)) =
      (2 * (weight x : ℝ) / n) ^ r * ((n - weight x : ℝ) / n) *
        (1 - ((weight x + 1 : ℝ) / n) ^ r) ^ (2 ^ r - 1) := by
    rw [mul_div_assoc, mul_pow]
    ring
  rw [hmul_eq]
  calc (11 / 128 : ℝ) = (11 / 16) * (1 / 2) * (1 / 4) := by norm_num
    _ ≤ _ := by gcongr

open scoped Classical in
private theorem expect_relDistMonotone_ge {n : ℕ} (hn : 2 ^ 62 ≤ n) :
    let r := Nat.sqrt n / 8
    (55 / 2048 : ℝ) ≤ 𝔼 ω : TermFamily n r, relDistMonotone (truncUniqueTermDNF true ω) := by
  dsimp only
  set r := Nat.sqrt n / 8
  have hn_pos : 0 < n := by omega
  let matchedX (ω : TermFamily n r) : Finset (BitString n) :=
    (lowerBand n).filter fun x => ∃ k₀ : Fin (2 ^ r), GoodMatchedPoint ω x k₀
  have hpoint_prob : ∀ x ∈ lowerBand n,
      (11 / 128 : ℝ) ≤ 𝔼 ω : TermFamily n r, if x ∈ matchedX ω then (1 : ℝ) else 0 := by
    intro x hxGood
    have hdisj (ω : TermFamily n r) :
        (if x ∈ matchedX ω then (1 : ℝ) else 0) =
          ∑ k₀ : Fin (2 ^ r), if GoodMatchedPoint ω x k₀ then (1 : ℝ) else 0 := by
      split_ifs with hmem
      · obtain ⟨k₀, hk₀⟩ := (mem_filter.1 hmem).2
        rw [Finset.sum_eq_single k₀
          (fun k _ hk_ne => ite_eq_right fun hk =>
            hk_ne (Finset.singleton_injective (hk.2.1.symm.trans hk₀.2.1)))
          (fun h => absurd (mem_univ k₀) h), ite_eq_left hk₀]
      · exact (Finset.sum_eq_zero fun k₀ _ =>
          ite_eq_right fun hk₀ => hmem (mem_filter.2 ⟨hxGood, k₀, hk₀⟩)).symm
    simp_rw [hdisj]
    rw [Finset.expect_sum_comm]
    simp_rw [expect_goodMatchedPoint_eq hn_pos x hxGood]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    exact lower_band_factor_ge hn x hxGood
  have hcard_eq (ω : TermFamily n r) :
      (#(matchedX ω) : ℝ) = ∑ x ∈ lowerBand n, if x ∈ matchedX ω then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (filter_subset _ _)]
  have hgood_div : (5 / 16 : ℝ) ≤ (#(lowerBand n) : ℝ) / (2 : ℝ) ^ n := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : (5 * (2 : ℝ) ^ n) ≤ 16 * (#(lowerBand n) : ℝ) := by
      exact_mod_cast card_lower_band_ge hn
    linarith
  calc (55 / 2048 : ℝ) = (5 / 16 : ℝ) * (11 / 128 : ℝ) := by norm_num
    _ ≤ ((#(lowerBand n) : ℝ) / (2 : ℝ) ^ n) * (11 / 128 : ℝ) := by gcongr
    _ = ∑ _x ∈ lowerBand n, ((11 / 128 : ℝ) / (2 : ℝ) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ x ∈ lowerBand n, 𝔼 ω : TermFamily n r,
          (if x ∈ matchedX ω then (1 : ℝ) else 0) / (2 : ℝ) ^ n :=
        Finset.sum_le_sum fun x hx => by
          rw [← Finset.expect_div]
          exact div_le_div_of_nonneg_right (hpoint_prob x hx) (by positivity)
    _ = 𝔼 ω : TermFamily n r, (#(matchedX ω) : ℝ) / (2 : ℝ) ^ n := by
        rw [← Finset.expect_sum_comm]
        simp_rw [hcard_eq, Finset.sum_div]
    _ ≤ 𝔼 ω : TermFamily n r, relDistMonotone (truncUniqueTermDNF true ω) :=
        Finset.expect_le_expect fun ω _ => by
          rw [relDistMonotone_eq, Fintype.card_fin]
          exact div_le_div_of_nonneg_right (by exact_mod_cast card_matched_le_distMonotone ω)
            (by positivity)

private theorem density_far_truncUniqueTermDNF_true {n : ℕ} (hn : 2 ^ 62 ≤ n) :
    let r := Nat.sqrt n / 8
    (1 / 47 : ℝ) ≤
      𝔼 ω : TermFamily n r,
        if (1 / 192 : ℝ) ≤ relDistMonotone (truncUniqueTermDNF true ω) then 1 else 0 := by
  classical
  dsimp only
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set r := Nat.sqrt n / 8
  have hrev :
      𝔼 ω : TermFamily n r, relDistMonotone (truncUniqueTermDNF true ω) ≤
        (1 / 192 : ℝ) +
          𝔼 ω : TermFamily n r,
            if (1 / 192 : ℝ) ≤ relDistMonotone (truncUniqueTermDNF true ω) then 1 else 0 := by
    have hstep :
        𝔼 ω : TermFamily n r, relDistMonotone (truncUniqueTermDNF true ω) ≤
          𝔼 ω : TermFamily n r,
            ((1 / 192 : ℝ) +
              if (1 / 192 : ℝ) ≤ relDistMonotone (truncUniqueTermDNF true ω) then 1 else 0) :=
      Finset.expect_le_expect fun ω _ => by
        split_ifs with hfar <;> linarith [relDistMonotone_le_one (truncUniqueTermDNF true ω)]
    rwa [Finset.expect_add_distrib, Fintype.expect_const] at hstep
  linarith [expect_relDistMonotone_ge hn]

/-! ### Helper 4: TV indistinguishability on any query set `S` of size `≤ q'` -/

/-- Hybrid DNF agreeing with `anti = false` on terms in `s` and `anti = true` on terms off `s`. -/
private def hybridDNF {n r : ℕ} (T : Fin (2 ^ r) → Fin r → Fin n) (s : Finset (Fin (2 ^ r)))
    (L : Fin (2 ^ r) → Fin n) (x : BitString n) : Bool :=
  truncMiddleDNF T (fun k₀ => if k₀ ∈ s then x (L k₀) else !x (L k₀)) x

private theorem indicator_exists_le_sum {ι : Type*} (s : Finset ι) (P : ι → Prop)
    [DecidablePred P] [Decidable (∃ i ∈ s, P i)] :
    (if ∃ i ∈ s, P i then (1 : ℝ) else 0) ≤ ∑ i ∈ s, if P i then (1 : ℝ) else 0 := by
  split_ifs with h
  · obtain ⟨i, hi, hPi⟩ := h
    exact (ite_eq_left hPi).symm.trans_le
      (Finset.single_le_sum (f := fun i => if P i then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hi)
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

open scoped Classical in
private theorem pair_collision_prob_le_pow {n r : ℕ} (hn_pos : 0 < n) (x y : BitString n) :
    (𝔼 T : Fin (2 ^ r) → Fin r → Fin n,
      if ∃ k : Fin (2 ^ r), (∀ j : Fin r, x (T k j) = true) ∧ (∀ j : Fin r, y (T k j) = true)
      then (1 : ℝ) else 0) ≤
      (2 * (#{i : Fin n | x i = true ∧ y i = true} : ℝ) / n) ^ r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hexp_k (k : Fin (2 ^ r)) :
      (𝔼 T : Fin (2 ^ r) → Fin r → Fin n,
        if (∀ j : Fin r, x (T k j) = true) ∧ (∀ j : Fin r, y (T k j) = true)
        then (1 : ℝ) else 0) =
      ((#{i : Fin n | x i = true ∧ y i = true} : ℝ) / n) ^ r := by
    rw [Finset.expect_pi_eval k (fun v : Fin r → Fin n =>
      if (∀ j : Fin r, x (v j) = true) ∧ (∀ j : Fin r, y (v j) = true) then (1 : ℝ) else 0)]
    simpa only [forall_and] using
      expect_forall_fin_bool (r := r) hn_pos (fun i => x i = true ∧ y i = true)
  calc _ ≤ 𝔼 T : Fin (2 ^ r) → Fin r → Fin n, ∑ k : Fin (2 ^ r),
          if (∀ j : Fin r, x (T k j) = true) ∧ (∀ j : Fin r, y (T k j) = true)
          then (1 : ℝ) else 0 := Finset.expect_le_expect fun T _ => by
            simpa only [mem_univ, true_and] using
              indicator_exists_le_sum (univ : Finset (Fin (2 ^ r)))
                fun k => (∀ j : Fin r, x (T k j) = true) ∧ (∀ j : Fin r, y (T k j) = true)
    _ = ∑ k : Fin (2 ^ r), 𝔼 T : Fin (2 ^ r) → Fin r → Fin n,
          if (∀ j : Fin r, x (T k j) = true) ∧ (∀ j : Fin r, y (T k j) = true)
          then (1 : ℝ) else 0 := by rw [Finset.expect_sum_comm]
    _ = (2 * (#{i : Fin n | x i = true ∧ y i = true} : ℝ) / n) ^ r := by
        simp_rw [hexp_k]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc, mul_pow]

private theorem far_pair_common_true_le {n q' : ℕ} (hn : 2 ^ 62 ≤ n) (hq' : 1 ≤ q')
    (hscale : 2 ^ 17 * q' ^ 2 ≤ Nat.sqrt n) (x y : BitString n)
    (hwx : weight x ≤ n / 2 + 2 * Nat.sqrt n) (hwy : weight y ≤ n / 2 + 2 * Nat.sqrt n)
    (hfar : 1 / (512 * (q' : ℝ)) * (n : ℝ) < (hammingDist x y : ℝ)) :
    2 * (#{i : Fin n | x i = true ∧ y i = true} : ℝ) / n ≤ 1 - (1 / (512 * (q' : ℝ))) / 2 := by
  set t := Nat.sqrt n
  set θ : ℝ := 1 / (512 * (q' : ℝ))
  have ht2 : t ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hand_eq : 2 * #{i : Fin n | x i = true ∧ y i = true} + hammingDist x y =
      weight x + weight y := by
    simp only [weight, hammingDist, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> decide
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_w : weight x + weight y ≤ n + 4 * t := by omega
  have h4t : 4 * (t : ℝ) ≤ (θ / 2) * (n : ℝ) := by
    have hq_le : 4096 * q' ≤ t := by nlinarith only [hq', hscale]
    have hnat : 8 * 512 * q' * t ≤ n := by nlinarith only [hq_le, ht2]
    have hqpos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
    dsimp only [θ]
    rw [div_div, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    cast_linarith
  rw [div_le_iff₀ hn_rpos]
  cast_linarith

open scoped Classical in
private theorem single_far_pair_collision_le {n q' : ℕ} (hn : 2 ^ 62 ≤ n) (hq' : 1 ≤ q')
    (hscale : 2 ^ 17 * q' ^ 2 ≤ Nat.sqrt n) (x y : BitString n)
    (hwx : weight x ≤ n / 2 + 2 * Nat.sqrt n) (hwy : weight y ≤ n / 2 + 2 * Nat.sqrt n)
    (hfar : 1 / (512 * (q' : ℝ)) * (n : ℝ) < (hammingDist x y : ℝ)) :
    let r := Nat.sqrt n / 8
    (𝔼 T : Fin (2 ^ r) → Fin r → Fin n,
      if ∃ k : Fin (2 ^ r), (∀ j : Fin r, x (T k j) = true) ∧ (∀ j : Fin r, y (T k j) = true)
      then (1 : ℝ) else 0) ≤
      1 / (256 * (q' : ℝ) ^ 4) := by
  dsimp only
  set t := Nat.sqrt n
  set r := t / 8
  set θ : ℝ := 1 / (512 * (q' : ℝ))
  have hn_pos : 0 < n := by omega
  have hbase_le : 2 * (#{i : Fin n | x i = true ∧ y i = true} : ℝ) / n ≤ 1 - θ / 2 :=
    far_pair_common_true_le hn hq' hscale x y hwx hwy hfar
  set B := r / 4
  have hqpos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hθ2_le1 : θ / 2 ≤ 1 := by
    dsimp only [θ]
    rw [div_div, div_le_one (by positivity)]
    cast_linarith
  have hblock : (1 - θ / 2) ^ B ≤ 1 / (4 * (q' : ℝ)) := by
    refine (Real.one_sub_pow_le_one_div_one_add_mul (by positivity) hθ2_le1 B).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hB_ge : 4096 * q' ^ 2 ≤ B := by
      have : 32 * (4096 * q' ^ 2) ≤ t := by nlinarith only [hscale]
      omega
    have hBθ : 4 * (q' : ℝ) ≤ (B : ℝ) * (θ / 2) := by
      dsimp only [θ]
      rw [div_div, mul_one_div, le_div_iff₀ (by positivity)]
      have hmul : 4 * q' * (512 * q' * 2) ≤ B := by
        calc 4 * q' * (512 * q' * 2) = 4096 * q' ^ 2 := by ring
          _ ≤ B := hB_ge
      cast_linarith
    linarith
  have hθ_pos : (0 : ℝ) < θ := by positivity
  calc _ ≤ (2 * (#{i : Fin n | x i = true ∧ y i = true} : ℝ) / n) ^ r :=
        pair_collision_prob_le_pow hn_pos x y
    _ ≤ (1 - θ / 2) ^ r := pow_le_pow_left₀ (by positivity) hbase_le r
    _ ≤ (1 - θ / 2) ^ (4 * B) := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    _ = ((1 - θ / 2) ^ B) ^ 4 := by rw [← pow_mul, mul_comm]
    _ ≤ (1 / (4 * (q' : ℝ))) ^ 4 := pow_le_pow_left₀ (by positivity) hblock 4
    _ = 1 / (256 * (q' : ℝ) ^ 4) := by ring

private def middleBandQueries {n : ℕ} (S : Finset (BitString n)) : Finset (BitString n) :=
  S.filter fun x => n / 2 - 2 * Nat.sqrt n ≤ weight x ∧ weight x ≤ n / 2 + 2 * Nat.sqrt n

private def HasFarCollision {n : ℕ} (q' : ℕ) (S : Finset (BitString n))
    (T : Fin (2 ^ (Nat.sqrt n / 8)) → Fin (Nat.sqrt n / 8) → Fin n) : Prop :=
  ∃ x ∈ middleBandQueries S, ∃ y ∈ middleBandQueries S,
    1 / (512 * (q' : ℝ)) * (n : ℝ) < (hammingDist x y : ℝ) ∧
    ∃ k : Fin (2 ^ (Nat.sqrt n / 8)),
      (∀ j, x (T k j) = true) ∧ (∀ j, y (T k j) = true)

open scoped Classical in
/-- Step 4a: Far-pair collision probability bound (`≤ 1 / 256`) via 4-block Bernoulli. -/
private theorem far_collision_prob_le {n q' : ℕ} (hn : 2 ^ 62 ≤ n) (hq' : 1 ≤ q')
    (hscale : 2 ^ 17 * q' ^ 2 ≤ Nat.sqrt n) (S : Finset (BitString n)) (hS : #S ≤ q') :
    let r := Nat.sqrt n / 8
    (𝔼 T : Fin (2 ^ r) → Fin r → Fin n,
      if HasFarCollision q' S T then (1 : ℝ) else 0) ≤ 1 / 256 := by
  dsimp only
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let r := Nat.sqrt n / 8
  let FarPairs : Finset (BitString n × BitString n) :=
    (middleBandQueries S ×ˢ middleBandQueries S).filter fun p =>
      1 / (512 * (q' : ℝ)) * (n : ℝ) < (hammingDist p.1 p.2 : ℝ)
  have hcard_far : (#FarPairs : ℝ) ≤ (q' : ℝ) ^ 2 := by
    have h2 : #(middleBandQueries S) ≤ q' := (Finset.card_filter_le _ _).trans hS
    have h3 : #FarPairs ≤ q' ^ 2 := by
      rw [sq]
      exact ((Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)).trans
        (Nat.mul_le_mul h2 h2)
    exact_mod_cast h3
  have hhas_iff (T : Fin (2 ^ r) → Fin r → Fin n) :
      HasFarCollision q' S T ↔
        ∃ p ∈ FarPairs, ∃ k : Fin (2 ^ r),
          (∀ j : Fin r, p.1 (T k j) = true) ∧ (∀ j : Fin r, p.2 (T k j) = true) :=
    ⟨fun ⟨x, hx, y, hy, hfar, hk⟩ =>
       ⟨(x, y), mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hfar⟩, hk⟩,
     fun ⟨⟨x, y⟩, hp, hk⟩ =>
       let ⟨hprod, hfar⟩ := mem_filter.1 hp
       let ⟨hx, hy⟩ := Finset.mem_product.1 hprod
       ⟨x, hx, y, hy, hfar, hk⟩⟩
  calc _ ≤ 𝔼 T : Fin (2 ^ r) → Fin r → Fin n, ∑ p ∈ FarPairs,
          if ∃ k : Fin (2 ^ r),
            (∀ j : Fin r, p.1 (T k j) = true) ∧ (∀ j : Fin r, p.2 (T k j) = true)
          then (1 : ℝ) else 0 := Finset.expect_le_expect fun T _ => by
            simpa only [hhas_iff T] using indicator_exists_le_sum FarPairs fun p =>
              ∃ k : Fin (2 ^ r),
                (∀ j : Fin r, p.1 (T k j) = true) ∧ (∀ j : Fin r, p.2 (T k j) = true)
    _ = ∑ p ∈ FarPairs, 𝔼 T : Fin (2 ^ r) → Fin r → Fin n,
          if ∃ k : Fin (2 ^ r),
            (∀ j : Fin r, p.1 (T k j) = true) ∧ (∀ j : Fin r, p.2 (T k j) = true)
          then (1 : ℝ) else 0 := by rw [Finset.expect_sum_comm]
    _ ≤ ∑ _p ∈ FarPairs, (1 / (256 * (q' : ℝ) ^ 4)) := Finset.sum_le_sum fun p hp => by
          obtain ⟨hprod, hfar⟩ := mem_filter.1 hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.1 hprod
          exact single_far_pair_collision_le hn hq' hscale p.1 p.2
            (mem_filter.1 h1).2.2 (mem_filter.1 h2).2.2 hfar
    _ = (#FarPairs : ℝ) / (256 * (q' : ℝ) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (q' : ℝ) ^ 2 / (256 * (q' : ℝ) ^ 4) := by gcongr
    _ ≤ 1 / 256 := by
        have hq2 : (q' : ℝ) ^ 2 ≤ (q' : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by exact_mod_cast hq') (by norm_num)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith

private def clusterSet {n r : ℕ} (T : Fin (2 ^ r) → Fin r → Fin n) (S : Finset (BitString n))
    (k : Fin (2 ^ r)) : Finset (BitString n) :=
  (middleBandQueries S).filter fun x => firedTerms T x = {k}

private theorem mem_clusterSet {n r : ℕ} {T : Fin (2 ^ r) → Fin r → Fin n}
    {S : Finset (BitString n)} {k : Fin (2 ^ r)} {x : BitString n} :
    x ∈ clusterSet T S k ↔
      x ∈ S ∧ (n / 2 - 2 * Nat.sqrt n ≤ weight x ∧ weight x ≤ n / 2 + 2 * Nat.sqrt n) ∧
      firedTerms T x = {k} := by
  simp only [clusterSet, middleBandQueries, mem_filter, and_assoc]

private theorem card_diffIdx_le {n : ℕ} {θ : ℝ} (C : Finset (BitString n)) (xk : BitString n)
    (hxk : xk ∈ C) (hC_diam : ∀ x ∈ C, ∀ y ∈ C, (hammingDist x y : ℝ) ≤ θ * (n : ℝ)) :
    (#(univ.filter fun a : Fin n => a ∉ univ.filter fun a => ∀ y ∈ C, y a = xk a) : ℝ) ≤
      (#C : ℝ) * (θ * (n : ℝ)) := by
  let diffIdx : Finset (Fin n) :=
    univ.filter fun a => a ∉ univ.filter fun a => ∀ y ∈ C, y a = xk a
  have hsub : diffIdx ⊆ C.biUnion (fun y => univ.filter fun a : Fin n => y a ≠ xk a) := by
    intro a ha
    have hna : ¬ ∀ y ∈ C, y a = xk a := by
      simp only [diffIdx, mem_filter, mem_univ, true_and] at ha
      exact ha
    push Not at hna
    obtain ⟨y, hy, hne⟩ := hna
    exact Finset.mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨mem_univ a, hne⟩⟩
  have hnat : #diffIdx ≤ ∑ y ∈ C, hammingDist xk y :=
    (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans_eq <|
      Finset.sum_congr rfl fun y _ => by
        rw [hammingDist]
        exact congrArg Finset.card (Finset.filter_congr fun a _ => ne_comm)
  calc (#diffIdx : ℝ) ≤ ∑ y ∈ C, (hammingDist xk y : ℝ) := by exact_mod_cast hnat
    _ ≤ ∑ _y ∈ C, (θ * (n : ℝ)) := Finset.sum_le_sum fun y hy => hC_diam xk hxk y hy
    _ = (#C : ℝ) * (θ * (n : ℝ)) := by simp

private theorem abs_agree_sub_le {n : ℕ} (C : Finset (BitString n)) (xk : BitString n)
    (hlo : n / 2 - 2 * Nat.sqrt n ≤ weight xk) (hhi : weight xk ≤ n / 2 + 2 * Nat.sqrt n) :
    let agreeIdx : Finset (Fin n) := univ.filter fun a => ∀ y ∈ C, y a = xk a
    let agreeT : Finset (Fin n) := agreeIdx.filter fun a => xk a = true
    let agreeF : Finset (Fin n) := agreeIdx.filter fun a => xk a = false
    let diffIdx : Finset (Fin n) := univ.filter fun a => a ∉ agreeIdx
    |(#agreeT : ℝ) - (#agreeF : ℝ)| ≤ (4 * (Nat.sqrt n : ℝ) + 1) + (#diffIdx : ℝ) := by
  intro agreeIdx agreeT agreeF diffIdx
  have hsplit (b : Bool) :
      #(agreeIdx.filter fun a => xk a = b) + #(diffIdx.filter fun a => xk a = b) =
        #{a : Fin n | xk a = b} := by
    rw [← card_filter_add_card_filter_not (s := (univ.filter fun a : Fin n => xk a = b))
      (· ∈ agreeIdx)]
    exact congrArg₂ (· + ·)
      (congrArg Finset.card (Finset.ext fun a => by simp [and_comm]))
      (congrArg Finset.card (Finset.ext fun a => by simp [diffIdx, and_comm]))
  have hwT : #agreeT + #(diffIdx.filter fun a => xk a = true) = weight xk := hsplit true
  have hwF : #agreeF + #(diffIdx.filter fun a => xk a = false) = n - weight xk := by
    simpa [Fintype.card_fin, card_filter_eq_false_eq_card_sub_weight] using hsplit false
  have hdiff_sum : #(diffIdx.filter fun a => xk a = true) +
      #(diffIdx.filter fun a => xk a = false) = #diffIdx := by
    simpa only [Bool.not_eq_true] using
      card_filter_add_card_filter_not (s := diffIdx) (fun a => xk a = true)
  have h1 : n ≤ 2 * weight xk + 4 * Nat.sqrt n + 1 := by omega
  have h2 : 2 * weight xk ≤ n + 4 * Nat.sqrt n := by omega
  have h3 : #agreeF + #(diffIdx.filter fun a => xk a = false) + weight xk = n := by
    have := weight_le_length xk
    omega
  rw [abs_le]
  constructor <;> cast_linarith

private theorem hybridDNF_eq_of_notMem_cluster {n r : ℕ} (T : Fin (2 ^ r) → Fin r → Fin n)
    (S : Finset (BitString n)) (k : Fin (2 ^ r)) (s s' : Finset (Fin (2 ^ r)))
    (hs' : ∀ j, j ≠ k → (j ∈ s' ↔ j ∈ s)) (L : Fin (2 ^ r) → Fin n) (a : Fin n)
    (x : BitString n) (hxS : x ∈ S) (hxnc : x ∉ clusterSet T S k) :
    hybridDNF T s' (update L k a) x = hybridDNF T s L x :=
  truncMiddleDNF_congr T x fun hlo hhi k₀ hfx => by
    have hk₀_ne : k₀ ≠ k := fun heq =>
      hxnc (mem_clusterSet.2 ⟨hxS, ⟨hlo, hhi⟩, heq ▸ hfx⟩)
    simp [update_of_ne hk₀_ne, hs' k₀ hk₀_ne]

private theorem hybridDNF_eq_of_mem_cluster {n r : ℕ} (T : Fin (2 ^ r) → Fin r → Fin n)
    (S : Finset (BitString n)) (k : Fin (2 ^ r)) (b : Bool) (s' : Finset (Fin (2 ^ r)))
    (hks' : k ∈ s' ↔ b = true) (L : Fin (2 ^ r) → Fin n) (a : Fin n)
    (x : BitString n) (hxc : x ∈ clusterSet T S k) :
    hybridDNF T s' (update L k a) x = if b then x a else !x a := by
  obtain ⟨_, ⟨hlo, hhi⟩, hfx⟩ := mem_clusterSet.1 hxc
  rw [hybridDNF, truncMiddleDNF_eq_of_fired_singleton T _ x k hlo hhi hfx, update_self]
  cases b <;> simp [hks']

private theorem hybrid_agree_eval {n r : ℕ} (T : Fin (2 ^ r) → Fin r → Fin n)
    (S : Finset (BitString n)) (A : (BitString n → Bool) → Bool)
    (hdep : ∀ f g : BitString n → Bool, (∀ x ∈ S, f x = g x) → A f = A g)
    (k : Fin (2 ^ r)) (s : Finset (Fin (2 ^ r))) (hks : k ∉ s) (L : Fin (2 ^ r) → Fin n)
    (b : Bool) (a : Fin n) (hall : ∀ y ∈ clusterSet T S k, y a = b) :
    let C := clusterSet T S k
    let gT : BitString n → Bool := fun x => if x ∈ C then true else hybridDNF T s L x
    let gF : BitString n → Bool := fun x => if x ∈ C then false else hybridDNF T s L x
    A (hybridDNF T (insert k s) (update L k a)) = A (if b then gT else gF) ∧
      A (hybridDNF T s (update L k a)) = A (if b then gF else gT) := by
  intro C gT gF
  have hval (c : Bool) (s' : Finset (Fin (2 ^ r))) (hks' : k ∈ s' ↔ c = true)
      (hs' : ∀ j, j ≠ k → (j ∈ s' ↔ j ∈ s)) :
      A (hybridDNF T s' (update L k a)) = A (if b = c then gT else gF) :=
    hdep _ _ fun x hxS => by
      by_cases hxc : x ∈ C
      · rw [hybridDNF_eq_of_mem_cluster T S k c s' hks' L a x hxc, hall x hxc]
        cases b <;> cases c <;> simp [gT, gF, hxc]
      · rw [hybridDNF_eq_of_notMem_cluster T S k s s' hs' L a x hxS hxc]
        split_ifs <;> simp [gT, gF, hxc]
  exact ⟨by simpa using hval true (insert k s) (by simp) (fun _ hj => by simp [hj]),
    by cases b <;> simpa using hval false s (by simp [hks]) (fun _ _ => Iff.rfl)⟩

private theorem sum_split_agree_diff {n : ℕ} (agreeIdx : Finset (Fin n)) (xk : BitString n)
    (d : Fin n → ℝ) :
    ∑ a : Fin n, d a =
      (∑ a ∈ agreeIdx.filter fun a => xk a = true, d a) +
      (∑ a ∈ agreeIdx.filter fun a => xk a = false, d a) +
      ∑ a ∈ univ.filter fun a => a ∉ agreeIdx, d a := by
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin n)) (· ∈ agreeIdx) d]
  have h1 : (univ : Finset (Fin n)).filter (· ∈ agreeIdx) = agreeIdx := by simp
  rw [h1, ← Finset.sum_filter_add_sum_filter_not agreeIdx (fun a => xk a = true) d]
  simp only [Bool.not_eq_true]

private theorem sum_agree_hybrid_eq {n r : ℕ} (T : Fin (2 ^ r) → Fin r → Fin n)
    (S : Finset (BitString n)) (A : (BitString n → Bool) → Bool)
    (hdep : ∀ f g : BitString n → Bool, (∀ x ∈ S, f x = g x) → A f = A g)
    (k : Fin (2 ^ r)) (s : Finset (Fin (2 ^ r))) (hks : k ∉ s) (L : Fin (2 ^ r) → Fin n)
    (xk : BitString n) (b : Bool) :
    let C := clusterSet T S k
    let agreeIdx : Finset (Fin n) := univ.filter fun a => ∀ y ∈ C, y a = xk a
    let gT : BitString n → Bool := fun x => if x ∈ C then true else hybridDNF T s L x
    let gF : BitString n → Bool := fun x => if x ∈ C then false else hybridDNF T s L x
    let cT : ℝ := if A gT = true then 1 else 0
    let cF : ℝ := if A gF = true then 1 else 0
    ∑ a ∈ agreeIdx.filter fun a => xk a = b,
        ((if A (hybridDNF T (insert k s) (update L k a)) = true then (1 : ℝ) else 0) -
         (if A (hybridDNF T s (update L k a)) = true then (1 : ℝ) else 0)) =
      (#(agreeIdx.filter fun a => xk a = b) : ℝ) * (if b then cT - cF else cF - cT) := by
  intro C agreeIdx gT gF cT cF
  have hcongr : ∀ a ∈ agreeIdx.filter fun a => xk a = b,
      ((if A (hybridDNF T (insert k s) (update L k a)) = true then (1 : ℝ) else 0) -
       (if A (hybridDNF T s (update L k a)) = true then (1 : ℝ) else 0)) =
      if b then cT - cF else cF - cT := fun a ha => by
    have h := hybrid_agree_eval T S A hdep k s hks L b a fun y hy =>
      ((mem_filter.1 (mem_filter.1 ha).1).2 y hy).trans (mem_filter.1 ha).2
    cases b <;>
      simpa only [cT, cF, Bool.false_eq_true, ↓reduceIte] using congrArg₂ (fun u v =>
        (if u = true then (1 : ℝ) else 0) - (if v = true then (1 : ℝ) else 0)) h.1 h.2
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]

private theorem hybrid_step_leader_fixed_le {n r : ℕ} (hn_pos : 0 < n) (θ : ℝ)
    (T : Fin (2 ^ r) → Fin r → Fin n) (S : Finset (BitString n))
    (A : (BitString n → Bool) → Bool)
    (hdep : ∀ f g : BitString n → Bool, (∀ x ∈ S, f x = g x) → A f = A g)
    (k : Fin (2 ^ r)) (s : Finset (Fin (2 ^ r))) (hks : k ∉ s)
    (xk : BitString n) (hxk : xk ∈ clusterSet T S k)
    (hC_diam : ∀ x ∈ clusterSet T S k, ∀ y ∈ clusterSet T S k,
      (hammingDist x y : ℝ) ≤ θ * (n : ℝ))
    (L : Fin (2 ^ r) → Fin n) :
    (𝔼 a : Fin n, if A (hybridDNF T (insert k s) (update L k a)) = true then (1 : ℝ) else 0) -
    (𝔼 a : Fin n, if A (hybridDNF T s (update L k a)) = true then (1 : ℝ) else 0) ≤
      (4 * (Nat.sqrt n : ℝ) + 1) / n + 2 * (#(clusterSet T S k) : ℝ) * θ := by
  classical
  set C := clusterSet T S k
  obtain ⟨_, ⟨hlo, hhi⟩, _⟩ := mem_clusterSet.1 hxk
  let agreeIdx : Finset (Fin n) := univ.filter fun a => ∀ y ∈ C, y a = xk a
  let agreeT : Finset (Fin n) := agreeIdx.filter fun a => xk a = true
  let agreeF : Finset (Fin n) := agreeIdx.filter fun a => xk a = false
  let diffIdx : Finset (Fin n) := univ.filter fun a => a ∉ agreeIdx
  have hdiff_le : (#diffIdx : ℝ) ≤ (#C : ℝ) * (θ * (n : ℝ)) := card_diffIdx_le C xk hxk hC_diam
  let gT : BitString n → Bool := fun x => if x ∈ C then true else hybridDNF T s L x
  let gF : BitString n → Bool := fun x => if x ∈ C then false else hybridDNF T s L x
  let d (a : Fin n) : ℝ :=
    (if A (hybridDNF T (insert k s) (update L k a)) = true then 1 else 0) -
    (if A (hybridDNF T s (update L k a)) = true then 1 else 0)
  let cT : ℝ := if A gT = true then 1 else 0
  let cF : ℝ := if A gF = true then 1 else 0
  have hsumT : ∑ a ∈ agreeT, d a = (#agreeT : ℝ) * (cT - cF) := by
    simpa only [↓reduceIte] using sum_agree_hybrid_eq T S A hdep k s hks L xk true
  have hsumF : ∑ a ∈ agreeF, d a = (#agreeF : ℝ) * (cF - cT) := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      sum_agree_hybrid_eq T S A hdep k s hks L xk false
  have hsumD : ∑ a ∈ diffIdx, d a ≤ (#diffIdx : ℝ) :=
    (Finset.sum_le_sum fun a _ => show d a ≤ 1 by
      dsimp only [d]
      split_ifs <;> norm_num).trans_eq (by simp)
  have hmain : (#agreeT : ℝ) * (cT - cF) + (#agreeF : ℝ) * (cF - cT) ≤
      (4 * (Nat.sqrt n : ℝ) + 1) + (#diffIdx : ℝ) := by
    have hcTF : |cT - cF| ≤ 1 := by
      dsimp only [cT, cF]
      split_ifs <;> norm_num
    calc _ = ((#agreeT : ℝ) - (#agreeF : ℝ)) * (cT - cF) := by ring
      _ ≤ |_| := le_abs_self _
      _ = |(#agreeT : ℝ) - (#agreeF : ℝ)| * |cT - cF| := abs_mul _ _
      _ ≤ ((4 * (Nat.sqrt n : ℝ) + 1) + (#diffIdx : ℝ)) * 1 :=
          mul_le_mul (abs_agree_sub_le C xk hlo hhi) hcTF (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  rw [← Finset.expect_sub_distrib, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  rw [div_le_iff₀ hn_rpos]
  calc ∑ a : Fin n, d a
      = (∑ a ∈ agreeT, d a) + (∑ a ∈ agreeF, d a) + ∑ a ∈ diffIdx, d a :=
          sum_split_agree_diff agreeIdx xk d
    _ ≤ ((4 * (Nat.sqrt n : ℝ) + 1) + (#diffIdx : ℝ)) + (#diffIdx : ℝ) := by
          rw [hsumT, hsumF]
          linarith
    _ ≤ (4 * (Nat.sqrt n : ℝ) + 1) + 2 * ((#C : ℝ) * (θ * (n : ℝ))) := by linarith
    _ = ((4 * (Nat.sqrt n : ℝ) + 1) / n + 2 * (#C : ℝ) * θ) * n := by
          rw [add_mul, div_mul_cancel₀ _ hn_rpos.ne']
          ring

/-- Step 4b: Single-cluster leader-coupling bound for `hybridDNF`. -/
private theorem hybrid_step_leader_le {n r : ℕ} (hn_pos : 0 < n) (θ : ℝ)
    (T : Fin (2 ^ r) → Fin r → Fin n) (S : Finset (BitString n))
    (A : (BitString n → Bool) → Bool)
    (hdep : ∀ f g : BitString n → Bool, (∀ x ∈ S, f x = g x) → A f = A g)
    (k : Fin (2 ^ r)) (s : Finset (Fin (2 ^ r))) (hks : k ∉ s)
    (hC_ne : (clusterSet T S k).Nonempty)
    (hC_diam : ∀ x ∈ clusterSet T S k, ∀ y ∈ clusterSet T S k,
      (hammingDist x y : ℝ) ≤ θ * (n : ℝ)) :
    (𝔼 L : Fin (2 ^ r) → Fin n, if A (hybridDNF T (insert k s) L) = true then (1 : ℝ) else 0) -
    (𝔼 L : Fin (2 ^ r) → Fin n, if A (hybridDNF T s L) = true then (1 : ℝ) else 0) ≤
      (4 * (Nat.sqrt n : ℝ) + 1) / n + 2 * (#(clusterSet T S k) : ℝ) * θ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  obtain ⟨xk, hxk⟩ := hC_ne
  rw [← Fintype.expect_expect_update (fun L : Fin (2 ^ r) → Fin n =>
    if A (hybridDNF T (insert k s) L) = true then (1 : ℝ) else 0) k,
    ← Fintype.expect_expect_update (fun L : Fin (2 ^ r) → Fin n =>
      if A (hybridDNF T s L) = true then (1 : ℝ) else 0) k,
    ← Finset.expect_sub_distrib]
  exact Finset.expect_le univ_nonempty fun L _ =>
    hybrid_step_leader_fixed_le hn_pos θ T S A hdep k s hks xk hxk hC_diam L

private theorem truncUniqueTermDNF_false_eq_hybrid {n r : ℕ}
    (T : Fin (2 ^ r) → Fin r → Fin n) (S : Finset (BitString n))
    (L : Fin (2 ^ r) → Fin n) (x : BitString n) (hxS : x ∈ S) :
    truncUniqueTermDNF false ⟨T, L⟩ x =
      hybridDNF T (univ.filter fun k => (clusterSet T S k).Nonempty) L x := by
  rw [truncUniqueTermDNF_eq_truncMiddleDNF, hybridDNF]
  exact truncMiddleDNF_congr T x fun hlo hhi k₀ hfx => by
    have hk₀_U : k₀ ∈ univ.filter fun k => (clusterSet T S k).Nonempty :=
      mem_filter.2 ⟨mem_univ k₀, x, mem_clusterSet.2 ⟨hxS, ⟨hlo, hhi⟩, hfx⟩⟩
    simp [hk₀_U]

private theorem sum_card_clusterSet_le {n r q' : ℕ} (T : Fin (2 ^ r) → Fin r → Fin n)
    (S : Finset (BitString n)) (hS : #S ≤ q') :
    let U : Finset (Fin (2 ^ r)) := univ.filter fun k => (clusterSet T S k).Nonempty
    #U ≤ q' ∧ ∑ k ∈ U, #(clusterSet T S k) ≤ q' := by
  intro U
  have hdisj : (U : Set (Fin (2 ^ r))).PairwiseDisjoint (clusterSet T S) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    exact hne (Finset.singleton_injective
      ((mem_clusterSet.1 hx1).2.2.symm.trans (mem_clusterSet.1 hx2).2.2))
  have hsum_cl : ∑ k ∈ U, #(clusterSet T S k) ≤ q' := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_card fun x hx => by
      obtain ⟨_, _, hxk⟩ := Finset.mem_biUnion.1 hx
      exact (mem_clusterSet.1 hxk).1).trans hS
  have hU_card : #U ≤ q' :=
    (show #U ≤ ∑ k ∈ U, #(clusterSet T S k) from by
      simpa using Finset.sum_le_sum (f := fun _ => 1) fun k hk =>
        Nat.succ_le_of_lt (card_pos.2 (mem_filter.1 hk).2)).trans hsum_cl
  exact ⟨hU_card, hsum_cl⟩

private theorem tv_telescope_le {n q' : ℕ} (hn_pos : 0 < n) (S : Finset (BitString n))
    (A : (BitString n → Bool) → Bool)
    (hdep : ∀ f g : BitString n → Bool, (∀ x ∈ S, f x = g x) → A f = A g)
    (T : Fin (2 ^ (Nat.sqrt n / 8)) → Fin (Nat.sqrt n / 8) → Fin n)
    (hTgood : ¬ HasFarCollision q' S T)
    (s : Finset (Fin (2 ^ (Nat.sqrt n / 8))))
    (hsU : s ⊆ univ.filter fun k => (clusterSet T S k).Nonempty) :
    let r := Nat.sqrt n / 8
    let θ : ℝ := 1 / (512 * (q' : ℝ))
    (𝔼 L : Fin (2 ^ r) → Fin n, if A (hybridDNF T s L) = true then (1 : ℝ) else 0) -
    (𝔼 L : Fin (2 ^ r) → Fin n, if A (hybridDNF T ∅ L) = true then (1 : ℝ) else 0) ≤
      ∑ k ∈ s, ((4 * (Nat.sqrt n : ℝ) + 1) / n + 2 * (#(clusterSet T S k) : ℝ) * θ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert k s hks ih =>
    have hstep := hybrid_step_leader_le hn_pos (1 / (512 * (q' : ℝ))) T S A hdep k s hks
      (mem_filter.1 (hsU (mem_insert_self k s))).2 fun x hx y hy => by
        by_contra hgt
        push Not at hgt
        obtain ⟨hxM, hxf⟩ := mem_filter.1 hx
        obtain ⟨hyM, hyf⟩ := mem_filter.1 hy
        exact hTgood ⟨x, hxM, y, hyM, hgt, k, mem_firedTerms.1 (hxf ▸ mem_singleton_self k),
          mem_firedTerms.1 (hyf ▸ mem_singleton_self k)⟩
    have ih' := ih fun j hj => hsU (mem_insert_of_mem hj)
    dsimp only at ih' ⊢
    rw [Finset.sum_insert hks]
    linarith

private theorem tv_bound_given_good_terms {n q' : ℕ} (hn : 2 ^ 62 ≤ n) (hq' : 1 ≤ q')
    (hscale : 2 ^ 17 * q' ^ 2 ≤ Nat.sqrt n) (S : Finset (BitString n)) (hS : #S ≤ q')
    (A : (BitString n → Bool) → Bool)
    (hdep : ∀ f g : BitString n → Bool, (∀ x ∈ S, f x = g x) → A f = A g)
    (T : Fin (2 ^ (Nat.sqrt n / 8)) → Fin (Nat.sqrt n / 8) → Fin n)
    (hTgood : ¬ HasFarCollision q' S T) :
    let r := Nat.sqrt n / 8
    (𝔼 L : Fin (2 ^ r) → Fin n,
        if A (truncUniqueTermDNF false ⟨T, L⟩) = true then (1 : ℝ) else 0) -
      (𝔼 L : Fin (2 ^ r) → Fin n,
        if A (truncUniqueTermDNF true ⟨T, L⟩) = true then (1 : ℝ) else 0) ≤
      1 / 200 := by
  classical
  dsimp only
  let t := Nat.sqrt n
  let r := t / 8
  let θ : ℝ := 1 / (512 * (q' : ℝ))
  have hn_pos : 0 < n := by omega
  have ht2 : t ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  let U : Finset (Fin (2 ^ r)) := univ.filter fun k => (clusterSet T S k).Nonempty
  have hfalse (L : Fin (2 ^ r) → Fin n) :
      A (truncUniqueTermDNF false ⟨T, L⟩) = A (hybridDNF T U L) :=
    hdep _ _ fun x hx => truncUniqueTermDNF_false_eq_hybrid T S L x hx
  have htrue (L : Fin (2 ^ r) → Fin n) :
      A (truncUniqueTermDNF true ⟨T, L⟩) = A (hybridDNF T ∅ L) :=
    hdep _ _ fun x _ => by
      rw [truncUniqueTermDNF_eq_truncMiddleDNF, hybridDNF]
      exact truncMiddleDNF_congr T x fun _ _ _ _ => by simp
  simp_rw [hfalse, htrue]
  obtain ⟨hU_card, hsum_cl⟩ := sum_card_clusterSet_le T S hS
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hfirst : (#U : ℝ) * ((4 * (t : ℝ) + 1) / n) ≤ 1 / 1000 := by
    have hq_le : 5000 * q' ≤ t := by nlinarith only [hq', hscale]
    have ht_ge : 1 ≤ t := by nlinarith only [hq', hq_le]
    have hnat : 1000 * q' * (4 * t + 1) ≤ n := by nlinarith only [hq_le, ht_ge, ht2]
    calc (#U : ℝ) * ((4 * (t : ℝ) + 1) / n)
        ≤ (q' : ℝ) * ((4 * (t : ℝ) + 1) / n) := by gcongr
      _ ≤ 1 / 1000 := by
          rw [mul_div_assoc', div_le_div_iff₀ hn_rpos (by norm_num)]
          cast_linarith
  have hsecond : 2 * (∑ k ∈ U, (#(clusterSet T S k) : ℝ)) * θ ≤ 1 / 256 := by
    have hsum_cl_r : ∑ k ∈ U, (#(clusterSet T S k) : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hsum_cl
    have hqpos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
    calc 2 * (∑ k ∈ U, (#(clusterSet T S k) : ℝ)) * θ ≤ 2 * (q' : ℝ) * θ := by gcongr
      _ = 1 / 256 := by
          dsimp only [θ]
          rw [mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]
          ring
  have hsum_eq : ∑ k ∈ U, ((4 * (t : ℝ) + 1) / n + 2 * (#(clusterSet T S k) : ℝ) * θ) =
      (#U : ℝ) * ((4 * (t : ℝ) + 1) / n) + 2 * (∑ k ∈ U, (#(clusterSet T S k) : ℝ)) * θ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  linarith [tv_telescope_le hn_pos S A hdep T hTgood U subset_rfl]

open scoped Classical in
/-- Step 4c: Combined TV indistinguishability bound (`≤ 1 / 100`) on any query set `S` of size
`≤ q'`. -/
private theorem tv_bound_truncUniqueTermDNF {n q' : ℕ} (hn : 2 ^ 62 ≤ n) (hq' : 1 ≤ q')
    (hscale : 2 ^ 17 * q' ^ 2 ≤ Nat.sqrt n) (S : Finset (BitString n)) (hS : #S ≤ q')
    (A : (BitString n → Bool) → Bool)
    (hdep : ∀ f g : BitString n → Bool, (∀ x ∈ S, f x = g x) → A f = A g) :
    let r := Nat.sqrt n / 8
    (𝔼 ω : TermFamily n r, if A (truncUniqueTermDNF false ω) = true then (1 : ℝ) else 0) -
      (𝔼 ω : TermFamily n r, if A (truncUniqueTermDNF true ω) = true then (1 : ℝ) else 0) ≤
      1 / 100 := by
  dsimp only
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let r := Nat.sqrt n / 8
  rw [expect_termFamily, expect_termFamily, ← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 T : Fin (2 ^ r) → Fin r → Fin n,
          ((if HasFarCollision q' S T then (1 : ℝ) else 0) + 1 / 200) := by
        refine Finset.expect_le_expect fun T _ => ?_
        split_ifs with hT
        · have h1 : (𝔼 L : Fin (2 ^ r) → Fin n,
              if A (truncUniqueTermDNF false ⟨T, L⟩) = true then (1 : ℝ) else 0) ≤ 1 :=
            Finset.expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num
          have h2 : (0 : ℝ) ≤ 𝔼 L : Fin (2 ^ r) → Fin n,
              if A (truncUniqueTermDNF true ⟨T, L⟩) = true then (1 : ℝ) else 0 :=
            Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
          linarith
        · rw [zero_add]
          exact tv_bound_given_good_terms hn hq' hscale S hS A hdep T hT
    _ = (𝔼 T : Fin (2 ^ r) → Fin r → Fin n,
          if HasFarCollision q' S T then (1 : ℝ) else 0) + 1 / 200 := by
        rw [Finset.expect_add_distrib, Fintype.expect_const]
    _ ≤ 1 / 256 + 1 / 200 := by linarith [far_collision_prob_le hn hq' hscale S hS]
    _ ≤ 1 / 100 := by norm_num

/-! ### Helper 5: Contradiction core with `121`-trial majority amplification -/

private theorem amplified_yes_bound {n : ℕ} {α : Type*} [Fintype α]
    (w1 : α → ℝ) (hw1_nn : ∀ a, 0 ≤ w1 a) (hw1_sum : ∑ a, w1 a = 1)
    (accept1 : α → (BitString n → Bool) → Bool)
    (g : BitString n → Bool)
    (hyes1 : ∑ a, w1 a * (if accept1 a g = false then (1 : ℝ) else 0) ≤ 1 / 3) :
    1 - 1 / 512 ≤
      ∑ τ : Fin 121 → α, (∏ j : Fin 121, w1 (τ j)) *
        (if decide (61 ≤ #{j : Fin 121 | accept1 (τ j) g = true}) = true then (1 : ℝ) else 0) := by
  have hw1 : ∑ τ : Fin 121 → α, ∏ j : Fin 121, w1 (τ j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin 121) a => w1 a), Finset.prod_const, hw1_sum, one_pow]
  have hmaj : ∑ τ : Fin 121 → α, (∏ j : Fin 121, w1 (τ j)) *
      (if 61 ≤ #{j : Fin 121 | accept1 (τ j) g = false} then (1 : ℝ) else 0) ≤ 1 / 512 :=
    (odd_majority_error_le w1 hw1_nn hw1_sum (fun a => accept1 a g = false) hyes1 60).trans
      (by norm_num)
  have hcomp (τ : Fin 121 → α) :
      (if decide (61 ≤ #{j : Fin 121 | accept1 (τ j) g = true}) = true then (1 : ℝ) else 0) =
        1 - (if 61 ≤ #{j : Fin 121 | accept1 (τ j) g = false} then (1 : ℝ) else 0) := by
    have hsum : #{j : Fin 121 | accept1 (τ j) g = true} +
        #{j : Fin 121 | accept1 (τ j) g = false} = 121 := by
      simpa only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] using
        card_filter_add_card_filter_not (s := (univ : Finset (Fin 121)))
          (fun j => accept1 (τ j) g = true)
    simp only [decide_eq_true_eq]
    split_ifs <;> first | omega | norm_num
  simp_rw [hcomp, mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
  linarith

private theorem amplified_no_avg_le {n : ℕ} {α : Type*} [Fintype α] (hn : 2 ^ 62 ≤ n)
    (w1 : α → ℝ) (hw1_nn : ∀ a, 0 ≤ w1 a) (hw1_sum : ∑ a, w1 a = 1)
    (accept1 : α → (BitString n → Bool) → Bool)
    (hno1 : ∀ f : BitString n → Bool, (1 / 192 : ℝ) ≤ relDistMonotone f →
      ∑ a, w1 a * (if accept1 a f = true then (1 : ℝ) else 0) ≤ 1 / 3) :
    let r := Nat.sqrt n / 8
    (𝔼 ω : TermFamily n r,
      ∑ τ : Fin 121 → α, (∏ j : Fin 121, w1 (τ j)) *
        (if decide (61 ≤ #{j : Fin 121 | accept1 (τ j) (truncUniqueTermDNF true ω) = true}) = true
          then (1 : ℝ) else 0)) ≤
      1 - (511 / 512 : ℝ) * (1 / 47 : ℝ) := by
  classical
  dsimp only
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set r := Nat.sqrt n / 8
  have hw0 (τ : Fin 121 → α) : 0 ≤ ∏ j : Fin 121, w1 (τ j) :=
    Finset.prod_nonneg fun j _ => hw1_nn (τ j)
  have hw1 : ∑ τ : Fin 121 → α, ∏ j : Fin 121, w1 (τ j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin 121) a => w1 a), Finset.prod_const, hw1_sum, one_pow]
  calc _ ≤ 𝔼 ω : TermFamily n r, (1 - (511 / 512 : ℝ) *
            (if (1 / 192 : ℝ) ≤ relDistMonotone (truncUniqueTermDNF true ω) then 1 else 0)) := by
          refine Finset.expect_le_expect fun ω _ => ?_
          split_ifs with hfar
          · have hno : ∑ τ : Fin 121 → α, (∏ j : Fin 121, w1 (τ j)) *
                (if 61 ≤ #{j : Fin 121 | accept1 (τ j) (truncUniqueTermDNF true ω) = true}
                  then (1 : ℝ) else 0) ≤ 1 / 512 :=
              (odd_majority_error_le w1 hw1_nn hw1_sum
                (fun a => accept1 a (truncUniqueTermDNF true ω) = true) (hno1 _ hfar) 60).trans
                (by norm_num)
            simp only [decide_eq_true_eq]
            linarith
          · rw [mul_zero, sub_zero]
            calc _ ≤ ∑ τ : Fin 121 → α, (∏ j : Fin 121, w1 (τ j)) * 1 :=
                  Finset.sum_le_sum fun τ _ =>
                    mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hw0 τ)
              _ = 1 := by simp [hw1]
    _ = 1 - (511 / 512 : ℝ) * 𝔼 ω : TermFamily n r,
          (if (1 / 192 : ℝ) ≤ relDistMonotone (truncUniqueTermDNF true ω) then 1 else 0) := by
        rw [Finset.expect_sub_distrib, Fintype.expect_const, Finset.mul_expect]
    _ ≤ 1 - (511 / 512 : ℝ) * (1 / 47 : ℝ) := by linarith [density_far_truncUniqueTermDNF_true hn]

/-- Shared contradiction core with built-in `121`-trial majority amplification for both
non-adaptive and adaptive two-sided monotonicity testers. -/
private theorem contradiction_of_single_trial_tester {n q : ℕ} {α : Type*} [Fintype α]
    (hn : 2 ^ 62 ≤ n) (hq : 1 ≤ q) (hscale : 2 ^ 17 * (121 * q) ^ 2 ≤ Nat.sqrt n)
    (w1 : α → ℝ) (hw1_nn : ∀ a, 0 ≤ w1 a) (hw1_sum : ∑ a, w1 a = 1)
    (accept1 : α → (BitString n → Bool) → Bool)
    (qset1 : α → Finset (BitString n))
    (hqcard1 : ∀ a, #(qset1 a) ≤ q)
    (hdep1 : ∀ a f g, (∀ x ∈ qset1 a, f x = g x) → accept1 a f = accept1 a g)
    (hyes1 : ∀ g : BitString n → Bool, Monotone g →
      ∑ a, w1 a * (if accept1 a g = false then (1 : ℝ) else 0) ≤ 1 / 3)
    (hno1 : ∀ f : BitString n → Bool, (1 / 192 : ℝ) ≤ relDistMonotone f →
      ∑ a, w1 a * (if accept1 a f = true then (1 : ℝ) else 0) ≤ 1 / 3) :
    False := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set q' := 121 * q
  have hq'_pos : 1 ≤ q' := by omega
  let w : (Fin 121 → α) → ℝ := fun τ => ∏ j : Fin 121, w1 (τ j)
  have hw0 (τ : Fin 121 → α) : 0 ≤ w τ := Finset.prod_nonneg fun j _ => hw1_nn (τ j)
  have hw1 : ∑ τ : Fin 121 → α, w τ = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin 121) a => w1 a), Finset.prod_const, hw1_sum, one_pow]
  let evalA : (Fin 121 → α) → (BitString n → Bool) → Bool := fun τ f =>
    decide (61 ≤ #{j : Fin 121 | accept1 (τ j) f = true})
  let qset : (Fin 121 → α) → Finset (BitString n) := fun τ =>
    univ.biUnion fun j : Fin 121 => qset1 (τ j)
  have hqcard (τ : Fin 121 → α) : #(qset τ) ≤ q' :=
    Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun j _ => hqcard1 (τ j)).trans_eq (by simp [q']))
  have hdep : ∀ τ f g, (∀ x ∈ qset τ, f x = g x) → evalA τ f = evalA τ g := fun τ f g hfg => by
    dsimp only [evalA]
    congr 1
    refine congrArg (61 ≤ ·) (congrArg Finset.card (Finset.filter_congr fun j _ => ?_))
    rw [hdep1 (τ j) f g fun x hx => hfg x (Finset.mem_biUnion.2 ⟨j, mem_univ j, hx⟩)]
  set r := Nat.sqrt n / 8
  have hyes_avg : (1 - 1 / 512 : ℝ) ≤
      𝔼 ω : TermFamily n r,
        ∑ a : Fin 121 → α,
          w a * (if evalA a (truncUniqueTermDNF false ω) = true then (1 : ℝ) else 0) :=
    Finset.le_expect univ_nonempty fun ω _ =>
      amplified_yes_bound w1 hw1_nn hw1_sum accept1 _
        (hyes1 _ (monotone_truncUniqueTermDNF_false ω))
  have hno_avg := amplified_no_avg_le hn w1 hw1_nn hw1_sum accept1 hno1
  have htv_avg :
      (𝔼 ω : TermFamily n r,
        ∑ a : Fin 121 → α,
          w a * (if evalA a (truncUniqueTermDNF false ω) = true then (1 : ℝ) else 0)) -
      (𝔼 ω : TermFamily n r,
        ∑ a : Fin 121 → α,
          w a * (if evalA a (truncUniqueTermDNF true ω) = true then (1 : ℝ) else 0)) ≤
      1 / 100 := by
    rw [Finset.expect_sum_comm, Finset.expect_sum_comm, ← Finset.sum_sub_distrib]
    calc _ = ∑ a : Fin 121 → α, w a *
            ((𝔼 ω : TermFamily n r,
                if evalA a (truncUniqueTermDNF false ω) = true then 1 else 0) -
              (𝔼 ω : TermFamily n r,
                if evalA a (truncUniqueTermDNF true ω) = true then 1 else 0)) :=
          Finset.sum_congr rfl fun a _ => by
            rw [← Finset.mul_expect, ← Finset.mul_expect, ← mul_sub]
      _ ≤ ∑ a : Fin 121 → α, w a * (1 / 100 : ℝ) := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left
            (tv_bound_truncUniqueTermDNF hn hq'_pos hscale (qset a) (hqcard a) (evalA a) (hdep a))
            (hw0 a)
      _ = 1 / 100 := by rw [← Finset.sum_mul, hw1, one_mul]
  linarith

/-! ### Main theorems -/

private theorem one_le_card_query_of_mono_tester {n : ℕ} {R Q : Type*} [Fintype R] [Fintype Q]
    (hn : 1 ≤ n) (T : PCP.LocalTest (BitString n) R Q Bool)
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → (2 / 3 : ℝ) ≤ T.acceptProb g)
    (hsound : ∀ f : BitString n → Bool, (1 / 192 : ℝ) ≤ relDistMonotone f →
      T.acceptProb f ≤ 1 / 3) :
    1 ≤ Fintype.card Q := by
  classical
  by_contra h0
  have : IsEmpty Q := Fintype.card_eq_zero_iff.1 (by omega)
  have hconst : T.acceptProb (fun _ => false) =
      T.acceptProb (fun x : BitString n => !x ⟨0, by omega⟩) := by
    refine Finset.expect_congr rfl fun r _ => ?_
    have hpass : T.Passes (fun _ => false) r ↔
        T.Passes (fun x : BitString n => !x ⟨0, by omega⟩) r := by
      simp only [PCP.LocalTest.Passes,
        show (fun _ : Q => false) = (fun i : Q => !(T.query r i) ⟨0, by omega⟩) from
          Subsingleton.elim _ _]
    exact if_congr hpass rfl rfl
  have hfar : (1 / 192 : ℝ) ≤ relDistMonotone (fun x : BitString n => !x ⟨0, by omega⟩) := by
    rw [relDistMonotone_eq, (distMonotone_not_coord_eq (⟨0, by omega⟩ : Fin n)).1,
      Fintype.card_fin]
    push_cast
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    linarith
  linarith [hcomplete (fun _ => false) monotone_const, hsound _ hfar]

/-- **Unconditional two-sided non-adaptive monotonicity lower bound `Ω(n ^ (1 / 4))`**
([ChenServedioTan2014]): any non-adaptive `PCP.LocalTest` on `BitString n` accepting every monotone
function with probability at least `2 / 3` and every `(1 / 192)`-far function with probability at
most `1 / 3` satisfies `n ≤ 2 ^ 62 * |Q| ^ 4`. -/
theorem twoSided_nonadaptive_mono_lower {n : ℕ} {R Q : Type*} [Fintype R] [Nonempty R] [Fintype Q]
    (T : PCP.LocalTest (BitString n) R Q Bool)
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → (2 / 3 : ℝ) ≤ T.acceptProb g)
    (hsound : ∀ f : BitString n → Bool, (1 / 192 : ℝ) ≤ relDistMonotone f →
      T.acceptProb f ≤ 1 / 3) :
    n ≤ 2 ^ 62 * Fintype.card Q ^ 4 := by
  classical
  by_contra hlt
  push Not at hlt
  have hQ_pos : 1 ≤ Fintype.card Q :=
    one_le_card_query_of_mono_tester (by omega) T hcomplete hsound
  set q := Fintype.card Q
  have hn : 2 ^ 62 ≤ n := by
    have : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ hQ_pos
    nlinarith only [hlt, this]
  have hscale : 2 ^ 17 * (121 * q) ^ 2 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    have h1 : 2 ^ 17 * (121 * q) ^ 2 ≤ 2 ^ 31 * q ^ 2 := by nlinarith only [hQ_pos]
    have h2 : (2 ^ 31 * q ^ 2) ^ 2 = 2 ^ 62 * q ^ 4 := by ring
    nlinarith only [h1, h2, hlt]
  let wR : R → ℝ := fun _ => 1 / (Fintype.card R : ℝ)
  have hwR_sum (P : R → Prop) [DecidablePred P] :
      ∑ r : R, wR r * (if P r then (1 : ℝ) else 0) =
        (#(univ.filter P) : ℝ) / (Fintype.card R : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_boole, one_div_mul_eq_div]
  refine contradiction_of_single_trial_tester hn hQ_pos hscale wR (fun _ => by positivity)
    (by simp [wR]) (fun r f => decide (T.Passes f r)) (fun r => univ.image (T.query r))
    (fun r => Finset.card_image_le.trans_eq Finset.card_univ)
    (fun r f g hfg => ?_) (fun g hg => ?_) (fun f hf => ?_)
  · have hqeq : (fun i : Q => f (T.query r i)) = (fun i : Q => g (T.query r i)) :=
      funext fun i => hfg _ (Finset.mem_image.2 ⟨i, mem_univ i, rfl⟩)
    exact decide_eq_decide.2 (by simp only [PCP.LocalTest.Passes, hqeq])
  · rw [hwR_sum]
    have h1 : (#(univ.filter fun r => decide (T.Passes g r) = false) : ℝ) / (Fintype.card R : ℝ) =
        1 - T.acceptProb g := by
      rw [T.one_sub_acceptProb]
      refine congrArg (fun s : Finset R => (s.card : ℝ) / (Fintype.card R : ℝ)) ?_
      ext r
      simp
    linarith [hcomplete g hg]
  · rw [hwR_sum]
    have h1 : (#(univ.filter fun r => decide (T.Passes f r) = true) : ℝ) / (Fintype.card R : ℝ) =
        T.acceptProb f := by
      rw [T.acceptProb_eq_card_div]
      refine congrArg (fun s : Finset R => (s.card : ℝ) / (Fintype.card R : ℝ)) ?_
      ext r
      simp
    linarith [hsound f hf]

/-- **Unconditional two-sided adaptive monotonicity lower bound `Ω(log n)`**
([ChenServedioTan2014]): any adaptive `RandomizedDecisionTree` on `BitString n` distinguishing
monotone functions from `(1 / 192)`-far functions with two-sided error at most `1 / 3` satisfies
`Nat.log 2 n ≤ 4 * μ.depth + 61`. -/
theorem twoSided_adaptive_mono_lower {n : ℕ} (μ : RandomizedDecisionTree (BitString n) Bool)
    (hcomplete : ∀ g : BitString n → Bool, Monotone g → μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hsound : ∀ f : BitString n → Bool, (1 / 192 : ℝ) ≤ relDistMonotone f →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    Nat.log 2 n ≤ 4 * μ.depth + 61 := by
  classical
  by_contra hlt
  push Not at hlt
  set d := μ.depth
  have hn_pow : 2 ^ (4 * d + 62) ≤ n := by
    have hn_ne : n ≠ 0 := by
      intro h0
      subst h0
      simp at hlt
    exact (Nat.pow_le_pow_right Nat.two_pos (by omega : 4 * d + 62 ≤ Nat.log 2 n)).trans
      (Nat.pow_log_le_self 2 hn_ne)
  have hn : 2 ^ 62 ≤ n :=
    (Nat.pow_le_pow_right Nat.two_pos (by omega : 62 ≤ 4 * d + 62)).trans hn_pow
  have hscale : 2 ^ 17 * (121 * 2 ^ d) ^ 2 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    have h1 : 121 * 2 ^ d ≤ 2 ^ (d + 7) := by
      rw [pow_add, mul_comm (2 ^ d)]
      exact Nat.mul_le_mul_right _ (by decide : 121 ≤ 2 ^ 7)
    have h2 : 2 ^ 17 * (121 * 2 ^ d) ^ 2 ≤ 2 ^ (2 * d + 31) :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)).trans_eq (by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega)
    calc (2 ^ 17 * (121 * 2 ^ d) ^ 2) * (2 ^ 17 * (121 * 2 ^ d) ^ 2)
        ≤ 2 ^ (2 * d + 31) * 2 ^ (2 * d + 31) := Nat.mul_le_mul h2 h2
      _ = 2 ^ (4 * d + 62) := by
          rw [← pow_add]
          congr 1
          omega
      _ ≤ n := hn_pow
  let Supp := {t : DecisionTree (BitString n) Bool // t ∈ μ.weights.support}
  let wS : Supp → ℝ := fun t => μ.weights t.val
  have herr (b : Bool) (h : BitString n → Bool) :
      ∑ t : Supp, wS t * (if t.val.eval h = b then (1 : ℝ) else 0) =
        μ.errorProb (fun _ => !b) h := μ.sum_support_weights_mul_ite_eval_eq b h
  refine contradiction_of_single_trial_tester hn (Nat.one_le_pow _ _ (by decide)) hscale wS
    (fun t => μ.nonneg t.val) (Cslib.ForMathlib.Convexity.StdSimplex.sum_support_weights μ)
    (fun t f => t.val.eval f) (fun t => t.val.allQueries)
    (fun t => ?_) (fun t f g hfg => ?_) (fun g hg => ?_) (fun f hf => ?_)
  · have hd : t.val.depth ≤ d := RandomizedDecisionTree.depth_le_depth t.property
    have hleaf := t.val.leafCount_le_two_pow_depth
    rw [DecisionTree.leafCount_eq_nodeCount_add_one] at hleaf
    have hpow := Nat.pow_le_pow_right Nat.two_pos hd
    have hnode := t.val.card_allQueries_le_nodeCount
    omega
  · exact t.val.eval_eq_of_forall_mem_queries fun z hz =>
      hfg z (t.val.queries_subset_allQueries g hz)
  · simpa only [Bool.not_false] using (herr false g).le.trans (hcomplete g hg)
  · simpa only [Bool.not_true] using (herr true f).le.trans (hsound f hf)

end Cslib.BitString
