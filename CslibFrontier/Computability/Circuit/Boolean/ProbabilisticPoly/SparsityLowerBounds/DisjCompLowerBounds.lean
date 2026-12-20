/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.SubcubeMethod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-free sparsity–error lower bounds for `DISJ_n` and `COMP_n`

Formalizes Theorems 4 and 5 of Alman, Chattopadhyay, and Williams
[AlmanChattopadhyayWilliams2025]: over every commutative ring `R`, with `0` representing `false`
and any nonzero `b ≠ 0 : R` representing `true`, and with **no degree restriction**:

1. **Set disjointness `DISJ_n` (ITCS 2025, Theorem 4):** every probabilistic polynomial of
   sparsity `≤ S` and error `≤ ε` satisfies `1 ≤ (2 ^ r + 1) * ε + S * (k / n) ^ r` for all
   `1 ≤ r ≤ k ≤ n` (`disjBool_sparsity_error_tradeoff`), ruling out sparsity
   `≤ f c * 2 ^ (d * n / c)` and error `≤ f c / 2 ^ (e * n / c)` simultaneously
   (`not_exists_probPoly_disjBool`).
2. **Bitwise complements `COMP_n` (ITCS 2025, Theorem 5):** every probabilistic polynomial of
   sparsity `≤ S` and error `≤ ε` satisfies
   `1 ≤ (2 ^ r + 1) * ε + S / 2 ^ (D - k) + S * Nat.choose D r * (k / n) ^ r` for all
   `1 ≤ r ≤ k ≤ n` and all cutoffs `D` (`compBool_sparsity_error_tradeoff`). This rules out
   sparsity `≤ f c * 2 ^ (d * n / c)` and error `≤ f c / 2 ^ (e * n / c)` simultaneously
   (`not_exists_probPoly_compBool`).

## Main results

* `Cslib.Circuits.Boolean.ProbabilisticPoly.disjBool_sparsity_error_tradeoff`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.not_exists_probPoly_disjBool`: degree-free `DISJ_n`
  sparsity–error lower bounds ([AlmanChattopadhyayWilliams2025], Theorem 4).
* `Cslib.Circuits.Boolean.ProbabilisticPoly.compBool_sparsity_error_tradeoff`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.not_exists_probPoly_compBool`: degree-free `COMP_n`
  sparsity–error lower bounds ([AlmanChattopadhyayWilliams2025], Theorem 5).

## Implementation notes

* Setting outside coordinates to `0` (`liftDisj` for `DISJ_n`) or a random complementary pair
  `(w i, !(w i))` (`liftComp` for `COMP_n`) kills high-support monomials directly, removing the
  need for any total-degree hypothesis.
* The good-subcube conditions are packaged as `Prop`-valued structures (`DisjGoodSubcube` and
  `CompGoodSubcube`) with named fields so subcube averaging and Schwartz–Zippel lower bounds avoid
  positional projection chains.

## References

* [J. Alman, A. Chattopadhyay, and R. R. Williams, *Sparsity Lower Bounds for Probabilistic
  Polynomials*][AlmanChattopadhyayWilliams2025]
-/

public section

namespace Cslib.Circuits.Boolean.ProbabilisticPoly

open Finset BitString MvPolynomial

variable {R : Type*} [CommRing R]

/-! ### 1. Shared coordinate-pair projections and tail helpers -/

/-- Coordinate index projection `Fin n ⊕ Fin n → Fin n` collapsing `x_i` and `y_i` to `i`. -/
private def pairCoord {n : ℕ} : Fin n ⊕ Fin n → Fin n := Sum.elim id id

/-- Coordinate support of a monomial `α : (Fin n ⊕ Fin n) →₀ ℕ` projected to `Fin n`. -/
private def pairSupport {n : ℕ} (α : (Fin n ⊕ Fin n) →₀ ℕ) : Finset (Fin n) :=
  α.support.image pairCoord

/-- Tail helper: `F * x ^ r ≤ 1 / 8` when `0 ≤ x ≤ 1 / 2`, `0 < F`, and `8 * F ≤ 2 ^ r`. -/
private theorem mul_pow_le_eighth {F x : ℝ} {r : ℕ} (hF : 0 < F) (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / 2) (h2r : 8 * F ≤ (2 : ℝ) ^ r) :
    F * x ^ r ≤ 1 / 8 := by
  calc F * x ^ r
      ≤ F * (1 / 2 : ℝ) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx r) hF.le
    _ = F / (2 : ℝ) ^ r := by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ F / (8 * F) := div_le_div_of_nonneg_left hF.le (by positivity) h2r
    _ = 1 / 8 := by field_simp [hF.ne']

/-- Ceiling-log threshold guaranteeing `8 * F ≤ 2 ^ rMin`. -/
private theorem eight_mul_le_two_pow_rMin (F : ℝ) :
    8 * F ≤ (2 : ℝ) ^ (Nat.clog 2 (⌈8 * F⌉₊ + 1) + 3) := by
  have h1 : (⌈8 * F⌉₊ : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.clog 2 (⌈8 * F⌉₊ + 1) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (⌈8 * F⌉₊ + 1)
  have h2 : 8 * F ≤ (⌈8 * F⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : (2 : ℝ) ^ Nat.clog 2 (⌈8 * F⌉₊ + 1) ≤ (2 : ℝ) ^ (Nat.clog 2 (⌈8 * F⌉₊ + 1) + 3) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ 3)
  linarith

private noncomputable abbrev rMinOf (fc : ℝ) : ℕ :=
  Nat.clog 2 (⌈8 * max 1 fc⌉₊ + 1) + 3

private theorem one_le_rMinOf (fc : ℝ) : 1 ≤ rMinOf fc :=
  (by decide : 1 ≤ 3).trans (Nat.le_add_left 3 _)

private theorem term1_exp_le_quarter_of_rMin {ε e c fc : ℝ} {n r : ℕ}
    (hr_ge : rMinOf fc ≤ r)
    (hr_upper : (r : ℝ) ≤ e * (n : ℝ) / (2 * c))
    (hε_bd : ε ≤ fc / (2 : ℝ) ^ (e * (n : ℝ) / c)) :
    8 * max 1 fc ≤ (2 : ℝ) ^ r ∧ ((2 : ℝ) ^ r + 1) * ε ≤ 1 / 4 := by
  have h2r : 8 * max 1 fc ≤ (2 : ℝ) ^ r :=
    (eight_mul_le_two_pow_rMin (max 1 fc)).trans (pow_le_pow_right₀ (by norm_num) hr_ge)
  exact ⟨h2r, term1_exp_le_quarter hr_upper h2r
    (hε_bd.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))⟩

/-! ### 2. Set disjointness `DISJ_n` lower bounds (ITCS 2025, Theorem 4) -/

/-- Embed `z : A → Bool` into `DISJ_n` by setting `(x_i, y_i) = (z i, true)` for `i ∈ A` and
`(x_i, y_i) = (false, false)` for `i ∉ A`. -/
private def liftDisj {n : ℕ} (A : Finset (Fin n)) (z : A → Bool) : (Fin n ⊕ Fin n) → Bool
  | .inl i => if h : i ∈ A then z ⟨i, h⟩ else false
  | .inr i => decide (i ∈ A)

private theorem disjBool_liftDisj {n : ℕ} (A : Finset (Fin n)) (z : A → Bool) :
    disjBool n (liftDisj A z) = decide (∀ j : A, z j = false) := by
  rw [disjBool, decide_eq_decide]
  constructor
  · intro h j
    have hj := h j.val
    simp only [liftDisj, dite_eq_left j.property, decide_eq_true j.property, Bool.and_true,
      Bool.not_eq_true'] at hj
    exact hj
  · intro h i
    by_cases hi : i ∈ A
    · simp only [liftDisj, dite_eq_left hi, decide_eq_true hi, Bool.and_true, h ⟨i, hi⟩,
        Bool.not_false]
    · simp only [liftDisj, dite_eq_right hi, Bool.false_and, Bool.not_false]

/-- Good event for a polynomial `p` on the `DISJ_n` subcube `A`: `p` outputs `b` at the all-`false`
point of `A`, and every surviving monomial (`pairSupport α ⊆ A`) has fewer than `r` coordinates. -/
private structure DisjGoodSubcube {n : ℕ} (b : R) (r : ℕ)
    (p : MvPolynomial (Fin n ⊕ Fin n) R) (A : Finset (Fin n)) : Prop where
  eval_zero : MvPolynomial.eval (encodeBits 0 b (liftDisj A (fun _ => false))) p = b
  small_support : ∀ α ∈ p.support, pairSupport α ⊆ A → #(pairSupport α) < r

private theorem disjBool_good_subcube_err_lb [DecidableEq R] {b : R} (hb : b ≠ 0)
    {n k r : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) R) (A : Finset (Fin n)) (hcardA : #A = k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (hg : DisjGoodSubcube b r p A) :
    (2 : ℝ) ^ (k - r) ≤ ∑ z : A → Bool,
      (if MvPolynomial.eval (encodeBits 0 b (liftDisj A z)) p =
          encodeBit 0 b (disjBool n (liftDisj A z)) then (0 : ℝ) else 1) := by
  have hcardA' : Fintype.card A = k := by rw [Fintype.card_coe, hcardA]
  let live : Finset (Fin n ⊕ Fin n) := A.image Sum.inl
  let Q : (A → Bool) → R := fun z => MvPolynomial.eval (encodeBits 0 b (liftDisj A z)) p
  -- Every monomial either vanishes outside `A` or survives with degree `< r` on `A`.
  have hQ_mem : Q ∈ lowDegree R A (r - 1) := by
    refine eval_restrict_mem_lowDegree p
      (fun v z => encodeBit 0 b (liftDisj A z v)) live ?_ ?_ (r - 1) ?_
    · rintro (i | i) hv
      · have hi : i ∉ A := fun h => hv (mem_image.2 ⟨i, h, rfl⟩)
        exact ⟨0, funext fun z => by simp only [liftDisj, dite_eq_right hi, encodeBit_false]⟩
      · exact ⟨encodeBit 0 b (decide (i ∈ A)), funext fun z => by simp only [liftDisj]⟩
    · intro v hv
      rcases mem_image.1 hv with ⟨i, hi, rfl⟩
      exact ⟨0, b, ⟨i, hi⟩, funext fun z => by simp only [liftDisj, dite_eq_left hi]⟩
    · intro α hα
      by_cases hsub : pairSupport α ⊆ A
      · right
        have hcard_le : #(α.support ∩ live) ≤ #(pairSupport α) :=
          Finset.card_le_card_of_injOn pairCoord
            (fun _ hv => mem_image.2 ⟨_, (mem_inter.1 hv).1, rfl⟩)
            fun _ hv₁ _ hv₂ heq => by
              rcases mem_image.1 (mem_inter.1 hv₁).2 with ⟨i₁, _, rfl⟩
              rcases mem_image.1 (mem_inter.1 hv₂).2 with ⟨i₂, _, rfl⟩
              simpa [pairCoord] using heq
        exact hcard_le.trans (Nat.le_sub_one_of_lt (hg.small_support α hα hsub))
      · left
        obtain ⟨i, hi_mem, hi_notA⟩ := Finset.not_subset.1 hsub
        rcases mem_image.1 hi_mem with ⟨v, hv, hcoord⟩
        refine ⟨v, hv, fun z => ?_⟩
        cases v <;> simp only [pairCoord, Sum.elim_inl, Sum.elim_inr, id_eq] at hcoord <;>
          subst hcoord <;>
          simp only [liftDisj, dite_eq_right hi_notA, decide_eq_false hi_notA, encodeBit_false]
  have hQ_ne : Q (fun _ => false) ≠ 0 := by
    change MvPolynomial.eval (encodeBits 0 b (liftDisj A fun _ => false)) p ≠ 0
    rw [hg.eval_zero]
    exact hb
  -- Apply the Boolean Schwartz–Zippel lower bound on `A → Bool`.
  refine sum_err_ge_two_pow_sub_of_lowDegree hcardA' hr1 hrk hQ_mem hQ_ne
    (fun z => by split_ifs <;> simp) fun z hz hQz => ?_
  have hdisj : disjBool n (liftDisj A z) = false := by
    rw [disjBool_liftDisj]
    exact decide_eq_false fun hall => hz (funext hall)
  dsimp only [Q] at hQz
  simp only [hdisj, encodeBit_false, ite_eq_right hQz]

private theorem disjBool_badDeg_card_le {n S k r : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) R) (hS : p.support.card ≤ S)
    (hn_pos : 0 < n)
    [DecidablePred fun A : Finset (Fin n) =>
      ¬ ∀ α ∈ p.support, pairSupport α ⊆ A → #(pairSupport α) < r] :
    (#(((univ : Finset (Fin n)).powersetCard k).filter fun A =>
        ¬ ∀ α ∈ p.support, pairSupport α ⊆ A → #(pairSupport α) < r) : ℝ) ≤
      (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r * (#((univ : Finset (Fin n)).powersetCard k) : ℝ) := by
  let subs : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  have hsub_union :
      (subs.filter fun A => ¬ ∀ α ∈ p.support, pairSupport α ⊆ A → #(pairSupport α) < r) ⊆
        (p.support.filter fun α => r ≤ #(pairSupport α)).biUnion fun α =>
          subs.filter fun A => pairSupport α ⊆ A := by
    intro A hA
    simp only [mem_filter, not_forall, not_lt, mem_biUnion] at hA ⊢
    obtain ⟨α, hα, hsubA, hge⟩ := hA.2
    exact ⟨α, ⟨hα, hge⟩, hA.1, hsubA⟩
  have hcard_nat :
      #(subs.filter fun A => ¬ ∀ α ∈ p.support, pairSupport α ⊆ A → #(pairSupport α) < r) *
          n ^ r ≤ S * k ^ r * Nat.choose n k :=
    calc _ ≤ (∑ α ∈ p.support with r ≤ #(pairSupport α),
            #(subs.filter fun A => pairSupport α ⊆ A)) * n ^ r :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub_union).trans Finset.card_biUnion_le)
      _ = ∑ α ∈ p.support with r ≤ #(pairSupport α),
            #(subs.filter fun A => pairSupport α ⊆ A) * n ^ r := Finset.sum_mul _ _ _
      _ ≤ ∑ _α ∈ p.support with r ≤ #(pairSupport _α), k ^ r * Nat.choose n k :=
          Finset.sum_le_sum fun α hα =>
            card_powersetCard_subset_le (pairSupport α) (mem_filter.1 hα).2
      _ = #(p.support.filter fun α => r ≤ #(pairSupport α)) * (k ^ r * Nat.choose n k) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S * (k ^ r * Nat.choose n k) :=
          Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hS)
      _ = S * k ^ r * Nat.choose n k := by ring
  refine real_le_mul_div_pow (Nat.cast_pos.2 hn_pos) ?_
  rw [card_powersetCard_fin_real]
  exact_mod_cast hcard_nat

/-- **Exact finite degree-free sparsity–error tradeoff for `DISJ_n` over any commutative ring `R`**
with `0` = false and any `b ≠ 0` = true: for every `1 ≤ r ≤ k ≤ n`,
`1 ≤ (2 ^ r + 1) * ε + S * (k / n) ^ r`. -/
theorem disjBool_sparsity_error_tradeoff {b : R} (hb : b ≠ 0)
    {n S k r : ℕ} {ε : ℝ} (P : ProbPoly R (Fin n ⊕ Fin n))
    (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 b (disjBool n) ε)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (hkn : k ≤ n) :
    1 ≤ ((2 : ℝ) ^ r + 1) * ε + (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r := by
  classical
  let subs : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  have hsubs_pos : (0 : ℝ) < (#subs : ℝ) := card_powersetCard_fin_pos hkn
  let errInd (ω : P.Seed) (u : (Fin n ⊕ Fin n) → Bool) : ℝ :=
    if MvPolynomial.eval (encodeBits 0 b u) (P.poly ω) = encodeBit 0 b (disjBool n u)
      then 0 else 1
  have havg_upper := sum_subcube_errInd_le (k := k) P herr liftDisj
  let goodDeg (ω : P.Seed) (A : Finset (Fin n)) : Prop :=
    ∀ α ∈ (P.poly ω).support, pairSupport α ⊆ A → #(pairSupport α) < r
  let goodZero (ω : P.Seed) (A : Finset (Fin n)) : Prop :=
    MvPolynomial.eval (encodeBits 0 b (liftDisj A (fun _ => false))) (P.poly ω) = b
  -- Phase 1: Bound the total weight failing correctness at `0` or degree `< r`.
  have hbadZero_sum :
      ∑ A ∈ subs, ∑ ω : P.Seed, (if goodZero ω A then (0 : ℝ) else P.weight ω) ≤
        (#subs : ℝ) * ε := by
    calc ∑ A ∈ subs, ∑ ω : P.Seed, (if goodZero ω A then (0 : ℝ) else P.weight ω)
        ≤ ∑ _A ∈ subs, ε := Finset.sum_le_sum fun A _ => by
          have hd0 : disjBool n (liftDisj A (fun _ => false)) = true := by
            rw [disjBool_liftDisj]
            simp
          exact herr.sum_weight_eval_ne_le_of_true hd0
      _ = (#subs : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbadDeg_sum :
      ∑ A ∈ subs, ∑ ω : P.Seed, (if goodDeg ω A then (0 : ℝ) else P.weight ω) ≤
        (#subs : ℝ) * ((S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r) := by
    rw [Finset.sum_comm]
    calc ∑ ω : P.Seed, ∑ A ∈ subs, (if goodDeg ω A then (0 : ℝ) else P.weight ω)
        = ∑ ω : P.Seed, P.weight ω * (#(subs.filter fun A => ¬ goodDeg ω A) : ℝ) :=
          Finset.sum_congr rfl fun ω _ => sum_ite_not_eq_mul_card_filter subs (P.weight ω) _
      _ ≤ ∑ ω : P.Seed, P.weight ω * ((S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r * (#subs : ℝ)) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hw0 : P.weight ω = 0
          · simp [hw0]
          · exact mul_le_mul_of_nonneg_left
              (disjBool_badDeg_card_le (P.poly ω) (hS ω hw0) (by omega)) (P.weight_nonneg ω)
      _ = (#subs : ℝ) * ((S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r) := by
          rw [← Finset.sum_mul, P.sum_weight_eq_one, one_mul]
          ring
  -- Phase 2: Combine via union bound to lower bound the good subcube–seed mass.
  have hgood_mass :
      (#subs : ℝ) * (1 - ε - (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r) ≤
        ∑ A ∈ subs, ∑ ω : P.Seed, if DisjGoodSubcube b r (P.poly ω) A then P.weight ω else 0 := by
    have hpoint : ∑ A ∈ subs, ∑ ω : P.Seed, P.weight ω ≤
        (∑ A ∈ subs, ∑ ω : P.Seed, if DisjGoodSubcube b r (P.poly ω) A then P.weight ω else 0) +
        (∑ A ∈ subs, ∑ ω : P.Seed, if goodZero ω A then (0 : ℝ) else P.weight ω) +
        (∑ A ∈ subs, ∑ ω : P.Seed, if goodDeg ω A then (0 : ℝ) else P.weight ω) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun ω _ => ?_
      have hw := P.weight_nonneg ω
      split_ifs with hg
      all_goals try linarith
      exact absurd ⟨‹goodZero ω A›, ‹goodDeg ω A›⟩ hg
    have htot : ∑ _A ∈ subs, ∑ ω : P.Seed, P.weight ω = (#subs : ℝ) := by
      simp [P.sum_weight_eq_one]
    linarith
  -- Phase 3: Apply the subcube Schwartz–Zippel lower bound on every good pair and average.
  have hlow : (#subs : ℝ) * (1 - ε - (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r) * (2 : ℝ) ^ (k - r) ≤
      (#subs : ℝ) * (2 : ℝ) ^ k * ε := by
    calc (#subs : ℝ) * (1 - ε - (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r) * (2 : ℝ) ^ (k - r)
        ≤ (∑ A ∈ subs, ∑ ω : P.Seed, if DisjGoodSubcube b r (P.poly ω) A then P.weight ω else 0) *
            (2 : ℝ) ^ (k - r) := mul_le_mul_of_nonneg_right hgood_mass (by positivity)
      _ = ∑ A ∈ subs, ∑ ω : P.Seed,
            (if DisjGoodSubcube b r (P.poly ω) A then P.weight ω else 0) * (2 : ℝ) ^ (k - r) := by
          simp only [Finset.sum_mul]
      _ ≤ ∑ A ∈ subs, ∑ ω : P.Seed, P.weight ω * ∑ z : A → Bool, errInd ω (liftDisj A z) := by
          refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun ω _ => ?_
          split_ifs with hgood
          · exact mul_le_mul_of_nonneg_left
              (disjBool_good_subcube_err_lb hb (P.poly ω) A (mem_powersetCard.1 hA).2 hr1 hrk hgood)
              (P.weight_nonneg ω)
          · rw [zero_mul]
            exact mul_nonneg (P.weight_nonneg ω) (Finset.sum_nonneg fun _ _ => by
              dsimp only [errInd]
              split_ifs <;> norm_num)
      _ = ∑ A ∈ subs, ∑ z : A → Bool, ∑ ω : P.Seed, P.weight ω * errInd ω (liftDisj A z) :=
          Finset.sum_congr rfl fun A _ => sum_weight_mul_sum_comm univ P.weight _
      _ ≤ (#subs : ℝ) * (2 : ℝ) ^ k * ε := havg_upper
  have hdiv := div_pow_le_of_subcube_lb hsubs_pos hrk hlow
  linarith

/-- **Alman–Chattopadhyay–Williams (ITCS 2025, Theorem 4):** for every commutative ring `R`,
every `b ≠ 0 : R`, every function `f : ℝ → ℝ`, every real `d`, and every `e > 0`, there exists
`c ≥ 1` such that for all sufficiently large `n`, `disjBool n` (with `0` = false, `b` = true) has no
`R`-probabilistic polynomial (of arbitrary degree) simultaneously achieving sparsity
`≤ f c * 2 ^ (d * n / c)` and error `≤ f c / 2 ^ (e * n / c)`. -/
theorem not_exists_probPoly_disjBool {b : R} (hb : b ≠ 0)
    (f : ℝ → ℝ) {d e : ℝ} (he : 0 < e) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {S : ℕ} {ε : ℝ} (P : ProbPoly R (Fin n ⊕ Fin n)),
        (S : ℝ) ≤ f c * (2 : ℝ) ^ (d * (n : ℝ) / c) →
        ε ≤ f c / (2 : ℝ) ^ (e * (n : ℝ) / c) →
        P.SparsityLe S →
        ¬ P.ComputesWithError 0 b (disjBool n) ε := by
  let d' : ℝ := max 1 d
  have hd : 0 < d' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Phase 1: Choose subcube fraction `p`, constant `c ≥ 1`, and threshold `n₀`.
  let p : ℝ := min (1 / 2) ((2 : ℝ) ^ (-(3 * d' / e + 1)))
  have hp_pos : 0 < p := lt_min (by norm_num) (by positivity)
  have hp_half : p ≤ 1 / 2 := min_le_left _ _
  have hp_exp : (2 : ℝ) ^ (3 * d' / e) * p ≤ 1 / 2 := by
    calc (2 : ℝ) ^ (3 * d' / e) * p
        ≤ (2 : ℝ) ^ (3 * d' / e) * (2 : ℝ) ^ (-(3 * d' / e + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (2 : ℝ) ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
      _ = 1 / 2 := by norm_num
  let c : ℝ := max 1 (e / p)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := by linarith
  have hec_le_p : e / c ≤ p := by
    rw [div_le_iff₀ hc_pos]
    have h1 := (div_le_iff₀ hp_pos).1 (le_max_right (1 : ℝ) (e / p))
    linarith
  let F : ℝ := max 1 (f c)
  let rMin : ℕ := rMinOf (f c)
  refine ⟨c, hc1, ⌈(6 * (rMin : ℝ) + 18) * c / e⌉₊ + 1, fun n hn S ε P hS_bd hε_bd hS herr => ?_⟩
  -- Phase 2: Instantiate `r = ⌊e * n / (2 * c)⌋` and `k = ⌊p * n⌋` in the finite tradeoff.
  have hn_ge : (6 * (rMin : ℝ) + 18) * c / e ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge
  set r : ℕ := ⌊e * (n : ℝ) / (2 * c)⌋₊
  set k : ℕ := ⌊p * (n : ℝ)⌋₊
  have hen_ge : 3 * (rMin : ℝ) + 9 ≤ e * (n : ℝ) / (2 * c) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ he).1 hn_ge
    linarith
  have hr_ge_min : rMin ≤ r := Nat.le_floor (by linarith)
  have hr_upper : (r : ℝ) ≤ e * (n : ℝ) / (2 * c) := Nat.floor_le (by positivity)
  have hr_lower : e * (n : ℝ) / (3 * c) ≤ (r : ℝ) := floor_half_ge_third (by linarith)
  have hrk : r ≤ k := Nat.floor_mono (by
    have he2c : e / (2 * c) ≤ p := by
      have h1 : e / (2 * c) = (e / c) / 2 := by ring
      linarith
    calc e * (n : ℝ) / (2 * c) = (e / (2 * c)) * (n : ℝ) := by ring
      _ ≤ p * (n : ℝ) := mul_le_mul_of_nonneg_right he2c hn_pos.le)
  have hkn : k ≤ n := Nat.floor_le_of_le (by nlinarith)
  have htrade := disjBool_sparsity_error_tradeoff hb P hS herr
    ((one_le_rMinOf (f c)).trans hr_ge_min) hrk hkn
  -- Phase 3: Bound both terms below `1 / 4` and `1 / 8`, contradicting `1 ≤ ...`.
  obtain ⟨h2r_ge, hterm1⟩ := term1_exp_le_quarter_of_rMin hr_ge_min hr_upper hε_bd
  have hterm2 : (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r ≤ 1 / 8 := by
    have hkn_le : (k : ℝ) / (n : ℝ) ≤ p := (div_le_iff₀ hn_pos).2 (Nat.floor_le (by positivity))
    have hS_le : (S : ℝ) ≤ F * ((2 : ℝ) ^ (3 * d' / e)) ^ r :=
      sparsity_le_mul_rpow_r hd he hc_pos (le_trans zero_le_one (le_max_left _ _))
        (sparsity_le_max_one_rpow hn_pos.le hc_pos hS_bd) hr_lower
    calc (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r
        ≤ (F * ((2 : ℝ) ^ (3 * d' / e)) ^ r) * p ^ r := by gcongr
      _ = F * ((2 : ℝ) ^ (3 * d' / e) * p) ^ r := by rw [mul_assoc, ← mul_pow]
      _ ≤ 1 / 8 := mul_pow_le_eighth (by positivity) (by positivity) hp_exp h2r_ge
  linarith

/-! ### 3. Bitwise complements `COMP_n` lower bounds (ITCS 2025, Theorem 5) -/

/-- Embed `z : A → Bool` with outside choice `w : Fin n → Bool` into `COMP_n`:
for `i ∈ A`, `(x_i, y_i) = (z i, true)` (complements iff `z i = false`);
for `i ∉ A`, `(x_i, y_i) = (w i, !(w i))` (always complements, killing each monomial coordinate
outside `A` with probability at least `1 / 2`). -/
private def liftComp {n : ℕ} (A : Finset (Fin n)) (w : Fin n → Bool) (z : A → Bool) :
    (Fin n ⊕ Fin n) → Bool
  | .inl i => if h : i ∈ A then z ⟨i, h⟩ else w i
  | .inr i => if i ∈ A then true else !(w i)

private theorem compBool_liftComp {n : ℕ} (A : Finset (Fin n)) (w : Fin n → Bool) (z : A → Bool) :
    compBool n (liftComp A w z) = decide (∀ j : A, z j = false) := by
  rw [compBool, decide_eq_decide]
  constructor
  · intro h j
    have hj := h j.val
    simp only [liftComp, dite_eq_left j.property, ite_eq_left j.property] at hj
    cases hz : z j with
    | false => rfl
    | true => exact absurd hz hj
  · intro h i
    by_cases hi : i ∈ A
    · simp only [liftComp, dite_eq_left hi, ite_eq_left hi, h ⟨i, hi⟩, ne_eq,
        Bool.false_eq_true, not_false_eq_true]
    · simp only [liftComp, dite_eq_right hi, ite_eq_right hi]
      cases w i <;> decide

/-- For any fixed `A : Finset (Fin n)` and monomial `α` with `m := #(pairSupport α \ A)` outside
coordinates, at most `2 ^ (n - m)` choices of `w : Fin n → Bool` avoid killing `α` under
`liftComp A w`. -/
private theorem card_survive_comp_outside_le {n : ℕ} (A : Finset (Fin n))
    (α : (Fin n ⊕ Fin n) →₀ ℕ) :
    #(univ.filter fun w : Fin n → Bool =>
      ∀ v ∈ α.support, pairCoord v ∉ A →
        (match v with | .inl i => w i | .inr i => !(w i)) = true) *
      2 ^ #(pairSupport α \ A) ≤ 2 ^ n := by
  classical
  -- Each `i ∈ pairSupport α \ A` comes from a variable in `α.support` that forces `w i`.
  have hforce : ∀ i ∈ pairSupport α \ A,
      ∃ b : Bool, ∀ w : Fin n → Bool,
        (∀ v ∈ α.support, pairCoord v ∉ A →
          (match v with | .inl j => w j | .inr j => !(w j)) = true) → w i = b := by
    intro i hi
    rcases mem_image.1 (mem_sdiff.1 hi).1 with ⟨v, hv, hcoord⟩
    have hiA : i ∉ A := (mem_sdiff.1 hi).2
    cases v with
    | inl j =>
      simp only [pairCoord, Sum.elim_inl, id_eq] at hcoord
      subst hcoord
      exact ⟨true, fun w hw => hw (.inl j) hv hiA⟩
    | inr j =>
      simp only [pairCoord, Sum.elim_inr, id_eq] at hcoord
      subst hcoord
      refine ⟨false, fun w hw => ?_⟩
      have h := hw (.inr j) hv hiA
      simpa only [Bool.not_eq_true'] using h
  choose forcedBit hforced using hforce
  let S := pairSupport α \ A
  let surv := univ.filter fun w : Fin n → Bool =>
    ∀ v ∈ α.support, pairCoord v ∉ A →
      (match v with | .inl i => w i | .inr i => !(w i)) = true
  -- Restricting `w ∈ surv` to `univ \ S` is injective, bounding `#surv ≤ 2 ^ (n - #S)`.
  have hinj : #surv ≤ Fintype.card ((univ \ S : Finset (Fin n)) → Bool) := by
    have h := Finset.card_le_card_of_injOn
      (s := surv) (t := (univ : Finset ((univ \ S : Finset (Fin n)) → Bool)))
      (fun (w : Fin n → Bool) (j : {i : Fin n // i ∈ univ \ S}) => w j.val)
      (fun _ _ => mem_univ _)
      (fun w₁ hw₁ w₂ hw₂ heq => by
        funext i
        by_cases hi : i ∈ S
        · rw [hforced i hi w₁ (mem_filter.1 (Finset.mem_coe.1 hw₁)).2,
            hforced i hi w₂ (mem_filter.1 (Finset.mem_coe.1 hw₂)).2]
        · exact congrFun heq ⟨i, mem_sdiff.2 ⟨mem_univ i, hi⟩⟩)
    simpa only [Finset.card_univ] using h
  have hcard_rhs : Fintype.card ((univ \ S : Finset (Fin n)) → Bool) = 2 ^ (n - #S) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_sdiff,
      Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hS_le : #S ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  calc #surv * 2 ^ #S ≤ 2 ^ (n - #S) * 2 ^ #S := Nat.mul_le_mul_right _ (hcard_rhs ▸ hinj)
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hS_le]

/-- Every heavy monomial (`D ≤ #(pairSupport α)`) of `p` is killed outside `A` by `w`. -/
private abbrev CompGoodHeavy {n : ℕ} (D : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) R)
    (A : Finset (Fin n)) (w : BitString n) : Prop :=
  ∀ α ∈ p.support, D ≤ #(pairSupport α) →
    ∃ v ∈ α.support, pairCoord v ∉ A ∧
      (match v with | .inl i => w i | .inr i => !(w i)) = false

/-- Every light monomial (`#(pairSupport α) < D`) of `p` meets `A` in fewer than `r` indices. -/
private abbrev CompGoodLight {n : ℕ} (D r : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) R)
    (A : Finset (Fin n)) : Prop :=
  ∀ α ∈ p.support, #(pairSupport α) < D → #(pairSupport α ∩ A) < r

/-- `p` evaluates to `b` at the all-`false` point of the `COMP_n` subcube `(A, w)`. -/
private abbrev CompGoodZero {n : ℕ} (b : R) (p : MvPolynomial (Fin n ⊕ Fin n) R)
    (A : Finset (Fin n)) (w : BitString n) : Prop :=
  MvPolynomial.eval (encodeBits 0 b (liftComp A w (fun _ => false))) p = b

/-- Combined good event for `p` on the `COMP_n` subcube `(A, w)`: correctness at the all-`false`
point, killing of all heavy monomials outside `A`, and degree shrinkage of all light monomials. -/
private structure CompGoodSubcube {n : ℕ} (b : R) (D r : ℕ)
    (p : MvPolynomial (Fin n ⊕ Fin n) R) (A : Finset (Fin n)) (w : BitString n) : Prop where
  eval_zero : CompGoodZero b p A w
  heavy_killed : CompGoodHeavy D p A w
  light_small_inter : CompGoodLight D r p A

private theorem compBool_good_subcube_err_lb [DecidableEq R] {b : R} (hb : b ≠ 0)
    {n D k r : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) R) (A : Finset (Fin n)) (hcardA : #A = k)
    (w : BitString n) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hg : CompGoodSubcube b D r p A w) :
    (2 : ℝ) ^ (k - r) ≤ ∑ z : A → Bool,
      (if MvPolynomial.eval (encodeBits 0 b (liftComp A w z)) p =
          encodeBit 0 b (compBool n (liftComp A w z)) then (0 : ℝ) else 1) := by
  have hcardA' : Fintype.card A = k := by rw [Fintype.card_coe, hcardA]
  let live : Finset (Fin n ⊕ Fin n) := A.image Sum.inl
  let Q : (A → Bool) → R := fun z => MvPolynomial.eval (encodeBits 0 b (liftComp A w z)) p
  -- Heavy monomials vanish outside `A` while light monomials restrict to degree `< r` on `A`.
  have hQ_mem : Q ∈ lowDegree R A (r - 1) := by
    refine eval_restrict_mem_lowDegree p
      (fun v z => encodeBit 0 b (liftComp A w z v)) live ?_ ?_ (r - 1) ?_
    · rintro (i | i) hv
      · have hi : i ∉ A := fun h => hv (mem_image.2 ⟨i, h, rfl⟩)
        exact ⟨encodeBit 0 b (w i), funext fun z => by simp only [liftComp, dite_eq_right hi]⟩
      · exact ⟨encodeBit 0 b (if i ∈ A then true else !(w i)),
          funext fun z => by simp only [liftComp]⟩
    · intro v hv
      rcases mem_image.1 hv with ⟨i, hi, rfl⟩
      exact ⟨0, b, ⟨i, hi⟩, funext fun z => by simp only [liftComp, dite_eq_left hi]⟩
    · intro α hα
      by_cases hDα : D ≤ #(pairSupport α)
      · left
        obtain ⟨v, hv, hvOut, hvFalse⟩ := hg.heavy_killed α hα hDα
        refine ⟨v, hv, fun z => ?_⟩
        cases v <;> simp only [pairCoord, Sum.elim_inl, Sum.elim_inr, id_eq] at hvOut <;>
          simp only [liftComp, dite_eq_right hvOut, ite_eq_right hvOut, hvFalse, encodeBit_false]
      · right
        have hcard_le : #(α.support ∩ live) ≤ #(pairSupport α ∩ A) :=
          Finset.card_le_card_of_injOn pairCoord
            (fun _ hv => by
              rcases mem_image.1 (mem_inter.1 hv).2 with ⟨i, hi, rfl⟩
              exact mem_inter.2 ⟨mem_image.2 ⟨.inl i, (mem_inter.1 hv).1, rfl⟩, hi⟩)
            fun _ hv₁ _ hv₂ heq => by
              rcases mem_image.1 (mem_inter.1 hv₁).2 with ⟨i₁, _, rfl⟩
              rcases mem_image.1 (mem_inter.1 hv₂).2 with ⟨i₂, _, rfl⟩
              simpa [pairCoord] using heq
        exact hcard_le.trans
          (Nat.le_sub_one_of_lt (hg.light_small_inter α hα (Nat.lt_of_not_ge hDα)))
  have hQ_ne : Q (fun _ => false) ≠ 0 := by
    change MvPolynomial.eval (encodeBits 0 b (liftComp A w fun _ => false)) p ≠ 0
    rw [hg.eval_zero]
    exact hb
  -- Apply the Boolean Schwartz–Zippel lower bound on `A → Bool`.
  refine sum_err_ge_two_pow_sub_of_lowDegree hcardA' hr1 hrk hQ_mem hQ_ne
    (fun z => by split_ifs <;> simp) fun z hz hQz => ?_
  have hcomp : compBool n (liftComp A w z) = false := by
    rw [compBool_liftComp]
    exact decide_eq_false fun hall => hz (funext hall)
  dsimp only [Q] at hQz
  simp only [hcomp, encodeBit_false, ite_eq_right hQz]

private theorem compBool_badHeavy_card_le {n S D k : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) R) (hS : p.support.card ≤ S)
    (A : Finset (Fin n)) (hcardA : #A = k)
    [DecidablePred fun w : BitString n => ¬ CompGoodHeavy D p A w] :
    (#(univ.filter fun w : BitString n => ¬ CompGoodHeavy D p A w) : ℝ) ≤
      (S : ℝ) / (2 : ℝ) ^ (D - k) * (2 : ℝ) ^ n := by
  have hsub_union :
      (univ.filter fun w : BitString n => ¬ CompGoodHeavy D p A w) ⊆
        (p.support.filter fun α => D ≤ #(pairSupport α)).biUnion fun α =>
          univ.filter fun w : BitString n =>
            ∀ v ∈ α.support, pairCoord v ∉ A →
              (match v with | .inl i => w i | .inr i => !(w i)) = true := by
    intro w hw
    rw [mem_filter] at hw
    simp only [CompGoodHeavy, not_forall, not_exists, not_and, Bool.not_eq_false] at hw
    obtain ⟨α, hα, hDα, hsurv⟩ := hw.2
    exact mem_biUnion.2 ⟨α, mem_filter.2 ⟨hα, hDα⟩, mem_filter.2 ⟨mem_univ _, hsurv⟩⟩
  have hcard_nat :
      #(univ.filter fun w : BitString n => ¬ CompGoodHeavy D p A w) * 2 ^ (D - k) ≤ S * 2 ^ n :=
    calc _ ≤ (∑ α ∈ p.support with D ≤ #(pairSupport α),
            #(univ.filter fun w : BitString n =>
              ∀ v ∈ α.support, pairCoord v ∉ A →
                (match v with | .inl i => w i | .inr i => !(w i)) = true)) * 2 ^ (D - k) :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub_union).trans Finset.card_biUnion_le)
      _ = ∑ α ∈ p.support with D ≤ #(pairSupport α),
            #(univ.filter fun w : BitString n =>
              ∀ v ∈ α.support, pairCoord v ∉ A →
                (match v with | .inl i => w i | .inr i => !(w i)) = true) * 2 ^ (D - k) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _α ∈ p.support with D ≤ #(pairSupport _α), 2 ^ n :=
          Finset.sum_le_sum fun α hα => by
            have hDα : D ≤ #(pairSupport α) := (mem_filter.1 hα).2
            have hdiff_ge : D - k ≤ #(pairSupport α \ A) := by
              have hle := Finset.le_card_sdiff A (pairSupport α)
              omega
            exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hdiff_ge)).trans
              (card_survive_comp_outside_le A α)
      _ = #(p.support.filter fun α => D ≤ #(pairSupport α)) * 2 ^ n := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S * 2 ^ n := Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hS)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast hcard_nat

private theorem compBool_badLight_card_le {n S D k r : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) R) (hS : p.support.card ≤ S)
    (hn_pos : 0 < n)
    [DecidablePred fun A : Finset (Fin n) => ¬ CompGoodLight D r p A] :
    (#(((univ : Finset (Fin n)).powersetCard k).filter fun A => ¬ CompGoodLight D r p A) : ℝ) ≤
      (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r *
        (#((univ : Finset (Fin n)).powersetCard k) : ℝ) := by
  let subs : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  have hsub_union :
      (subs.filter fun A => ¬ CompGoodLight D r p A) ⊆
        (p.support.filter fun α => #(pairSupport α) < D).biUnion fun α =>
          subs.filter fun A => r ≤ #(pairSupport α ∩ A) := by
    intro A hA
    simp only [CompGoodLight, mem_filter, not_forall, not_lt, mem_biUnion] at hA ⊢
    obtain ⟨α, hα, hltD, hge⟩ := hA.2
    exact ⟨α, ⟨hα, hltD⟩, hA.1, hge⟩
  have hcard_nat :
      #(subs.filter fun A => ¬ CompGoodLight D r p A) * n ^ r ≤
        S * Nat.choose D r * k ^ r * Nat.choose n k :=
    calc _ ≤ (∑ α ∈ p.support with #(pairSupport α) < D,
            #(subs.filter fun A => r ≤ #(pairSupport α ∩ A))) * n ^ r :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub_union).trans Finset.card_biUnion_le)
      _ = ∑ α ∈ p.support with #(pairSupport α) < D,
            #(subs.filter fun A => r ≤ #(pairSupport α ∩ A)) * n ^ r := Finset.sum_mul _ _ _
      _ ≤ ∑ _α ∈ p.support with #(pairSupport _α) < D,
            Nat.choose D r * k ^ r * Nat.choose n k :=
          Finset.sum_le_sum fun α hα =>
            (card_powersetCard_inter_ge_le (pairSupport α)).trans
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.choose_le_choose r (mem_filter.1 hα).2.le)))
      _ = #(p.support.filter fun α => #(pairSupport α) < D) *
            (Nat.choose D r * k ^ r * Nat.choose n k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S * (Nat.choose D r * k ^ r * Nat.choose n k) :=
          Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hS)
      _ = S * Nat.choose D r * k ^ r * Nat.choose n k := by ring
  refine real_le_mul_div_pow (Nat.cast_pos.2 hn_pos) ?_
  rw [card_powersetCard_fin_real]
  exact_mod_cast hcard_nat

private theorem compBool_goodMass_lb {b : R}
    {n S D k r : ℕ} {ε : ℝ} (P : ProbPoly R (Fin n ⊕ Fin n))
    (hS : P.SparsityLe S) (herr : P.ComputesWithError 0 b (compBool n) ε)
    (hn_pos : 0 < n)
    [∀ A w ω, Decidable (CompGoodSubcube b D r (P.poly ω) A w)] :
    (#((univ : Finset (Fin n)).powersetCard k) : ℝ) * (2 : ℝ) ^ n *
        (1 - ε - (S : ℝ) / (2 : ℝ) ^ (D - k) -
          (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r) ≤
      ∑ A ∈ (univ : Finset (Fin n)).powersetCard k, ∑ w : BitString n, ∑ ω : P.Seed,
        if CompGoodSubcube b D r (P.poly ω) A w then P.weight ω else 0 := by
  classical
  set subs : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  set badH : ℝ := (S : ℝ) / (2 : ℝ) ^ (D - k)
  set badL : ℝ := (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r
  -- Phase 1: Bound the total weight failing correctness at the all-`false` point of `A`.
  have hZ : ∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
      (if CompGoodZero b (P.poly ω) A w then (0 : ℝ) else P.weight ω) ≤
        (#subs : ℝ) * (2 : ℝ) ^ n * ε :=
    calc _ ≤ ∑ _A ∈ subs, ∑ _w : BitString n, ε :=
          Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun w _ =>
            herr.sum_weight_eval_ne_le_of_true (by rw [compBool_liftComp]; simp)
      _ = (#subs : ℝ) * (2 : ℝ) ^ n * ε := by
          simp only [sum_const_bitString]
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  -- Phase 2: Bound the total weight failing the heavy-monomial killing event.
  have hH : ∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
      (if CompGoodHeavy D (P.poly ω) A w then (0 : ℝ) else P.weight ω) ≤
        (#subs : ℝ) * (2 : ℝ) ^ n * badH :=
    calc _ = ∑ A ∈ subs, ∑ ω : P.Seed,
            P.weight ω *
              (#(univ.filter fun w : BitString n => ¬ CompGoodHeavy D (P.poly ω) A w) : ℝ) :=
          Finset.sum_congr rfl fun A _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ω _ =>
              sum_ite_not_eq_mul_card_filter (univ : Finset (BitString n)) (P.weight ω) _
      _ ≤ ∑ A ∈ subs, ∑ ω : P.Seed, P.weight ω * (badH * (2 : ℝ) ^ n) :=
          Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun ω _ => by
            by_cases hw0 : P.weight ω = 0
            · simp [hw0]
            · exact mul_le_mul_of_nonneg_left
                (compBool_badHeavy_card_le (P.poly ω) (hS ω hw0) A (mem_powersetCard.1 hA).2)
                (P.weight_nonneg ω)
      _ = (#subs : ℝ) * (2 : ℝ) ^ n * badH := by
          simp only [← Finset.sum_mul, P.sum_weight_eq_one, one_mul, Finset.sum_const,
            nsmul_eq_mul]
          ring
  -- Phase 3: Bound the total weight failing light-monomial degree shrinkage.
  have hL : ∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
      (if CompGoodLight D r (P.poly ω) A then (0 : ℝ) else P.weight ω) ≤
        (#subs : ℝ) * (2 : ℝ) ^ n * badL :=
    calc _ = ∑ A ∈ subs, (2 : ℝ) ^ n *
            ∑ ω : P.Seed,
              (if CompGoodLight D r (P.poly ω) A then (0 : ℝ) else P.weight ω) :=
          Finset.sum_congr rfl fun A _ => sum_const_bitString n _
      _ = (2 : ℝ) ^ n * ∑ ω : P.Seed,
            P.weight ω *
              (#(subs.filter fun A => ¬ CompGoodLight D r (P.poly ω) A) : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          exact congrArg ((2 : ℝ) ^ n * ·) (Finset.sum_congr rfl fun ω _ =>
            sum_ite_not_eq_mul_card_filter subs (P.weight ω) _)
      _ ≤ (2 : ℝ) ^ n * ∑ ω : P.Seed, P.weight ω * (badL * (#subs : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => by
            by_cases hw0 : P.weight ω = 0
            · simp [hw0]
            · exact mul_le_mul_of_nonneg_left
                (compBool_badLight_card_le (P.poly ω) (hS ω hw0) hn_pos)
                (P.weight_nonneg ω)) (by positivity)
      _ = (#subs : ℝ) * (2 : ℝ) ^ n * badL := by
          rw [← Finset.sum_mul, P.sum_weight_eq_one, one_mul]
          ring
  -- Phase 4: Combine all three bad-event bounds by pointwise union bound.
  have hpoint :
      ∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed, P.weight ω ≤
        (∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
          if CompGoodSubcube b D r (P.poly ω) A w then P.weight ω else 0) +
        (∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
          if CompGoodZero b (P.poly ω) A w then (0 : ℝ) else P.weight ω) +
        (∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
          if CompGoodHeavy D (P.poly ω) A w then (0 : ℝ) else P.weight ω) +
        (∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
          if CompGoodLight D r (P.poly ω) A then (0 : ℝ) else P.weight ω) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun ω _ => ?_
    have hw := P.weight_nonneg ω
    split_ifs with hg
    all_goals try linarith
    exact absurd ⟨‹CompGoodZero b (P.poly ω) A w›, ‹CompGoodHeavy D (P.poly ω) A w›,
      ‹CompGoodLight D r (P.poly ω) A›⟩ hg
  have htot : ∑ _A ∈ subs, ∑ _w : BitString n, ∑ ω : P.Seed, P.weight ω =
      (#subs : ℝ) * (2 : ℝ) ^ n := by
    simp only [P.sum_weight_eq_one, sum_const_bitString, mul_one]
    rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- **Exact finite degree-free sparsity–error tradeoff for `COMP_n` over any commutative ring `R`**
with `0` = false and any `b ≠ 0` = true: for every `1 ≤ r ≤ k ≤ n` and cutoff `D`,
`1 ≤ (2 ^ r + 1) * ε + S / 2 ^ (D - k) + S * Nat.choose D r * (k / n) ^ r`.
When `D < k`, the heavy term is `S` because natural subtraction truncates to zero. -/
theorem compBool_sparsity_error_tradeoff {b : R} (hb : b ≠ 0)
    {n S D k r : ℕ} {ε : ℝ} (P : ProbPoly R (Fin n ⊕ Fin n))
    (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 b (compBool n) ε)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (hkn : k ≤ n) :
    1 ≤ ((2 : ℝ) ^ r + 1) * ε + (S : ℝ) / (2 : ℝ) ^ (D - k) +
      (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r := by
  classical
  let subs : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  have hsubs_pos : (0 : ℝ) < (#subs : ℝ) * (2 : ℝ) ^ n :=
    mul_pos (card_powersetCard_fin_pos hkn) (by positivity)
  let errInd (ω : P.Seed) (u : (Fin n ⊕ Fin n) → Bool) : ℝ :=
    if MvPolynomial.eval (encodeBits 0 b u) (P.poly ω) = encodeBit 0 b (compBool n u)
      then 0 else 1
  -- Phase 1: Upper bound total subcube errors across all `(A, w)` by `#subs * 2^n * 2^k * ε`.
  have havg_upper :
      ∑ A ∈ subs, ∑ w : BitString n, ∑ z : A → Bool, ∑ ω : P.Seed,
          P.weight ω * errInd ω (liftComp A w z) ≤
        (#subs : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ k * ε := by
    calc ∑ A ∈ subs, ∑ w : BitString n, ∑ z : A → Bool, ∑ ω : P.Seed,
            P.weight ω * errInd ω (liftComp A w z)
        = ∑ w : BitString n, ∑ A ∈ subs, ∑ z : A → Bool, ∑ ω : P.Seed,
            P.weight ω * errInd ω (liftComp A w z) := Finset.sum_comm
      _ ≤ ∑ _w : BitString n, (#subs : ℝ) * (2 : ℝ) ^ k * ε :=
          Finset.sum_le_sum fun w _ => sum_subcube_errInd_le P herr (fun A z => liftComp A w z)
      _ = (#subs : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ k * ε := by
          rw [sum_const_bitString]
          ring
  -- Phase 2: Lower bound errors on every good `(A, w, ω)` triple and divide by `#subs * 2^(n+k-r)`.
  set badH : ℝ := (S : ℝ) / (2 : ℝ) ^ (D - k)
  set badL : ℝ := (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r
  have hgood_mass := compBool_goodMass_lb (D := D) (k := k) (r := r) P hS herr (by omega)
  have hlow : (#subs : ℝ) * (2 : ℝ) ^ n * (1 - ε - badH - badL) * (2 : ℝ) ^ (k - r) ≤
      (#subs : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ k * ε := by
    calc (#subs : ℝ) * (2 : ℝ) ^ n * (1 - ε - badH - badL) * (2 : ℝ) ^ (k - r)
        ≤ (∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
            if CompGoodSubcube b D r (P.poly ω) A w then P.weight ω else 0) *
            (2 : ℝ) ^ (k - r) := mul_le_mul_of_nonneg_right hgood_mass (by positivity)
      _ = ∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
            (if CompGoodSubcube b D r (P.poly ω) A w then P.weight ω else 0) *
              (2 : ℝ) ^ (k - r) := by simp only [Finset.sum_mul]
      _ ≤ ∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
            P.weight ω * ∑ z : A → Bool, errInd ω (liftComp A w z) := by
          refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun w _ =>
            Finset.sum_le_sum fun ω _ => ?_
          split_ifs with hg
          · exact mul_le_mul_of_nonneg_left
              (compBool_good_subcube_err_lb hb (P.poly ω) A (mem_powersetCard.1 hA).2 w hr1 hrk hg)
              (P.weight_nonneg ω)
          · rw [zero_mul]
            exact mul_nonneg (P.weight_nonneg ω) (Finset.sum_nonneg fun _ _ => by
              dsimp only [errInd]
              split_ifs <;> norm_num)
      _ = ∑ A ∈ subs, ∑ w : BitString n, ∑ z : A → Bool, ∑ ω : P.Seed,
            P.weight ω * errInd ω (liftComp A w z) :=
          Finset.sum_congr rfl fun A _ =>
            Finset.sum_congr rfl fun w _ => sum_weight_mul_sum_comm univ P.weight _
      _ ≤ (#subs : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ k * ε := havg_upper
  have hdiv := div_pow_le_of_subcube_lb hsubs_pos hrk hlow
  linarith

private theorem compBool_heavy_term_le {S n k D rMin : ℕ} {d e c F : ℝ}
    (hF1 : 1 ≤ F) (hkD : k ≤ D) (hrMin_pow : 8 * F ≤ (2 : ℝ) ^ rMin)
    (hdn_ge : (rMin : ℝ) + 2 ≤ d * (n : ℝ) / c)
    (hD_gt : (e + 3 * d) * (n : ℝ) / c - 1 < (D : ℝ))
    (hk_le : (k : ℝ) ≤ e * (n : ℝ) / c)
    (hS_bd : (S : ℝ) ≤ F * (2 : ℝ) ^ (d * (n : ℝ) / c)) :
    (S : ℝ) / (2 : ℝ) ^ (D - k) ≤ 1 / 8 := by
  have hsplit : (e + 3 * d) * (n : ℝ) / c - e * (n : ℝ) / c = 3 * (d * (n : ℝ) / c) := by ring
  have hDk_lower : 2 * (d * (n : ℝ) / c) ≤ ((D - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkD]
    linarith
  have h2Dk_ge : (2 : ℝ) ^ (d * (n : ℝ) / c) * (2 : ℝ) ^ (d * (n : ℝ) / c) ≤
      (2 : ℝ) ^ (D - k) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2dn_ge : 8 * F ≤ (2 : ℝ) ^ (d * (n : ℝ) / c) := by
    refine hrMin_pow.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc (S : ℝ) / (2 : ℝ) ^ (D - k)
      ≤ (F * (2 : ℝ) ^ (d * (n : ℝ) / c)) /
          ((2 : ℝ) ^ (d * (n : ℝ) / c) * (2 : ℝ) ^ (d * (n : ℝ) / c)) :=
        div_le_div₀ (by positivity) hS_bd (by positivity) h2Dk_ge
    _ = F / (2 : ℝ) ^ (d * (n : ℝ) / c) := by
        have hne : (2 : ℝ) ^ (d * (n : ℝ) / c) ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ F / (8 * F) := div_le_div_of_nonneg_left (by positivity) (by positivity) h2dn_ge
    _ = 1 / 8 := by field_simp [show F ≠ 0 by linarith]

/-- **Alman–Chattopadhyay–Williams ([AlmanChattopadhyayWilliams2025], Theorem 5):** for every
commutative ring `R`, every `b ≠ 0 : R`, every function `f : ℝ → ℝ`, every real `d`, and every
`e > 0`, there exists `c ≥ 1` such that for all sufficiently large `n`, `compBool n` (with
`0` = false, `b` = true) has no `R`-probabilistic polynomial (of arbitrary degree) simultaneously
achieving sparsity `≤ f c * 2 ^ (d * n / c)` and error `≤ f c / 2 ^ (e * n / c)`. -/
theorem not_exists_probPoly_compBool {b : R} (hb : b ≠ 0)
    (f : ℝ → ℝ) {d e : ℝ} (he : 0 < e) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {S : ℕ} {ε : ℝ} (P : ProbPoly R (Fin n ⊕ Fin n)),
        (S : ℝ) ≤ f c * (2 : ℝ) ^ (d * (n : ℝ) / c) →
        ε ≤ f c / (2 : ℝ) ^ (e * (n : ℝ) / c) →
        P.SparsityLe S →
        ¬ P.ComputesWithError 0 b (compBool n) ε := by
  let d' : ℝ := max 1 d
  have hd : 0 < d' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Phase 1: Choose constant `c ≥ 1` and threshold `n₀` from `(d', e, f)`.
  let c : ℝ := max 1 (max (e + 3 * d') (18 * (e + 3 * d') * (2 : ℝ) ^ (3 * d' / e)))
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := by linarith
  have hc_ge_ed : e + 3 * d' ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hc_ge_big : 18 * (e + 3 * d') * (2 : ℝ) ^ (3 * d' / e) ≤ c :=
    (le_max_right _ _).trans (le_max_right _ _)
  let F : ℝ := max 1 (f c)
  let rMin : ℕ := rMinOf (f c)
  let n0 : ℕ := max (⌈(6 * (rMin : ℝ) + 18) * c / e⌉₊ + 1) (⌈((rMin : ℝ) + 2) * c / d'⌉₊ + 1)
  refine ⟨c, hc1, n0, fun n hn S ε P hS_bd hε_bd hS herr => ?_⟩
  -- Phase 2: Set `r = ⌊e * n / (2 * c)⌋`, `k = ⌊e * n / c⌋`, `D = ⌊(e + 3 * d') * n / c⌋`.
  have hn_e : (6 * (rMin : ℝ) + 18) * c / e ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_left _ _).trans hn))
  have hn_d : ((rMin : ℝ) + 2) * c / d' ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_e
  set r : ℕ := ⌊e * (n : ℝ) / (2 * c)⌋₊
  set k : ℕ := ⌊e * (n : ℝ) / c⌋₊
  set D : ℕ := ⌊(e + 3 * d') * (n : ℝ) / c⌋₊
  have hbase_e := (div_le_iff₀ he).1 hn_e
  have hbase_d := (div_le_iff₀ hd).1 hn_d
  have hen_ge : 3 * (rMin : ℝ) + 9 ≤ e * (n : ℝ) / (2 * c) :=
    (le_div_iff₀ (by positivity)).2 (by linarith)
  have hdn_ge : (rMin : ℝ) + 2 ≤ d' * (n : ℝ) / c :=
    (le_div_iff₀ hc_pos).2 (by linarith)
  have hr_ge_min : rMin ≤ r := Nat.le_floor (by linarith)
  have hr1 : 1 ≤ r := (one_le_rMinOf (f c)).trans hr_ge_min
  have hr_upper : (r : ℝ) ≤ e * (n : ℝ) / (2 * c) := Nat.floor_le (by positivity)
  have hr_lower : e * (n : ℝ) / (3 * c) ≤ (r : ℝ) := floor_half_ge_third (by linarith)
  have hrk : r ≤ k := Nat.floor_mono (by
    have : 0 ≤ e * (n : ℝ) / c := by positivity
    linarith [show e * (n : ℝ) / (2 * c) = (e * (n : ℝ) / c) / 2 by ring])
  have hkD : k ≤ D := Nat.floor_mono (div_le_div_of_nonneg_right (by nlinarith) hc_pos.le)
  have hDn : D ≤ n := Nat.floor_le_of_le (by
    rw [div_le_iff₀ hc_pos, mul_comm (n : ℝ) c]
    exact mul_le_mul_of_nonneg_right hc_ge_ed hn_pos.le)
  have htrade := compBool_sparsity_error_tradeoff hb (D := D) P hS herr hr1 hrk (hkD.trans hDn)
  -- Phase 3: Bound all three tradeoff terms below `1 / 4`, `1 / 8`, and `1 / 8`.
  obtain ⟨h2r_ge, hterm1⟩ := term1_exp_le_quarter_of_rMin hr_ge_min hr_upper hε_bd
  have hS_F : (S : ℝ) ≤ F * (2 : ℝ) ^ (d' * (n : ℝ) / c) :=
    sparsity_le_max_one_rpow hn_pos.le hc_pos hS_bd
  have hterm2 : (S : ℝ) / (2 : ℝ) ^ (D - k) ≤ 1 / 8 :=
    compBool_heavy_term_le (le_max_left _ _) hkD (eight_mul_le_two_pow_rMin F) hdn_ge
      (Nat.sub_one_lt_floor _) (Nat.floor_le (by positivity)) hS_F
  have hterm3 : (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r ≤ 1 / 8 := by
    have hD_le : (D : ℝ) ≤ (e + 3 * d') * (n : ℝ) / c := Nat.floor_le (by positivity)
    have hDr : 3 * (D : ℝ) ≤ (9 * (e + 3 * d') / e) * (r : ℝ) := by
      calc 3 * (D : ℝ) ≤ 3 * ((e + 3 * d') * (n : ℝ) / c) := by linarith
        _ = (9 * (e + 3 * d') / e) * (e * (n : ℝ) / (3 * c)) := by
            field_simp [he.ne', hc_pos.ne']
            ring
        _ ≤ (9 * (e + 3 * d') / e) * (r : ℝ) := mul_le_mul_of_nonneg_left hr_lower (by positivity)
    have hchoose_le : (Nat.choose D r : ℝ) ≤ (9 * (e + 3 * d') / e) ^ r :=
      choose_le_pow_of_three_mul_le hDr
    have hkn_le : (k : ℝ) / (n : ℝ) ≤ e / c := by
      rw [div_le_iff₀ hn_pos]
      calc (k : ℝ) ≤ e * (n : ℝ) / c := Nat.floor_le (by positivity)
        _ = e / c * (n : ℝ) := by ring
    have hS_le : (S : ℝ) ≤ F * ((2 : ℝ) ^ (3 * d' / e)) ^ r :=
      sparsity_le_mul_rpow_r hd he hc_pos (le_trans zero_le_one (le_max_left _ _)) hS_F hr_lower
    have hbase : (2 : ℝ) ^ (3 * d' / e) * (9 * (e + 3 * d') / e) * (e / c) ≤ 1 / 2 := by
      have hsimpl : (2 : ℝ) ^ (3 * d' / e) * (9 * (e + 3 * d') / e) * (e / c) =
          9 * (e + 3 * d') * (2 : ℝ) ^ (3 * d' / e) / c := by field_simp [he.ne', hc_pos.ne']
      rw [hsimpl, div_le_iff₀ hc_pos]
      linarith
    calc (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r
        ≤ (F * ((2 : ℝ) ^ (3 * d' / e)) ^ r) * (9 * (e + 3 * d') / e) ^ r * (e / c) ^ r := by
          gcongr
      _ = F * ((2 : ℝ) ^ (3 * d' / e) * (9 * (e + 3 * d') / e) * (e / c)) ^ r := by
          rw [mul_pow, mul_pow]
          ring
      _ ≤ 1 / 8 := mul_pow_le_eighth (by positivity) (by positivity) hbase h2r_ge
  linarith

end Cslib.Circuits.Boolean.ProbabilisticPoly
