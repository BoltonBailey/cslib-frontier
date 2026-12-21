/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Group.Indicator
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.Order.UpperLower
import Mathlib.Algebra.BigOperators.Fin

/-!
# Bernoulli coordinate sampling and transference

A Boolean mask `selected : ι → Bool` is a set of coordinates. Selecting each coordinate
independently with probability `p` gives it the weight `bernoulliWeight p selected`, and
`bernoulliAverage p f` is the expectation of `f` over the random mask, a finite sum. The coordinates
of the random mask are independent (`bernoulliAverage_prod`), the union of independent masks of
rates `p` and `q` has rate `p + q - p q` (`bernoulliAverage_union`), and increasing the rate
decreases the expectation of an antitone function
(`bernoulliAverage_le_bernoulliAverage_of_antitone`).

The union of `h` independent masks of rate `p` lies in a lower set `A` only if each of them does.
So when `h p ≤ q`, the probability of `A` at rate `q` is at most its probability at rate `p` to the
power `h` (`bernoulliAverage_lowerSet_pow_le`). This transference principle appears in Section 2 of
[Korten2026] (Lemma 3) and again in Section 4; Korten attributes it to
[Zhao, Lemma 4.3.7][Zhao2023]. Its form at small rates, with a real exponent, is
`BitString.bernoulliAverage_lowerSet_transfer`.

## Main definitions

* `Cslib.BitString.bernoulliWeight`: the probability of a mask.
* `Cslib.BitString.bernoulliAverage`: the expectation over a random mask.

## Main results

* `Cslib.BitString.bernoulliAverage_prod`: the coordinates of a random mask are independent.
* `Cslib.BitString.bernoulliAverage_eq_bernoulliAverage_update`: conditioning on one coordinate,
  an instance of `Cslib.BitString.sum_prod_erase_mul_ite_mul_eq_bernoulliAverage`, which reweights
  one coordinate.
* `Cslib.BitString.bernoulliAverage_sub_bernoulliAverage_mul_sub_bernoulliAverage`,
  `Cslib.BitString.bernoulliAverage_sub_bernoulliAverage_sq`: covariance and variance as
  `𝔼[f g] - 𝔼[f] 𝔼[g]` and `𝔼[f²] - 𝔼[f]²`.
* `Cslib.BitString.bernoulliAverage_reindex`, `Cslib.BitString.bernoulliAverage_sumElim`,
  `Cslib.BitString.bernoulliAverage_restrict`: reindexing, splitting over a disjoint union, and
  restricting the coordinates of a random mask.
* `Cslib.BitString.bernoulliAverage_zero`, `Cslib.BitString.bernoulliWeight_one_half`,
  `Cslib.BitString.bernoulliAverage_one_half`: sampling at rates `0` and `1 / 2`.
* `Cslib.BitString.expect_fin_lt_eq_bernoulliAverage`: a mask of rational rate `a / q` from
  uniform digits in `Fin q`.
* `Cslib.BitString.bernoulliAverage_one_sub`: complementing the mask exchanges the rates `p` and
  `1 - p`.
* `Cslib.BitString.bernoulliAverage_coordinate`,
  `Cslib.BitString.bernoulliAverage_nonempty`, `Cslib.BitString.bernoulliAverage_hits`,
  `Cslib.BitString.bernoulliAverage_weight`: the probability that a coordinate is selected,
  that some coordinate is, that some coordinate of a given set is, and the expected number of
  selected coordinates.
* `Cslib.BitString.bernoulliWeight_eq_pow_mul_pow`, `Cslib.BitString.bernoulliAverage_comp_weight`,
  `Cslib.BitString.bernoulliAverage_lt_weight`: the weight of a random mask is binomially
  distributed, with upper tail `∑_{r < k ≤ n} C(n, k) p ^ k (1 - p) ^ (n - k)`.
* `Cslib.BitString.bernoulliAverage_bernoulliAverage_eq_sum`: the law of a coordinatewise
  image of two independent masks.
* `Cslib.BitString.bernoulliAverage_union`: unions of independent masks.
* `Cslib.BitString.bernoulliAverage_le_bernoulliAverage_of_antitone`: antitone functions have
  smaller expectations at larger rates.
* `Cslib.BitString.bernoulliAverage_lowerSet_union`,
  `Cslib.BitString.bernoulliAverage_lowerSet_pow_le`: transference for lower sets.

## References

* [O. Korten, *Top-Down Lower Bounds for All Depths*][Korten2026]
* [Y. Zhao, *Probabilistic Methods in Combinatorics*][Zhao2023]
-/

@[expose] public section

open Cslib.ForMathlib.IsLowerSet (antitone_indicator_one)

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-- The probability of the mask `selected` when each coordinate is selected independently with
probability `p`. -/
def bernoulliWeight {ι : Type*} [Fintype ι] (p : ℝ) (selected : ι → Bool) : ℝ :=
  ∏ i, if selected i then p else 1 - p

/-- The expectation of `f` over a random mask selecting each coordinate independently with
probability `p`. It is a probability expectation when `0 ≤ p ≤ 1`. -/
def bernoulliAverage {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ selected, bernoulliWeight p selected * f selected

/-! ### Reindexing and splitting the coordinates -/

/-- The weight of a mask on `Fin (n + 1)` is the weight of its first coordinate times the weight
of the others. -/
theorem bernoulliWeight_cons {n : ℕ} (p : ℝ) (b : Bool) (selected : Fin n → Bool) :
    bernoulliWeight p (Fin.cons b selected) =
      (if b then p else 1 - p) * bernoulliWeight p selected := by
  simp only [bernoulliWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- **Conditioning on the first coordinate**: the expectation over a mask on `Fin (n + 1)` is the
average, with weights `1 - p` and `p`, of the expectations with the first coordinate unselected
and selected. -/
theorem bernoulliAverage_cons {n : ℕ} (p : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) :
    bernoulliAverage p f =
      (1 - p) * bernoulliAverage p (fun x => f (Fin.cons false x)) +
        p * bernoulliAverage p (fun x => f (Fin.cons true x)) := by
  unfold bernoulliAverage
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  simp only [Fin.consEquiv_apply, bernoulliWeight_cons, Bool.false_eq_true, ite_false, ite_true,
    mul_assoc, ← mul_sum]

/-- An equivalence of coordinate types preserves the weights of masks. -/
theorem bernoulliWeight_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (p : ℝ) (s : κ → Bool) :
    bernoulliWeight p (fun i => s (e i)) = bernoulliWeight p s :=
  e.prod_comp (fun i => if s i then p else 1 - p)

/-- An equivalence of coordinate types preserves Bernoulli expectations. -/
theorem bernoulliAverage_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (p : ℝ) (f : (κ → Bool) → ℝ) :
    bernoulliAverage p (fun x => f (fun j => x (e.symm j))) = bernoulliAverage p f :=
  Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun x =>
    congrArg (· * _) (bernoulliWeight_reindex e.symm p x).symm

/-- **Random masks on a disjoint union of coordinates are pairs of independent masks**: the
expectation over a mask on `ι ⊕ κ` is the iterated expectation over a mask on `ι` and one on
`κ`. -/
theorem bernoulliAverage_sumElim {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (p : ℝ) (h : (ι ⊕ κ → Bool) → ℝ) :
    bernoulliAverage p h =
      bernoulliAverage p fun P₁ => bernoulliAverage p fun P₂ => h (Sum.elim P₁ P₂) := by
  have hw (P₁ : ι → Bool) (P₂ : κ → Bool) :
      bernoulliWeight p (Sum.elim P₁ P₂) = bernoulliWeight p P₁ * bernoulliWeight p P₂ := by
    rw [bernoulliWeight, Fintype.prod_sum_type]
    rfl
  simp only [bernoulliAverage, mul_sum, ← mul_assoc, ← hw]
  rw [← Fintype.sum_prod_type fun P : (ι → Bool) × (κ → Bool) =>
    bernoulliWeight p (Sum.elim P.1 P.2) * h (Sum.elim P.1 P.2)]
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ Bool) _ _ fun P => by
    rw [← Sum.elim_comp_inl_inr P]
    rfl

theorem bernoulliWeight_split {ι : Type*} [Fintype ι] (p : ℝ) (s x : ι → Bool) :
    bernoulliWeight p x = bernoulliWeight p (fun i : {i // s i = true} => x i) *
      bernoulliWeight p (fun i : {i // s i ≠ true} => x i) :=
  (Fintype.prod_subtype_mul_prod_subtype (fun i => s i = true)
    (fun i => if x i then p else 1 - p)).symm

/-- The probability of a mask is `p ^ |s| (1 - p) ^ (|ι| - |s|)`, where `|s|` is its weight. -/
theorem bernoulliWeight_eq_pow_mul_pow {ι : Type*} [Fintype ι] (p : ℝ) (s : ι → Bool) :
    bernoulliWeight p s = p ^ weight s * (1 - p) ^ (Fintype.card ι - weight s) := by
  classical
  rw [bernoulliWeight, ← prod_filter_mul_prod_filter_not univ (fun i => s i = true)]
  rw [prod_congr rfl (fun i hi => ite_eq_left (mem_filter.mp hi).2),
    prod_congr rfl (fun i hi => ite_eq_right (mem_filter.mp hi).2), prod_const, prod_const]
  congr 2
  rw [← card_filter_eq_false_eq_card_sub_weight]
  congr 1

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Linearity and positivity -/

/-- Bernoulli expectation preserves pointwise inequalities at probability rates. -/
theorem bernoulliAverage_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : (ι → Bool) → ℝ}
    (hfg : ∀ x, f x ≤ g x) : bernoulliAverage p f ≤ bernoulliAverage p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x)
    (prod_nonneg fun i _ => by
      cases x i
      · exact sub_nonneg.2 hp'
      · exact hp)

omit [DecidableEq ι] in
/-- At a rate strictly between `0` and `1`, every mask has positive probability. -/
theorem bernoulliWeight_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) (s : ι → Bool) :
    0 < bernoulliWeight p s :=
  prod_pos fun i _ => by
    cases s i
    · exact sub_pos.2 hp'
    · exact hp

/-- The weights of the masks sum to one, so constants are their own expectations. This holds for
every `p`; the weights are nonnegative when `p ∈ [0, 1]`. -/
theorem bernoulliAverage_const (p c : ℝ) :
    bernoulliAverage p (fun _ : ι → Bool => c) = c := by
  unfold bernoulliAverage bernoulliWeight
  rw [← sum_mul, ← Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then p else 1 - p)]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_sub_cancel,
    prod_const_one, one_mul]

/-- Bernoulli expectation is additive. -/
theorem bernoulliAverage_add (p : ℝ) (f g : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => f x + g x) = bernoulliAverage p f + bernoulliAverage p g := by
  simp only [bernoulliAverage, mul_add, sum_add_distrib]

/-- Bernoulli expectation commutes with subtraction. -/
theorem bernoulliAverage_sub (p : ℝ) (f g : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => f x - g x) = bernoulliAverage p f - bernoulliAverage p g := by
  simp only [bernoulliAverage, mul_sub, sum_sub_distrib]

/-- Bernoulli expectation commutes with multiplication by a constant. -/
theorem bernoulliAverage_const_mul (p a : ℝ) (f : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => a * f x) = a * bernoulliAverage p f := by
  simp only [bernoulliAverage, mul_sum, mul_left_comm]

/-- Bernoulli expectation commutes with finite sums. -/
theorem bernoulliAverage_sum {α : Type*} (s : Finset α) (p : ℝ) (f : α → (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, bernoulliAverage p (f a) := by
  simp only [bernoulliAverage, mul_sum]
  exact sum_comm

/-- The covariance under Bernoulli expectation is the mean of the product minus the product of
the means, for every `p`, since the weights sum to one. -/
theorem bernoulliAverage_sub_bernoulliAverage_mul_sub_bernoulliAverage (p : ℝ)
    (f g : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => (f x - bernoulliAverage p f) * (g x - bernoulliAverage p g)) =
      bernoulliAverage p (fun x => f x * g x) - bernoulliAverage p f * bernoulliAverage p g := by
  have h (x : ι → Bool) : (f x - bernoulliAverage p f) * (g x - bernoulliAverage p g) =
      f x * g x - bernoulliAverage p g * f x -
        (bernoulliAverage p f * g x - bernoulliAverage p f * bernoulliAverage p g) := by
    rw [sub_mul, mul_sub, mul_sub, mul_comm (f x) (bernoulliAverage p g)]
  simp only [h, bernoulliAverage_sub, bernoulliAverage_const_mul, bernoulliAverage_const]
  rw [mul_comm (bernoulliAverage p g), sub_sub_sub_cancel_right]

/-- The variance under Bernoulli expectation is the second moment minus the squared mean, for
every `p`, since the weights sum to one. -/
theorem bernoulliAverage_sub_bernoulliAverage_sq (p : ℝ) (f : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => (f x - bernoulliAverage p f) ^ 2) =
      bernoulliAverage p (fun x => f x ^ 2) - bernoulliAverage p f ^ 2 := by
  simpa only [sq] using bernoulliAverage_sub_bernoulliAverage_mul_sub_bernoulliAverage p f f

/-- Bernoulli expectation commutes with finite averages. -/
theorem bernoulliAverage_expect_comm {α : Type*} (A : Finset α) (p : ℝ)
    (f : (ι → Bool) → α → ℝ) :
    bernoulliAverage p (fun s => 𝔼 x ∈ A, f s x) =
      𝔼 x ∈ A, bernoulliAverage p (fun s => f s x) := by
  unfold bernoulliAverage
  simp_rw [mul_expect]
  exact (expect_sum_comm A univ _).symm

/-- The probability of a set of masks is between zero and one. -/
theorem bernoulliAverage_indicator_mem_Icc (A : Set (ι → Bool)) {p : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1) : bernoulliAverage p (A.indicator 1) ∈ Set.Icc 0 1 := by
  constructor
  · simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp hp' (f := fun _ => 0)
      (g := A.indicator 1) fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  · simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp hp' (f := A.indicator 1)
      (g := fun _ => 1) fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x

/-! ### Independence of the coordinates -/

/-- **The coordinates of a random mask are independent**: the average of a product of functions of
the separate coordinates is the product of their averages. -/
theorem bernoulliAverage_prod (p : ℝ) (g : ι → Bool → ℝ) :
    bernoulliAverage p (fun P => ∏ i, g i (P i)) = ∏ i, ((1 - p) * g i false + p * g i true) := by
  simp only [bernoulliAverage, bernoulliWeight, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i (b : Bool) => (if b then p else 1 - p) * g i b]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_comm]

/-- Restricting a Bernoulli mask to fixed coordinates preserves its product law. -/
theorem bernoulliAverage_restrict (p : ℝ) (s : ι → Bool) (f : ({i // s i = true} → Bool) → ℝ) :
    bernoulliAverage p (fun x : ι → Bool => f (fun i => x i)) = bernoulliAverage p f := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => s i = true) (fun _ => Bool)
  rw [bernoulliAverage, ← e.symm.sum_comp, Fintype.sum_prod_type]
  have htotal : (∑ y : {i // s i ≠ true} → Bool, bernoulliWeight p y) = 1 := by
    simpa only [bernoulliAverage, mul_one] using
      bernoulliAverage_const (ι := {i // s i ≠ true}) p 1
  have hstep (a : {i // s i = true} → Bool) (b : {i // s i ≠ true} → Bool) :
      bernoulliWeight p (e.symm (a, b)) * f (fun i => e.symm (a, b) i) =
        bernoulliWeight p a * bernoulliWeight p b * f a := by
    rw [bernoulliWeight_split p s,
      show (fun i : {i // s i = true} => e.symm (a, b) i) = a from
        congrArg Prod.fst (e.apply_symm_apply (a, b)),
      show (fun i : {i // s i ≠ true} => e.symm (a, b) i) = b from
        congrArg Prod.snd (e.apply_symm_apply (a, b))]
  simp only [hstep, mul_assoc, ← mul_sum, ← sum_mul, htotal, one_mul, bernoulliAverage]

/-- Sampling at rate zero selects the empty coordinate set. -/
theorem bernoulliAverage_zero (f : (ι → Bool) → ℝ) :
    bernoulliAverage 0 f = f (fun _ => false) := by
  rw [bernoulliAverage, Fintype.sum_eq_single (fun _ => false) fun s hs => ?_]
  · simp only [bernoulliWeight, Bool.false_eq_true, ite_false, sub_zero, prod_const_one, one_mul]
  obtain ⟨i, hi⟩ : ∃ i, s i = true := by
    by_contra h
    exact hs (funext fun i => Bool.eq_false_iff.2 fun hi => h ⟨i, hi⟩)
  rw [bernoulliWeight, prod_eq_zero (mem_univ i) (by simp only [hi, ite_true]), zero_mul]

omit [DecidableEq ι] in
/-- At rate `1 / 2`, every mask has weight `(1 / 2) ^ |ι|`. -/
theorem bernoulliWeight_one_half (selected : ι → Bool) :
    bernoulliWeight (1 / 2) selected = (1 / 2) ^ Fintype.card ι := by
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := sub_eq_of_eq_add (add_halves 1).symm
  simp only [bernoulliWeight, hhalf, ite_self, prod_const, card_univ]

/-- At rate `1 / 2`, the Bernoulli expectation is the uniform expectation on the cube. -/
theorem bernoulliAverage_one_half (f : (ι → Bool) → ℝ) :
    bernoulliAverage (1 / 2) f = 𝔼 selected, f selected := by
  simp only [bernoulliAverage, bernoulliWeight_one_half, ← mul_sum,
    Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [one_div, inv_pow, div_eq_inv_mul]

/-- **A mask of rational rate from uniform digits**: selecting each coordinate `i` exactly when an
independent uniformly random digit `m i ∈ Fin q` is below `a ≤ q` gives a random mask of rate
`a / q`. -/
theorem expect_fin_lt_eq_bernoulliAverage {q a : ℕ} (hq : 0 < q) (ha : a ≤ q)
    (f : (ι → Bool) → ℝ) :
    𝔼 m : ι → Fin q, f (fun i => decide ((m i : ℕ) < a)) = bernoulliAverage (a / q) f := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have hdigit (b : Bool) : ∑ r : Fin q, (if decide ((r : ℕ) < a) = b then (1 : ℝ) else 0) =
      q * if b then (a : ℝ) / q else 1 - a / q := by
    have hlt : ∑ r : Fin q, (if (r : ℕ) < a then (1 : ℝ) else 0) = a := by
      rw [sum_boole, Fin.card_filter_val_lt, min_eq_right ha]
    cases b
    · have hnot (r : Fin q) : (if decide ((r : ℕ) < a) = false then (1 : ℝ) else 0) =
          1 - if (r : ℕ) < a then 1 else 0 := by
        by_cases h : (r : ℕ) < a
        · simp only [h, decide_true, Bool.true_eq_false, ite_false, ite_true, sub_self]
        · simp only [h, decide_false, ite_true, ite_false, sub_zero]
      simp only [hnot, sum_sub_distrib, hlt, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Bool.false_eq_true, ite_false]
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hq']
    · simp only [decide_eq_true_eq, hlt, ite_true]
      exact (mul_div_cancel₀ _ hq').symm
  have hmask (P : ι → Bool) : ∑ m : ι → Fin q,
      (if (fun i => decide ((m i : ℕ) < a)) = P then (1 : ℝ) else 0) =
        q ^ Fintype.card ι * bernoulliWeight (a / q) P := by
    simp only [funext_iff, ← Fintype.prod_boole, bernoulliWeight]
    rw [← Fintype.prod_sum fun i (r : Fin q) => if decide ((r : ℕ) < a) = P i then (1 : ℝ) else 0]
    simp only [hdigit, prod_mul_distrib, prod_const, card_univ]
  have hfiber : ∑ m : ι → Fin q, f (fun i => decide ((m i : ℕ) < a)) =
      ∑ P, (∑ m : ι → Fin q,
        if (fun i => decide ((m i : ℕ) < a)) = P then (1 : ℝ) else 0) * f P := by
    simp only [sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => by rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  rw [Fintype.expect_eq_sum_div_card, hfiber, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    div_eq_mul_inv, sum_mul, bernoulliAverage]
  refine sum_congr rfl fun P _ => ?_
  rw [hmask, mul_right_comm _ (f P), mul_right_comm _ (bernoulliWeight _ P),
    mul_inv_cancel₀ (pow_ne_zero _ hq'), one_mul]

/-- **Complementing the mask** exchanges the rates `p` and `1 - p`: the expectation of `f` at
rate `1 - p` is the expectation of `f` of the complemented mask at rate `p`. -/
theorem bernoulliAverage_one_sub (p : ℝ) (f : (ι → Bool) → ℝ) :
    bernoulliAverage (1 - p) f = bernoulliAverage p (fun s => f fun i => !s i) := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun s i => !s i, fun s i => !s i,
      fun s => funext fun i => Bool.not_not _, fun s => funext fun i => Bool.not_not _⟩
  refine (Fintype.sum_equiv e _ _ fun s => ?_).symm
  congr 1
  refine prod_congr rfl fun i _ => ?_
  change (if s i then p else 1 - p) = if !s i then 1 - p else 1 - (1 - p)
  cases s i <;>
    simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_false, ite_true,
      sub_sub_cancel]

/-- **Reweighting one coordinate**: weighting `g` by the mass `∏_{j ≠ i} π_q(x j)` of the
coordinates other than `i`, and by `a` or `b` according as bit `i` is `false` or `true`, gives the
`q`-biased expectation of `a g(x^{i ↦ false}) + b g(x^{i ↦ true})`, for every `q`, `a` and `b`.
With `a = 1 - q` and `b = q` the left side is the expectation of `g`
(`bernoulliAverage_eq_bernoulliAverage_update`); with `a = -1` and `b = 1` it is the term of bit `i`
in the derivative in `q` of that expectation (`hasDerivAt_bernoulliAverage` of
`CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso`). -/
theorem sum_prod_erase_mul_ite_mul_eq_bernoulliAverage (q a b : ℝ) (i : ι)
    (g : (ι → Bool) → ℝ) :
    ∑ x, (∏ j ∈ univ.erase i, if x j then q else 1 - q) * (if x i then b else a) * g x =
      bernoulliAverage q fun x =>
        a * g (Function.update x i false) + b * g (Function.update x i true) := by
  have hR := prod_apply_update_of_notMem (notMem_erase i univ)
    (fun _ (b : Bool) => if b then q else 1 - q)
  have hW (x : ι → Bool) : bernoulliWeight q x =
      (if x i then q else 1 - q) * ∏ j ∈ univ.erase i, if x j then q else 1 - q :=
    (mul_prod_erase univ _ (mem_univ i)).symm
  refine mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_
  rw [two_mul, two_mul, bernoulliAverage, ← sum_update_false_add_update_true i,
    ← sum_update_false_add_update_true i]
  refine sum_congr rfl fun x _ => ?_
  simp only [hW, hR, Function.update_self, Function.update_idem, Bool.false_eq_true, ite_false,
    ite_true]
  rw [mul_assoc, mul_assoc, ← mul_add, ← add_mul, ← add_mul, sub_add_cancel, one_mul]

/-- **Conditioning on one coordinate**: the expectation of `g` is the expectation of its average
over bit `i`, which is `false` with probability `1 - p` and `true` with probability `p`. -/
theorem bernoulliAverage_eq_bernoulliAverage_update (p : ℝ) (i : ι) (g : (ι → Bool) → ℝ) :
    bernoulliAverage p g = bernoulliAverage p fun x =>
      (1 - p) * g (Function.update x i false) + p * g (Function.update x i true) := by
  rw [← sum_prod_erase_mul_ite_mul_eq_bernoulliAverage p (1 - p) p i g, bernoulliAverage]
  exact sum_congr rfl fun x _ => by rw [bernoulliWeight, ← prod_erase_mul univ _ (mem_univ i)]

/-- A coordinate is selected with probability `p`. -/
theorem bernoulliAverage_coordinate (p : ℝ) (i : ι) :
    bernoulliAverage p (fun s : ι → Bool => if s i then (1 : ℝ) else 0) = p := by
  rw [bernoulliAverage_eq_bernoulliAverage_update p i]
  simp only [Function.update_self, Bool.false_eq_true, ite_false, ite_true, mul_zero, zero_add,
    mul_one, bernoulliAverage_const]

/-- A mask is nonempty with probability `1 - (1 - p) ^ |ι|`. -/
theorem bernoulliAverage_nonempty (p : ℝ) :
    bernoulliAverage p (fun P : ι → Bool => if ∃ i, P i = true then (1 : ℝ) else 0) =
      1 - (1 - p) ^ Fintype.card ι := by
  have he (P : ι → Bool) : (if ∃ i, P i = true then (1 : ℝ) else 0) =
      1 - (if P = (fun _ => false) then 1 else 0) := by
    by_cases h : P = fun _ => false
    · simp only [h, Bool.false_eq_true, exists_false, ite_false, ite_true, sub_self]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      have he' : ∃ i, P i = true := ⟨i, Bool.eq_true_of_not_eq_false hi⟩
      simp only [h, he', ite_true, ite_false, sub_zero]
  simp_rw [he, bernoulliAverage_sub, bernoulliAverage_const]
  congr 1
  simp only [bernoulliAverage, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true,
    bernoulliWeight, Bool.false_eq_true, ite_false, prod_const, card_univ]

/-- A mask of rate `p` has `|ι| p` coordinates on average. -/
theorem bernoulliAverage_weight (p : ℝ) :
    bernoulliAverage p (fun P : ι → Bool => (BitString.weight P : ℝ)) = Fintype.card ι * p := by
  have he : (fun P : ι → Bool => (BitString.weight P : ℝ)) =
      fun P => ∑ i, if P i then (1 : ℝ) else 0 :=
    funext fun P => by rw [BitString.weight, ← sum_boole]
  rw [he, bernoulliAverage_sum]
  simp only [bernoulliAverage_coordinate, sum_const, card_univ, nsmul_eq_mul]

/-- The weight of a mask of rate `p` is binomially distributed: the expectation of a function of
the weight is its average against `C(n, k) p ^ k (1 - p) ^ (n - k)`, where `n = |ι|`. -/
theorem bernoulliAverage_comp_weight (p : ℝ) (g : ℕ → ℝ) :
    bernoulliAverage p (fun s : ι → Bool => g (weight s)) =
      ∑ k ∈ range (Fintype.card ι + 1),
        ((Fintype.card ι).choose k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card ι - k) * g k := by
  rw [bernoulliAverage, ← sum_fiberwise_of_maps_to (g := weight)
    (t := range (Fintype.card ι + 1)) (fun s _ => mem_range.mpr (Nat.lt_succ_of_le (weight_le s)))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl fun s hs => by rw [bernoulliWeight_eq_pow_mul_pow, (mem_filter.mp hs).2],
    sum_const, card_filter_weight_eq, nsmul_eq_mul, mul_assoc, mul_assoc, mul_assoc]

/-- A mask of rate `p` has more than `r` coordinates with probability
`∑_{r < k ≤ n} C(n, k) p ^ k (1 - p) ^ (n - k)`, the upper tail of the binomial distribution. -/
theorem bernoulliAverage_lt_weight (p : ℝ) (r : ℕ) :
    bernoulliAverage p (fun s : ι → Bool => if r < weight s then 1 else 0) =
      ∑ k ∈ range (Fintype.card ι + 1) with r < k,
        ((Fintype.card ι).choose k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card ι - k) := by
  rw [sum_filter]
  exact (bernoulliAverage_comp_weight p fun k => if r < k then 1 else 0).trans
    (sum_congr rfl fun k _ => by split_ifs <;> simp only [mul_one, mul_zero])

/-- A mask of rate `p` meets the coordinates selected by `s` with probability
`1 - (1 - p) ^ |s|`. -/
theorem bernoulliAverage_hits (p : ℝ) (s : ι → Bool) :
    bernoulliAverage p (fun P : ι → Bool =>
      if ∃ i, s i = true ∧ P i = true then (1 : ℝ) else 0) =
        1 - (1 - p) ^ BitString.weight s := by
  let f (Q : {i // s i = true} → Bool) : ℝ := if ∃ i, Q i = true then 1 else 0
  rw [show (fun P : ι → Bool => if ∃ i, s i = true ∧ P i = true then (1 : ℝ) else 0) =
      fun P => f (fun i => P i) from
    funext fun P => if_congr (by simp only [Subtype.exists, exists_prop]) rfl rfl,
    bernoulliAverage_restrict p s f, bernoulliAverage_nonempty, Fintype.card_subtype,
    BitString.weight]

/-! ### Unions of independent masks -/

/-- **Coordinatewise images of two independent masks**: the expectation of `f` at the image
`i ↦ φ (P i) (Q i)` of independent masks `P` and `Q` of rates `p` and `q` is the sum of its values
against a product weight, in which each coordinate takes the value `b` with weight
`(1 - p) (1 - q) [φ false false = b] + (1 - p) q [φ false true = b] + p (1 - q) [φ true false = b]
+ p q [φ true true = b]`. -/
theorem bernoulliAverage_bernoulliAverage_eq_sum {β : Type*} [Fintype β] [DecidableEq β]
    (p q : ℝ) (φ : Bool → Bool → β) (f : (ι → β) → ℝ) :
    bernoulliAverage p (fun P => bernoulliAverage q (fun Q => f (fun i => φ (P i) (Q i)))) =
      ∑ a : ι → β, f a * ∏ i,
        ((1 - p) * ((1 - q) * (if φ false false = a i then 1 else 0) +
            q * (if φ false true = a i then 1 else 0)) +
          p * ((1 - q) * (if φ true false = a i then 1 else 0) +
            q * (if φ true true = a i then 1 else 0))) := by
  have hf (z : ι → β) : f z = ∑ a, f a * ∏ i, (if z i = a i then (1 : ℝ) else 0) := by
    simp only [prod_boole, mem_univ, forall_const, ← funext_iff, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_ite_eq]
  conv_lhs =>
    enter [2, P, 2, Q]
    rw [hf]
  simp_rw [bernoulliAverage_sum, bernoulliAverage_const_mul]
  refine sum_congr rfl fun a _ => congrArg _ ?_
  have hinner (P : ι → Bool) :=
    bernoulliAverage_prod q (fun i b => if φ (P i) b = a i then (1 : ℝ) else 0)
  simp_rw [hinner]
  exact bernoulliAverage_prod p (fun i c =>
    (1 - q) * (if φ c false = a i then 1 else 0) + q * (if φ c true = a i then 1 else 0))

/-- The union of independent masks of rates `p` and `q` has rate `p + q - p * q`. -/
theorem bernoulliAverage_union (p q : ℝ) (f : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun r => bernoulliAverage q (fun s =>
      f (fun i => r i || s i))) = bernoulliAverage (p + q - p * q) f := by
  have h := bernoulliAverage_bernoulliAverage_eq_sum (p + q - p * q) 0 (fun a _ => a) f
  simp only [bernoulliAverage_const] at h
  rw [bernoulliAverage_bernoulliAverage_eq_sum p q (fun a b => a || b) f, h]
  refine sum_congr rfl fun a _ => congrArg _ (prod_congr rfl fun i _ => ?_)
  cases a i
  · simp only [Bool.or_true, Bool.or_false, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero,
      mul_one, sub_zero]
    rw [sub_mul, one_mul, mul_sub, mul_one, sub_sub_eq_add_sub, sub_sub_eq_add_sub,
      sub_add_eq_sub_sub, sub_add_eq_add_sub, sub_right_comm]
  · simp only [Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero,
      zero_add, mul_one, sub_zero]
    rw [sub_add_cancel, mul_one, add_comm, sub_mul, one_mul, add_sub_assoc]

/-- Increasing the sampling rate decreases the expectation of an antitone function. -/
theorem bernoulliAverage_le_bernoulliAverage_of_antitone {f : (ι → Bool) → ℝ} (hf : Antitone f)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    bernoulliAverage q f ≤ bernoulliAverage p f := by
  rcases (hpq.trans hq).eq_or_lt with rfl | hp1
  · rw [le_antisymm hq hpq]
  let s := (q - p) / (1 - p)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hpq) h1p.le
  have hs' : s ≤ 1 := (div_le_one h1p).mpr (sub_le_sub_right hq p)
  have hq' : p + s - p * s = q := by
    rw [add_sub_assoc, ← one_sub_mul, mul_div_cancel₀ _ h1p.ne', add_sub_cancel]
  rw [← hq', ← bernoulliAverage_union]
  exact bernoulliAverage_mono hp hp1.le fun P =>
    (bernoulliAverage_mono hs hs' fun S => hf fun i => Bool.left_le_or _ _).trans_eq
      (bernoulliAverage_const s _)

/-! ### Transference for lower sets -/

/-- The union of independent masks of rates `p` and `q` lies in a lower set only if both masks do,
so the probability of a lower set at rate `p + q - p q` is at most the product of its
probabilities at rates `p` and `q`. -/
theorem bernoulliAverage_lowerSet_union {A : Set (ι → Bool)} (hA : IsLowerSet A)
    {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    bernoulliAverage (p + q - p * q) (A.indicator 1) ≤
      bernoulliAverage p (A.indicator 1) * bernoulliAverage q (A.indicator 1) := by
  have hpoint (r s : ι → Bool) :
      A.indicator (1 : (ι → Bool) → ℝ) (fun i => r i || s i) ≤
        A.indicator 1 r * A.indicator 1 s := by
    by_cases hu : (fun i => r i || s i) ∈ A
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hA (fun i => Bool.left_le_or _ _) hu),
        Set.indicator_of_mem (hA (fun i => Bool.right_le_or _ _) hu)]
      simp only [Pi.one_apply, mul_one, le_rfl]
    · rw [Set.indicator_of_notMem hu]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) r)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) s)
  rw [← bernoulliAverage_union]
  refine (bernoulliAverage_mono hp hp' fun r =>
    bernoulliAverage_mono hq hq' (hpoint r)).trans_eq ?_
  simp_rw [bernoulliAverage_const_mul]
  simp only [bernoulliAverage, ← mul_assoc, sum_mul]

/-- **Transference for lower sets**, with an integer number of repetitions: if `h` independent
masks of rate `p` have a union of rate at most `q` (`h p ≤ q`), then the probability of a lower set
at rate `q` is at most the `h`-th power of its probability at rate `p`. -/
theorem bernoulliAverage_lowerSet_pow_le {A : Set (ι → Bool)} (hA : IsLowerSet A)
    {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : q ≤ 1) (h : ℕ) (hh : (h : ℝ) * p ≤ q) :
    bernoulliAverage q (A.indicator 1) ≤ bernoulliAverage p (A.indicator 1) ^ h := by
  let u (j : ℕ) : ℝ := 1 - (1 - p) ^ j
  have hu (j : ℕ) : 0 ≤ u j ∧ u j ≤ 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp') (sub_le_self 1 hp)),
      sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hp') j)⟩
  have hs (j : ℕ) : u (j + 1) = p + u j - p * u j := by
    dsimp only [u]
    rw [pow_succ', sub_mul, one_mul, mul_sub, mul_one, ← sub_add, ← sub_add, add_sub_cancel_left]
  have hb (j : ℕ) : u j ≤ (j : ℝ) * p := by
    induction j with
    | zero => simp only [u, pow_zero, sub_self, Nat.cast_zero, zero_mul, le_rfl]
    | succ j ih =>
      rw [hs, Nat.cast_succ, add_mul, one_mul, add_comm ((j : ℝ) * p)]
      exact (sub_le_self _ (mul_nonneg hp (hu j).1)).trans (add_le_add_right ih p)
  have hi (j : ℕ) :
      bernoulliAverage (u j) (A.indicator 1) ≤ bernoulliAverage p (A.indicator 1) ^ j := by
    induction j with
    | zero =>
      simpa only [pow_zero] using (bernoulliAverage_indicator_mem_Icc A (hu 0).1 (hu 0).2).2
    | succ j ih =>
      rw [hs, pow_succ']
      exact (bernoulliAverage_lowerSet_union hA hp hp' (hu j).1 (hu j).2).trans
        (mul_le_mul_of_nonneg_left ih (bernoulliAverage_indicator_mem_Icc A hp hp').1)
  exact (bernoulliAverage_le_bernoulliAverage_of_antitone (antitone_indicator_one hA)
    (hu h).1 ((hb h).trans hh) hq).trans (hi h)

end

end Cslib.BitString
