/-
Copyright (c) 2026 Swarat Chaudhuri, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-subset Bernoulli product measures, Harris–FKG, Janson, and slice probabilities

Explicit real-valued product Bernoulli(`p`) measures on `s.powerset` for any finite ambient set
`s : Finset α` (avoiding measure-theory overhead), together with uniform fixed-size slice
probabilities on `s.powersetCard r`:

1. **Finite-subset Bernoulli product algebra** (`bernWeight`, `bernExpect`, `bernProb`):
   conditioning (pivotal) expansion `bernExpect_insert`, disjoint factorization
   `bernExpect_union_of_disjoint`, nested subsampling composition `bernExpect_comp`, expected
   `k`-subset count `bernExpect_choose`, conditioning `bernExpect_mul_ind_subset`, complement
   `bernProb_compl`, parameter monotonicity `bernProb_le_of_le`, subset-event independence
   `bernProb_subset_and_of_forall_insert`, Markov's inequality `bernProb_markov`, Jensen's
   inequality for `Real.exp` (`exp_bernExpect_le`), and the mask-carrier bridge
   `bernExpect_eq_bernoulliAverage` / `bernProb_eq_bernoulliAverage` to
   `Cslib.BitString.bernoulliAverage`. Here `bernProb` is the shared `Finset`-carrier Bernoulli
   probability used by `Cslib.Complexity.PPSZ` (`Placement`, `Frozen`, `Unique`) and
   `Cslib.Circuits.Monotone.RealWPluck`.
2. **Weighted Harris–FKG correlation inequality** (`harris_antitone_mul_le`,
   `harris_monotone_mul_le`, `bernProb_mul_le_of_monotone`, `prod_le_bernProb_forall`,
   `harris_bernoulli_avoid_ge`): proved via Mathlib's `Finset.four_functions_theorem`, showing that
   on any finite set `s` (without `[Finite α]`) any two real-valued functions antitone (or monotone)
   on `s.powerset` are positively correlated under `Bern(p)^⊗s` (`0 ≤ p ≤ 1`), yielding both the
   monotone-event Harris inequality and the exponential upper-set avoidance bound
   ([AlonSpencer2016], Theorem 6.2.1 pp. 93–94, Theorem 6.3.2 p. 96; historically
   [Harris1960]).
3. **Uniform fixed-size slice probabilities & de-Poissonization** (`sliceProb`,
   `sliceProb_le_of_le`, `sliceProb_subset_le`, `bernProb_le_tail_add_sliceProb`,
   `bernProb_card_lt_le_exp`): monotonicity of `r ↦ sliceProb s r E` for downward-closed events,
   monotone de-Poissonization, lower-tail binomial Chernoff bound, and uniform `k`-subset
   containment `Pr[S ⊆ X] ≤ (k / #s) ^ #S`.
4. **Janson's inequalities & Chebyshev tails** (`bernProb_card_filter_subset_le_half`,
   `extSum`, `extSum_mono_left`, `sum_pow_sdiff_le_two_pow_mul`,
   `bernProb_uniform_petal_forall_not_subset_le`, `bernProb_uniform_petal_le_half`,
   `bernProb_subset_and_forall_not_subset_ge`, `bernProb_forall_not_subset_le_prod`,
   `bernProb_card_dev_ge`, `bernProb_card_lt_half`): uniform-overlap Janson half-expectation
   lower tail ([AlonSpencer2016], Theorem 8.7.2 p. 143; model and ordered-pair `Δ` p. 128),
   generic extension-sum peeling and uniform-size `e`-petal Janson zero-event (`t → ∞` MGF limit)
   and half-expectation bounds, general-`p` greedy Janson, two-sided Chebyshev deviation
   `Pr[t ≤ |#G - #s * q|] ≤ #s * q / t ^ 2`, and its lower-tail specialization
   `Pr[#G < #s * q / 2] ≤ 4 / (#s * q)`.

## Main definitions

* `Cslib.Combinatorics.BernoulliSubset.bernWeight`, `bernExpect`, `bernProb`: product
  Bernoulli(`p`) weights, expectation, and event probability on `s.powerset`.
* `Cslib.Combinatorics.BernoulliSubset.sliceProb`: uniform probability on `s.powersetCard r`.
* `Cslib.Combinatorics.BernoulliSubset.extSum`: strict extension sum
  `∑_{A ∈ B, T ⊂ A} p ^ #(A \ T)`.

## Main results

* `Cslib.Combinatorics.BernoulliSubset.bernExpect_comp`,
  `Cslib.Combinatorics.BernoulliSubset.bernExpect_choose`,
  `Cslib.Combinatorics.BernoulliSubset.bernProb_half`: nested subsampling composition,
  expected `k`-subset count, and uniform `p = 1 / 2` fraction bridge.
* `Cslib.Combinatorics.BernoulliSubset.bernExpect_eq_bernoulliAverage`,
  `Cslib.Combinatorics.BernoulliSubset.bernProb_eq_bernoulliAverage`: identification with
  `Cslib.BitString.bernoulliAverage` over masks `s → Bool`.
* `Cslib.Combinatorics.BernoulliSubset.harris_antitone_mul_le`,
  `Cslib.Combinatorics.BernoulliSubset.harris_monotone_mul_le`,
  `Cslib.Combinatorics.BernoulliSubset.bernProb_mul_le_of_monotone`,
  `Cslib.Combinatorics.BernoulliSubset.prod_le_bernProb_forall`,
  `Cslib.Combinatorics.BernoulliSubset.harris_bernoulli_avoid_ge`: weighted Harris–FKG correlation
  inequalities and exponential avoidance bound.
* `Cslib.Combinatorics.BernoulliSubset.sliceProb_le_of_le`,
  `Cslib.Combinatorics.BernoulliSubset.sliceProb_subset_le`,
  `Cslib.Combinatorics.BernoulliSubset.bernProb_le_tail_add_sliceProb`,
  `Cslib.Combinatorics.BernoulliSubset.bernProb_card_lt_le_exp`: fixed-size slice monotonicity,
  containment bound, de-Poissonization, and lower-tail Chernoff bound.
* `Cslib.Combinatorics.BernoulliSubset.bernProb_card_filter_subset_le_half`,
  `Cslib.Combinatorics.BernoulliSubset.sum_pow_sdiff_le_two_pow_mul`,
  `Cslib.Combinatorics.BernoulliSubset.bernProb_uniform_petal_forall_not_subset_le`,
  `Cslib.Combinatorics.BernoulliSubset.bernProb_uniform_petal_le_half`,
  `Cslib.Combinatorics.BernoulliSubset.bernProb_subset_and_forall_not_subset_ge`,
  `Cslib.Combinatorics.BernoulliSubset.bernProb_forall_not_subset_le_prod`,
  `Cslib.Combinatorics.BernoulliSubset.bernProb_card_dev_ge`,
  `Cslib.Combinatorics.BernoulliSubset.bernProb_card_lt_half`: Janson lower-tail, uniform-petal,
  greedy Janson, and Chebyshev concentration bounds.

## References

* [T. E. Harris, *A lower bound for the critical probability in a certain percolation
  process*][Harris1960]
* [N. Alon and J. H. Spencer, *The Probabilistic Method*][AlonSpencer2016], 4th ed. (2016),
  Theorems 6.2.1 (pp. 93–94), 6.3.2 (p. 96), and 8.7.2 (p. 143; model/Δ p. 128).
-/

public section

namespace Cslib.Combinatorics.BernoulliSubset

open Finset

variable {α : Type*}

/-! ### Finite-subset Bernoulli product weights, expectation, and probability -/

/-- Bernoulli(`p`) product weight `p ^ #R * (1 - p) ^ (#s - #R)` of a subset `R ⊆ s`. -/
@[expose] def bernWeight (s : Finset α) (p : ℝ) (R : Finset α) : ℝ :=
  p ^ R.card * (1 - p) ^ (s.card - R.card)

/-- Expectation of `f : Finset α → ℝ` under `Bern(p)^⊗s`. -/
@[expose] def bernExpect (s : Finset α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ R ∈ s.powerset, bernWeight s p R * f R

open Classical in
/-- Probability of `E` under `Bern(p)^⊗s` when `0 ≤ p ≤ 1`. Outside that interval this
polynomial in `p` can be negative. -/
@[expose] noncomputable def bernProb (s : Finset α) (p : ℝ) (E : Finset α → Prop) : ℝ :=
  bernExpect s p fun R => if E R then 1 else 0

/-- Probability of `E` on a uniformly random size-`r` subset when `r ≤ s.card`.
For larger `r` the sample space is empty and the ratio is zero for every event. -/
@[expose] noncomputable def sliceProb (s : Finset α) (r : ℕ) (E : Finset α → Prop)
    [DecidablePred E] : ℝ :=
  (((s.powersetCard r).filter E).card : ℝ) / (s.card.choose r : ℝ)

/-- Every Bernoulli(`p`) weight is nonnegative for `0 ≤ p ≤ 1`. -/
theorem bernWeight_nonneg (s : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (R : Finset α) : 0 ≤ bernWeight s p R :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

/-- Expectation over the empty ambient set evaluates `f ∅`. -/
@[simp] theorem bernExpect_empty (p : ℝ) (f : Finset α → ℝ) :
    bernExpect (∅ : Finset α) p f = f ∅ := by
  simp [bernExpect, bernWeight]

/-- Decomposing `bernExpect (insert x s) p f` according to whether `x` is selected. -/
theorem bernExpect_insert [DecidableEq α] {x : α} {s : Finset α} (hx : x ∉ s) (p : ℝ)
    (f : Finset α → ℝ) :
    bernExpect (insert x s) p f =
      (1 - p) * bernExpect s p f + p * bernExpect s p (fun R => f (insert x R)) := by
  rw [bernExpect, powerset_insert, sum_union]
  · congr 1
    · rw [bernExpect, mul_sum]
      refine sum_congr rfl fun R hR => ?_
      have hRs : R.card ≤ s.card := card_le_card (mem_powerset.mp hR)
      simp only [bernWeight, card_insert_of_notMem hx, Nat.sub_add_comm hRs, pow_succ]
      ring
    · rw [sum_image, bernExpect, mul_sum]
      · refine sum_congr rfl fun R hR => ?_
        have hxR : x ∉ R := fun h => hx (mem_powerset.mp hR h)
        simp only [bernWeight, card_insert_of_notMem hx, card_insert_of_notMem hxR,
          Nat.add_sub_add_right, pow_succ]
        ring
      · intro R₁ hR₁ R₂ hR₂ h
        have hx₁ : x ∉ R₁ := fun hm => hx (mem_powerset.mp hR₁ hm)
        have hx₂ : x ∉ R₂ := fun hm => hx (mem_powerset.mp hR₂ hm)
        simpa [erase_insert hx₁, erase_insert hx₂] using congrArg (erase · x) h
  · rw [disjoint_left]
    intro R hR₁ hR₂
    obtain ⟨H, _, rfl⟩ := mem_image.mp hR₂
    exact hx (mem_powerset.mp hR₁ (mem_insert_self x H))

/-- Expectation of a constant function is that constant. -/
theorem bernExpect_const (s : Finset α) (p c : ℝ) :
    bernExpect s p (fun _ => c) = c := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [bernExpect_insert hx, ih]
    ring

/-- The Bernoulli product weights sum to `1`. -/
private theorem bernExpect_one (s : Finset α) (p : ℝ) :
    bernExpect s p (fun _ => 1) = 1 :=
  bernExpect_const s p 1

/-- Linearity of `bernExpect` with respect to addition. -/
theorem bernExpect_add (s : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    bernExpect s p (fun R => f R + g R) = bernExpect s p f + bernExpect s p g := by
  simp only [bernExpect, mul_add, sum_add_distrib]

/-- Linearity of `bernExpect` with respect to scalar multiplication. -/
theorem bernExpect_mul_const (s : Finset α) (p c : ℝ) (f : Finset α → ℝ) :
    bernExpect s p (fun R => c * f R) = c * bernExpect s p f := by
  sum_ring [bernExpect]

/-- Linearity of `bernExpect` over a finite sum. -/
theorem bernExpect_sum {ι : Type*} (I : Finset ι) (s : Finset α) (p : ℝ)
    (f : ι → Finset α → ℝ) :
    bernExpect s p (fun R => ∑ i ∈ I, f i R) = ∑ i ∈ I, bernExpect s p (f i) := by
  sum_ring [bernExpect]

/-- Congruence of `bernExpect` for functions agreeing on all subsets of `s`. -/
theorem bernExpect_congr {s : Finset α} {p : ℝ} {f g : Finset α → ℝ}
    (h : ∀ R, R ⊆ s → f R = g R) : bernExpect s p f = bernExpect s p g :=
  sum_congr rfl fun R hR => by rw [h R (mem_powerset.mp hR)]

/-- Identify a `0`/`1`-indicator expectation (under any `DecidablePred`) with `bernProb`. -/
theorem bernExpect_ite_eq_bernProb {s : Finset α} {p : ℝ}
    (Q : Finset α → Prop) [DecidablePred Q] :
    bernExpect s p (fun R => if Q R then (1 : ℝ) else 0) = bernProb s p Q :=
  bernExpect_congr fun _ _ => by split_ifs <;> rfl

/-- Monotonicity of `bernExpect` for `0 ≤ p ≤ 1`. -/
theorem bernExpect_le_bernExpect {s : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : Finset α → ℝ} (h : ∀ R, R ⊆ s → f R ≤ g R) :
    bernExpect s p f ≤ bernExpect s p g :=
  sum_le_sum fun R hR =>
    mul_le_mul_of_nonneg_left (h R (mem_powerset.mp hR)) (bernWeight_nonneg s hp0 hp1 R)

/-- Nonnegativity of `bernExpect` for nonnegative functions. -/
theorem bernExpect_nonneg {s : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Finset α → ℝ} (h : ∀ R, R ⊆ s → 0 ≤ f R) : 0 ≤ bernExpect s p f :=
  sum_nonneg fun R hR =>
    mul_nonneg (bernWeight_nonneg s hp0 hp1 R) (h R (mem_powerset.mp hR))

/-- Every event probability is nonnegative for `0 ≤ p ≤ 1`. -/
theorem bernProb_nonneg (s : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Finset α → Prop) : 0 ≤ bernProb s p P := by
  classical
  exact bernExpect_nonneg hp0 hp1 fun _ _ => by split_ifs <;> norm_num

/-- Every event probability is at most `1` for `0 ≤ p ≤ 1`. -/
theorem bernProb_le_one (s : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Finset α → Prop) : bernProb s p P ≤ 1 := by
  classical
  calc bernProb s p P ≤ bernExpect s p (fun _ => 1) :=
        bernExpect_le_bernExpect hp0 hp1 fun _ _ => by split_ifs <;> norm_num
    _ = 1 := bernExpect_one s p

/-- Monotonicity of `bernProb` under pointwise implication on subsets of `s`. -/
theorem bernProb_mono {s : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {P Q : Finset α → Prop}
    (h : ∀ R, R ⊆ s → P R → Q R) : bernProb s p P ≤ bernProb s p Q := by
  classical
  exact bernExpect_le_bernExpect hp0 hp1 fun R hR => by
    split_ifs with hP hQ
    · rfl
    · exact absurd (h R hR hP) hQ
    · norm_num
    · rfl

/-- Binary union bound for `bernProb`. -/
theorem bernProb_or_le (s : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : Finset α → Prop) :
    bernProb s p (fun R => P R ∨ Q R) ≤ bernProb s p P + bernProb s p Q := by
  classical
  rw [bernProb, bernProb, bernProb, ← bernExpect_add]
  exact bernExpect_le_bernExpect hp0 hp1 fun _ _ => by
    split_ifs <;> simp_all

/-- Finite union bound for `bernProb`. -/
theorem bernProb_exists_le {ι : Type*} (I : Finset ι) (s : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : ι → Finset α → Prop) :
    bernProb s p (fun R => ∃ i ∈ I, P i R) ≤ ∑ i ∈ I, bernProb s p (P i) := by
  classical
  simp only [bernProb, ← bernExpect_sum]
  refine bernExpect_le_bernExpect hp0 hp1 fun R _ => ?_
  split_ifs with h
  · obtain ⟨i, hi, hPi⟩ := h
    have := single_le_sum (f := fun j => if P j R then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) hi
    simpa [hPi] using this
  · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Markov's inequality for `bernExpect`. -/
theorem bernProb_markov {s : Finset α} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t)
    {f : Finset α → ℝ} (hf : ∀ R, R ⊆ s → 0 ≤ f R) :
    bernProb s p (fun R => t ≤ f R) ≤ bernExpect s p f / t := by
  classical
  rw [le_div_iff₀ ht, mul_comm, bernProb, ← bernExpect_mul_const]
  exact bernExpect_le_bernExpect hp0 hp1 fun R hR => by
    split_ifs with h
    · linarith
    · simpa using hf R hR

/-- Factorization of `bernExpect` over a disjoint union `s ∪ t`. -/
theorem bernExpect_union_of_disjoint [DecidableEq α] {s t : Finset α} (hdisj : Disjoint s t)
    (p : ℝ) (f : Finset α → ℝ) :
    bernExpect (s ∪ t) p f =
      bernExpect s p fun R₁ => bernExpect t p fun R₂ => f (R₁ ∪ R₂) := by
  induction s using Finset.induction generalizing f with
  | empty => simp
  | insert u s hu ih =>
    have hut : u ∉ t := disjoint_left.mp hdisj (mem_insert_self u s)
    have hdisj' : Disjoint s t := disjoint_of_subset_left (subset_insert u s) hdisj
    have hu' : u ∉ s ∪ t := by simp [hu, hut]
    rw [insert_union, bernExpect_insert hu', bernExpect_insert hu, ih hdisj',
      ih hdisj' (fun R => f (insert u R))]
    simp only [insert_union]

/-- Conditioning `bernExpect` on containing a subset `A ⊆ s`. -/
theorem bernExpect_mul_ind_subset [DecidableEq α] {s A : Finset α} (hAs : A ⊆ s) (p : ℝ)
    (f : Finset α → ℝ) :
    bernExpect s p (fun R => if A ⊆ R then f R else 0) =
      p ^ A.card * bernExpect (s \ A) p (fun H => f (A ∪ H)) := by
  have hsplit : s = A ∪ (s \ A) := (union_sdiff_of_subset hAs).symm
  conv_lhs => rw [hsplit]
  rw [bernExpect_union_of_disjoint disjoint_sdiff]
  have hterm : ∀ R₁ ∈ A.powerset,
      bernWeight A p R₁ *
        bernExpect (s \ A) p (fun R₂ => if A ⊆ R₁ ∪ R₂ then f (R₁ ∪ R₂) else 0) =
      if R₁ = A then p ^ A.card * bernExpect (s \ A) p (fun H => f (A ∪ H)) else 0 := by
    intro R₁ hR₁
    have hR₁A : R₁ ⊆ A := mem_powerset.mp hR₁
    split_ifs with hEq
    · subst hEq
      simp only [bernWeight, Nat.sub_self, pow_zero, mul_one]
      congr 1
      exact bernExpect_congr fun R₂ _ => by simp only [subset_union_left, ↓reduceIte]
    · have : ∀ R₂, R₂ ⊆ s \ A → ¬ A ⊆ R₁ ∪ R₂ := by
        intro R₂ hR₂ hsub
        apply hEq
        refine Subset.antisymm hR₁A fun x hx => ?_
        rcases mem_union.mp (hsub hx) with hx₁ | hx₂
        · exact hx₁
        · exact absurd hx (mem_sdiff.mp (hR₂ hx₂)).2
      rw [bernExpect_congr (g := fun _ => 0) fun R₂ hR₂ => by
        simp only [this R₂ hR₂, ↓reduceIte], bernExpect_const, mul_zero]
  rw [bernExpect, sum_congr rfl hterm, sum_ite_eq']
  simp

/-- The probability that a Bernoulli(`p`) subset of `s` contains `A ⊆ s` is `p ^ #A`. -/
theorem bernProb_subset {s A : Finset α} (hAs : A ⊆ s) (p : ℝ) :
    bernProb s p (fun R => A ⊆ R) = p ^ A.card := by
  classical
  rw [← bernExpect_ite_eq_bernProb, bernExpect_mul_ind_subset hAs, bernExpect_one, mul_one]

/-- Expectation of a function ignoring elements outside `t ⊆ s`. -/
theorem bernExpect_of_subset [DecidableEq α] {s t : Finset α} (hts : t ⊆ s) (p : ℝ)
    (f : Finset α → ℝ) :
    bernExpect s p (fun R => f (R ∩ t)) = bernExpect t p f := by
  have hsplit : s = t ∪ (s \ t) := (union_sdiff_of_subset hts).symm
  conv_lhs => rw [hsplit]
  rw [bernExpect_union_of_disjoint disjoint_sdiff]
  refine bernExpect_congr fun R₁ hR₁ => ?_
  have hcongr : ∀ R₂, R₂ ⊆ s \ t → (R₁ ∪ R₂) ∩ t = R₁ := by
    intro R₂ hR₂
    ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hx₁ | hx₂, hxt⟩
      · exact hx₁
      · exact absurd hxt (mem_sdiff.mp (hR₂ hx₂)).2
    · intro hx₁
      exact ⟨Or.inl hx₁, hR₁ hx₁⟩
  rw [bernExpect_congr fun R₂ hR₂ => congrArg f (hcongr R₂ hR₂), bernExpect_const]

/-- Composition of two nested Bernoulli subsamplings is a single Bernoulli(`q * q'`) sampling. -/
theorem bernExpect_comp (s : Finset α) (q q' : ℝ) (f : Finset α → ℝ) :
    bernExpect s q (fun t => bernExpect t q' f) = bernExpect s (q * q') f := by
  classical
  induction s using Finset.induction generalizing f with
  | empty => simp
  | insert u s hu ih =>
    rw [bernExpect_insert hu, bernExpect_insert hu, ih]
    have h1 : bernExpect s q (fun t => bernExpect (insert u t) q' f) =
        (1 - q') * bernExpect s (q * q') f +
          q' * bernExpect s (q * q') (fun t => f (insert u t)) := by
      have hcongr : ∀ t, t ⊆ s →
          bernExpect (insert u t) q' f =
            (1 - q') * bernExpect t q' f + q' * bernExpect t q' (fun G => f (insert u G)) :=
        fun t ht => bernExpect_insert (fun hm => hu (ht hm)) q' f
      rw [bernExpect_congr hcongr, bernExpect_add, bernExpect_mul_const,
        bernExpect_mul_const, ih, ih]
    rw [h1]
    ring

/-- Expected number of `k`-element subsets of a Bernoulli(`q`) random subset of `s`:
`bernExpect s q (fun G => (#G).choose k) = q ^ k * (#s).choose k`. -/
theorem bernExpect_choose (s : Finset α) (k : ℕ) (q : ℝ) :
    bernExpect s q (fun G => (G.card.choose k : ℝ)) = q ^ k * (s.card.choose k : ℝ) := by
  classical
  have hrew : ∀ G, G ⊆ s → (G.card.choose k : ℝ) =
      ∑ X ∈ s.powersetCard k, if X ⊆ G then (1 : ℝ) else 0 := by
    intro G hG
    have hflt : G.powersetCard k = (s.powersetCard k).filter (· ⊆ G) := by
      ext X
      simp only [mem_powersetCard, mem_filter]
      exact ⟨fun ⟨hXG, hXk⟩ => ⟨⟨hXG.trans hG, hXk⟩, hXG⟩, fun ⟨⟨_, hXk⟩, hXG⟩ => ⟨hXG, hXk⟩⟩
    rw [← card_powersetCard, hflt, ← sum_boole]
  rw [bernExpect_congr hrew, bernExpect_sum]
  have hterm : ∀ X ∈ s.powersetCard k,
      bernExpect s q (fun G => if X ⊆ G then (1 : ℝ) else 0) = q ^ k := by
    intro X hX
    obtain ⟨hXs, hXk⟩ := mem_powersetCard.mp hX
    rw [bernExpect_ite_eq_bernProb, bernProb_subset hXs q, hXk]
  rw [sum_congr rfl hterm, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

/-- Jensen's inequality for `Real.exp` under `bernExpect`. -/
theorem exp_bernExpect_le (s : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Finset α → ℝ) :
    Real.exp (bernExpect s p f) ≤ bernExpect s p (fun R => Real.exp (f R)) := by
  set m := bernExpect s p f
  have hstep : ∀ R, R ⊆ s → Real.exp m * (1 + (f R - m)) ≤ Real.exp (f R) := by
    intro R _
    have h1 := Real.add_one_le_exp (f R - m)
    have h2 : Real.exp m * Real.exp (f R - m) = Real.exp (f R) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos m]
  calc Real.exp m
      = Real.exp m * (1 + (m - m)) := by ring
    _ = bernExpect s p (fun R => Real.exp m * (1 + (f R - m))) := by
        rw [bernExpect_mul_const]
        have : bernExpect s p (fun R => (1 - m) + f R) = (1 - m) + m := by
          rw [bernExpect_add, bernExpect_const]
        have hcongr : bernExpect s p (fun R => 1 + (f R - m)) =
            bernExpect s p (fun R => (1 - m) + f R) :=
          bernExpect_congr fun _ _ => by ring
        rw [hcongr, this]
        ring
    _ ≤ bernExpect s p (fun R => Real.exp (f R)) :=
        bernExpect_le_bernExpect hp0 hp1 hstep

/-- `bernProb` written directly as a filtered sum of `bernWeight` over subsets satisfying `E`. -/
theorem bernProb_eq_sum (s : Finset α) (p : ℝ) (E : Finset α → Prop) [DecidablePred E] :
    bernProb s p E = ∑ R ∈ s.powerset with E R, bernWeight s p R := by
  rw [bernProb, bernExpect, sum_filter]
  exact sum_congr rfl fun _ _ => by split_ifs <;> simp

/-- At `p = 1 / 2`, every subset `R ⊆ s` has uniform Bernoulli weight `(1 / 2) ^ #s`. -/
private theorem bernWeight_half {s R : Finset α} (hRs : R ⊆ s) :
    bernWeight s (1 / 2) R = (1 / 2 : ℝ) ^ s.card := by
  have hc : R.card ≤ s.card := card_le_card hRs
  rw [bernWeight, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hc]

/-- At `p = 1 / 2`, `bernProb s (1 / 2) E` equals the uniform fraction
`#(s.powerset.filter E) / 2 ^ #s`. -/
theorem bernProb_half (s : Finset α) (E : Finset α → Prop) [DecidablePred E] :
    bernProb s (1 / 2) E = ((s.powerset.filter E).card : ℝ) / 2 ^ s.card := by
  rw [bernProb_eq_sum, sum_congr rfl fun R hR =>
    bernWeight_half (mem_powerset.mp (mem_filter.mp hR).1), sum_const, nsmul_eq_mul,
    one_div, inv_pow, div_eq_mul_inv]

/-- Events that agree on all subsets of `s` have the same Bernoulli probability. -/
theorem bernProb_congr {s : Finset α} {p : ℝ} {P Q : Finset α → Prop}
    (h : ∀ R, R ⊆ s → (P R ↔ Q R)) :
    bernProb s p P = bernProb s p Q := by
  classical
  exact bernExpect_congr fun R hR => by simp only [h R hR]

/-- The always-true event has probability `1`. -/
@[simp] theorem bernProb_true (s : Finset α) (p : ℝ) : bernProb s p (fun _ => True) = 1 := by
  simp only [bernProb, ↓reduceIte, bernExpect_one]

/-- The always-false event has probability `0`. -/
@[simp] theorem bernProb_false (s : Finset α) (p : ℝ) : bernProb s p (fun _ => False) = 0 := by
  simp only [bernProb, ↓reduceIte, bernExpect_const]

/-- Complement probability `Pr[¬ E] = 1 - Pr[E]`. -/
theorem bernProb_compl (s : Finset α) (p : ℝ) (E : Finset α → Prop) :
    bernProb s p (fun R => ¬ E R) = 1 - bernProb s p E := by
  classical
  have hadd : bernProb s p (fun R => ¬ E R) + bernProb s p E = 1 := by
    rw [bernProb, bernProb, ← bernExpect_add]
    exact (bernExpect_congr fun R _ => by by_cases h : E R <;> simp [h]).trans
      (bernExpect_one s p)
  linarith

/-- The probability of an event is a polynomial in `p`, hence continuous. -/
@[fun_prop]
theorem continuous_bernProb (s : Finset α) (E : Finset α → Prop) :
    Continuous fun p => bernProb s p E := by
  classical
  simp only [bernProb_eq_sum, bernWeight]
  fun_prop

/-- Conditioning `bernProb (insert x s) p E` on whether `x` is selected. -/
theorem bernProb_insert [DecidableEq α] {x : α} {s : Finset α} (hx : x ∉ s) (p : ℝ)
    (E : Finset α → Prop) :
    bernProb (insert x s) p E =
      (1 - p) * bernProb s p E + p * bernProb s p fun R => E (insert x R) := by
  classical
  exact bernExpect_insert hx p fun R => if E R then 1 else 0

/-- Increasing the sampling rate increases the probability of any upward-closed event on
`s.powerset`. -/
theorem bernProb_le_of_le (s : Finset α) {p₁ p₂ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂)
    (hp₂1 : p₂ ≤ 1) {E : Finset α → Prop}
    (hE : ∀ ⦃A B : Finset α⦄, A ⊆ s → B ⊆ s → A ⊆ B → E A → E B) :
    bernProb s p₁ E ≤ bernProb s p₂ E := by
  classical
  induction s using Finset.induction generalizing E with
  | empty =>
    simp only [bernProb, bernExpect_empty, le_refl]
  | insert x s hx ih =>
    have hmono₀ : ∀ ⦃A B : Finset α⦄, A ⊆ s → B ⊆ s → A ⊆ B → E A → E B :=
      fun _ _ hA hB hAB => hE (hA.trans (subset_insert x s)) (hB.trans (subset_insert x s)) hAB
    have hmono₁ : ∀ ⦃A B : Finset α⦄, A ⊆ s → B ⊆ s → A ⊆ B → E (insert x A) → E (insert x B) :=
      fun _ _ hA hB hAB => hE (insert_subset_insert x hA) (insert_subset_insert x hB)
        (insert_subset_insert x hAB)
    have hA : bernProb s p₁ E ≤ bernProb s p₂ E := ih hmono₀
    have hB : bernProb s p₁ (fun R => E (insert x R)) ≤
        bernProb s p₂ (fun R => E (insert x R)) := ih hmono₁
    have hAB : bernProb s p₂ E ≤ bernProb s p₂ (fun R => E (insert x R)) :=
      bernProb_mono (hp₁0.trans hp₁₂) hp₂1 fun R hR =>
        hE (hR.trans (subset_insert x s)) (insert_subset_insert x hR) (subset_insert x R)
    rw [bernProb_insert hx, bernProb_insert hx]
    nlinarith

/-- If `v ∈ s` and `E` does not depend on `v`, then a random subset of `s` contains `v` or
satisfies `E` with probability `p + (1 - p) * bernProb s p E`. -/
theorem bernProb_mem_or [DecidableEq α] {s : Finset α} {p : ℝ} {v : α} (hv : v ∈ s)
    {E : Finset α → Prop} (hind : ∀ R, E (insert v R) ↔ E R) :
    bernProb s p (fun R => v ∈ R ∨ E R) = p + (1 - p) * bernProb s p E := by
  have hv' : v ∉ s.erase v := notMem_erase v s
  have h1 : bernProb (s.erase v) p (fun R => v ∈ R ∨ E R) = bernProb (s.erase v) p E :=
    bernProb_congr fun R hR => or_iff_right fun h => hv' (hR h)
  have h2 : bernProb (s.erase v) p (fun R => v ∈ insert v R ∨ E (insert v R)) = 1 := by
    rw [← bernProb_true (s.erase v) p]
    exact bernProb_congr fun R _ => by simp
  have h3 : bernProb (s.erase v) p (fun R => E (insert v R)) = bernProb (s.erase v) p E :=
    bernProb_congr fun R _ => hind R
  rw [← insert_erase hv, bernProb_insert hv', bernProb_insert hv', h1, h2, h3]
  ring

/-- A given element `v ∈ s` lies in the random subset with probability `p`. -/
theorem bernProb_mem {s : Finset α} {p : ℝ} {v : α} (hv : v ∈ s) :
    bernProb s p (fun R => v ∈ R) = p := by
  classical
  have h := bernProb_subset (s := s) (A := {v}) (singleton_subset_iff.mpr hv) p
  rw [card_singleton, pow_one] at h
  exact (bernProb_congr fun R _ => singleton_subset_iff).symm.trans h

/-- If `D` is disjoint from `s` and `E` does not depend on elements of `D`, then a random subset
of `s ∪ D` satisfies `E` with the same probability as a random subset of `s`. -/
theorem bernProb_union_of_forall_insert [DecidableEq α] {s D : Finset α} {p : ℝ}
    (hUD : Disjoint s D) {E : Finset α → Prop}
    (hE : ∀ v ∈ D, ∀ R, E (insert v R) ↔ E R) :
    bernProb (s ∪ D) p E = bernProb s p E := by
  induction D using Finset.induction_on with
  | empty => rw [union_empty]
  | insert v D hv ih =>
    have hvU : v ∉ s ∪ D :=
      mem_union.not.2 <| not_or.2 ⟨fun h => disjoint_left.1 hUD h (mem_insert_self v D), hv⟩
    rw [union_insert, bernProb_insert hvU,
      bernProb_congr (P := fun R => E (insert v R)) (Q := E)
        fun R _ => hE v (mem_insert_self v D) R,
      ih (disjoint_of_subset_right (subset_insert v D) hUD) fun u hu => hE u (mem_insert_of_mem hu)]
    ring

/-- If `K ⊆ s` and `E` does not depend on elements of `K`, then `K ⊆ R` and `E R` are independent
under `Bern(p)^⊗s`: `Pr[K ⊆ R ∧ E R] = p ^ #K * Pr[E R]`. -/
theorem bernProb_subset_and_of_forall_insert [DecidableEq α] {s K : Finset α} (hKs : K ⊆ s)
    (p : ℝ) {E : Finset α → Prop} (hE : ∀ v ∈ K, ∀ R, E (insert v R) ↔ E R) :
    bernProb s p (fun R => K ⊆ R ∧ E R) = p ^ K.card * bernProb s p E := by
  classical
  have h1 : bernProb s p (fun R => K ⊆ R ∧ E R) =
      bernExpect s p (fun R => if K ⊆ R then (if E R then (1 : ℝ) else 0) else 0) :=
    bernExpect_congr fun R _ => by by_cases hK : K ⊆ R <;> by_cases hER : E R <;> simp [hK, hER]
  have hEK : ∀ R, E (K ∪ R) ↔ E R := by
    clear hKs h1
    induction K using Finset.induction_on with
    | empty => intro R; simp
    | insert v K' _ ih =>
      intro R
      rw [insert_union]
      exact (hE v (mem_insert_self v K') _).trans
        (ih (fun u hu => hE u (mem_insert_of_mem hu)) R)
  rw [h1, bernExpect_mul_ind_subset hKs]
  congr 1
  have h2 : bernExpect (s \ K) p (fun H => if E (K ∪ H) then (1 : ℝ) else 0) =
      bernProb (s \ K) p E :=
    bernExpect_congr fun H _ => by simp only [hEK H]
  rw [h2, ← bernProb_union_of_forall_insert disjoint_sdiff_self_left hE, sdiff_union_of_subset hKs]

/-- **Masks and subsets.** `bernExpect s p f` is the expectation, under
`BitString.bernoulliAverage` at rate `p`, of `f` evaluated at the subset `{a ∈ s | mask a}` of `s`
selected by a mask `mask : s → Bool`. -/
theorem bernExpect_eq_bernoulliAverage [DecidableEq α] (s : Finset α) (p : ℝ)
    (f : Finset α → ℝ) :
    bernExpect s p f = BitString.bernoulliAverage p fun mask : s → Bool =>
      f (({i | mask i} : Finset s).map (Function.Embedding.subtype (· ∈ s))) := by
  unfold bernExpect bernWeight BitString.bernoulliAverage BitString.bernoulliWeight
  symm
  refine sum_nbij' (fun mask => ({i | mask i} : Finset s).map (Function.Embedding.subtype (· ∈ s)))
    (fun R i => decide (i.val ∈ R)) ?_ ?_ ?_ ?_ ?_
  · intro mask _
    rw [mem_powerset]
    intro a ha
    obtain ⟨i, -, rfl⟩ := mem_map.1 ha
    exact i.property
  · intro _ _
    exact mem_univ _
  · intro mask _
    funext i
    simp
  · intro R hR
    rw [mem_powerset] at hR
    ext a
    simp only [mem_map, mem_filter, mem_univ, true_and, decide_eq_true_eq,
      Function.Embedding.coe_subtype]
    exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun ha => ⟨⟨a, hR ha⟩, ha, rfl⟩⟩
  · intro mask _
    have hc : #({i | ¬ mask i} : Finset s) = #s - #({i | mask i} : Finset s) := by
      finset_card [Fintype.card_coe s]
    rw [prod_ite, prod_const, prod_const, card_map, hc]

/-- Indicator specialization of `bernExpect_eq_bernoulliAverage` for `bernProb`. -/
theorem bernProb_eq_bernoulliAverage [DecidableEq α] (s : Finset α) (p : ℝ)
    (E : Finset α → Prop) [DecidablePred E] :
    bernProb s p E = BitString.bernoulliAverage p fun mask : s → Bool =>
      if E (({i | mask i} : Finset s).map (Function.Embedding.subtype (· ∈ s))) then 1 else 0 := by
  rw [bernProb, bernExpect_eq_bernoulliAverage]
  congr 1
  funext mask
  split_ifs <;> rfl

/-! ### Weighted Harris–FKG correlation inequality -/

/-- Elementary exponential lower bound `Real.exp (-2 * x) ≤ 1 - x` on `[0, 1 / 2]`. -/
private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    (by nlinarith : (1 : ℝ) ≤ (1 - x) * (1 + 2 * x)).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * x)]) (by linarith))
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2 * x)).le
  rwa [one_mul, mul_assoc, ← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero,
    mul_one] at h2

/-- **Weighted Harris–FKG correlation inequality** ([AlonSpencer2016], Theorem 6.2.1 pp. 93–94,
Theorem 6.3.2 p. 96; historically [Harris1960]):
proved from Mathlib's `Finset.four_functions_theorem`, showing that on any finite set `s`, any two
real-valued functions `f, g : Finset α → ℝ` that are antitone on `s.powerset` are positively
correlated under `Bern(p)^⊗s` (`0 ≤ p ≤ 1`). -/
theorem harris_antitone_mul_le (s : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : Finset α → ℝ}
    (hf : ∀ ⦃R₁ R₂ : Finset α⦄, R₁ ⊆ s → R₂ ⊆ s → R₁ ⊆ R₂ → f R₂ ≤ f R₁)
    (hg : ∀ ⦃R₁ R₂ : Finset α⦄, R₁ ⊆ s → R₂ ⊆ s → R₁ ⊆ R₂ → g R₂ ≤ g R₁) :
    bernExpect s p f * bernExpect s p g ≤ bernExpect s p (fun R => f R * g R) := by
  classical
  set c : ℝ := f s
  set d : ℝ := g s
  let f' : Finset α → ℝ := fun R => max 0 (f R - c)
  let g' : Finset α → ℝ := fun R => max 0 (g R - d)
  have hf'_eq : ∀ R, R ⊆ s → f' R = f R - c := fun R hR =>
    max_eq_right (sub_nonneg.mpr (hf hR Subset.rfl hR))
  have hg'_eq : ∀ R, R ⊆ s → g' R = g R - d := fun R hR =>
    max_eq_right (sub_nonneg.mpr (hg hR Subset.rfl hR))
  have hf'_nn : ∀ R, 0 ≤ f' R := fun R => le_max_left 0 _
  have hg'_nn : ∀ R, 0 ≤ g' R := fun R => le_max_left 0 _
  have h4 := s.four_functions_theorem
    (f₁ := fun R => bernWeight s p R * f' R)
    (f₂ := fun R => bernWeight s p R * g' R)
    (f₃ := fun R => bernWeight s p R * (f' R * g' R))
    (f₄ := fun R => bernWeight s p R)
    (fun R => mul_nonneg (bernWeight_nonneg s hp0 hp1 R) (hf'_nn R))
    (fun R => mul_nonneg (bernWeight_nonneg s hp0 hp1 R) (hg'_nn R))
    (fun R => mul_nonneg (bernWeight_nonneg s hp0 hp1 R) (mul_nonneg (hf'_nn R) (hg'_nn R)))
    (fun R => bernWeight_nonneg s hp0 hp1 R)
    (fun A hA B hB => by
      have hAB : A ∩ B ⊆ s := inter_subset_left.trans hA
      have hAB' : A ∪ B ⊆ s := union_subset hA hB
      have ⟨e1, e2⟩ : #A + #B = #(A ∩ B) + #(A ∪ B) ∧
          (#s - #A) + (#s - #B) = (#s - #(A ∩ B)) + (#s - #(A ∪ B)) := by finset_card
      have hw_eq : bernWeight s p A * bernWeight s p B =
          bernWeight s p (A ∩ B) * bernWeight s p (A ∪ B) := by
        simp only [bernWeight]
        have h1 : p ^ #A * p ^ #B = p ^ #(A ∩ B) * p ^ #(A ∪ B) := by rw [← pow_add, e1, pow_add]
        have h2 : (1 - p) ^ (#s - #A) * (1 - p) ^ (#s - #B) =
            (1 - p) ^ (#s - #(A ∩ B)) * (1 - p) ^ (#s - #(A ∪ B)) := by rw [← pow_add, e2, pow_add]
        calc p ^ #A * (1 - p) ^ (#s - #A) * (p ^ #B * (1 - p) ^ (#s - #B))
            = (p ^ #A * p ^ #B) * ((1 - p) ^ (#s - #A) * (1 - p) ^ (#s - #B)) := by ring
          _ = _ := by rw [h1, h2]; ring
      have hf_le : f' A ≤ f' (A ∩ B) := by
        rw [hf'_eq A hA, hf'_eq (A ∩ B) hAB]
        linarith [hf hAB hA inter_subset_left]
      have hg_le : g' B ≤ g' (A ∩ B) := by
        rw [hg'_eq B hB, hg'_eq (A ∩ B) hAB]
        linarith [hg hAB hB inter_subset_right]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul hf_le hg_le (hg'_nn B) (hf'_nn (A ∩ B)))
        (mul_nonneg (bernWeight_nonneg s hp0 hp1 (A ∩ B)) (bernWeight_nonneg s hp0 hp1 (A ∪ B)))
      linarith [show bernWeight s p A * f' A * (bernWeight s p B * g' B) =
          (bernWeight s p (A ∩ B) * bernWeight s p (A ∪ B)) * (f' A * g' B) by
            rw [← hw_eq]; ring])
    Subset.rfl Subset.rfl
  simp only [powerset_sups_powerset_self, infs_eq_inter, coe_powerset,
    isLowerSet_preimage_coe_powerset, inter_self] at h4
  rw [show ∑ R ∈ s.powerset, bernWeight s p R = 1 by
    simpa only [bernExpect, mul_one] using bernExpect_one s p, mul_one] at h4
  have hf'_exp : bernExpect s p f' = bernExpect s p f - c := by
    rw [bernExpect_congr (g := fun R => f R + (-c)) fun R hR => by rw [hf'_eq R hR]; ring,
      bernExpect_add, bernExpect_const]
    ring
  have hg'_exp : bernExpect s p g' = bernExpect s p g - d := by
    rw [bernExpect_congr (g := fun R => g R + (-d)) fun R hR => by rw [hg'_eq R hR]; ring,
      bernExpect_add, bernExpect_const]
    ring
  have hfg'_exp : bernExpect s p (fun R => f' R * g' R) =
      bernExpect s p (fun R => f R * g R) - d * bernExpect s p f - c * bernExpect s p g +
        c * d := by
    rw [bernExpect_congr (g := fun R => (f R * g R + ((-d) * f R + (-c) * g R)) + c * d)
        fun R hR => by rw [hf'_eq R hR, hg'_eq R hR]; ring,
      bernExpect_add, bernExpect_add, bernExpect_add, bernExpect_mul_const, bernExpect_mul_const,
      bernExpect_const]
    ring
  change bernExpect s p f' * bernExpect s p g' ≤ bernExpect s p (fun R => f' R * g' R) at h4
  rw [hf'_exp, hg'_exp, hfg'_exp] at h4
  linarith

/-- **Weighted Harris–FKG correlation inequality for monotone functions**: on any finite set `s`,
any two real-valued functions `f, g : Finset α → ℝ` that are monotone on `s.powerset` are
positively correlated under `Bern(p)^⊗s` (`0 ≤ p ≤ 1`). -/
theorem harris_monotone_mul_le (s : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : Finset α → ℝ}
    (hf : ∀ ⦃R₁ R₂ : Finset α⦄, R₁ ⊆ s → R₂ ⊆ s → R₁ ⊆ R₂ → f R₁ ≤ f R₂)
    (hg : ∀ ⦃R₁ R₂ : Finset α⦄, R₁ ⊆ s → R₂ ⊆ s → R₁ ⊆ R₂ → g R₁ ≤ g R₂) :
    bernExpect s p f * bernExpect s p g ≤ bernExpect s p (fun R => f R * g R) := by
  have h := harris_antitone_mul_le s hp0 hp1 (f := fun R => -f R) (g := fun R => -g R)
    (fun _ _ h₁ h₂ h12 => neg_le_neg (hf h₁ h₂ h12))
    (fun _ _ h₁ h₂ h12 => neg_le_neg (hg h₁ h₂ h12))
  have hneg : ∀ u : Finset α → ℝ, bernExpect s p (fun R => -u R) = -bernExpect s p u := fun u => by
    simpa only [neg_one_mul] using bernExpect_mul_const s p (-1) u
  simpa only [hneg, neg_mul_neg] using h

/-- **Harris inequality for increasing events**: under `Bern(p)^⊗s` (`0 ≤ p ≤ 1`), any two
monotone events are positively correlated. -/
theorem bernProb_mul_le_of_monotone (s : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {P Q : Finset α → Prop} (hP : Monotone P) (hQ : Monotone Q) :
    bernProb s p P * bernProb s p Q ≤ bernProb s p fun R => P R ∧ Q R := by
  classical
  have hmono : ∀ (E : Finset α → Prop), Monotone E →
      ∀ ⦃R₁ R₂ : Finset α⦄, R₁ ⊆ s → R₂ ⊆ s → R₁ ⊆ R₂ →
        (if E R₁ then (1 : ℝ) else 0) ≤ if E R₂ then 1 else 0 := fun E hE R₁ _ _ _ h12 => by
    by_cases h1 : E R₁
    · simp only [h1, hE h12 h1, ↓reduceIte, le_refl]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num
  refine (harris_monotone_mul_le s hp0 hp1 (hmono P hP) (hmono Q hQ)).trans_eq ?_
  exact bernExpect_congr fun R _ => by
    by_cases h1 : P R <;> by_cases h2 : Q R <;> simp [h1, h2]

/-- Harris negative correlation between a decreasing event and an increasing event on `s.powerset`:
under `Bern(p)^⊗s` (`0 ≤ p ≤ 1`), if `P` is antitone on `s.powerset` and `Q` is monotone on
`s.powerset`, then `bernProb s p (fun R => P R ∧ Q R) ≤ bernProb s p P * bernProb s p Q`. -/
private theorem bernProb_and_le_mul_of_antitone_monotone (s : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {P Q : Finset α → Prop}
    (hP : ∀ ⦃R₁ R₂ : Finset α⦄, R₁ ⊆ s → R₂ ⊆ s → R₁ ⊆ R₂ → P R₂ → P R₁)
    (hQ : ∀ ⦃R₁ R₂ : Finset α⦄, R₁ ⊆ s → R₂ ⊆ s → R₁ ⊆ R₂ → Q R₁ → Q R₂) :
    bernProb s p (fun R => P R ∧ Q R) ≤ bernProb s p P * bernProb s p Q := by
  classical
  have hind : ∀ {E : Finset α → Prop},
      (∀ ⦃R₁ R₂ : Finset α⦄, R₁ ⊆ s → R₂ ⊆ s → R₁ ⊆ R₂ → E R₁ → E R₂) →
      ∀ ⦃R₁ R₂ : Finset α⦄, R₁ ⊆ s → R₂ ⊆ s → R₁ ⊆ R₂ →
        (if E R₁ then (1 : ℝ) else 0) ≤ if E R₂ then 1 else 0 := fun hE _ _ h₁ h₂ h12 => by
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (hE h₁ h₂ h12 h1)).elim
    · norm_num
    · exact le_rfl
  have hcorr : bernProb s p (fun R => ¬P R) * bernProb s p Q ≤
      bernProb s p (fun R => ¬P R ∧ Q R) :=
    (harris_monotone_mul_le s hp0 hp1 (hind fun _ _ h₁ h₂ h12 h1 h2 => h1 (hP h₁ h₂ h12 h2))
      (hind hQ)).trans_eq <|
      bernExpect_congr fun R _ => by by_cases h1 : P R <;> by_cases h2 : Q R <;> simp [h1, h2]
  have hsplit : bernProb s p (fun R => P R ∧ Q R) + bernProb s p (fun R => ¬P R ∧ Q R) =
      bernProb s p Q := by
    rw [bernProb, bernProb, ← bernExpect_add]
    exact bernExpect_congr fun R _ => by by_cases h1 : P R <;> by_cases h2 : Q R <;> simp [h1, h2]
  rw [bernProb_compl] at hcorr
  linarith

/-- **Harris inequality for a finite family** of increasing events. -/
theorem prod_le_bernProb_forall (s : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ι : Type*} (I : Finset ι) {E : ι → Finset α → Prop} (hE : ∀ i ∈ I, Monotone (E i)) :
    ∏ i ∈ I, bernProb s p (E i) ≤ bernProb s p fun R => ∀ i ∈ I, E i R := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty, bernProb_congr (P := fun R => ∀ i ∈ (∅ : Finset ι), E i R)
      (Q := fun _ => True) fun _ _ => by simp, bernProb_true]
  | insert a I ha ih =>
    rw [prod_insert ha]
    have hmono : Monotone fun R => ∀ i ∈ I, E i R :=
      fun _ _ hST hS i hi => hE i (mem_insert_of_mem hi) hST (hS i hi)
    calc bernProb s p (E a) * ∏ i ∈ I, bernProb s p (E i)
        ≤ bernProb s p (E a) * bernProb s p fun R => ∀ i ∈ I, E i R :=
          mul_le_mul_of_nonneg_left (ih fun i hi => hE i (mem_insert_of_mem hi))
            (bernProb_nonneg s hp0 hp1 _)
      _ ≤ bernProb s p fun R => E a R ∧ ∀ i ∈ I, E i R :=
          bernProb_mul_le_of_monotone s hp0 hp1 (hE a (mem_insert_self a I)) hmono
      _ = bernProb s p fun R => ∀ i ∈ insert a I, E i R :=
          bernProb_congr fun _ _ => by simp

/-- **Harris product & exponential lower bound for avoiding a list of nonempty sets**
(iterated from `harris_antitone_mul_le`, cf. [Harris1960]): for `0 ≤ p ≤ 1 / 2` and a list `ℬ` of
nonempty subsets of `s`,
`exp (-2 * ∑ B ∈ ℬ, p ^ #B) ≤ ∏ B ∈ ℬ, (1 - p ^ #B) ≤ bernProb s p (∀ B ∈ ℬ, ¬ B ⊆ R)`. -/
theorem harris_bernoulli_avoid_ge (s : Finset α)
    (ℬ : List (Finset α)) {p : ℝ} (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2)
    (hsub : ∀ B ∈ ℬ, B ⊆ s) (hne : ∀ B ∈ ℬ, B.Nonempty) :
    Real.exp (-2 * (ℬ.map fun B => p ^ B.card).sum) ≤
      bernProb s p (fun R => ∀ B ∈ ℬ, ¬ B ⊆ R) := by
  classical
  have hp1 : p ≤ 1 := by linarith
  have hprod : (ℬ.map fun B => 1 - p ^ B.card).prod ≤
      bernProb s p (fun R => ∀ B ∈ ℬ, ¬ B ⊆ R) := by
    induction ℬ with
    | nil =>
      rw [List.map_nil, List.prod_nil, bernProb_congr (Q := fun _ => True) fun _ _ => by simp,
        bernProb_true]
    | cons B t ih =>
      rw [List.map_cons, List.prod_cons]
      have htail := ih (fun B' hB' => hsub B' (List.mem_cons_of_mem B hB'))
        (fun B' hB' => hne B' (List.mem_cons_of_mem B hB'))
      have hneg := bernProb_and_le_mul_of_antitone_monotone s hp0 hp1
        (P := fun R => ∀ B' ∈ t, ¬ B' ⊆ R) (Q := fun R => B ⊆ R)
        (fun _ _ _ _ h hR B' hB' hsub' => hR B' hB' (hsub'.trans h))
        (fun _ _ _ _ h hsub' => hsub'.trans h)
      have hsplit : bernProb s p (fun R => ∀ B' ∈ B :: t, ¬ B' ⊆ R) +
          bernProb s p (fun R => (∀ B' ∈ t, ¬ B' ⊆ R) ∧ B ⊆ R) =
          bernProb s p (fun R => ∀ B' ∈ t, ¬ B' ⊆ R) := by
        rw [bernProb, bernProb, ← bernExpect_add]
        exact bernExpect_congr fun R _ => by
          by_cases hB : B ⊆ R <;> by_cases ht : ∀ B' ∈ t, ¬ B' ⊆ R <;> simp [hB, ht]
      rw [bernProb_subset (hsub B List.mem_cons_self)] at hneg
      nlinarith [sub_nonneg.mpr (pow_le_one₀ hp0 hp1 : p ^ B.card ≤ 1)]
  refine le_trans ?_ hprod
  clear hsub hprod
  induction ℬ with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero, Real.exp_zero, List.prod_nil, le_refl]
  | cons B t ih =>
    rw [List.map_cons, List.sum_cons, mul_add, Real.exp_add, List.map_cons, List.prod_cons]
    have hcard : 1 ≤ B.card := Finset.card_pos.mpr (hne B List.mem_cons_self)
    have hpow_le : p ^ B.card ≤ 1 / 2 :=
      (pow_le_pow_of_le_one hp0 hp1 hcard).trans (by rw [pow_one]; exact hp_half)
    exact mul_le_mul (exp_neg_two_mul_le_one_sub (pow_nonneg hp0 B.card) hpow_le)
      (ih fun B' hB' => hne B' (List.mem_cons_of_mem B hB')) (Real.exp_nonneg _) (by linarith)

/-! ### Fixed-size slice probabilities, de-Poissonization, and lower-tail Chernoff -/

/-- Every uniform fixed-size slice probability is nonnegative. -/
theorem sliceProb_nonneg (s : Finset α) (r : ℕ) (P : Finset α → Prop) [DecidablePred P] :
    0 ≤ sliceProb s r P := by
  unfold sliceProb; positivity

/-- Monotonicity of `sliceProb` under pointwise implication on `s.powersetCard r`. -/
theorem sliceProb_mono (s : Finset α) (r : ℕ)
    {P Q : Finset α → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ X ∈ s.powersetCard r, P X → Q X) :
    sliceProb s r P ≤ sliceProb s r Q := by
  unfold sliceProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (card_le_card fun X hX => ?_)
  simp only [mem_filter] at hX ⊢
  exact ⟨hX.1, h X hX.1 hX.2⟩

/-- Binary union bound for `sliceProb`. -/
theorem sliceProb_or_le (s : Finset α) (r : ℕ)
    (P Q : Finset α → Prop) [DecidablePred P] [DecidablePred Q] :
    sliceProb s r (fun X => P X ∨ Q X) ≤ sliceProb s r P + sliceProb s r Q := by
  classical
  unfold sliceProb
  rw [← add_div]
  gcongr
  have : ((s.powersetCard r).filter fun X => P X ∨ Q X).card ≤
      ((s.powersetCard r).filter P).card + ((s.powersetCard r).filter Q).card := by
    rw [filter_or]
    exact card_union_le _ _
  exact_mod_cast this

/-- Finite union bound for `sliceProb`. -/
theorem sliceProb_exists_le {ι : Type*} (I : Finset ι) (s : Finset α) (r : ℕ)
    (P : ι → Finset α → Prop) [∀ i, DecidablePred (P i)] :
    sliceProb s r (fun X => ∃ i ∈ I, P i X) ≤ ∑ i ∈ I, sliceProb s r (P i) := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp [sliceProb]
  | insert i I hi ih =>
    rw [sum_insert hi]
    have hmono : sliceProb s r (fun X => ∃ j ∈ insert i I, P j X) ≤
        sliceProb s r (fun X => P i X ∨ ∃ j ∈ I, P j X) :=
      sliceProb_mono s r fun X _ ⟨j, hj, hPj⟩ => by
        rcases mem_insert.mp hj with rfl | hj'
        · exact Or.inl hPj
        · exact Or.inr ⟨j, hj', hPj⟩
    exact hmono.trans ((sliceProb_or_le s r _ _).trans (add_le_add le_rfl ih))

/-- Step monotonicity of uniform fixed-size slice probability for any downward-closed event `E`. -/
private theorem sliceProb_succ_le (s : Finset α) {r : ℕ}
    (hr : r + 1 ≤ s.card) {E : Finset α → Prop} [DecidablePred E]
    (hE : ∀ ⦃R₁ R₂ : Finset α⦄, R₁ ⊆ R₂ → E R₂ → E R₁) :
    sliceProb s (r + 1) E ≤ sliceProb s r E := by
  classical
  let P : Finset (Finset α × α) :=
    ((s.powersetCard r).filter E ×ˢ s).filter fun Rx => Rx.2 ∉ Rx.1 ∧ E (insert Rx.2 Rx.1)
  have hlo : (r + 1) * ((s.powersetCard (r + 1)).filter E).card ≤ P.card := by
    have hsum : (r + 1) * ((s.powersetCard (r + 1)).filter E).card =
        ∑ R' ∈ (s.powersetCard (r + 1)).filter E, R'.card := by
      have hcongr : ∀ R' ∈ (s.powersetCard (r + 1)).filter E, R'.card = r + 1 := fun R' hR' =>
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR').1).2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum, ← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun Rx => (Rx.1.erase Rx.2, Rx.2)) ?_ ?_
    · intro Rx hRx
      rw [Finset.mem_coe, Finset.mem_sigma] at hRx
      obtain ⟨hR'pc, hER'⟩ := Finset.mem_filter.mp hRx.1
      obtain ⟨hR's, hR'c⟩ := Finset.mem_powersetCard.mp hR'pc
      have hxR' : Rx.2 ∈ Rx.1 := hRx.2
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.insert_erase hxR']
      exact ⟨⟨⟨⟨(Finset.erase_subset _ _).trans hR's,
        by rw [Finset.card_erase_of_mem hxR', hR'c]; omega⟩,
        hE (Finset.erase_subset _ _) hER'⟩, hR's hxR'⟩, ⟨Finset.notMem_erase _ _, hER'⟩⟩
    · intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_sigma] at ha hb
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨her, h2⟩
      have h1 : a.1 = b.1 := by
        rw [← Finset.insert_erase ha.2, ← Finset.insert_erase hb.2, her, h2]
      exact Sigma.ext h1 (by simp only [h2, heq_eq_eq])
  have hhi : P.card ≤ (s.card - r) * ((s.powersetCard r).filter E).card := by
    have hsub : P ⊆ ((s.powersetCard r).filter E).biUnion
        (fun R => (s \ R).image fun x => (R, x)) := by
      intro Rx hRx
      simp only [P, Finset.mem_filter, Finset.mem_product] at hRx
      rw [Finset.mem_biUnion]
      refine ⟨Rx.1, Finset.mem_filter.mpr hRx.1.1, Finset.mem_image.mpr ⟨Rx.2, Finset.mem_sdiff.mpr
        ⟨hRx.1.2, hRx.2.1⟩, rfl⟩⟩
    calc P.card
        ≤ (((s.powersetCard r).filter E).biUnion
            (fun R => (s \ R).image fun x => (R, x))).card := Finset.card_le_card hsub
      _ ≤ ∑ R ∈ (s.powersetCard r).filter E, ((s \ R).image fun x => (R, x)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ R ∈ (s.powersetCard r).filter E, (s \ R).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = (s.card - r) * ((s.powersetCard r).filter E).card := by
          have hcongr : ∀ R ∈ (s.powersetCard r).filter E, (s \ R).card = s.card - r := by
            intro R hR
            obtain ⟨hRs, hRc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1
            rw [Finset.card_sdiff_of_subset hRs, hRc]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcomb : (r + 1) * ((s.powersetCard (r + 1)).filter E).card ≤
      (s.card - r) * ((s.powersetCard r).filter E).card := hlo.trans hhi
  have hchoose := Nat.choose_succ_right_eq s.card r
  have hc1_pos : (0 : ℝ) < (s.card.choose (r + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hc0_pos : (0 : ℝ) < (s.card.choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  unfold sliceProb
  rw [div_le_div_iff₀ hc1_pos hc0_pos]
  have hcombR : ((r + 1 : ℕ) : ℝ) * (((s.powersetCard (r + 1)).filter E).card : ℝ) ≤
      ((s.card - r : ℕ) : ℝ) * (((s.powersetCard r).filter E).card : ℝ) := by
    exact_mod_cast hcomb
  have hchooseR : (s.card.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
      (s.card.choose r : ℝ) * ((s.card - r : ℕ) : ℝ) := by
    exact_mod_cast hchoose
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- Full monotonicity `r ≤ j ≤ #s → sliceProb s j E ≤ sliceProb s r E` for downward-closed `E`. -/
theorem sliceProb_le_of_le (s : Finset α) {r j : ℕ}
    (hrj : r ≤ j) (hj : j ≤ s.card) {E : Finset α → Prop} [DecidablePred E]
    (hE : ∀ ⦃R₁ R₂ : Finset α⦄, R₁ ⊆ R₂ → E R₂ → E R₁) :
    sliceProb s j E ≤ sliceProb s r E := by
  induction j with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hrj with rfl | hlt
    · exact le_rfl
    · exact (sliceProb_succ_le s hj hE).trans (ih (by omega) (by omega))

/-- Monotone de-Poissonization: `bernProb s p E ≤ bernProb s p (#R < r) + sliceProb s r E`. -/
theorem bernProb_le_tail_add_sliceProb (s : Finset α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {r : ℕ}
    {E : Finset α → Prop} [DecidablePred E]
    (hE : ∀ ⦃R₁ R₂ : Finset α⦄, R₁ ⊆ R₂ → E R₂ → E R₁) :
    bernProb s p E ≤ bernProb s p (fun R => R.card < r) + sliceProb s r E := by
  classical
  have hsplit : bernProb s p E ≤
      bernProb s p (fun R => R.card < r) + bernProb s p (fun R => r ≤ R.card ∧ E R) :=
    (bernProb_mono hp0 hp1 fun R _ hER => (lt_or_ge R.card r).imp id (⟨·, hER⟩)).trans
      (bernProb_or_le s hp0 hp1 _ _)
  refine hsplit.trans (add_le_add_right ?_ _)
  have hsub : Finset.Icc r s.card ⊆ Finset.range (s.card + 1) := fun j hj => by
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (by omega)
  have hpart : bernProb s p (fun R => r ≤ R.card ∧ E R) =
      ∑ j ∈ Finset.Icc r s.card,
        p ^ j * (1 - p) ^ (s.card - j) * (((s.powersetCard j).filter E).card : ℝ) := by
    rw [bernProb_eq_sum (E := fun R => r ≤ R.card ∧ E R), sum_filter,
      ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (s.card + 1))
        (fun R hR => Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hR)))),
      ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [show s.powerset.filter (fun R => R.card = j) = s.powersetCard j from
          ext fun _ => by simp only [mem_filter, mem_powerset, mem_powersetCard],
        ← Finset.sum_boole, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [bernWeight, (Finset.mem_powersetCard.mp hR).2]
      by_cases hER : E R <;> simp [hj.1, hER]
    · intro j hj hnot
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc] at hnot
      refine Finset.sum_eq_zero fun R hR =>
        ite_eq_right (fun h => by have := (Finset.mem_filter.mp hR).2; omega)
  rw [hpart]
  calc ∑ j ∈ Finset.Icc r s.card,
          p ^ j * (1 - p) ^ (s.card - j) * (((s.powersetCard j).filter E).card : ℝ)
      ≤ ∑ j ∈ Finset.Icc r s.card,
          p ^ j * (1 - p) ^ (s.card - j) * (s.card.choose j : ℝ) * sliceProb s r E := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have hmono := sliceProb_le_of_le s hj.1 hj.2 hE
        rw [sliceProb, div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hj.2)), mul_comm] at hmono
        rw [mul_assoc (p ^ j * (1 - p) ^ (s.card - j))]
        exact mul_le_mul_of_nonneg_left hmono
          (mul_nonneg (pow_nonneg hp0 j) (pow_nonneg (by linarith) _))
    _ = (∑ j ∈ Finset.Icc r s.card,
          p ^ j * (1 - p) ^ (s.card - j) * (s.card.choose j : ℝ)) * sliceProb s r E :=
        (Finset.sum_mul ..).symm
    _ ≤ (∑ j ∈ Finset.range (s.card + 1),
          p ^ j * (1 - p) ^ (s.card - j) * (s.card.choose j : ℝ)) * sliceProb s r E :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            mul_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))
              (Nat.cast_nonneg _))
          (sliceProb_nonneg s r E)
    _ = sliceProb s r E := by
        rw [← add_pow p (1 - p) s.card, add_sub_cancel, one_pow, one_mul]

/-- For any finite subset `S`, the probability that a uniform `k`-subset `X` of `s` contains `S`
is at most `(k / #s) ^ #S` (when `#s ≥ k` and `#S ≤ k`; it is `0` if `#S > k` or `¬ S ⊆ s`). -/
theorem sliceProb_subset_le [DecidableEq α] (s S : Finset α) {k : ℕ} (hk : k ≤ s.card) :
    sliceProb s k (fun X => S ⊆ X) ≤
      if S.card ≤ k then ((k : ℝ) / (s.card : ℝ)) ^ S.card else 0 := by
  split_ifs with hSk
  · by_cases hSs : S ⊆ s
    · rw [sliceProb, card_filter_powersetCard_subset S s k hSs hSk]
      by_cases hs0 : s.card = 0
      · simp [hs0, show k = 0 by omega, show S.card = 0 by omega]
      · have key : (s.card - S.card).choose (k - S.card) * s.card ^ S.card ≤
            s.card.choose k * k ^ S.card := by
          refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos (card_le_card hSs))
          calc s.card.choose S.card * ((s.card - S.card).choose (k - S.card) * s.card ^ S.card)
              = s.card.choose k * (k.choose S.card * s.card ^ S.card) := by
                rw [← mul_assoc, ← Nat.choose_mul hSk]; ring
            _ ≤ s.card.choose k * (s.card.choose S.card * k ^ S.card) :=
                Nat.mul_le_mul_left _ (Nat.choose_mul_pow_le hk S.card)
            _ = s.card.choose S.card * (s.card.choose k * k ^ S.card) := by ring
        have hs_pos : (0 : ℝ) < (s.card : ℝ) := by positivity
        have hch_pos : (0 : ℝ) < (s.card.choose k : ℝ) := by
          exact_mod_cast Nat.choose_pos hk
        rw [div_pow, div_le_div_iff₀ hch_pos (by positivity), mul_comm ((k : ℝ) ^ S.card)]
        exact_mod_cast key
    · have hemp : (s.powersetCard k).filter (S ⊆ ·) = ∅ := by
        rw [filter_eq_empty_iff]
        intro X hX hSX
        exact hSs (hSX.trans (mem_powersetCard.mp hX).1)
      rw [sliceProb, hemp, card_empty, Nat.cast_zero, zero_div]
      positivity
  · have hemp : (s.powersetCard k).filter (S ⊆ ·) = ∅ := by
      rw [filter_eq_empty_iff]
      intro X hX hSX
      have := (card_le_card hSX).trans_eq (mem_powersetCard.mp hX).2
      omega
    rw [sliceProb, hemp, card_empty, Nat.cast_zero, zero_div]

/-! ### Janson's inequalities (uniform-overlap, uniform-petal, and greedy) -/

/-- Ordered-pair overlap parameter `Δ = ∑_{P ∈ B} ∑_{Q ∈ B \ {P}, P ∩ Q ≠ ∅} p ^ #(P ∪ Q)`
for Janson's inequality ([AlonSpencer2016], §8.1 p. 128). -/
private def jansonDelta [DecidableEq α] (p : ℝ) (B : Finset (Finset α)) : ℝ :=
  ∑ P ∈ B, ∑ Q ∈ (B.erase P).filter (fun Q => ¬Disjoint P Q), p ^ (P ∪ Q).card

/-- Rewriting `jansonDelta p B` by factoring out `p ^ #P` from each inner overlap sum. -/
private theorem jansonDelta_eq_sum_sdiff [DecidableEq α] (p : ℝ) (B : Finset (Finset α)) :
    jansonDelta p B =
      ∑ P ∈ B, p ^ P.card *
        ∑ Q ∈ (B.erase P).filter (fun Q => ¬Disjoint P Q), p ^ (Q \ P).card :=
  sum_congr rfl fun P _ => by
    rw [mul_sum]
    refine sum_congr rfl fun Q _ => ?_
    rw [← pow_add, ← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]

/-- Uniform conditional overlap bound `Δ ≤ μ * D`. -/
private theorem jansonDelta_le_mul_of_deg [DecidableEq α] {p D : ℝ} (hp0 : 0 ≤ p)
    {B : Finset (Finset α)}
    (hdeg : ∀ P ∈ B, ∑ Q ∈ (B.erase P).filter (fun Q => ¬Disjoint P Q),
      p ^ (Q \ P).card ≤ D) :
    jansonDelta p B ≤ (∑ P ∈ B, p ^ P.card) * D := by
  rw [jansonDelta_eq_sum_sdiff, sum_mul]
  exact sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hdeg P hP) (pow_nonneg hp0 _)

/-- Single-pattern Janson MGF step: Harris–FKG and Jensen bound the conditional exponential MGF
`E[exp (-t X (P ∪ H))]` below by `exp (-t (1 + d_P)) * E[exp (-t X G)]`, where
`d_P = ∑ Q ∈ (B.erase P).filter (¬Disjoint P ·), p ^ #(Q \ P)`. -/
private theorem janson_mgf_step [DecidableEq α] {s P : Finset α} {B : Finset (Finset α)}
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t)
    (hBs : ∀ Q ∈ B, Q ⊆ s) :
    Real.exp (-t * (1 + ∑ Q ∈ (B.erase P).filter (fun Q => ¬Disjoint P Q), p ^ (Q \ P).card)) *
        bernExpect s p (fun G => Real.exp (-t * ((B.filter (· ⊆ G)).card : ℝ))) ≤
      bernExpect (s \ P) p (fun H => Real.exp (-t * ((B.filter (· ⊆ P ∪ H)).card : ℝ))) := by
  let X : Finset α → ℝ := fun G => ((B.filter (· ⊆ G)).card : ℝ)
  let B₁ := (B.erase P).filter fun Q => ¬Disjoint P Q
  let B₂ := B.filter fun Q => Disjoint P Q
  let X₁ : Finset α → ℝ := fun H => ((B₁.filter (fun Q => Q \ P ⊆ H)).card : ℝ)
  let X₂ : Finset α → ℝ := fun H => ((B₂.filter (fun Q => Q ⊆ H)).card : ℝ)
  have hX_split : ∀ H, X (P ∪ H) ≤ 1 + X₁ H + X₂ H := fun H => by
    have hsub : B.filter (· ⊆ P ∪ H) ⊆
        insert P (B₁.filter (fun Q => Q \ P ⊆ H) ∪ B₂.filter (fun Q => Q ⊆ H)) := fun Q hQ => by
      obtain ⟨hQB, hQsub⟩ := mem_filter.mp hQ
      by_cases hQP : Q = P
      · exact hQP ▸ mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        by_cases hd : Disjoint P Q
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hQB, hd⟩, fun x hx =>
            (mem_union.mp (hQsub hx)).resolve_left fun hxP => disjoint_left.mp hd hxP hx⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hQP, hQB⟩, hd⟩,
            fun x hx =>
              (mem_union.mp (hQsub (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2⟩)
    have hcard : (B.filter (· ⊆ P ∪ H)).card ≤
        1 + (B₁.filter (fun Q => Q \ P ⊆ H)).card + (B₂.filter (fun Q => Q ⊆ H)).card := by
      finset_card [hsub]
    dsimp only [X, X₁, X₂]
    exact_mod_cast hcard
  have hanti : ∀ (C : Finset (Finset α)) (g : Finset α → Finset α),
      ∀ ⦃A₁ A₂ : Finset α⦄, A₁ ⊆ s \ P → A₂ ⊆ s \ P → A₁ ⊆ A₂ →
        Real.exp (-t * ((C.filter (fun Q => g Q ⊆ A₂)).card : ℝ)) ≤
          Real.exp (-t * ((C.filter (fun Q => g Q ⊆ A₁)).card : ℝ)) := fun C g _ _ _ _ hA =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Nat.cast_le.mpr (card_le_card fun Q hQ =>
        mem_filter.mpr ⟨(mem_filter.mp hQ).1, (mem_filter.mp hQ).2.trans hA⟩)) (by linarith))
  have hE1 : bernExpect (s \ P) p X₁ = ∑ Q ∈ B₁, p ^ (Q \ P).card := by
    rw [bernExpect_congr fun H _ => (sum_boole (R := ℝ) (fun Q => Q \ P ⊆ H) B₁).symm,
      bernExpect_sum]
    exact sum_congr rfl fun Q hQ => (bernExpect_ite_eq_bernProb _).trans
      (bernProb_subset
        (sdiff_subset_sdiff (hBs Q (mem_erase.mp (mem_filter.mp hQ).1).2) Subset.rfl) p)
  have hJ1 : Real.exp (-t * ∑ Q ∈ B₁, p ^ (Q \ P).card) ≤
      bernExpect (s \ P) p (fun H => Real.exp (-t * X₁ H)) := by
    rw [← hE1, ← bernExpect_mul_const]
    exact exp_bernExpect_le (s \ P) hp0 hp1 _
  have hJ2 : bernExpect s p (fun G => Real.exp (-t * X G)) ≤
      bernExpect (s \ P) p (fun H => Real.exp (-t * X₂ H)) := by
    rw [← bernExpect_of_subset (sdiff_subset (s := s) (t := P))]
    refine bernExpect_le_bernExpect hp0 hp1 fun G _ => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (card_le_card fun Q hQ =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hQ).1).1,
          (mem_filter.mp hQ).2.trans inter_subset_left⟩)) (by linarith))
  calc Real.exp (-t * (1 + ∑ Q ∈ B₁, p ^ (Q \ P).card)) *
        bernExpect s p (fun G => Real.exp (-t * X G))
      = Real.exp (-t) * (Real.exp (-t * ∑ Q ∈ B₁, p ^ (Q \ P).card) *
          bernExpect s p (fun G => Real.exp (-t * X G))) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ Real.exp (-t) *
          bernExpect (s \ P) p (fun H => Real.exp (-t * X₁ H) * Real.exp (-t * X₂ H)) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul hJ1 hJ2 (bernExpect_nonneg hp0 hp1 fun _ _ => (Real.exp_pos _).le)
              (bernExpect_nonneg hp0 hp1 fun _ _ => (Real.exp_pos _).le)).trans
            (harris_antitone_mul_le (s \ P) hp0 hp1 (hanti B₁ (· \ P)) (hanti B₂ id)))
          (Real.exp_pos _).le
    _ ≤ bernExpect (s \ P) p (fun H => Real.exp (-t * X (P ∪ H))) := by
        rw [← bernExpect_mul_const]
        exact bernExpect_le_bernExpect hp0 hp1 fun H _ => by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hX_split H])

/-- Differential inequality for the Janson MGF `ψ(t) = E[exp (-t X)]`:
whenever `jansonDelta p B ≤ μ * (M - 1)`, `μ * exp (-t * M) * ψ(t) ≤ E[X * exp (-t X)]`. -/
private theorem janson_mgf_deriv_le_of_mul [DecidableEq α] {s : Finset α} {B : Finset (Finset α)}
    {p M t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t)
    (hBs : ∀ P ∈ B, P ⊆ s)
    (hΔ : jansonDelta p B ≤ (∑ P ∈ B, p ^ P.card) * (M - 1)) :
    (∑ P ∈ B, p ^ P.card) * Real.exp (-t * M) *
        bernExpect s p (fun G => Real.exp (-t * ((B.filter (· ⊆ G)).card : ℝ))) ≤
      bernExpect s p (fun G =>
        ((B.filter (· ⊆ G)).card : ℝ) * Real.exp (-t * ((B.filter (· ⊆ G)).card : ℝ))) := by
  let X : Finset α → ℝ := fun G => ((B.filter (· ⊆ G)).card : ℝ)
  let d : Finset α → ℝ := fun P =>
    ∑ Q ∈ (B.erase P).filter (fun Q => ¬Disjoint P Q), p ^ (Q \ P).card
  set μ : ℝ := ∑ P ∈ B, p ^ P.card
  have hjensen : μ * Real.exp (-t * M) ≤ ∑ P ∈ B, p ^ P.card * Real.exp (-t * (1 + d P)) := by
    have hpt : ∀ P ∈ B, p ^ P.card * (Real.exp (-t * M) * (1 + t * (M - 1) - t * d P)) ≤
        p ^ P.card * Real.exp (-t * (1 + d P)) := fun P _ =>
      mul_le_mul_of_nonneg_left (by
        have h1 := Real.add_one_le_exp (-t * (1 + d P) - -t * M)
        have h2 : Real.exp (-t * M) * Real.exp (-t * (1 + d P) - -t * M) =
            Real.exp (-t * (1 + d P)) := by rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (-t * M)]) (pow_nonneg hp0 _)
    have hsum : ∑ P ∈ B, p ^ P.card * (Real.exp (-t * M) * (1 + t * (M - 1) - t * d P)) =
        Real.exp (-t * M) * (μ + t * (μ * (M - 1) - jansonDelta p B)) := by
      rw [jansonDelta_eq_sum_sdiff]
      dsimp only [d, μ]
      sum_ring
    exact (by nlinarith [Real.exp_pos (-t * M), mul_nonneg ht (sub_nonneg.mpr hΔ)] :
      μ * Real.exp (-t * M) ≤ _).trans (hsum ▸ sum_le_sum hpt)
  have hX_expand : ∀ G, X G * Real.exp (-t * X G) =
      ∑ P ∈ B, if P ⊆ G then Real.exp (-t * X G) else 0 := fun G => by
    simp only [X, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul]
    exact sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [bernExpect_congr fun G _ => hX_expand G, bernExpect_sum]
  refine (mul_le_mul_of_nonneg_right hjensen
    (bernExpect_nonneg hp0 hp1 fun _ _ => (Real.exp_pos _).le)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun P hP => ?_
  rw [mul_assoc, bernExpect_mul_ind_subset (hBs P hP)]
  exact mul_le_mul_of_nonneg_left (janson_mgf_step hp0 hp1 ht hBs) (pow_nonneg hp0 _)

/-- Integrated Janson MGF bound: whenever `0 < M` and `jansonDelta p B ≤ μ * (M - 1)`,
`E[exp (-t X)] ≤ exp (-(μ / M) * (1 - exp (-t * M)))` for all `0 ≤ t`. -/
private theorem janson_mgf_le_of_mul [DecidableEq α] {s : Finset α} {B : Finset (Finset α)}
    {p M t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM : 0 < M) (ht : 0 ≤ t)
    (hBs : ∀ P ∈ B, P ⊆ s)
    (hΔ : jansonDelta p B ≤ (∑ P ∈ B, p ^ P.card) * (M - 1)) :
    bernExpect s p (fun G => Real.exp (-t * ((B.filter (· ⊆ G)).card : ℝ))) ≤
      Real.exp (-((∑ P ∈ B, p ^ P.card) / M) * (1 - Real.exp (-t * M))) := by
  set μ : ℝ := ∑ P ∈ B, p ^ P.card
  let X : Finset α → ℝ := fun G => ((B.filter (· ⊆ G)).card : ℝ)
  let ψ : ℝ → ℝ := fun u => bernExpect s p fun G => Real.exp (-u * X G)
  let φ : ℝ → ℝ := fun u => (μ / M) * (1 - Real.exp (-u * M))
  let F : ℝ → ℝ := fun u => ψ u * Real.exp (φ u)
  have hF_deriv : ∀ u, HasDerivAt F
      ((-bernExpect s p (fun G => X G * Real.exp (-u * X G)) +
          μ * Real.exp (-u * M) * ψ u) * Real.exp (φ u)) u := fun u => by
    have hψ : HasDerivAt ψ (-bernExpect s p fun G => X G * Real.exp (-u * X G)) u := by
      have h1 : HasDerivAt ψ
          (∑ G ∈ s.powerset, bernWeight s p G * ((-X G) * Real.exp (-u * X G))) u :=
        HasDerivAt.fun_sum fun G _ => by
          have harg : HasDerivAt (fun x => -x * X G) (-X G) u := by
            simpa using (hasDerivAt_id u).neg.mul_const (X G)
          simpa [mul_comm] using (harg.exp).const_mul (bernWeight s p G)
      refine h1.congr_deriv ?_
      rw [bernExpect, ← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have hφ : HasDerivAt φ (μ * Real.exp (-u * M)) u := by
      have h1 : HasDerivAt (fun x => -x * M) (-M) u := by
        simpa using (hasDerivAt_id u).neg.mul_const M
      refine (((h1.exp).const_sub 1).const_mul (μ / M)).congr_deriv ?_
      field_simp [hM.ne']
    exact ((hψ.mul hφ.exp).congr_deriv (by ring))
  have hle : F t ≤ F 0 :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _ => (hF_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hF_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Ici] at hu
        rw [(hF_deriv u).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg
          (by linarith [janson_mgf_deriv_le_of_mul hp0 hp1 hu.le hBs hΔ]) (Real.exp_pos _).le)
      (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp only [F, φ, ψ, neg_zero, zero_mul, Real.exp_zero, sub_self, mul_zero, mul_one,
    bernExpect_one] at hle
  have hres : ψ t ≤ Real.exp (-φ t) :=
    le_of_mul_le_mul_right
      (hle.trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])) (Real.exp_pos (φ t))
  exact hres.trans_eq (by congr 1; simp only [φ]; ring)

/-- Core Janson zero-event bound (`t → ∞` limit of the MGF inequality, cf. [AlonSpencer2016],
Theorem 8.7.2 p. 143): whenever `0 < M` and `jansonDelta p B ≤ μ * (M - 1)`,
`Pr[∀ P ∈ B, ¬P ⊆ G] ≤ exp (-μ / M)`. -/
private theorem janson_zero_le_of_mul [DecidableEq α] {s : Finset α} {B : Finset (Finset α)}
    {p M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM : 0 < M)
    (hBs : ∀ P ∈ B, P ⊆ s)
    (hΔ : jansonDelta p B ≤ (∑ P ∈ B, p ^ P.card) * (M - 1)) :
    bernProb s p (fun G => ∀ P ∈ B, ¬P ⊆ G) ≤ Real.exp (-(∑ P ∈ B, p ^ P.card) / M) := by
  set c : ℝ := (∑ P ∈ B, p ^ P.card) / M
  have hbound : ∀ t : ℝ, 0 ≤ t →
      bernProb s p (fun G => ∀ P ∈ B, ¬P ⊆ G) ≤ Real.exp (-c * (1 - Real.exp (-t * M))) :=
    fun t ht =>
      (bernExpect_le_bernExpect hp0 hp1 fun G _ => by
        classical
        split_ifs with hG
        · rw [filter_eq_empty_iff.mpr hG, card_empty, Nat.cast_zero, mul_zero, Real.exp_zero]
        · exact (Real.exp_pos _).le).trans (janson_mgf_le_of_mul hp0 hp1 hM ht hBs hΔ)
  have htend : Filter.Tendsto (fun t : ℝ => Real.exp (-c * (1 - Real.exp (-t * M))))
      Filter.atTop (nhds (Real.exp (-c))) := by
    have h1 : Filter.Tendsto (fun t : ℝ => -t * M) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.atBot_mul_const hM
    simpa only [Function.comp_def, sub_zero, mul_one] using
      (Real.continuous_exp.tendsto _).comp
        (((Real.tendsto_exp_atBot.comp h1).const_sub 1).const_mul (-c))
  rw [show -(∑ P ∈ B, p ^ P.card) / M = -c by simp only [c, neg_div]]
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, hbound⟩)

/-- Core Janson lower-tail bound: whenever `0 < M`, `0 ≤ ε`, and `jansonDelta p B ≤ μ * (M - 1)`,
`Pr[#(B.filter (· ⊆ G)) ≤ (1 - ε) * μ] ≤ exp (-(ε ^ 2 * μ) / (2 * M))`. -/
private theorem janson_lower_tail_le_of_mul [DecidableEq α] {s : Finset α}
    {B : Finset (Finset α)} {p M ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM : 0 < M) (hε : 0 ≤ ε)
    (hBs : ∀ P ∈ B, P ⊆ s)
    (hΔ : jansonDelta p B ≤ (∑ P ∈ B, p ^ P.card) * (M - 1)) :
    bernProb s p (fun G => ((B.filter (· ⊆ G)).card : ℝ) ≤ (1 - ε) * (∑ P ∈ B, p ^ P.card)) ≤
      Real.exp (-(ε ^ 2 * (∑ P ∈ B, p ^ P.card)) / (2 * M)) := by
  set μ : ℝ := ∑ P ∈ B, p ^ P.card
  set t₀ : ℝ := ε / M
  have ht₀ : 0 ≤ t₀ := div_nonneg hε hM.le
  have hmarkov : bernProb s p (fun G => ((B.filter (· ⊆ G)).card : ℝ) ≤ (1 - ε) * μ) ≤
      Real.exp (t₀ * ((1 - ε) * μ)) *
        bernExpect s p (fun G => Real.exp (-t₀ * ((B.filter (· ⊆ G)).card : ℝ))) := by
    refine (bernProb_mono (s := s) hp0 hp1
        (Q := fun G => Real.exp (-t₀ * ((1 - ε) * μ)) ≤
          Real.exp (-t₀ * ((B.filter (· ⊆ G)).card : ℝ)))
        (fun G _ hG => Real.exp_le_exp.mpr (by nlinarith))).trans
      ((bernProb_markov (s := s) (f := fun G => Real.exp (-t₀ * ((B.filter (· ⊆ G)).card : ℝ)))
        hp0 hp1 (Real.exp_pos (-t₀ * ((1 - ε) * μ))) (fun _ _ => (Real.exp_pos _).le)).trans_eq ?_)
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]
    congr 2
    ring
  refine hmarkov.trans ((mul_le_mul_of_nonneg_left (janson_mgf_le_of_mul hp0 hp1 hM ht₀ hBs hΔ)
    (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have htm : -t₀ * M = -ε := by dsimp only [t₀]; field_simp [hM.ne']
  have hterm : t₀ * ((1 - ε) * μ) = (μ / M) * (ε * (1 - ε)) := by
    dsimp only [t₀]; field_simp [hM.ne']
  have hgoal : (μ / M) * (-(ε ^ 2 / 2)) = -(ε ^ 2 * μ) / (2 * M) := by field_simp [hM.ne']
  rw [htm, hterm, ← hgoal]
  have hμM : 0 ≤ μ / M := div_nonneg (sum_nonneg fun _ _ => pow_nonneg hp0 _) hM.le
  nlinarith [Real.exp_neg_le_one_sub_add_sq_div_two hε]

/-- Uniform-overlap Janson lower-tail inequality ([AlonSpencer2016], Theorem 8.7.2 p. 143):
for `0 ≤ p ≤ 1`, `0 ≤ D`, `0 ≤ ε`, and `B ⊆ s.powerset` with conditional overlap bounded by `D`,
`bernProb s p (fun G => #(B.filter (· ⊆ G)) ≤ (1 - ε) * μ) ≤ exp (-(ε ^ 2 * μ) / (2 * (1 + D)))`. -/
private theorem bernProb_card_filter_subset_le [DecidableEq α] {s : Finset α} {p D ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    {B : Finset (Finset α)} (hBs : ∀ P ∈ B, P ⊆ s)
    (hdeg : ∀ P ∈ B, ∑ Q ∈ (B.erase P).filter (fun Q => ¬Disjoint P Q),
      p ^ (Q \ P).card ≤ D) :
    bernProb s p (fun G => ((B.filter (· ⊆ G)).card : ℝ) ≤ (1 - ε) * (∑ P ∈ B, p ^ P.card)) ≤
      Real.exp (-(ε ^ 2 * (∑ P ∈ B, p ^ P.card)) / (2 * (1 + D))) :=
  janson_lower_tail_le_of_mul hp0 hp1 (by linarith) hε hBs
    (by simpa only [add_sub_cancel_left] using jansonDelta_le_mul_of_deg hp0 hdeg)

/-- **Uniform-overlap Janson lower-tail corollary** on `s.powerset` ([AlonSpencer2016],
Theorem 8.7.2 p. 143; model and ordered-pair `Δ` p. 128, `γ = 1 / 2` with `Δ ≤ μ * D`): if every
`P ∈ B` satisfies `P ⊆ s`, `μ = ∑ P ∈ B, p ^ #P`, and for every `P ∈ B` the
overlapping conditional expectation satisfies
`∑ Q ∈ (B.erase P).filter (¬Disjoint P ·), p ^ #(Q \ P) ≤ D`, then
`bernProb s p (fun G => #(B.filter (· ⊆ G)) ≤ μ / 2) ≤ exp (-μ / (8 * (1 + D)))`. -/
theorem bernProb_card_filter_subset_le_half [DecidableEq α] {s : Finset α} {p D : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 ≤ D)
    {B : Finset (Finset α)} (hBs : ∀ P ∈ B, P ⊆ s)
    (hdeg : ∀ P ∈ B, ∑ Q ∈ (B.erase P).filter (fun Q => ¬Disjoint P Q),
      p ^ (Q \ P).card ≤ D) :
    bernProb s p (fun G => ((B.filter (· ⊆ G)).card : ℝ) ≤
        (∑ P ∈ B, p ^ P.card) / 2) ≤
      Real.exp (-(∑ P ∈ B, p ^ P.card) / (8 * (1 + D))) := by
  have h := bernProb_card_filter_subset_le hp0 hp1 hD (by norm_num : (0 : ℝ) ≤ 1 / 2) hBs hdeg
  refine (bernProb_congr fun _ _ => by ring_nf).trans_le (h.trans_eq ?_)
  congr 1
  field_simp [show (1 : ℝ) + D ≠ 0 by linarith]
  ring

/-- Elementary lower-tail binomial Chernoff bound for `p = (r / #s) * (1 + δ)` (`0 ≤ δ ≤ 1`):
`bernProb s p (#R < r) ≤ exp (-r * δ ^ 2 / 4)`. Proved as the disjoint (`D = 0`) specialization
of the uniform-overlap Janson lower-tail bound on singletons `{x} ⊆ s`. -/
theorem bernProb_card_lt_le_exp (s : Finset α) {r : ℕ}
    (hs : 0 < s.card) {p δ : ℝ} (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hp_eq : p = (r : ℝ) / (s.card : ℝ) * (1 + δ)) :
    bernProb s p (fun R => R.card < r) ≤ Real.exp (-(r : ℝ) * δ ^ 2 / 4) := by
  classical
  have hp0 : 0 ≤ p := by rw [hp_eq]; positivity
  set B : Finset (Finset α) := s.image singleton
  have hμ : ∑ P ∈ B, p ^ P.card = (r : ℝ) * (1 + δ) := by
    rw [sum_image fun _ _ _ _ h => singleton_injective h,
      sum_congr rfl fun _ _ => by rw [card_singleton, pow_one], sum_const, nsmul_eq_mul, hp_eq]
    field_simp [show (s.card : ℝ) ≠ 0 by positivity]
  have hdeg : ∀ P ∈ B, ∑ Q ∈ (B.erase P).filter (fun Q => ¬Disjoint P Q),
      p ^ (Q \ P).card ≤ (0 : ℝ) := fun P hP => by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hP
    rw [filter_eq_empty_iff.mpr fun Q hQ => by
      obtain ⟨hQP, hQB⟩ := mem_erase.mp hQ
      obtain ⟨y, _, rfl⟩ := mem_image.mp hQB
      exact not_not.mpr (disjoint_singleton.mpr fun h => hQP (h ▸ rfl)), sum_empty]
  have hmono : bernProb s p (fun R => R.card < r) ≤
      bernProb s p (fun R => ((B.filter (· ⊆ R)).card : ℝ) ≤
        (1 - δ / (1 + δ)) * ∑ P ∈ B, p ^ P.card) :=
    bernProb_mono hp0 hp1 fun R hRs hR => by
      have hflt : B.filter (· ⊆ R) = R.image singleton := by
        ext P
        simp only [B, mem_filter, mem_image]
        exact ⟨fun ⟨⟨x, _, hP⟩, hsub⟩ => ⟨x, singleton_subset_iff.mp (hP ▸ hsub), hP⟩,
          fun ⟨x, hxR, hP⟩ => ⟨⟨x, hRs hxR, hP⟩, hP ▸ singleton_subset_iff.mpr hxR⟩⟩
      rw [hflt, card_image_of_injective _ singleton_injective, hμ,
        show (1 - δ / (1 + δ)) * ((r : ℝ) * (1 + δ)) = (r : ℝ) by
          field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring]
      exact_mod_cast hR.le
  refine hmono.trans ((bernProb_card_filter_subset_le hp0 hp1 le_rfl (by positivity)
    (fun P hP => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hP
      exact singleton_subset_iff.mpr hx) hdeg).trans (Real.exp_le_exp.mpr ?_))
  rw [hμ, add_zero, mul_one,
    show -((δ / (1 + δ)) ^ 2 * ((r : ℝ) * (1 + δ))) / 2 =
      -(r : ℝ) * δ ^ 2 / (2 * (1 + δ)) by
      field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg (Nat.cast_nonneg r) (sq_nonneg δ)]

/-- Strict extension sum `∑_{A ∈ B, T ⊂ A} p ^ #(A \ T)` of a set family `B` above `T`. -/
@[expose] def extSum [DecidableEq α] (p : ℝ) (B : Finset (Finset α))
    (T : Finset α) : ℝ :=
  ∑ A ∈ B.filter (T ⊂ ·), p ^ (A \ T).card

/-- `extSum` is monotone in the set family when `0 ≤ p`. -/
theorem extSum_mono_left [DecidableEq α] {p : ℝ} (hp0 : 0 ≤ p)
    {B₁ B₂ : Finset (Finset α)} (h : B₁ ⊆ B₂) (T : Finset α) :
    extSum p B₁ T ≤ extSum p B₂ T :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) fun _ _ _ => pow_nonneg hp0 _

/-- Fiberwise powerset peeling over `E.powerset`: if no member of `B` is contained in `E` and every
nonempty fiber `T = A ∩ E` has strict extension sum bounded by `M`, then
`∑ A ∈ B, p ^ #(A \ E) ≤ 2 ^ #E * M`. -/
theorem sum_pow_sdiff_le_two_pow_mul [DecidableEq α] {p M : ℝ}
    (hp0 : 0 ≤ p) (hM0 : 0 ≤ M) {B : Finset (Finset α)} {E : Finset α}
    (hnsub : ∀ A ∈ B, ¬A ⊆ E)
    (hbound : ∀ T ∈ E.powerset, (B.filter (fun A => A ∩ E = T)).Nonempty →
      extSum p B T ≤ M) :
    ∑ A ∈ B, p ^ (A \ E).card ≤ (2 : ℝ) ^ E.card * M := by
  rw [← sum_fiberwise_of_maps_to (g := fun A => A ∩ E) (t := E.powerset)
    (fun _ _ => mem_powerset.mpr inter_subset_right)]
  refine (sum_le_sum fun T hT => ?_).trans_eq
    (by rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat])
  by_cases hne : (B.filter (fun A => A ∩ E = T)).Nonempty
  · rw [sum_congr (g := fun A => p ^ (A \ T).card) rfl fun A hA => by
      rw [← (mem_filter.mp hA).2, sdiff_inter_self_left]]
    refine (sum_le_sum_of_subset_of_nonneg (fun A hA => by
      simp only [mem_filter] at hA ⊢
      exact ⟨hA.1, Finset.ssubset_iff_subset_ne.mpr ⟨hA.2 ▸ inter_subset_left,
        fun heq => hnsub A hA.1 (heq ▸ hA.2 ▸ inter_subset_right)⟩⟩)
      fun _ _ _ => pow_nonneg hp0 _).trans (hbound T hT hne)
  · simp [not_nonempty_iff_eq_empty.mp hne, hM0]

/-- Conditional overlap bound for a uniform-size `e`-petal family with bounded nonempty extension
sums. -/
private theorem uniform_petal_deg_le [DecidableEq α] {B : Finset (Finset α)}
    {p M_lo : ℝ} {e : ℕ} (hp0 : 0 ≤ p) (hM0 : 0 ≤ M_lo)
    (he : ∀ P ∈ B, P.card = e)
    (hBlo : ∀ S : Finset α, S.Nonempty → extSum p B S ≤ M_lo)
    {P : Finset α} (hP : P ∈ B) :
    ∑ Q ∈ (B.erase P).filter (fun Q => ¬Disjoint P Q), p ^ (Q \ P).card ≤
      (2 : ℝ) ^ e * M_lo := by
  rw [← he P hP]
  refine sum_pow_sdiff_le_two_pow_mul hp0 hM0 (fun Q hQ hQP => ?_)
    fun S _ ⟨Q, hQ⟩ => ?_
  · simp only [mem_filter, mem_erase] at hQ
    exact hQ.1.1 (eq_of_subset_of_card_le hQP (by rw [he Q hQ.1.2, he P hP]))
  · simp only [mem_filter] at hQ
    have hSn : S.Nonempty := ne_empty_iff_nonempty.mp fun h =>
      hQ.1.2 (disjoint_iff_inter_eq_empty.mpr (by rw [inter_comm]; exact hQ.2.trans h))
    exact (extSum_mono_left hp0
      ((filter_subset _ _).trans (erase_subset _ _)) S).trans (hBlo S hSn)

/-- Extended Janson zero-event bound (`t → ∞` MGF limit) for a uniform-size `e`-petal family
`B ⊆ s.powerset` whose nonempty extension sums are bounded by `M_lo`:
`Pr[∀ P ∈ B, ¬P ⊆ G] ≤ exp (-(#B * p ^ e) / (1 + 2 ^ e * M_lo))`. -/
theorem bernProb_uniform_petal_forall_not_subset_le [DecidableEq α] {s : Finset α}
    {B : Finset (Finset α)} {p M_lo : ℝ} {e : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM0 : 0 ≤ M_lo)
    (hBs : ∀ P ∈ B, P ⊆ s) (he : ∀ P ∈ B, P.card = e)
    (hBlo : ∀ S : Finset α, S.Nonempty → extSum p B S ≤ M_lo) :
    bernProb s p (fun G => ∀ P ∈ B, ¬P ⊆ G) ≤
      Real.exp (-((B.card : ℝ) * p ^ e) / (1 + (2 : ℝ) ^ e * M_lo)) := by
  have hsum_eq : ∑ P ∈ B, p ^ P.card = (B.card : ℝ) * p ^ e := by
    rw [sum_congr rfl fun P hP => by rw [he P hP], sum_const, nsmul_eq_mul]
  rw [← hsum_eq]
  exact janson_zero_le_of_mul hp0 hp1 (by positivity) hBs
    (by simpa only [add_sub_cancel_left] using
      jansonDelta_le_mul_of_deg hp0 fun P hP => uniform_petal_deg_le hp0 hM0 he hBlo hP)

/-- Extended Janson half-expectation lower tail for a uniform-size `e`-petal family
`B ⊆ s.powerset` whose nonempty extension sums are bounded by `M_lo`:
`Pr[#(B.filter (· ⊆ G)) ≤ (#B * p ^ e) / 2] ≤ exp (-(#B * p ^ e) / (8 * (1 + 2 ^ e * M_lo)))`. -/
theorem bernProb_uniform_petal_le_half [DecidableEq α] {s : Finset α}
    {B : Finset (Finset α)} {p M_lo : ℝ} {e : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM0 : 0 ≤ M_lo)
    (hBs : ∀ P ∈ B, P ⊆ s) (he : ∀ P ∈ B, P.card = e)
    (hBlo : ∀ S : Finset α, S.Nonempty → extSum p B S ≤ M_lo) :
    bernProb s p (fun G => ((B.filter (· ⊆ G)).card : ℝ) ≤ ((B.card : ℝ) * p ^ e) / 2) ≤
      Real.exp (-((B.card : ℝ) * p ^ e) / (8 * (1 + (2 : ℝ) ^ e * M_lo))) := by
  have hsum_eq : ∑ P ∈ B, p ^ P.card = (B.card : ℝ) * p ^ e := by
    rw [sum_congr rfl fun P hP => by rw [he P hP], sum_const, nsmul_eq_mul]
  rw [← hsum_eq]
  exact bernProb_card_filter_subset_le_half hp0 hp1 (by positivity) hBs fun P hP =>
    uniform_petal_deg_le hp0 hM0 he hBlo hP

/-- **Greedy Janson step** under `Bern(p)^⊗s`: if `x K ⊆ s` and `x K` overlaps earlier
sets by at most `∑_{j < K, x j ∩ x K ≠ ∅} p ^ #(x j \ x K) ≤ θ`, then at least a
`(1 - θ) * p ^ #(x K)` fraction of the mass avoiding `x 0, …, x (K - 1)` contains `x K`. -/
theorem bernProb_subset_and_forall_not_subset_ge [DecidableEq α] {s : Finset α}
    {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : ℕ → Finset α) (K : ℕ) (hxK : x K ⊆ s)
    (hK : ∑ j ∈ (range K).filter (fun j => ¬Disjoint (x j) (x K)),
      p ^ (x j \ x K).card ≤ θ) :
    (1 - θ) * p ^ (x K).card * bernProb s p (fun y => ∀ j < K, ¬x j ⊆ y) ≤
      bernProb s p (fun y => x K ⊆ y ∧ ∀ j < K, ¬x j ⊆ y) := by
  by_cases hθ : θ ≤ 1
  · set C := (range K).filter fun j => ¬Disjoint (x j) (x K)
    let A : Finset α → Prop := fun y => ∀ j < K, ¬x j ⊆ y
    let D : Finset α → Prop := fun y => ∀ j < K, Disjoint (x j) (x K) → ¬x j ⊆ y
    have hAD : bernProb s p A ≤ bernProb s p D :=
      bernProb_mono hp0 hp1 fun _ _ hy j hj _ => hy j hj
    have hDind : bernProb s p (fun y => x K ⊆ y ∧ D y) = p ^ (x K).card * bernProb s p D :=
      bernProb_subset_and_of_forall_insert hxK p fun v hv R =>
        forall₂_congr fun j _ => imp_congr_right fun hdj => not_congr
          ⟨fun h u hu => (mem_insert.mp (h hu)).resolve_left fun hvu =>
              disjoint_left.mp hdj hu (hvu ▸ hv),
            fun h => h.trans (subset_insert v R)⟩
    have hDanti : ∀ ⦃A₁ A₂ : Finset α⦄, A₁ ⊆ s → A₂ ⊆ s → A₁ ⊆ A₂ → D A₂ → D A₁ :=
      fun _ _ _ _ hab h j hj hdj hsub => h j hj hdj (hsub.trans hab)
    have hpair : ∀ j ∈ C, bernProb s p (fun y => D y ∧ x K ∪ x j ⊆ y) ≤
        bernProb s p D * (p ^ (x K).card * p ^ (x j \ x K).card) := fun j _ => by
      by_cases hjs : x j ⊆ s
      · refine (bernProb_and_le_mul_of_antitone_monotone s hp0 hp1 hDanti
          (fun _ _ _ _ h hab => hab.trans h)).trans_eq ?_
        rw [bernProb_subset (union_subset hxK hjs), ← pow_add,
          ← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
      · rw [bernProb_congr (Q := fun _ => False) fun y hys =>
            ⟨fun ⟨_, hsub⟩ => hjs (subset_union_right.trans (hsub.trans hys)), False.elim⟩,
          bernProb_false]
        exact mul_nonneg (bernProb_nonneg s hp0 hp1 _) (by positivity)
    have hcov : bernProb s p (fun y => x K ⊆ y ∧ D y) ≤
        bernProb s p (fun y => x K ⊆ y ∧ A y) +
          ∑ j ∈ C, bernProb s p (fun y => D y ∧ x K ∪ x j ⊆ y) :=
      (bernProb_mono hp0 hp1 fun y _ ⟨hKsub, hDy⟩ => by
        by_cases hAy : A y
        · exact Or.inl ⟨hKsub, hAy⟩
        · dsimp only [A] at hAy
          push Not at hAy
          obtain ⟨j, hj, hjy⟩ := hAy
          exact Or.inr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, fun hd => hDy j hj hd hjy⟩,
            hDy, union_subset hKsub hjy⟩).trans
        ((bernProb_or_le s hp0 hp1 _ _).trans
          (add_le_add le_rfl (bernProb_exists_le C s hp0 hp1 _)))
    have hsum : ∑ j ∈ C, bernProb s p (fun y => D y ∧ x K ∪ x j ⊆ y) ≤
        bernProb s p D * p ^ (x K).card * θ :=
      ((sum_le_sum hpair).trans_eq (by sum_ring)).trans
        (mul_le_mul_of_nonneg_left hK (mul_nonneg (bernProb_nonneg s hp0 hp1 _) (pow_nonneg hp0 _)))
    nlinarith [hDind, hcov, hsum, mul_le_mul_of_nonneg_left hAD
      (mul_nonneg (sub_nonneg.mpr hθ) (pow_nonneg hp0 (x K).card))]
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hp0 _))
      (bernProb_nonneg s hp0 hp1 _)).trans (bernProb_nonneg s hp0 hp1 _)

/-- **Greedy Janson inequality** under `Bern(p)^⊗s`: if each `x k ⊆ s` (`k < K`) has backward
overlap `∑_{j < k, x j ∩ x k ≠ ∅} p ^ #(x j \ x k) ≤ θ`, then
`bernProb s p (fun y => ∀ k < K, ¬x k ⊆ y) ≤ ∏ k ∈ range K, (1 - (1 - θ) * p ^ #(x k))`. -/
theorem bernProb_forall_not_subset_le_prod [DecidableEq α] {s : Finset α}
    {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : ℕ → Finset α) (K : ℕ) (hxs : ∀ k < K, x k ⊆ s)
    (hx : ∀ k < K, ∑ j ∈ (range k).filter (fun j => ¬Disjoint (x j) (x k)),
      p ^ (x j \ x k).card ≤ θ) :
    bernProb s p (fun y => ∀ k < K, ¬x k ⊆ y) ≤
      ∏ k ∈ range K, (1 - (1 - θ) * p ^ (x k).card) := by
  classical
  by_cases hθ1 : θ ≤ 1
  · induction K with
    | zero =>
      rw [prod_range_zero, bernProb_congr (Q := fun _ => True) fun _ _ => by simp, bernProb_true]
    | succ K ih =>
      have hθ0 : 0 ≤ θ :=
        (sum_nonneg fun _ _ => pow_nonneg hp0 _).trans (hx K (Nat.lt_succ_self K))
      have hstep := bernProb_subset_and_forall_not_subset_ge hp0 hp1 x K
        (hxs K (Nat.lt_succ_self K)) (hx K (Nat.lt_succ_self K))
      have hsplit : bernProb s p (fun y => ∀ k < K + 1, ¬x k ⊆ y) +
          bernProb s p (fun y => x K ⊆ y ∧ ∀ j < K, ¬x j ⊆ y) =
          bernProb s p (fun y => ∀ j < K, ¬x j ⊆ y) := by
        rw [bernProb, bernProb, ← bernExpect_add]
        refine bernExpect_congr fun y _ => ?_
        have hiff : (∀ k < K + 1, ¬x k ⊆ y) ↔ ¬x K ⊆ y ∧ ∀ j < K, ¬x j ⊆ y := by
          simp only [Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, forall_eq, and_comm]
        split_ifs <;> simp_all
      have hfac : 0 ≤ 1 - (1 - θ) * p ^ (x K).card := by
        have : (1 - θ) * p ^ (x K).card ≤ 1 * 1 :=
          mul_le_mul (by linarith) (pow_le_one₀ hp0 hp1) (pow_nonneg hp0 _) zero_le_one
        linarith
      rw [prod_range_succ]
      exact (by linarith : bernProb s p (fun y => ∀ k < K + 1, ¬x k ⊆ y) ≤
          bernProb s p (fun y => ∀ j < K, ¬x j ⊆ y) * (1 - (1 - θ) * p ^ (x K).card)).trans
        (mul_le_mul_of_nonneg_right
          (ih (fun k hk => hxs k (Nat.lt_succ_of_lt hk)) (fun k hk => hx k (Nat.lt_succ_of_lt hk)))
          hfac)
  · exact (bernProb_le_one s hp0 hp1 _).trans <|
      (prod_const_one (s := range K)).symm.trans_le <|
        prod_le_prod₀ (fun _ _ => zero_le_one) fun k _ => by
          nlinarith [pow_nonneg hp0 (x k).card]

/-! ### Chebyshev lower tails -/

/-- Two-sided Chebyshev deviation bound for Bernoulli(`q`) subset cardinality:
`bernProb s q (fun G => t ≤ |#G - #s * q|) ≤ #s * q / t ^ 2`. -/
theorem bernProb_card_dev_ge (s : Finset α) {q t : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 < t) :
    bernProb s q (fun G => t ≤ |(G.card : ℝ) - (s.card : ℝ) * q|) ≤
      (s.card : ℝ) * q / t ^ 2 := by
  classical
  have hch2 : ∀ m : ℕ, 2 * (m.choose 2 : ℝ) = (m : ℝ) ^ 2 - (m : ℝ) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ, mul_add, ih]
      ring
  have hmean : bernExpect s q (fun G => (G.card : ℝ)) = (s.card : ℝ) * q := by
    simpa only [Nat.choose_one_right, pow_one, mul_comm] using bernExpect_choose s 1 q
  have hvar : bernExpect s q (fun G => ((G.card : ℝ) - (s.card : ℝ) * q) ^ 2) =
      (s.card : ℝ) * q * (1 - q) := by
    set μ : ℝ := (s.card : ℝ) * q
    have hrew : ∀ G : Finset α, ((G.card : ℝ) - μ) ^ 2 =
        2 * (G.card.choose 2 : ℝ) + (1 - 2 * μ) * (G.card : ℝ) + μ ^ 2 := fun G => by
      linarith [hch2 G.card]
    rw [bernExpect_congr fun G _ => hrew G, bernExpect_add, bernExpect_add,
      bernExpect_mul_const, bernExpect_mul_const, bernExpect_const,
      bernExpect_choose s 2 q, hmean]
    rw [show 2 * (q ^ 2 * (s.card.choose 2 : ℝ)) = q ^ 2 * (2 * (s.card.choose 2 : ℝ)) by ring,
      hch2 s.card]
    dsimp only [μ]
    ring
  have h1 := bernProb_markov (s := s) (p := q) (t := t ^ 2) hq0 hq1 (sq_pos_of_pos ht)
    (f := fun G => ((G.card : ℝ) - (s.card : ℝ) * q) ^ 2) (fun _ _ => sq_nonneg _)
  have h2 : bernProb s q (fun G => t ≤ |(G.card : ℝ) - (s.card : ℝ) * q|) ≤
      bernProb s q (fun G => t ^ 2 ≤ ((G.card : ℝ) - (s.card : ℝ) * q) ^ 2) :=
    bernProb_mono hq0 hq1 fun G _ hG => by
      have : t ^ 2 ≤ |(G.card : ℝ) - (s.card : ℝ) * q| ^ 2 := pow_le_pow_left₀ ht.le hG 2
      rwa [sq_abs] at this
  refine h2.trans (h1.trans ?_)
  rw [hvar]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
  have h1q : 1 - q ≤ 1 := by linarith
  nlinarith [mul_nonneg (Nat.cast_nonneg s.card) hq0]

/-- Chebyshev lower tail for Bernoulli(`q`) subset size:
`bernProb s q (fun G => (#G : ℝ) < #s * q / 2) ≤ 4 / (#s * q)`. -/
theorem bernProb_card_lt_half (s : Finset α) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hs : 0 < s.card) :
    bernProb s q (fun G => (G.card : ℝ) < (s.card : ℝ) * q / 2) ≤
      4 / ((s.card : ℝ) * q) := by
  set μ : ℝ := (s.card : ℝ) * q
  have hμ : 0 < μ := mul_pos (Nat.cast_pos.mpr hs) hq0
  have hmono : bernProb s q (fun G => (G.card : ℝ) < μ / 2) ≤
      bernProb s q (fun G => μ / 2 ≤ |(G.card : ℝ) - μ|) :=
    bernProb_mono hq0.le hq1 fun G _ hG => by
      rw [abs_of_neg (by linarith)]
      linarith
  refine hmono.trans ((bernProb_card_dev_ge s hq0.le hq1 (by positivity)).trans_eq ?_)
  field_simp [hμ.ne']
  ring

end Cslib.Combinatorics.BernoulliSubset
