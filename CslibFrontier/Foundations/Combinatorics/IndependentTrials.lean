/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Many independent Bernoulli trials avoiding each other's selected coordinates

A subset of the product of trial indices and coordinates represents the independent samples.
A trial may select a set of coordinates using its own sample. In the decision-tree
application these coordinates are the queries on the paths used by a successful term.

## Main definitions

* `Cslib.Combinatorics.BernoulliSubset.trial` extracts one sample from the product.

## Main results

* `Cslib.Combinatorics.BernoulliSubset.bernProb_two_trials` gives the joint probability of
  a predicate of two samples as an iterated Bernoulli expectation.
* `Cslib.Combinatorics.BernoulliSubset.bernProb_many_trials` gives a simultaneous lower bound
  for many successful trials and avoidance of all coordinates selected by other trials.
* `Cslib.Combinatorics.BernoulliSubset.card_le_of_bernProb_ge_half` converts a bound on
  successful arrays for each sample into a bound on arrays with frequent success.
-/

public section

namespace Cslib.Combinatorics.BernoulliSubset

open Finset

variable {α β κ : Type*}

/-- Double counting with Bernoulli weights. If each array in `B` succeeds on at least
half the probability mass, while each fixed sample admits at most `K` successful arrays,
then `B` has at most `2 * K` elements. -/
theorem card_le_of_bernProb_ge_half {X : Type*} (R : Finset α) (B : Finset X)
    (J : X → Finset α → Prop) {p K : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hprob : ∀ x ∈ B, 1 / 2 ≤ bernProb R p (J x))
    (hcount : ∀ W ⊆ R, ∀ C : Finset X, (∀ x ∈ C, J x W) → (#C : ℝ) ≤ K) :
    (#B : ℝ) ≤ 2 * K := by
  classical
  have h : (∑ x ∈ B, bernProb R p (J x)) ≤ K := by
    simp only [bernProb, ← bernExpect_sum]
    refine le_trans ?_ (bernExpect_const R p K).le
    refine bernExpect_le_bernExpect hp0 hp1 fun W hW => ?_
    rw [sum_boole]
    exact hcount W hW _ fun x hx => (mem_filter.mp hx).2
  have hl := (sum_le_sum hprob).trans h
  rw [sum_const, nsmul_eq_mul] at hl
  linarith

private theorem bernExpect_map (R : Finset α) (e : α ↪ β) (p : ℝ) (f : Finset β → ℝ) :
    bernExpect (R.map e) p f = bernExpect R p (fun S => f (S.map e)) := by
  classical
  induction R using Finset.induction generalizing f with
  | empty => simp
  | insert x R hx ih =>
    rw [map_insert, bernExpect_insert (by simpa only [mem_map'] using hx),
      bernExpect_insert hx, ih, ih]
    simp only [map_insert]

variable [DecidableEq α] [DecidableEq κ]

/-- The subset retained by trial `i` when `W` is sampled on a product with `R`. -/
@[expose] def trial (R : Finset α) (W : Finset (κ × α)) (i : κ) : Finset α :=
  R.filter fun x => (i, x) ∈ W

variable [Fintype κ]

/-- Distinct trial indices give independent samples, each with the original law. -/
theorem bernProb_two_trials (R : Finset α) (p : ℝ) {i j : κ} (hij : i ≠ j)
    (E : Finset α → Finset α → Prop) :
    bernProb (univ ×ˢ R) p (fun W => E (trial R W i) (trial R W j)) =
      bernExpect R p (fun S => bernProb R p (E S)) := by
  classical
  let Q := ({i} : Finset κ) ×ˢ R ∪ ({j} : Finset κ) ×ˢ R
  let f (W : Finset (κ × α)) := if E (trial R W i) (trial R W j) then (1 : ℝ) else 0
  have hQ : Q ⊆ univ ×ˢ R := union_subset
    (product_subset_product (subset_univ _) Subset.rfl)
    (product_subset_product (subset_univ _) Subset.rfl)
  have he (W : Finset (κ × α)) : f W = f (W ∩ Q) := by
    have h (k : κ) (hk : k = i ∨ k = j) : trial R (W ∩ Q) k = trial R W k := by
      ext x
      simp only [trial, Q, mem_filter, mem_inter, mem_union, mem_product, mem_singleton]
      grind
    simp only [f, h i (.inl rfl), h j (.inr rfl)]
  have hd : Disjoint (({i} : Finset κ) ×ˢ R) (({j} : Finset κ) ×ˢ R) :=
    disjoint_product.mpr (.inl (by simp [hij]))
  change bernExpect _ _ f = _
  rw [bernExpect_congr (fun W _ => he W), bernExpect_of_subset hQ,
    bernExpect_union_of_disjoint hd, singleton_product, bernExpect_map]
  refine bernExpect_congr fun S hS => ?_
  rw [singleton_product, bernExpect_map]
  refine bernExpect_congr fun T hT => ?_
  let U := S.map (Function.Embedding.sectR i α) ∪ T.map (Function.Embedding.sectR j α)
  have hi : trial R U i = S := by
    ext x
    simp [trial, U, hij.symm, and_iff_right_of_imp (show x ∈ S → x ∈ R from fun hx => hS hx)]
  have hj : trial R U j = T := by
    ext x
    simp [trial, U, hij, and_iff_right_of_imp (show x ∈ T → x ∈ R from fun hx => hT hx)]
  change f U = _
  simp only [f, hi, hj]

/-- A fixed trial chooses `D` coordinates or fewer without seeing the other samples.
A different trial hits this set with probability at most `D * p`. -/
private theorem cross_hit_le (R : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {D : ℕ} (watch : Finset α → Finset α) (hwatch : ∀ S ⊆ R, #(watch S) ≤ D)
    {i j : κ} (hij : i ≠ j) :
    bernProb (univ ×ˢ R) p (fun W => ¬ Disjoint (watch (trial R W i)) (trial R W j)) ≤
      D * p := by
  rw [bernProb_two_trials R p hij (fun S T => ¬ Disjoint (watch S) T)]
  refine le_trans ?_ (bernExpect_const R p (D * p)).le
  refine bernExpect_le_bernExpect hp0 hp1 fun S hS => ?_
  let U := watch S ∩ R
  calc
    _ ≤ bernProb R p (fun T => ∃ a ∈ U, a ∈ T) := by
      refine bernProb_mono hp0 hp1 fun T hT h => ?_
      obtain ⟨a, ha, haT⟩ := not_disjoint_iff.mp h
      exact ⟨a, mem_inter.mpr ⟨ha, hT haT⟩, haT⟩
    _ ≤ ∑ a ∈ U, bernProb R p (fun T => a ∈ T) :=
      bernProb_exists_le U R hp0 hp1 fun a T => a ∈ T
    _ ≤ #U • p := sum_le_card_nsmul _ _ _ fun _ ha => (bernProb_mem (mem_inter.mp ha).2).le
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card inter_subset_left).trans (hwatch S hS))) hp0

private theorem any_cross_hit_le (R : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {D : ℕ} (watch : Finset α → Finset α) (hwatch : ∀ S ⊆ R, #(watch S) ≤ D) :
    bernProb ((univ : Finset κ) ×ˢ R) p (fun W =>
      ¬ ∀ i j, i ≠ j → Disjoint (watch (trial R W i)) (trial R W j)) ≤
        (Fintype.card κ : ℝ) ^ 2 * D * p := by
  let I := (univ : Finset (κ × κ)).filter fun e => e.1 ≠ e.2
  let B (e : κ × κ) (W : Finset (κ × α)) :=
    ¬ Disjoint (watch (trial R W e.1)) (trial R W e.2)
  calc
    _ ≤ bernProb (univ ×ˢ R) p (fun W => ∃ e ∈ I, B e W) := by
      refine bernProb_mono hp0 hp1 fun W _ h => ?_
      by_contra hn
      exact h fun i j hij => by_contra fun hd =>
        hn ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, hd⟩
    _ ≤ ∑ e ∈ I, bernProb (univ ×ˢ R) p (B e) := bernProb_exists_le I _ hp0 hp1 B
    _ ≤ #I • (D * p) := sum_le_card_nsmul _ _ _ fun _ he =>
      cross_hit_le R hp0 hp1 watch hwatch (mem_filter.mp he).2
    _ ≤ _ := by
      have hI : #I ≤ (Fintype.card κ) ^ 2 :=
        (card_le_univ I).trans_eq (by rw [Fintype.card_prod, sq])
      rw [nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)

private theorem double_failure_le (R : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset α → Prop) (ha : 1 / 2 ≤ bernProb R p A) {i j : κ} (hij : i ≠ j) :
    bernProb (univ ×ˢ R) p (fun W => ¬ A (trial R W i) ∧ ¬ A (trial R W j)) ≤ 1 / 4 := by
  classical
  have hf : bernProb R p (fun T => ¬ A T) ≤ 1 / 2 := by
    rw [bernProb_compl]
    linarith
  rw [bernProb_two_trials R p hij (fun S T => ¬ A S ∧ ¬ A T)]
  calc
    _ ≤ bernExpect R p (fun S => 1 / 2 * (if ¬ A S then 1 else 0)) := by
      refine bernExpect_le_bernExpect hp0 hp1 fun S _ => ?_
      by_cases h : A S
      · simp [h]
      · simpa [h] using hf
    _ = 1 / 2 * bernProb R p (fun S => ¬ A S) := by
      rw [bernExpect_mul_const, bernExpect_ite_eq_bernProb]
    _ ≤ _ := by linarith

omit [DecidableEq κ] [Fintype κ] in
open Classical in
/-- Pair the `8L` trials. If at most `L` succeed, at least `3L` pairs fail twice. The
expected number of such pairs is at most `L`. -/
private theorem few_successes_le (R : Finset α) (L : ℕ) (hL : 0 < L)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α → Prop) (ha : 1 / 2 ≤ bernProb R p A) :
    bernProb ((univ : Finset (Fin (8 * L))) ×ˢ R) p (fun W =>
      #{i | A (trial R W i)} ≤ L) ≤ 1 / 3 := by
  let F (k : Fin (4 * L)) (W : Finset (Fin (8 * L) × α)) :=
    ¬ A (trial R W ⟨2 * k, by omega⟩) ∧ ¬ A (trial R W ⟨2 * k + 1, by omega⟩)
  let Z (W : Finset (Fin (8 * L) × α)) := (#{k | F k W} : ℝ)
  let U := (univ : Finset (Fin (8 * L))) ×ˢ R
  have hcount (W : Finset (Fin (8 * L) × α)) (h : #{i | A (trial R W i)} ≤ L) :
      3 * (L : ℝ) ≤ Z W := by
    let V := univ.filter fun i => A (trial R W i)
    have hV : #{k | ¬ F k W} ≤ #V := by
      refine card_le_card_of_surjOn (fun i => (⟨i / 2, by omega⟩ : Fin (4 * L))) ?_
      intro k hk
      have hk' := (mem_filter.mp hk).2
      by_cases ht : A (trial R W ⟨2 * k + 1, by omega⟩)
      · exact ⟨_, mem_filter.mpr ⟨mem_univ _, ht⟩, Fin.ext (by dsimp only; omega)⟩
      · exact ⟨⟨2 * k, by omega⟩, mem_filter.mpr ⟨mem_univ _,
          by_contra fun hf => hk' ⟨hf, ht⟩⟩, Fin.ext (by dsimp only; omega)⟩
    have hc := card_filter_add_card_filter_not (s := univ) (fun k => F k W)
    rw [card_univ, Fintype.card_fin] at hc
    have h' : #V ≤ L := h
    dsimp only [Z]
    exact_mod_cast (show 3 * L ≤ #{k | F k W} by omega)
  have hmean : bernExpect U p Z ≤ L := by
    have he : bernExpect U p Z = ∑ k, bernProb U p (F k) := by
      simp only [bernProb, ← bernExpect_sum]
      refine bernExpect_congr fun W _ => ?_
      rw [show Z W = _ from (sum_boole (R := ℝ) (fun k => F k W) univ).symm]
      exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
    rw [he]
    refine (sum_le_card_nsmul _ _ (1 / 4) ?_).trans ?_
    · intro k _
      exact double_failure_le R hp0 hp1 A ha (by simp [Fin.ext_iff])
    · rw [nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      linarith
  have hpos : 0 < 3 * (L : ℝ) := by positivity
  refine (bernProb_mono hp0 hp1 fun W _ => hcount W).trans ?_
  refine (bernProb_markov hp0 hp1 hpos (f := Z) (fun _ _ => Nat.cast_nonneg _)).trans ?_
  rw [div_le_iff₀ hpos]
  linarith

omit [DecidableEq κ] [Fintype κ] in
open Classical in
/-- Among `8L` independent samples with success probability at least one half, more than
`L` succeed and each avoids the coordinates selected by every other trial with probability
at least one half, provided the union bound on cross-trial hits is at most `1 / 8`. -/
theorem bernProb_many_trials (R : Finset α) (L D : ℕ) (hL : 0 < L)
    (A : Finset α → Prop) (watch : Finset α → Finset α)
    (hwatch : ∀ S ⊆ R, #(watch S) ≤ D) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 1 / 2 ≤ bernProb R p A) (hsmall : (8 * L : ℝ) ^ 2 * D * p ≤ 1 / 8) :
    1 / 2 ≤ bernProb ((univ : Finset (Fin (8 * L))) ×ˢ R) p (fun W =>
      L < #{i | A (trial R W i)} ∧
        ∀ i j, i ≠ j → Disjoint (watch (trial R W i)) (trial R W j)) := by
  let U := (univ : Finset (Fin (8 * L))) ×ˢ R
  let low (W : Finset (Fin (8 * L) × α)) := #{i | A (trial R W i)} ≤ L
  let safe (W : Finset (Fin (8 * L) × α)) :=
    ∀ i j, i ≠ j → Disjoint (watch (trial R W i)) (trial R W j)
  have hc : bernProb U p (fun W => ¬ safe W) ≤ 1 / 8 := by
    refine (any_cross_hit_le R hp0 hp1 watch hwatch).trans ?_
    simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using hsmall
  have hl : bernProb U p low ≤ 1 / 3 := few_successes_le R L hL hp0 hp1 A ha
  have hbad := (bernProb_or_le U hp0 hp1 low (fun W => ¬ safe W)).trans (add_le_add hl hc)
  refine le_trans ?_ ((bernProb_compl U p (fun W => low W ∨ ¬ safe W)).symm.le.trans ?_)
  · linarith
  · exact bernProb_mono hp0 hp1 fun W _ h =>
      ⟨lt_of_not_ge (fun hl' => h (.inl hl')), by_contra fun hn => h (.inr hn)⟩

end Cslib.Combinatorics.BernoulliSubset
