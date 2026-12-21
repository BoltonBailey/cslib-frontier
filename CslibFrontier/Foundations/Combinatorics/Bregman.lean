/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Combinatorics/)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Permanent
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogSum
import CslibFrontier.Foundations.Data.Matrix.Permanent
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Brégman's theorem (Minc's conjecture)

The permanent of an `n × n` 0/1 matrix with row sums `r i` is at most `∏ i, (r i)! ^ (1 / r i)`
[Bregman1973]. Equivalently, a bipartite graph whose left vertices have degrees `d a` has at most
`∏ a, (d a)! ^ (1 / d a)` perfect matchings. The bound is attained by disjoint unions of complete
bipartite graphs `K_{d,d}`, that is, by block-diagonal all-ones matrices.

A bipartite graph is a relation `R : α → β → Prop` between finite types, and its perfect matchings
are the bijections `e : α ≃ β` with `R a (e a)` for every `a`. The permanent of a 0/1 matrix `A`
counts the perfect matchings of `fun i j => A i j = 1` (`Matrix.permanent_eq_card_filter_of_le_one`
in `CslibFrontier.Foundations.Data.Matrix.Permanent`).

The proof is Schrijver's induction on `n` [Schrijver1978]: the log-sum inequality
(`Real.sum_mul_log_div_card_le`) bounds the number of matchings through the edges at one vertex,
the induction hypothesis bounds the matchings of each graph with an edge's two endpoints deleted,
and averaging over all left vertices turns the deleted-column counts into the identity
`log d + (d - 1) log (d - 1)! / (d - 1) + (n - d) log d! / d = n log d! / d`. Radhakrishnan's
entropy proof [Radhakrishnan1997] and the random-ordering proof in [AlonSpencer2016] (The
Probabilistic Lens: Brégman's Theorem, after Chapter 2) are alternative proofs of the same bound.

A vertex of degree `0` contributes the factor `0! ^ (1 / 0) = 1` with Mathlib's `Real.rpow`
convention `x ^ (1 / 0) = x ^ 0 = 1`; the graph then has no perfect matching, so the bound holds
for every relation and every 0/1 matrix, without positivity hypotheses.

## Main results

* `Equiv.card_filter_forall_rel_le_prod_factorial_rpow`: Brégman's bound on the number of perfect
  matchings of a bipartite graph in terms of its left degrees.
* `Equiv.log_card_filter_forall_rel_le_sum`: the same bound in logarithmic form.
* `Equiv.card_filter_forall_eq_eq_prod_factorial_rpow`: equality for disjoint unions of complete
  bipartite graphs.
* `Matrix.permanent_le_prod_factorial_rpow`: Brégman's theorem for the permanent of a 0/1 matrix.
* `Matrix.permanent_le_factorial_rpow_card_div`: `per A ≤ d! ^ (n / d)` when every row sum is `d`.
* `Matrix.permanent_eq_prod_factorial_rpow_of_eq_ite`: equality for block-diagonal all-ones
  matrices.

## References

* [L. M. Brégman, *Some properties of nonnegative matrices and their permanents*][Bregman1973]
* [A. Schrijver, *A short proof of Minc's conjecture*][Schrijver1978]
* [J. Radhakrishnan, *An entropy proof of Bregman's theorem*][Radhakrishnan1997]
* [N. Alon and J. H. Spencer, *The Probabilistic Method*][AlonSpencer2016], The Probabilistic Lens:
  Brégman's Theorem
-/

public section

open Finset

namespace Equiv

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The Brégman weight `log (r!) / r`, so that `exp (bregmanWeight r) = (r!) ^ (1 / r)`. -/
private noncomputable def bregmanWeight (r : ℕ) : ℝ := Real.log r.factorial / r

private theorem bregmanWeight_nonneg (r : ℕ) : 0 ≤ bregmanWeight r :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem mul_bregmanWeight (r : ℕ) : r * bregmanWeight r = Real.log r.factorial := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [bregmanWeight, mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]

/-- The row identity of Schrijver's proof: deleting column `k ∈ s` from row `s` lowers its degree
by one exactly when the column is in `s`. -/
private theorem row_identity (s : Finset β) {k : β} (hk : k ∈ s) :
    Real.log #s + ∑ b ∈ univ.erase k, bregmanWeight #(s.erase b) =
      Fintype.card β * bregmanWeight #s := by
  set a := #(s.erase k) with ha
  have hs : #s = a + 1 := (card_erase_add_one hk).symm
  have hpart : univ.erase k = s.erase k ∪ sᶜ := by
    ext b
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl]
    grind
  rw [hpart, sum_union (disjoint_compl_right.mono_left (erase_subset _ _)),
    sum_congr rfl (g := fun _ => bregmanWeight a) fun b hb => by
      rw [card_erase_of_mem (mem_of_mem_erase hb), hs, Nat.add_sub_cancel],
    sum_const, nsmul_eq_mul,
    sum_congr rfl (g := fun _ => bregmanWeight #s) fun b hb => by
      rw [erase_eq_of_notMem (mem_compl.1 hb)],
    sum_const, nsmul_eq_mul, ← ha, mul_bregmanWeight,
    ← card_compl_add_card s, Nat.cast_add, add_mul, mul_bregmanWeight, hs, Nat.factorial_succ,
    Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  ring

universe u v

/-- Schrijver's induction, in logarithmic form with the private weight. -/
private theorem log_card_le_sum_bregmanWeight :
    ∀ (n : ℕ) {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (R : α → β → Prop) [DecidableRel R], Fintype.card α = n →
      Real.log #{e : α ≃ β | ∀ a, R a (e a)} ≤
        ∑ a, bregmanWeight #{b | R a b}
  | 0, α, _, _, _, _, _, _, _, hn => by
    have : IsEmpty α := Fintype.card_eq_zero_iff.1 hn
    refine (Real.log_nonpos (Nat.cast_nonneg _) ?_).trans
      (sum_nonneg fun _ _ => bregmanWeight_nonneg _)
    exact_mod_cast card_le_one.2 fun _ _ _ _ => Equiv.ext isEmptyElim
  | n + 1, α, β, _, _, _, _, R, _, hn => by
    generalize hM : ({e : α ≃ β | ∀ a, R a (e a)} : Finset (α ≃ β)) = M
    have memM {e} : e ∈ M ↔ ∀ a, R a (e a) := by simp [← hM]
    let s : α → Finset β := fun a => {b | R a b}
    change Real.log #M ≤ ∑ a, bregmanWeight #(s a)
    rcases M.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
    · rw [card_empty, Nat.cast_zero, Real.log_zero]
      exact sum_nonneg fun _ _ => bregmanWeight_nonneg _
    have hMpos : (0 : ℝ) < #M := by exact_mod_cast card_pos.2 ⟨e₀, he₀⟩
    have hβ : Fintype.card β = n + 1 := (Fintype.card_congr e₀).symm.trans hn
    -- Step A: the minor bound, from the induction hypothesis.
    have hminor (i : α) (e : α ≃ β) (he : e ∈ M) :
        Real.log #{e' ∈ M | e' i = e i} ≤
          ∑ j ∈ univ.erase i, bregmanWeight #((s j).erase (e i)) := by
      set k := e i
      have hinj : #{e' ∈ M | e' i = k} ≤
          #{f : {a // a ≠ i} ≃ {b // b ≠ k} | ∀ a : {a // a ≠ i}, R a (f a)} := by
        rw [← card_attach]
        refine card_le_card_of_injOn
          (fun e' => e'.val.subtypeEquiv fun a =>
            ((mem_filter.mp e'.property).2 ▸ e'.val.injective.ne_iff (x := a) (y := i)).symm)
          (fun e' _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _,
            fun a => memM.1 (mem_filter.mp e'.property).1 a⟩))
          fun e₁ _ e₂ _ h => Subtype.ext (Equiv.ext fun a => by
            by_cases ha : a = i
            · rw [ha, (mem_filter.mp e₁.property).2, (mem_filter.mp e₂.property).2]
            · exact congrArg (fun f => (f ⟨a, ha⟩ : β)) h)
      refine (Real.log_le_log
        (Nat.cast_pos.2 ((card_pos (s := {e' ∈ M | e' i = k})).2 ⟨e, mem_filter.2 ⟨he, rfl⟩⟩))
        (by exact_mod_cast hinj)).trans
        ((log_card_le_sum_bregmanWeight n (fun (a : {a // a ≠ i}) (b : {b // b ≠ k}) => R a b)
          (by simp [Fintype.card_subtype_compl, hn])).trans_eq ?_)
      rw [sum_subtype (univ.erase i) (p := fun a => a ≠ i) (by simp)]
      refine sum_congr rfl fun a _ => congrArg bregmanWeight <|
        (card_map (Function.Embedding.subtype _)).symm.trans (congrArg card ?_)
      ext b
      simp [s, and_comm]
    -- Step B: the row bound, by the log-sum inequality.
    have hrow (i : α) : (#M : ℝ) * Real.log #M ≤
        #M * Real.log #(s i) + ∑ e ∈ M, Real.log #{e' ∈ M | e' i = e i} := by
      have hmaps : ∀ e ∈ M, e i ∈ s i := fun e he => mem_filter.2 ⟨mem_univ _, memM.1 he i⟩
      have hfib : (#M : ℝ) = ∑ k ∈ s i, (#{e ∈ M | e i = k} : ℝ) := by
        exact_mod_cast card_eq_sum_card_fiberwise hmaps
      have hJ := Real.sum_mul_log_div_card_le (s i)
        (x := fun k => (#{e ∈ M | e i = k} : ℝ)) fun _ _ => Nat.cast_nonneg _
      rw [← hfib, Real.log_div hMpos.ne' (Nat.cast_pos.2 (card_pos.2 ⟨e₀ i, hmaps e₀ he₀⟩)).ne',
        mul_sub, sub_le_iff_le_add'] at hJ
      refine hJ.trans_eq (congrArg _ ?_)
      rw [← sum_fiberwise_of_maps_to hmaps]
      exact sum_congr rfl fun k _ => by
        rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, nsmul_eq_mul]
    -- Step C: average over the rows and reindex.
    refine le_of_mul_le_mul_left (le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (n + 1 : ℕ)))
      hMpos
    calc ((n + 1 : ℕ) : ℝ) * (#M * Real.log #M) = ∑ _ : α, (#M : ℝ) * Real.log #M := by
          rw [sum_const, card_univ, hn, nsmul_eq_mul]
      _ ≤ ∑ i, (#M * Real.log #(s i) +
            ∑ e ∈ M, ∑ j ∈ univ.erase i, bregmanWeight #((s j).erase (e i))) :=
          sum_le_sum fun i _ =>
            (hrow i).trans (add_le_add le_rfl (sum_le_sum fun e he => hminor i e he))
      _ = ∑ e ∈ M, ∑ j,
            (Real.log #(s j) + ∑ b ∈ univ.erase (e j), bregmanWeight #((s j).erase b)) := by
          simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
          rw [sum_comm]
          refine congrArg _ (sum_congr rfl fun e _ => ?_)
          simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib]
          rw [sum_comm]
          exact congrArg (· - _)
            (sum_congr rfl fun j _ => e.sum_comp fun b => bregmanWeight #((s j).erase b))
      _ = ∑ _ ∈ M, ∑ j, ((n + 1 : ℕ) : ℝ) * bregmanWeight #(s j) :=
          sum_congr rfl fun e he => sum_congr rfl fun j _ => by
            rw [row_identity (s j) (mem_filter.2 ⟨mem_univ _, memM.1 he j⟩), hβ]
      _ = _ := by
          rw [← mul_sum, sum_const, nsmul_eq_mul]
          ring

/-- **Brégman's theorem** (Minc's conjecture), logarithmic form: the number of bijections
`e : α ≃ β` with `R a (e a)` for every `a` has logarithm at most `∑ a, log (d a)! / d a`, where
`d a = #{b | R a b}`. A vertex with `d a = 0` contributes `0`. -/
theorem log_card_filter_forall_rel_le_sum (R : α → β → Prop) [DecidableRel R] :
    Real.log #{e : α ≃ β | ∀ a, R a (e a)} ≤
      ∑ a, Real.log (#{b | R a b} : ℕ).factorial / #{b | R a b} :=
  log_card_le_sum_bregmanWeight _ R rfl

/-- **Brégman's theorem** (Minc's conjecture) for bipartite perfect matchings: the number of
bijections `e : α ≃ β` with `R a (e a)` for every `a` is at most `∏ a, (d a)! ^ (1 / d a)`, where
`d a = #{b | R a b}` is the degree of the left vertex `a`. A vertex with `d a = 0` contributes the
factor `0! ^ (1 / 0) = 1`; then there is no such bijection. -/
theorem card_filter_forall_rel_le_prod_factorial_rpow (R : α → β → Prop) [DecidableRel R] :
    (#{e : α ≃ β | ∀ a, R a (e a)} : ℝ) ≤
      ∏ a, ((#{b | R a b} : ℕ).factorial : ℝ) ^ (1 / (#{b | R a b} : ℝ)) := by
  rcases Nat.eq_zero_or_pos #{e : α ≃ β | ∀ a, R a (e a)} with h0 | hpos
  · rw [h0, Nat.cast_zero]
    exact prod_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← Real.exp_log (Nat.cast_pos.2 hpos)]
  refine (Real.exp_le_exp.2 (log_card_filter_forall_rel_le_sum R)).trans_eq ?_
  rw [Real.exp_sum]
  exact prod_congr rfl fun _ _ => by
    rw [Real.rpow_def_of_pos (by positivity), mul_one_div]

/-- **Equality in Brégman's theorem** for disjoint unions of complete bipartite graphs: when `a`
and `b` are adjacent exactly if `f a = f b`, the bound of
`card_filter_forall_rel_le_prod_factorial_rpow` is attained. Each fiber of `f` of size `d` is a
block `K_{d,d}` contributing `d!` matchings. -/
theorem card_filter_forall_eq_eq_prod_factorial_rpow {ι : Type*} [DecidableEq ι] (f : α → ι) :
    (#{e : α ≃ α | ∀ a, f a = f (e a)} : ℝ) =
      ∏ a, ((#{b | f a = f b} : ℕ).factorial : ℝ) ^ (1 / (#{b | f a = f b} : ℝ)) := by
  have hstab : #{e : α ≃ α | ∀ a, f a = f (e a)} =
      ∏ i ∈ univ.image f, (Fintype.card {a // f a = i}).factorial := by
    rw [← DomMulAct.stabilizer_card' f, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun σ => by
      simp only [funext_iff, Function.comp_apply, eq_comm])
  rw [hstab, Finset.prod_comp
    (fun i => ((#{b | i = f b} : ℕ).factorial : ℝ) ^ (1 / (#{b | i = f b} : ℝ))) f]
  push_cast
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨a, -, rfl⟩ := mem_image.1 hi
  have hfib : #{x | f x = f a} = #{b | f a = f b} := congrArg card (filter_congr fun _ _ => eq_comm)
  rw [Fintype.card_subtype, ← hfib, one_div,
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (card_pos.2 ⟨a, by simp⟩).ne']

end Equiv

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Brégman's theorem** (Minc's conjecture): the permanent of an `n × n` 0/1 matrix with row sums
`r i` is at most `∏ i, (r i)! ^ (1 / r i)`. A zero row makes both the permanent `0` and its factor
`0! ^ (1 / 0) = 1`. -/
theorem permanent_le_prod_factorial_rpow {A : Matrix n n ℕ} (hA : ∀ i j, A i j ≤ 1) :
    (A.permanent : ℝ) ≤ ∏ i, ((∑ j, A i j).factorial : ℝ) ^ (1 / ((∑ j, A i j : ℕ) : ℝ)) := by
  have hrow (i : n) : ∑ j, A i j = #{j | A i j = 1} := by
    rw [card_eq_sum_ones, sum_filter]
    exact sum_congr rfl fun j _ => by grind
  rw [permanent_eq_card_filter_of_le_one hA]
  simp only [hrow]
  convert Equiv.card_filter_forall_rel_le_prod_factorial_rpow (fun i j => A i j = 1)

/-- **Brégman's theorem for regular 0/1 matrices**: if every row sum is `d`, then
`per A ≤ d! ^ (n / d)`. For `d = 0` and nonempty `n` the two sides are `0` and `1`. -/
theorem permanent_le_factorial_rpow_card_div {A : Matrix n n ℕ} (hA : ∀ i j, A i j ≤ 1) {d : ℕ}
    (hd : ∀ i, ∑ j, A i j = d) :
    (A.permanent : ℝ) ≤ (d.factorial : ℝ) ^ ((Fintype.card n : ℝ) / d) := by
  refine (permanent_le_prod_factorial_rpow hA).trans_eq ?_
  simp only [hd, prod_const, card_univ]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_eq_div]

/-- **Equality in Brégman's theorem**: a 0/1 matrix whose one-entries form diagonal all-ones blocks
(`A i j = 1` exactly when `f i = f j`) attains the bound of `permanent_le_prod_factorial_rpow`. -/
theorem permanent_eq_prod_factorial_rpow_of_eq_ite {A : Matrix n n ℕ} {ι : Type*} [DecidableEq ι]
    (f : n → ι) (hA : ∀ i j, A i j = if f i = f j then 1 else 0) :
    (A.permanent : ℝ) = ∏ i, ((∑ j, A i j).factorial : ℝ) ^ (1 / ((∑ j, A i j : ℕ) : ℝ)) := by
  have hrow (i : n) : ∑ j, A i j = #{j | f i = f j} := by
    simp only [hA, sum_boole, Nat.cast_id]
  rw [permanent_eq_card_filter_of_le_one (fun i j => by grind)]
  simp only [hrow, ← Equiv.card_filter_forall_eq_eq_prod_factorial_rpow f]
  congr 1
  convert rfl using 2
  exact filter_congr fun _ _ => forall_congr' fun _ => by grind

end Matrix
