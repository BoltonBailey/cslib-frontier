/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier

/-!
# The parity criterion for evasiveness

A function is *evasive* when every decision tree computing it queries all variables on some input.
If the top Fourier coefficient `f̂([n])` of `f`, read as signs, is nonzero, then `f` is evasive in
this strong per-input sense (`DecisionTree.exists_queries_eq_univ_of_fourierCoeff_univ_ne_zero`),
so its decision tree complexity is the number of variables
(`DecisionTree.complexity_eq_card_of_fourierCoeff_univ_ne_zero`). For `n ≥ 1` the characters
`χ_{[n]}(x) = (-1) ^ |x|` sum to `0`, so `2 ^ n f̂([n]) = -2 (e - o)`, where `e` and `o` count the
inputs of even and of odd weight on which `f` is `true`. So this is the parity criterion of Rivest
and Vuillemin [Rivest and Vuillemin][RivestVuillemin1976]: a function whose `true` inputs of even
and of odd weight are not equinumerous is evasive.

The proof is an induction on the tree, over the subcubes of inputs agreeing with a base point `a`
off a set `S` of free coordinates. On the subcube, the sum of `(-1) ^ f(x) χ_S(x)` vanishes at a
leaf when `S` is nonempty, and at a node querying a free coordinate `i` it splits into the two
half-cubes with `i` fixed, so some half carries a nonzero sum for the subtree followed there. Hence
some input of the subcube is followed along a path querying all of `S`.

## Main results

* `Cslib.DecisionTree.exists_queries_eq_univ_of_fourierCoeff_univ_ne_zero`: a nonzero top Fourier
  coefficient forces every computing tree to query all variables on some input.
* `Cslib.DecisionTree.complexity_eq_card_of_fourierCoeff_univ_ne_zero`: then `D(f) = n`.

## References

* [R. L. Rivest, J. Vuillemin, *On recognizing graph properties from adjacency
  matrices*][RivestVuillemin1976]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.DecisionTree

open BitString Finset

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- The subcube of inputs agreeing with `a` off `S`. -/
private def subcube (S : Finset ι) (a : ι → Bool) : Finset (ι → Bool) :=
  univ.filter fun x => ∀ j ∉ S, x j = a j

/-- The signed character sum of a tree over a subcube. -/
private noncomputable def subcubeSum (t : DecisionTree ι Bool) (S : Finset ι) (a : ι → Bool) : ℝ :=
  ∑ x ∈ subcube S a, signVal (t.eval x) * chi ℝ S x

/-- Summing over the inputs agreeing with `a` off `insert i S` splits into the inputs agreeing with
`a` with bit `i` set to `false`, and set to `true`, off `S`. -/
private theorem sum_filter_insert {i : ι} {S : Finset ι} (hi : i ∉ S) (a : ι → Bool)
    (g : (ι → Bool) → ℝ) :
    ∑ x ∈ subcube (insert i S) a, g x =
      ∑ x ∈ subcube S (Function.update a i false), g x +
        ∑ x ∈ subcube S (Function.update a i true), g x := by
  have key (b : Bool) :
      subcube S (Function.update a i b) = (subcube (insert i S) a).filter fun x => x i = b := by
    ext x
    grind [subcube]
  rw [key, key, ← sum_filter_add_sum_filter_not _ (fun x => x i = false)]
  simp only [Bool.not_eq_false]

/-- On a subcube with at least one free coordinate, the characters of the free coordinates sum to
`0`. -/
private theorem sum_filter_chi_eq_zero {S : Finset ι} (hS : S ≠ ∅) (a : ι → Bool) :
    ∑ x ∈ subcube S a, chi ℝ S x = 0 := by
  obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 hS
  refine sum_involution (fun x _ => Function.update x i (!x i)) (fun x _ => ?_)
    (fun x _ _ h => Bool.not_ne_self (x i) (by simpa using congrFun h i))
    (fun x hx => by grind [subcube]) (fun x _ => by simp)
  have hself := chi_update_of_mem (R := ℝ) hi x (x i)
  rw [Function.update_eq_self] at hself
  rw [chi_update_of_mem hi, hself]
  cases x i <;> simp

/-- **The subcube form of the parity criterion.** If on the inputs agreeing with `a` off `S` the
sum of `(-1) ^ t(x) χ_S(x)` is nonzero, some such input is followed along a path querying all of
`S`. -/
private theorem exists_subset_queries (t : DecisionTree ι Bool) (S : Finset ι) (a : ι → Bool)
    (h : subcubeSum t S a ≠ 0) : ∃ x ∈ subcube S a, S ⊆ t.queries x := by
  induction t generalizing S a with
  | leaf b =>
    by_cases hS : S = ∅
    · exact ⟨a, by simp [subcube, hS], by simp [hS]⟩
    · exact absurd (by simp only [subcubeSum, eval_leaf, ← mul_sum, sum_filter_chi_eq_zero hS,
        mul_zero]) h
  | node i t₀ t₁ ih₀ ih₁ =>
    have ih (b : Bool) : ∀ S a, subcubeSum (cond b t₁ t₀) S a ≠ 0 →
        ∃ x ∈ subcube S a, S ⊆ (cond b t₁ t₀).queries x := by
      cases b <;> assumption
    have heval (b x) (hx : x i = b) : (node i t₀ t₁).eval x = (cond b t₁ t₀).eval x := by
      cases b <;> simp [hx]
    have hq (b x) (hx : x i = b) :
        (node i t₀ t₁).queries x = insert i ((cond b t₁ t₀).queries x) := by
      cases b <;> simp [hx]
    by_cases hiS : i ∈ S
    · -- split the subcube along the queried free coordinate `i`
      have hi : i ∉ S.erase i := notMem_erase i S
      have hhalf (b : Bool) :
          ∑ x ∈ subcube (S.erase i) (Function.update a i b),
            signVal ((node i t₀ t₁).eval x) * chi ℝ (insert i (S.erase i)) x =
          signVal b * subcubeSum (cond b t₁ t₀) (S.erase i) (Function.update a i b) := by
        rw [subcubeSum, mul_sum]
        refine sum_congr rfl fun x hx => ?_
        have hxi : x i = b := by simpa [subcube] using (mem_filter.1 hx).2 i hi
        rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_insert hi, heval b x hxi, hxi]
        ring
      rw [subcubeSum, ← insert_erase hiS, sum_filter_insert hi, hhalf, hhalf] at h
      obtain ⟨b, hb⟩ : ∃ b, subcubeSum (cond b t₁ t₀) (S.erase i) (Function.update a i b) ≠ 0 := by
        by_contra! hne
        exact h (by rw [hne false, hne true, mul_zero, mul_zero, add_zero])
      obtain ⟨x, hxa, hxq⟩ := ih b _ _ hb
      have hxi : x i = b := by simpa [subcube] using (mem_filter.1 hxa).2 i hi
      exact ⟨x, by grind [subcube],
        insert_erase hiS ▸ hq b x hxi ▸ insert_subset_insert i hxq⟩
    · -- the queried coordinate is fixed on the subcube, so the node follows one subtree
      rw [subcubeSum, sum_congr rfl fun x hx => by
        rw [heval (a i) x ((mem_filter.1 hx).2 i hiS)]] at h
      obtain ⟨x, hxa, hxq⟩ := ih (a i) S a h
      exact ⟨x, hxa, hxq.trans (hq (a i) x ((mem_filter.1 hxa).2 i hiS) ▸ subset_insert i _)⟩

/-- **The parity criterion for evasiveness** [Rivest and Vuillemin][RivestVuillemin1976]: if the
top Fourier coefficient of `f`, read as signs, is nonzero, then every decision tree computing `f`
queries every variable on some input. -/
theorem exists_queries_eq_univ_of_fourierCoeff_univ_ne_zero {f : (ι → Bool) → Bool}
    (hf : fourierCoeff (fun x => signVal (f x)) univ ≠ 0) {t : DecisionTree ι Bool}
    (ht : t.Computes f) : ∃ x, t.queries x = univ := by
  obtain ⟨x, -, hx⟩ := exists_subset_queries t univ (fun _ => false) fun h =>
    hf (by simp [fourierCoeff_eq_sum, show ∑ x, signVal (f x) * chi ℝ univ x = 0 by
      simpa [subcubeSum, subcube, computes_iff.1 ht] using h])
  exact ⟨x, univ_subset_iff.1 hx⟩

/-- A function with a nonzero top Fourier coefficient has decision tree complexity equal to the
number of variables. -/
theorem complexity_eq_card_of_fourierCoeff_univ_ne_zero {f : (ι → Bool) → Bool}
    (hf : fourierCoeff (fun x => signVal (f x)) univ ≠ 0) : complexity f = Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
  obtain ⟨x, hx⟩ := exists_queries_eq_univ_of_fourierCoeff_univ_ne_zero hf ht
  exact le_antisymm (complexity_le_card f)
    (hd ▸ (card_univ (α := ι)) ▸ hx ▸ card_queries_le_depth t x)

end Cslib.DecisionTree
