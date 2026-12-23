/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.LoewnerWhitney
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schoenberg–Gantmacher–Krein variation-diminishing theorems

Purely algebraic, strictly zero-`Real` formalization of minimum (`strictSignChanges`, `S⁻`) and
maximum (`maxSignChanges`, `S⁺`) sign variation counts, together with the strong
variation-diminishing theorem for totally positive matrices and the weak variation-diminishing
theorem for totally nonnegative matrices over arbitrary linearly ordered fields.

## Main definitions

* `Cslib.LinearAlgebra.TotalPositivity.boolSignFlips`: adjacent sign flips in a list of booleans.
* `Cslib.LinearAlgebra.TotalPositivity.strictSignChanges`: minimum sign variations `S⁻(x)` after
  discarding zero coordinates.
* `Cslib.LinearAlgebra.TotalPositivity.maxSignChanges`: maximum sign variations `S⁺(x)` over all
  sign completions of zero coordinates.

## Main results

* `Cslib.LinearAlgebra.TotalPositivity.strictSignChanges_le_maxSignChanges`: `S⁻(x) ≤ S⁺(x)`.
* `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.maxSignChanges_mulVec_le`: strong
  variation-diminishing `S⁺(A x) ≤ S⁻(x)` for totally positive `A` and nonzero `x`.
* `Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative.strictSignChanges_mulVec_le`: weak
  variation-diminishing `S⁻(A x) ≤ S⁻(x)` for totally nonnegative `A` and arbitrary `x`.

## Implementation notes

* The strong theorem decomposes a nonzero vector `x` into `S⁻(x) + 1` consecutive constant-sign
  blocks (`SignBlockDecomp`), forms the column-aggregated matrix `W = A.submatrix idx id * Xmat`,
  and derives a contradiction from a Laplace expansion of the singular bordered matrix
  `[A x | W]`.
* The weak theorem avoids real-analytic limits by perturbing `A` bilaterally with explicit
  ordered-field Loewner–Whitney matrices `lwConst m t * A * lwConst n t` at a small positive
  field element `t₀` chosen from an explicit entrywise Lipschitz bound, preserving all nonzero
  signs of `A *ᵥ x` while making every minor up to `A.rank` strictly positive.
* `assert_not_exists Real` guards the strictly ordered-field scope.

## References

* I. J. Schoenberg, *Math. Z.* (1930), and F. R. Gantmacher & M. G. Krein (1937/1950),
  variation-diminishing properties of totally positive and totally nonnegative matrices
  (exact locators not verified offline).
-/

assert_not_exists Real

public section

namespace Cslib.LinearAlgebra.TotalPositivity

open Finset _root_.Matrix
open scoped BigOperators

/-! ### 1. Sign-change definitions and monotonicity -/

section SignChanges

/-- Number of adjacent flips in a list of booleans. -/
@[expose] def boolSignFlips : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a != b then 1 else 0) + boolSignFlips (b :: rest)

/-- Strict sign changes `S⁻(x)`: sign alternations of `x` after removing zero entries. -/
@[expose] def strictSignChanges {R : Type*} [CommRing R] [LinearOrder R] {n : ℕ}
    (x : Fin n → R) : ℕ :=
  boolSignFlips (((List.ofFn x).filter fun a => decide (a ≠ 0)).map fun a => decide (0 < a))

/-- Maximum sign changes `S⁺(x)`: maximum sign flips over all sign assignments to zero entries. -/
@[expose] def maxSignChanges {R : Type*} [CommRing R] [LinearOrder R] {n : ℕ}
    (x : Fin n → R) : ℕ :=
  (Finset.univ : Finset (Fin n → Bool)).sup fun s =>
    boolSignFlips (List.ofFn fun i => if x i = 0 then s i else decide (0 < x i))

private theorem boolSignFlips_le_cons (a : Bool) (l : List Bool) :
    boolSignFlips l ≤ boolSignFlips (a :: l) := by
  cases l <;> simp [boolSignFlips]

private theorem bool_tri (a b c : Bool) :
    (if a != b then 1 else 0) ≤ (if a != c then 1 else 0) + (if c != b then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem boolSignFlips_cons_le_of_sublist :
    ∀ {l₂ l₁ : List Bool} (a : Bool), List.Sublist l₁ l₂ →
      boolSignFlips (a :: l₁) ≤ boolSignFlips (a :: l₂)
  | [], _, _, h => (List.sublist_nil.mp h) ▸ le_rfl
  | c :: _, [], _, _ => by simp [boolSignFlips]
  | c :: _, b :: _, a, .cons _ hsub => by
    have ih := boolSignFlips_cons_le_of_sublist c hsub
    have htri := bool_tri a b c
    simp only [boolSignFlips] at ih ⊢
    omega
  | c :: _, _ :: _, _, .cons_cons _ hsub => by
    have ih := boolSignFlips_cons_le_of_sublist c hsub
    simp only [boolSignFlips]
    omega

private theorem boolSignFlips_le_of_sublist {l₁ l₂ : List Bool} (h : List.Sublist l₁ l₂) :
    boolSignFlips l₁ ≤ boolSignFlips l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => exact ih.trans (boolSignFlips_le_cons a _)
  | cons_cons a hsub _ => exact boolSignFlips_cons_le_of_sublist a hsub

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R]

private theorem filter_map_sublist_sign (l : List R) :
    List.Sublist ((l.filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a)))
      (l.map fun a => if a = 0 then false else decide (0 < a)) := by
  induction l with
  | nil => exact .slnil
  | cons a _ ih =>
    by_cases ha : a = 0
    · simpa [ha] using ih.cons false
    · simpa [ha] using ih.cons_cons (decide (0 < a))

/-- Strict sign changes never exceed maximum sign changes. -/
theorem strictSignChanges_le_maxSignChanges {n : ℕ} (x : Fin n → R) :
    strictSignChanges x ≤ maxSignChanges x := by
  unfold strictSignChanges maxSignChanges
  have hsub := filter_map_sublist_sign (List.ofFn x)
  rw [List.map_ofFn] at hsub
  exact (boolSignFlips_le_of_sublist hsub).trans
    (Finset.le_sup (s := Finset.univ)
      (f := fun s : Fin n → Bool =>
        boolSignFlips (List.ofFn fun i => if x i = 0 then s i else decide (0 < x i)))
      (Finset.mem_univ fun _ => false))

private theorem strictSignChanges_le_of_same_sign {m : ℕ} {y z : Fin m → R}
    (hsame : ∀ i : Fin m, y i ≠ 0 → z i ≠ 0 ∧ (0 < y i ↔ 0 < z i)) :
    strictSignChanges y ≤ strictSignChanges z := by
  have hsub (l : List (Fin m)) :
      List.Sublist
        (((l.map y).filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a)))
        (((l.map z).filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a))) := by
    induction l with
    | nil => exact .slnil
    | cons i _ ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hy : y i = 0
      · by_cases hz : z i = 0
        · simp only [hy, hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih
        · simp only [hy, hz, ne_eq, not_true_eq_false, not_false_eq_true, decide_false, decide_true,
            Bool.false_eq_true, ↓reduceIte, List.map_cons]
          exact .cons _ ih
      · simp only [hy, (hsame i hy).1, (hsame i hy).2, ne_eq, not_false_eq_true, decide_true,
          ↓reduceIte, List.map_cons]
        exact .cons_cons _ ih
  simpa only [strictSignChanges, List.ofFn_eq_map] using
    boolSignFlips_le_of_sublist (hsub (List.finRange m))

private theorem strictSignChanges_zero (m : ℕ) :
    strictSignChanges (0 : Fin m → R) = 0 := by
  have hfil : ((List.ofFn (0 : Fin m → R)).filter fun a => decide (a ≠ 0)) = [] :=
    List.filter_eq_nil_iff.mpr fun _ ha => by
      rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩
      simp
  rw [strictSignChanges, hfil, List.map_nil, boolSignFlips]

end OrderedRing

end SignChanges

/-! ### 2. Alternating subsequences and constant-sign block decompositions -/

section AlternatingAndBlocks

private theorem exists_alternating_sublist {α : Type*} (g : α → Bool) :
    ∀ (rest : List α) (a : α) (k : ℕ),
      k ≤ boolSignFlips (g a :: rest.map g) →
      ∃ (sub : List α), List.Sublist sub (a :: rest) ∧ ∃ (hlen : sub.length = k + 1),
        ∀ (r : Fin (k + 1)), g (sub.get (Fin.cast hlen.symm r)) = if Even r.val then g a else !(g a)
  | [], a, k, hk => by
    simp only [List.map_nil, boolSignFlips, Nat.le_zero] at hk
    subst hk
    exact ⟨[a], .refl _, rfl, fun r => by simp [Fin.eq_zero r]⟩
  | _ :: _, a, 0, _ =>
    ⟨[a], .cons_cons _ (List.nil_sublist _), rfl, fun r => by simp [Fin.eq_zero r]⟩
  | a' :: tail, a, k' + 1, hk => by
    simp only [List.map_cons, boolSignFlips] at hk
    by_cases hbb' : g a = g a'
    · simp only [hbb', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add] at hk
      rcases exists_alternating_sublist g tail a' (k' + 1) hk with ⟨sub, hsub, hlen, halt⟩
      exact ⟨sub, .cons _ hsub, hlen, fun r => by simpa [hbb'] using halt r⟩
    · have hne : (g a != g a') = true := by cases h1 : g a <;> cases h2 : g a' <;> simp_all
      have hb'eq : g a' = !(g a) := by cases h1 : g a <;> cases h2 : g a' <;> simp_all
      simp only [hne, ↓reduceIte] at hk
      rcases exists_alternating_sublist g tail a' k' (by omega) with ⟨sub', hsub', hlen', halt'⟩
      refine ⟨a :: sub', .cons_cons _ hsub', by simp [hlen'], fun r =>
        Fin.cases (by simp) (fun r' => ?_) r⟩
      have hstep := halt' r'
      rw [hb'eq] at hstep
      simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_succ, List.getElem_cons_succ] at hstep ⊢
      rw [hstep]
      by_cases he : Even r'.val <;> simp [he, Nat.even_add_one]

private theorem exists_alternating_orderEmb {m k : ℕ} {l : List (Fin m)} {g : Fin m → Bool}
    (hlne : l ≠ []) (hpair : l.Pairwise (· < ·)) (hk : k ≤ boolSignFlips (l.map g)) :
    ∃ (idx : Fin (k + 1) ↪o Fin m) (b₀ : Bool),
      ∀ r : Fin (k + 1), idx r ∈ l ∧ g (idx r) = if Even r.val then b₀ else !b₀ := by
  obtain ⟨i₀, rest, rfl⟩ := List.exists_cons_of_ne_nil hlne
  rcases exists_alternating_sublist g rest i₀ k hk with ⟨sub, hsub, hlen, halt⟩
  let idxFn : Fin (k + 1) → Fin m := fun r => sub.get (Fin.cast hlen.symm r)
  have hmono : StrictMono idxFn := fun r₁ r₂ hlt => by
    simpa [idxFn, List.get_eq_getElem] using List.pairwise_iff_getElem.mp (hpair.sublist hsub)
      r₁.val r₂.val (Nat.lt_of_lt_of_eq r₁.isLt hlen.symm)
      (Nat.lt_of_lt_of_eq r₂.isLt hlen.symm) hlt
  exact ⟨OrderEmbedding.ofStrictMono idxFn hmono, g i₀,
    fun r => ⟨hsub.subset (List.get_mem sub _), halt r⟩⟩

private def groupBoolRuns {α : Type*} (g : α → Bool) : List α → List (List α)
  | [] => []
  | [a] => [[a]]
  | a :: a' :: tail =>
    match groupBoolRuns g (a' :: tail) with
    | [] => [[a]]
    | xs :: rest => if g a = g a' then (a :: xs) :: rest else [a] :: xs :: rest

/-- Specification of `groupBoolRuns g (a :: rest)` as maximal constant-boolean runs. -/
private structure BoolRunSpec {α : Type*} (g : α → Bool) (a : α) (rest : List α) : Prop where
  length_eq : (groupBoolRuns g (a :: rest)).length = boolSignFlips (g a :: rest.map g) + 1
  nonempty_runs : ∀ xs ∈ groupBoolRuns g (a :: rest), xs ≠ []
  flatten_eq : (groupBoolRuns g (a :: rest)).flatten = a :: rest
  sign_eq : ∀ (t : ℕ) (ht : t < (groupBoolRuns g (a :: rest)).length),
    ∀ x ∈ (groupBoolRuns g (a :: rest))[t]'ht, g x = if Even t then g a else !(g a)

private theorem groupBoolRuns_spec {α : Type*} (g : α → Bool) :
    ∀ (rest : List α) (a : α), BoolRunSpec g a rest
  | [], a => ⟨rfl, by simp [groupBoolRuns], rfl, fun t ht x hx => by
      have ht0 : t = 0 := Nat.lt_one_iff.mp (by simpa [groupBoolRuns] using ht)
      subst ht0
      simp only [groupBoolRuns, List.getElem_cons_zero, List.mem_singleton] at hx
      simp [hx]⟩
  | a' :: tail, a => by
    have ih := groupBoolRuns_spec g tail a'
    obtain ⟨xs, gtail, hGeq⟩ := List.exists_cons_of_ne_nil
      (show groupBoolRuns g (a' :: tail) ≠ [] from fun h => by simpa [h] using ih.length_eq)
    by_cases hbb' : g a = g a'
    · have hstep : groupBoolRuns g (a :: a' :: tail) = (a :: xs) :: gtail := by
        simp [groupBoolRuns, hGeq, hbb']
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [hstep, boolSignFlips, hbb', hGeq] using ih.length_eq
      · intro ys hys
        rcases List.mem_cons.mp (hstep ▸ hys) with rfl | hyt
        · simp
        · exact ih.nonempty_runs ys (hGeq ▸ List.mem_cons_of_mem _ hyt)
      · simpa [hstep, hGeq] using ih.flatten_eq
      · intro t ht x hx
        have hlt : t < (groupBoolRuns g (a' :: tail)).length := by simpa [hGeq, hstep] using ht
        cases t with
        | zero =>
          rcases List.mem_cons.mp (by simpa [hstep] using hx) with rfl | hxs
          · simp
          · simpa [hbb'] using ih.sign_eq 0 hlt x (by simpa [hGeq] using hxs)
        | succ t' =>
          simpa [hbb'] using ih.sign_eq (t' + 1) hlt x (by simpa [hstep, hGeq] using hx)
    · have hb'eq : g a' = !(g a) := by cases h1 : g a <;> cases h2 : g a' <;> simp_all
      have hstep : groupBoolRuns g (a :: a' :: tail) = [a] :: xs :: gtail := by
        simp [groupBoolRuns, hGeq, hbb']
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hlen := ih.length_eq
        simp only [hstep, List.map_cons, boolSignFlips, hb'eq, bne_iff_ne, ne_eq,
          Bool.eq_not_self, not_false_eq_true, ↓reduceIte, List.length_cons] at hlen ⊢
        rw [hGeq, List.length_cons] at hlen
        omega
      · intro ys hys
        rcases List.mem_cons.mp (hstep ▸ hys) with rfl | hyt
        · simp
        · exact ih.nonempty_runs ys (hGeq ▸ hyt)
      · simpa [hstep, hGeq] using ih.flatten_eq
      · intro t ht x hx
        cases t with
        | zero =>
          have hxa : x = a := by simpa [hstep] using hx
          simp [hxa]
        | succ t' =>
          have hlt : t' < (groupBoolRuns g (a' :: tail)).length := by simpa [hstep, hGeq] using ht
          rw [ih.sign_eq t' hlt x (by simpa [hstep, hGeq] using hx), hb'eq]
          by_cases he : Even t' <;> simp [he, Nat.even_add_one]

section OrderedFieldExtraction

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem altSign_mul_pos {b₀ : Bool} {k : ℕ} {a : K} (ha : a ≠ 0)
    (hsgn : decide (0 < a) = if Even k then b₀ else !b₀) :
    0 < (if b₀ then (1 : K) else -1) * (-1 : K) ^ k * a := by
  by_cases he : Even k
  · cases b₀ <;> simp only [he, ↓reduceIte, he.neg_one_pow, Bool.false_eq_true,
      decide_eq_false_iff_not, decide_eq_true_eq, not_lt] at hsgn ⊢
    · exact mul_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne hsgn ha)
    · simpa using hsgn
  · cases b₀ <;> simp only [he, ↓reduceIte, (Nat.not_even_iff_odd.mp he).neg_one_pow,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt] at hsgn ⊢
    · simpa using hsgn
    · exact mul_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne hsgn ha)

private theorem exists_alternating_of_maxSignChanges {m k : ℕ} {y : Fin m → K}
    (hk : k ≤ maxSignChanges y) (hkpos : 1 ≤ k) :
    ∃ (idx : Fin (k + 1) ↪o Fin m) (ε₀ : K), (ε₀ = 1 ∨ ε₀ = -1) ∧
      ∀ r : Fin (k + 1), 0 ≤ ε₀ * (-1 : K) ^ r.val * y (idx r) := by
  have hm : 0 < m := by
    by_contra hm0
    obtain rfl : m = 0 := by omega
    have h0 : maxSignChanges y = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ => by simp [boolSignFlips])
    omega
  obtain ⟨s, _, hs⟩ : ∃ s ∈ (Finset.univ : Finset (Fin m → Bool)),
      k ≤ boolSignFlips (List.ofFn fun i => if y i = 0 then s i else decide (0 < y i)) := by
    by_contra hall
    push Not at hall
    have hlt : maxSignChanges y < k := (Finset.sup_lt_iff (by omega : 0 < k)).mpr hall
    omega
  have hlne : List.finRange m ≠ [] := List.ne_nil_of_length_pos (by simp [hm])
  rcases exists_alternating_orderEmb (k := k)
    (g := fun i => if y i = 0 then s i else decide (0 < y i))
    hlne (List.pairwise_lt_finRange m) (by rwa [← List.ofFn_eq_map]) with ⟨idx, b₀, hmem⟩
  refine ⟨idx, if b₀ then 1 else -1, by cases b₀ <;> simp, fun r => ?_⟩
  by_cases hy0 : y (idx r) = 0
  · simp [hy0]
  · exact (altSign_mul_pos hy0 (by simpa [hy0] using (hmem r).2)).le

private theorem exists_strict_alternating_of_strictSignChanges {m k : ℕ} {y : Fin m → K}
    (hk : k ≤ strictSignChanges y) (hkpos : 1 ≤ k) :
    ∃ (idx : Fin (k + 1) ↪o Fin m) (ε₀ : K), (ε₀ = 1 ∨ ε₀ = -1) ∧
      ∀ r : Fin (k + 1), 0 < ε₀ * (-1 : K) ^ r.val * y (idx r) := by
  let nz : List (Fin m) := (List.finRange m).filter fun i => decide (y i ≠ 0)
  have hmap : nz.map (fun i => decide (0 < y i)) =
      ((List.ofFn y).filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a)) := by
    rw [List.ofFn_eq_map, List.filter_map, List.map_map]
    rfl
  have hne : nz ≠ [] := fun h => by
    have h0 : strictSignChanges y = 0 := by
      rw [strictSignChanges, ← hmap, h, List.map_nil, boolSignFlips]
    omega
  rcases exists_alternating_orderEmb (k := k) (g := fun i => decide (0 < y i)) hne
    ((List.pairwise_lt_finRange m).sublist List.filter_sublist)
    (by rwa [hmap]) with ⟨idx, b₀, hmem⟩
  refine ⟨idx, if b₀ then 1 else -1, by cases b₀ <;> simp, fun r =>
    altSign_mul_pos (by simpa using (List.mem_filter.mp (hmem r).1).2) (hmem r).2⟩

/-- Ordered partition of the support of a nonzero vector `x` into `strictSignChanges x + 1`
nonempty blocks of strictly alternating constant sign. -/
private structure SignBlockDecomp {n : ℕ} (x : Fin n → K) where
  blocks : Fin (strictSignChanges x + 1) → Finset (Fin n)
  sign₀ : K
  sign₀_eq : sign₀ = 1 ∨ sign₀ = -1
  ordered : ∀ t₁ t₂ : Fin (strictSignChanges x + 1), t₁ < t₂ →
    ∀ j₁ ∈ blocks t₁, ∀ j₂ ∈ blocks t₂, j₁ < j₂
  covers : ∀ j : Fin n, x j ≠ 0 → ∃ t : Fin (strictSignChanges x + 1), j ∈ blocks t
  nonempty : ∀ t : Fin (strictSignChanges x + 1), (blocks t).Nonempty
  entry_eq : ∀ t : Fin (strictSignChanges x + 1), ∀ j ∈ blocks t,
    x j ≠ 0 ∧ x j = (sign₀ * (-1 : K) ^ t.val) * |x j|

omit [IsStrictOrderedRing K] in
private theorem SignBlockDecomp.disjoint {n : ℕ} {x : Fin n → K} (D : SignBlockDecomp x)
    {t₁ t₂ : Fin (strictSignChanges x + 1)} (hne : t₁ ≠ t₂) :
    Disjoint (D.blocks t₁) (D.blocks t₂) :=
  Finset.disjoint_left.mpr fun j hj₁ hj₂ =>
    (lt_or_gt_of_ne hne).elim (fun h => lt_irrefl j (D.ordered t₁ t₂ h j hj₁ j hj₂))
      fun h => lt_irrefl j (D.ordered t₂ t₁ h j hj₂ j hj₁)

private theorem exists_signBlockDecomp_of_ne_zero {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    Nonempty (SignBlockDecomp x) := by
  set s := strictSignChanges x
  let g : Fin n → Bool := fun j => decide (0 < x j)
  let nz : List (Fin n) := (List.finRange n).filter fun j => decide (x j ≠ 0)
  have hne : nz ≠ [] := fun h => hx <| funext fun j => by_contra fun hj =>
    List.not_mem_nil (Eq.mp (congrArg (j ∈ ·) h)
      (List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩))
  obtain ⟨j₀, rest, hnzeq⟩ := List.exists_cons_of_ne_nil hne
  have hspec := groupBoolRuns_spec g rest j₀
  have hmap : nz.map g =
      ((List.ofFn x).filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a)) := by
    rw [List.ofFn_eq_map, List.filter_map, List.map_map]
    rfl
  have hGlen : (groupBoolRuns g nz).length = s + 1 := by
    dsimp only [s]
    rw [hnzeq, hspec.length_eq, strictSignChanges, ← hmap, hnzeq, List.map_cons]
  have hflat : (groupBoolRuns g nz).flatten = nz := hnzeq.symm ▸ hspec.flatten_eq
  have hpair_flat : (groupBoolRuns g nz).flatten.Pairwise (· < ·) := by
    rw [hflat]
    exact (List.pairwise_lt_finRange n).sublist List.filter_sublist
  let B : Fin (s + 1) → Finset (Fin n) := fun t => ((groupBoolRuns g nz)[t.val]'(by omega)).toFinset
  let δ₀ : K := if g j₀ then 1 else -1
  refine ⟨⟨B, δ₀, by cases h : g j₀ <;> simp [δ₀, h], ?_, ?_, ?_, ?_⟩⟩
  · intro t₁ t₂ ht₁₂ j₁ hj₁ j₂ hj₂
    exact List.pairwise_iff_getElem.mp (List.pairwise_flatten.mp hpair_flat).2
      t₁.val t₂.val (by omega) (by omega) ht₁₂
      j₁ (List.mem_toFinset.mp hj₁) j₂ (List.mem_toFinset.mp hj₂)
  · intro j hj
    have hmem : j ∈ (groupBoolRuns g nz).flatten :=
      hflat.symm ▸ List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩
    rcases List.mem_flatten.mp hmem with ⟨xs, hxs, hjxs⟩
    rcases List.mem_iff_getElem.mp hxs with ⟨t', ht', rfl⟩
    exact ⟨⟨t', by omega⟩, List.mem_toFinset.mpr hjxs⟩
  · intro t
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _
      ((hnzeq.symm ▸ hspec.nonempty_runs) _
        (List.getElem_mem (l := groupBoolRuns g nz) (n := t.val) (by omega)))
    exact ⟨j, List.mem_toFinset.mpr hj⟩
  · intro t j hj
    have hj' : j ∈ (groupBoolRuns g nz)[t.val]'(by omega) := List.mem_toFinset.mp hj
    have hjnz : j ∈ nz := hflat ▸ List.mem_flatten.mpr ⟨_, List.getElem_mem (by omega), hj'⟩
    have hjne : x j ≠ 0 := by simpa using (List.mem_filter.mp hjnz).2
    have hsgn : g j = if Even t.val then g j₀ else !(g j₀) :=
      hspec.sign_eq t.val (hnzeq ▸ show t.val < (groupBoolRuns g nz).length by omega) j
        (by simpa [← hnzeq] using hj')
    have hpos : 0 < (δ₀ * (-1 : K) ^ t.val) * x j := altSign_mul_pos hjne hsgn
    refine ⟨hjne, ?_⟩
    rcases neg_one_pow_eq_or K t.val with h | h <;> cases hb : g j₀ <;>
      simp only [δ₀, hb, h, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one, mul_neg, neg_mul,
        neg_neg] at hpos ⊢
    · linarith [abs_of_neg (neg_pos.mp hpos)]
    · exact (abs_of_pos hpos).symm
    · exact (abs_of_pos hpos).symm
    · linarith [abs_of_neg (neg_pos.mp hpos)]

end OrderedFieldExtraction

end AlternatingAndBlocks

/-! ### 3. Strong variation-diminishing theorem for totally positive matrices -/

section StrongVariationDiminishing

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def SignBlockDecomp.matrix {n : ℕ} {x : Fin n → K} (D : SignBlockDecomp x) :
    Matrix (Fin n) (Fin (strictSignChanges x + 1)) K :=
  Matrix.of fun j t => if j ∈ D.blocks t then |x j| else 0

omit [IsStrictOrderedRing K] in
private theorem SignBlockDecomp.submatrix_matrix_eq_diagonal {n : ℕ} {x : Fin n → K}
    (D : SignBlockDecomp x) {f : Fin (strictSignChanges x + 1) → Fin n}
    (hf : ∀ t, f t ∈ D.blocks t) :
    D.matrix.submatrix f id = Matrix.diagonal fun t => |x (f t)| :=
  Matrix.ext fun a b => by
    by_cases hab : a = b
    · subst hab
      simp [SignBlockDecomp.matrix, hf a]
    · simp [SignBlockDecomp.matrix, Finset.disjoint_left.mp (D.disjoint hab) (hf a), hab]

private theorem det_submatrix_eq_orderedMinor_image {R : Type*} [CommRing R] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) {f : Fin k → Fin m} (hf : StrictMono f)
    (J : Finset (Fin n)) (hJk : J.card = k) {g : Fin k → Fin n}
    (hg_mem : ∀ b, g b ∈ J) (hg : StrictMono g) :
    (A.submatrix f g).det =
      orderedMinor A (Finset.univ.image f) J
        (by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ,
          Fintype.card_fin, hJk]) :=
  (orderedMinor_eq_det_of_strictMono A _ J _
    (by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin])
    (fun a => Finset.mem_image_of_mem f (Finset.mem_univ a)) hf hg_mem hg).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_alt_mul_det_borderCol_eq_zero {q : ℕ}
    (u : Fin (q + 1) → K) (W : Matrix (Fin (q + 1)) (Fin q) K) (ε₀ : K)
    (hdet : (Matrix.of fun r c =>
      Fin.cases (motive := fun _ => K) (u r) (fun t => W r t) c).det = 0) :
    ∑ r : Fin (q + 1), (ε₀ * (-1 : K) ^ r.val * u r) * (W.submatrix r.succAbove id).det = 0 := by
  let N : Matrix (Fin (q + 1)) (Fin (q + 1)) K :=
    Matrix.of fun r c => Fin.cases (motive := fun _ => K) (u r) (fun t => W r t) c
  have hexp := congrArg (ε₀ * ·) (Matrix.det_succ_column N 0).symm
  rw [hdet, mul_zero, Finset.mul_sum] at hexp
  rw [← hexp]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsub : N.submatrix r.succAbove (0 : Fin (q + 1)).succAbove = W.submatrix r.succAbove id :=
    Matrix.ext fun _ _ => by simp [N, Fin.succAbove_zero]
  simp only [hsub, Fin.val_zero, add_zero, N, Matrix.of_apply, Fin.cases_zero]
  ring

/-- Every maximal minor of the sign-block column matrix `Xmat j t = if j ∈ D.blocks t then |x j|
else 0` is nonnegative (diagonal when `S` selects one index per block, and `0` otherwise). -/
private theorem orderedMinor_signBlockMatrix_nonneg {n : ℕ} {x : Fin n → K}
    (D : SignBlockDecomp x) (S : Finset (Fin n))
    (hS : S.card = (Finset.univ : Finset (Fin (strictSignChanges x + 1))).card) :
    0 ≤ orderedMinor D.matrix S Finset.univ hS := by
  set s := strictSignChanges x
  have hScard : S.card = s + 1 := by simpa [Fintype.card_fin] using hS
  let eS : Fin (s + 1) ↪o Fin n := S.orderEmbOfFin hScard
  rw [orderedMinor_eq_det_of_strictMono D.matrix S Finset.univ hS hScard
    (fun a => Finset.orderEmbOfFin_mem S hScard a) eS.strictMono
    (fun _ => Finset.mem_univ _) strictMono_id]
  by_cases hall : ∀ t : Fin (s + 1), eS t ∈ D.blocks t
  · rw [D.submatrix_matrix_eq_diagonal hall, Matrix.det_diagonal]
    exact Finset.prod_nonneg fun _ _ => abs_nonneg _
  · push Not at hall
    suffices (D.matrix.submatrix eS id).det = 0 by rw [this]
    by_cases hcov : ∀ a : Fin (s + 1), ∃ t : Fin (s + 1), eS a ∈ D.blocks t
    · choose φ hφ using hcov
      have hφ_mono : Monotone φ := fun a₁ a₂ hle => by_contra fun hgt =>
        not_lt_of_ge (eS.monotone hle)
          (D.ordered _ _ (not_le.mp hgt) _ (hφ a₂) _ (hφ a₁))
      have hnot_surj : ¬ Function.Surjective φ := fun hsurj => by
        have hstrict := hφ_mono.strictMono_of_injective (Finite.injective_iff_surjective.mpr hsurj)
        have hφid : φ = id :=
          (Finset.orderEmbOfFin_unique (Fintype.card_fin (s + 1)) (fun _ => Finset.mem_univ _)
            hstrict).trans (Finset.orderEmbOfFin_unique (Fintype.card_fin (s + 1))
            (fun _ => Finset.mem_univ _) strictMono_id).symm
        rcases hall with ⟨t, ht⟩
        exact ht (by simpa [hφid] using hφ t)
      rcases not_forall.mp hnot_surj with ⟨t₀, ht₀⟩
      rw [Matrix.det_eq_zero_of_column_eq_zero t₀]
      intro a
      simp [SignBlockDecomp.matrix,
        Finset.disjoint_left.mp (D.disjoint (not_exists.mp ht₀ a)) (hφ a)]
    · push Not at hcov
      rcases hcov with ⟨a, ha⟩
      exact Matrix.det_eq_zero_of_row_eq_zero a fun t => by simp [SignBlockDecomp.matrix, ha t]

private theorem maxSignChanges_mulVec_le_of_minors_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) K}
    {x : Fin n → K} (hx : x ≠ 0)
    (hminors : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
      I.card = strictSignChanges x + 1 → 0 < orderedMinor A I J hIJ) :
    maxSignChanges (A *ᵥ x) ≤ strictSignChanges x := by
  by_contra hlt
  push Not at hlt
  set s := strictSignChanges x
  rcases exists_alternating_of_maxSignChanges hlt (by omega) with ⟨idx, ε₀, hε₀, hysign⟩
  rcases exists_signBlockDecomp_of_ne_zero hx with ⟨D⟩
  let v : Fin (s + 1) → K := fun t => D.sign₀ * (-1 : K) ^ t.val
  have hXv : D.matrix *ᵥ v = x := funext fun j => by
    rw [Matrix.mulVec, dotProduct]
    by_cases hj : x j = 0
    · refine (Finset.sum_eq_zero fun t _ => ?_).trans hj.symm
      simp [SignBlockDecomp.matrix, show j ∉ D.blocks t from fun hm => (D.entry_eq t j hm).1 hj]
    · rcases D.covers j hj with ⟨t₀, ht₀⟩
      rw [Finset.sum_eq_single_of_mem t₀ (Finset.mem_univ t₀)
        fun t _ hne => by
          simp [SignBlockDecomp.matrix, Finset.disjoint_left.mp (D.disjoint hne.symm) ht₀]]
      simp only [SignBlockDecomp.matrix, Matrix.of_apply, ht₀, ↓reduceIte, v]
      rw [mul_comm, ← (D.entry_eq t₀ j ht₀).2]
  let W : Matrix (Fin (s + 2)) (Fin (s + 1)) K := A.submatrix idx id * D.matrix
  have hWv : W *ᵥ v = (A *ᵥ x) ∘ idx := by
    simp only [W, ← Matrix.mulVec_mulVec, hXv]
    exact funext fun _ => rfl
  let j0 : Fin (s + 1) → Fin n := fun t => (D.nonempty t).choose
  have hj0 : ∀ t, j0 t ∈ D.blocks t := fun t => (D.nonempty t).choose_spec
  have hj0_mono : StrictMono j0 := fun t₁ t₂ h => D.ordered t₁ t₂ h _ (hj0 t₁) _ (hj0 t₂)
  have hS0card : (Finset.univ.image j0).card = s + 1 := by
    rw [Finset.card_image_of_injective _ hj0_mono.injective, Finset.card_univ, Fintype.card_fin]
  have hS0_pos : 0 < orderedMinor D.matrix (Finset.univ.image j0) Finset.univ
      (by rw [hS0card, Finset.card_univ, Fintype.card_fin]) := by
    rw [← det_submatrix_eq_orderedMinor_image D.matrix hj0_mono Finset.univ (Fintype.card_fin _)
      (fun _ => Finset.mem_univ _) strictMono_id, D.submatrix_matrix_eq_diagonal hj0,
      Matrix.det_diagonal]
    exact Finset.prod_pos fun t _ => abs_pos.mpr (D.entry_eq t (j0 t) (hj0 t)).1
  have hWminor_pos (r : Fin (s + 2)) : 0 < (W.submatrix r.succAbove id).det := by
    have hr_mono : StrictMono (idx ∘ r.succAbove) :=
      idx.strictMono.comp (Fin.strictMono_succAbove r)
    have hIcard : (Finset.univ.image (idx ∘ r.succAbove)).card = s + 1 := by
      rw [Finset.card_image_of_injective _ hr_mono.injective, Finset.card_univ, Fintype.card_fin]
    rw [show W.submatrix r.succAbove id = (A * D.matrix).submatrix (idx ∘ r.succAbove) id from
        Matrix.ext fun _ _ => by simp [W, Matrix.mul_apply],
      det_submatrix_eq_orderedMinor_image (A * D.matrix) hr_mono Finset.univ (Fintype.card_fin _)
        (fun _ => Finset.mem_univ _) strictMono_id]
    exact lt_of_lt_of_le (mul_pos (hminors _ _ (hIcard.trans hS0card.symm) hIcard) hS0_pos)
      (single_le_orderedMinor_mul A D.matrix _ Finset.univ _ (Finset.univ.image j0)
        (hIcard.trans hS0card.symm) fun S hIS => mul_nonneg (hminors _ S hIS hIcard).le
          (orderedMinor_signBlockMatrix_nonneg D S _))
  let N : Matrix (Fin (s + 2)) (Fin (s + 2)) K :=
    Matrix.of fun r c => Fin.cases ((A *ᵥ x) (idx r)) (fun t => W r t) c
  have hNdet : N.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨Fin.cons (-1 : K) v, fun h0 => by simpa using congrFun h0 0, funext fun r => by
      have hrow : ∑ i : Fin (s + 1), W r i * v i = (A *ᵥ x) (idx r) := congrFun hWv r
      simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hrow]⟩
  have hsum0 := sum_alt_mul_det_borderCol_eq_zero ((A *ᵥ x) ∘ idx) W ε₀ hNdet
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
    mul_nonneg (hysign r) (hWminor_pos r).le).mp hsum0
  have hall_zero (r : Fin (s + 2)) : (A *ᵥ x) (idx r) = 0 := by
    have h1 := (mul_eq_zero.mp (hterm0 r (Finset.mem_univ r))).resolve_right (hWminor_pos r).ne'
    have hunit : ε₀ * (-1 : K) ^ r.val ≠ 0 :=
      mul_ne_zero (by rcases hε₀ with rfl | rfl <;> norm_num) (pow_ne_zero _ (by norm_num))
    exact (mul_eq_zero.mp h1).resolve_left hunit
  have hv_ne : v ≠ 0 := fun h0 => by
    have hv := congrFun h0 0
    simp only [v, Fin.val_zero, pow_zero, mul_one, Pi.zero_apply] at hv
    rcases D.sign₀_eq with h1 | h1 <;> simp [h1] at hv
  exact (hWminor_pos (Fin.last (s + 1))).ne' <| Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨v, hv_ne, funext fun q => (congrFun hWv ((Fin.last (s + 1)).succAbove q)).trans (hall_zero _)⟩

/-- **Schoenberg–Gantmacher–Krein strong variation-diminishing theorem:** every totally positive
matrix over an ordered field satisfies `maxSignChanges (A *ᵥ x) ≤ strictSignChanges x` for all
nonzero vectors `x`. -/
theorem IsTotallyPositive.maxSignChanges_mulVec_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) K}
    (hA : IsTotallyPositive A) {x : Fin n → K} (hx : x ≠ 0) :
    maxSignChanges (A *ᵥ x) ≤ strictSignChanges x :=
  maxSignChanges_mulVec_le_of_minors_pos hx fun I J hIJ hc =>
    hA I J hIJ (Finset.card_pos.mp (by omega))

end StrongVariationDiminishing

/-! ### 4. Bilateral ordered-field perturbation and weak variation-diminishing -/

section WeakVariationDiminishing

private def lwConst {K : Type*} [One K] (d : ℕ) (t : K) : LoewnerWhitneyData d K where
  lower _ _ := t
  diag _ := 1
  upper _ _ := t

private theorem exists_orderedMinor_ne_zero_of_le_rank {K : Type*} [Field K] {m n q : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (hq : q ≤ A.rank) :
    ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
      I.card = q ∧ orderedMinor A I J hIJ ≠ 0 := by
  obtain ⟨r, c, hr, hc, hdet⟩ := Matrix.exists_submatrix_det_ne_zero A
  let r₀ : Fin q → Fin m := r ∘ Fin.castLE hq
  let B : Matrix (Fin q) (Fin A.rank) K := A.submatrix r₀ c
  have hBrank : B.rank = q := by
    have hli : LinearIndependent K B.row :=
      (Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
        (IsUnit.mk0 _ hdet))).comp (Fin.castLE hq) (Fin.castLE_injective hq)
    simpa only [Fintype.card_fin] using hli.rank_matrix
  obtain ⟨r₁, c₁, hr₁, hc₁, hBdet⟩ := Matrix.exists_submatrix_det_ne_zero B
  let e : Fin B.rank ≃ Fin q := finCongr hBrank
  let f : Fin q → Fin m := r₀ ∘ r₁ ∘ e.symm
  let g : Fin q → Fin n := c ∘ c₁ ∘ e.symm
  have hord {d : ℕ} (u : Fin q → Fin d) (hu : Function.Injective u) :
      ∃ (S : Finset (Fin d)) (hS : S.card = q) (π : Equiv.Perm (Fin q)),
        ∀ a, S.orderEmbOfFin hS (π a) = u a := by
    let S : Finset (Fin d) := Finset.univ.image u
    have hS : S.card = q := by simpa using Finset.card_image_of_injective Finset.univ hu
    let eS : Fin q ≃ S := Equiv.ofBijective
      (fun a => ⟨u a, Finset.mem_image_of_mem u (Finset.mem_univ a)⟩)
      ⟨fun _ _ h => hu (congrArg Subtype.val h), fun ⟨_, hx⟩ => by
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        exact ⟨a, rfl⟩⟩
    exact ⟨S, hS, eS.trans (S.orderIsoOfFin hS).symm.toEquiv, fun a =>
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply (eS a))⟩
  rcases hord f ((hr.comp (Fin.castLE_injective hq)).comp (hr₁.comp e.symm.injective)) with
    ⟨I, hI, σ, hσ⟩
  rcases hord g (hc.comp (hc₁.comp e.symm.injective)) with ⟨J, hJ, τ, hτ⟩
  refine ⟨I, J, hI.trans hJ.symm, hI, fun hzero => hBdet ?_⟩
  have hsub : (B.submatrix r₁ c₁).submatrix e.symm e.symm =
      ((A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).submatrix σ id).submatrix id τ :=
    Matrix.ext fun a b => by simp [B, f, g, hσ, hτ]
  have hdet0 : (A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det = 0 := by
    rwa [← orderedMinor_eq_det_of_strictMono A I J (hI.trans hJ.symm) hI
      (fun a => Finset.orderEmbOfFin_mem I hI a) (I.orderEmbOfFin hI).strictMono
      (fun b => Finset.orderEmbOfFin_mem J hJ b) (J.orderEmbOfFin hJ).strictMono]
  rw [← Matrix.det_submatrix_equiv_self e.symm, hsub, Matrix.det_permute', Matrix.det_permute,
    hdet0, mul_zero, mul_zero]

section OrderedFieldPerturbation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem abs_sum_mul_le {p : ℕ} {u v : Fin p → K} {Cu Cv : K} (hCu : 0 ≤ Cu)
    (hu : ∀ a, |u a| ≤ Cu) (hv : ∀ a, |v a| ≤ Cv) :
    |∑ a : Fin p, u a * v a| ≤ (p : K) * (Cu * Cv) :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun a _ =>
      (abs_mul _ _).le.trans (mul_le_mul (hu a) (hv a) (abs_nonneg _) hCu)).trans
    (by simp [Finset.sum_const, nsmul_eq_mul])

private def IsLipAt {m n : ℕ} (F : K → Matrix (Fin m) (Fin n) K)
    (A : Matrix (Fin m) (Fin n) K) : Prop :=
  ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j, |(F t - A) i j| ≤ C * t

private theorem IsLipAt.const {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    IsLipAt (fun _ => A) A :=
  ⟨0, le_rfl, fun _ _ _ _ _ => by simp⟩

private theorem IsLipAt.mul {m p n : ℕ} {F : K → Matrix (Fin m) (Fin p) K}
    {G : K → Matrix (Fin p) (Fin n) K} {A : Matrix (Fin m) (Fin p) K}
    {B : Matrix (Fin p) (Fin n) K} (hF : IsLipAt F A) (hG : IsLipAt G B) :
    IsLipAt (fun t => F t * G t) (A * B) := by
  rcases hF with ⟨C₁, hC₁, hF'⟩
  rcases hG with ⟨C₂, hC₂, hG'⟩
  let MA : K := ∑ i : Fin m, ∑ j : Fin p, |A i j|
  let MB : K := ∑ i : Fin p, ∑ j : Fin n, |B i j|
  have hMA : ∀ i j, |A i j| ≤ MA := fun i j =>
    (Finset.single_le_sum (f := fun b => |A i b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, |A a b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hMB : ∀ i j, |B i j| ≤ MB := fun i j =>
    (Finset.single_le_sum (f := fun b => |B i b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, |B a b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hMA_nn : 0 ≤ MA := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMB_nn : 0 ≤ MB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(p : K) * (C₁ * C₂ + C₁ * MB + MA * C₂), by positivity, fun t ht0 ht1 i j => ?_⟩
  have hdec : F t * G t - A * B = (F t - A) * (G t - B) + (F t - A) * B + A * (G t - B) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have h1 : |((F t - A) * (G t - B)) i j| ≤ (p : K) * (C₁ * C₂) * t := calc
    |∑ x : Fin p, (F t - A) i x * (G t - B) x j| ≤ (p : K) * ((C₁ * t) * (C₂ * t)) :=
      abs_sum_mul_le (by positivity) (fun x => hF' t ht0 ht1 i x) (fun x => hG' t ht0 ht1 x j)
    _ = (p : K) * (C₁ * C₂) * t * t := by ring
    _ ≤ (p : K) * (C₁ * C₂) * t := mul_le_of_le_one_right (by positivity) ht1
  have h2 : |((F t - A) * B) i j| ≤ (p : K) * (C₁ * MB) * t := by
    simpa [Matrix.mul_apply, Matrix.sub_apply, mul_comm, mul_left_comm, mul_assoc] using
      abs_sum_mul_le (by positivity) (fun x => hF' t ht0 ht1 i x) (fun x => hMB x j)
  have h3 : |(A * (G t - B)) i j| ≤ (p : K) * (MA * C₂) * t := by
    simpa [Matrix.mul_apply, Matrix.sub_apply, mul_comm, mul_left_comm, mul_assoc] using
      abs_sum_mul_le hMA_nn (fun x => hMA i x) (fun x => hG' t ht0 ht1 x j)
  rw [hdec, Matrix.add_apply, Matrix.add_apply]
  have hab := abs_add_le (((F t - A) * (G t - B)) i j + ((F t - A) * B) i j) ((A * (G t - B)) i j)
  have hab2 := abs_add_le (((F t - A) * (G t - B)) i j) (((F t - A) * B) i j)
  linarith

private theorem IsLipAt.list_prod {d : ℕ} (L : List (K → Matrix (Fin d) (Fin d) K))
    (hL : ∀ F ∈ L, IsLipAt F 1) :
    IsLipAt (fun t => (L.map fun F => F t).prod) 1 := by
  induction L with
  | nil => exact ⟨0, le_rfl, fun _ _ _ _ _ => by simp⟩
  | cons F rest ih =>
    simpa [List.map_cons, List.prod_cons] using
      (hL F List.mem_cons_self).mul (ih fun G hG => hL G (List.mem_cons_of_mem F hG))

private theorem exists_lipschitz_lwConst (d : ℕ) :
    IsLipAt (fun t => (lwConst d t).toMatrix) (1 : Matrix (Fin d) (Fin d) K) := by
  have hlowShear (idx : Fin (d - 1)) : IsLipAt (fun t : K => lowerJacobiShear idx t) 1 :=
    ⟨1, zero_le_one, fun t ht0 _ i j => by
      simp only [lowerJacobiShear, Matrix.transvection, add_sub_cancel_left, Matrix.single_apply,
        one_mul]
      split_ifs
      · rw [abs_of_nonneg ht0]
      · simp [ht0]⟩
  have hL : IsLipAt (fun t : K => ((List.finRange d).map fun s =>
      ((List.finRange (d - 1 - s.val)).map fun k =>
        lowerJacobiShear (n := d) ⟨d - 2 - k.val, by omega⟩ t).prod).prod)
      (1 : Matrix (Fin d) (Fin d) K) := by
    simpa [List.map_map, Function.comp_def] using IsLipAt.list_prod
      ((List.finRange d).map fun s (t : K) => ((List.finRange (d - 1 - s.val)).map fun k =>
        lowerJacobiShear (n := d) ⟨d - 2 - k.val, by omega⟩ t).prod)
      fun F hF => by
        rcases List.mem_map.mp hF with ⟨s, _, rfl⟩
        simpa [List.map_map, Function.comp_def] using IsLipAt.list_prod
          ((List.finRange (d - 1 - s.val)).map fun k (t : K) =>
            lowerJacobiShear (n := d) ⟨d - 2 - k.val, by omega⟩ t)
          fun G hG => by
            rcases List.mem_map.mp hG with ⟨k, _, rfl⟩
            exact hlowShear _
  have hU : IsLipAt (fun t : K => ((List.finRange d).reverse.map fun s =>
      ((List.finRange (d - 1 - s.val)).reverse.map fun k =>
        upperJacobiShear (n := d) ⟨d - 2 - k.val, by omega⟩ t).prod).prod)
      (1 : Matrix (Fin d) (Fin d) K) := by
    rcases hL with ⟨C, hC, hbd⟩
    exact ⟨C, hC, fun t ht0 ht1 i j => by
      dsimp only
      rw [Matrix.sub_apply, upperJacobiProd_eq_transpose (fun _ _ => t)]
      simpa [Matrix.transpose_apply, Matrix.one_apply, eq_comm] using hbd t ht0 ht1 j i⟩
  simpa [LoewnerWhitneyData.toMatrix, lwConst] using hL.mul hU

/-- Uniform Lipschitz bound on the bilateral Loewner–Whitney perturbation `((lwConst m t) * A *
(lwConst n t)) *ᵥ x` near `t = 0`. -/
private theorem exists_lipschitz_bilateral_lwConst_mulVec {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (x : Fin n → K) :
    ∃ C : K, 0 ≤ C ∧ ∀ t : K, 0 ≤ t → t ≤ 1 → ∀ i : Fin m,
      |(((lwConst m t).toMatrix * A * (lwConst n t).toMatrix) *ᵥ x) i - (A *ᵥ x) i| ≤ C * t := by
  have hmat : IsLipAt (fun t => (lwConst m t).toMatrix * A * (lwConst n t).toMatrix) A := by
    simpa [Matrix.one_mul, Matrix.mul_one] using
      ((exists_lipschitz_lwConst (K := K) m).mul (IsLipAt.const A)).mul
        (exists_lipschitz_lwConst (K := K) n)
  rcases hmat with ⟨Cm, hCm, hbd⟩
  let Mx : K := ∑ j : Fin n, |x j|
  have hMx_nn : 0 ≤ Mx := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(n : K) * (Cm * Mx), by positivity, fun t ht0 ht1 i => ?_⟩
  rw [show (((lwConst m t).toMatrix * A * (lwConst n t).toMatrix) *ᵥ x) i - (A *ᵥ x) i =
      (((lwConst m t).toMatrix * A * (lwConst n t).toMatrix - A) *ᵥ x) i by
    simp [Matrix.sub_mulVec]]
  simpa [Matrix.mulVec, dotProduct, Matrix.sub_apply, Mx, mul_comm, mul_left_comm, mul_assoc] using
    abs_sum_mul_le (by positivity) (fun j => hbd t ht0 ht1 i j)
      fun j => Finset.single_le_sum (f := fun b => |x b|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)

/-- Multiplying a totally nonnegative matrix on both sides by totally positive matrices makes
every nonempty minor of order at most `A.rank` strictly positive. -/
private theorem orderedMinor_bilateral_tp_pos {m n : ℕ}
    {Mm : Matrix (Fin m) (Fin m) K} {A : Matrix (Fin m) (Fin n) K}
    {Mn : Matrix (Fin n) (Fin n) K}
    (hMm : IsTotallyPositive Mm) (hA : IsTotallyNonnegative A) (hMn : IsTotallyPositive Mn)
    {q : ℕ} (hq1 : 1 ≤ q) (hqr : q ≤ A.rank)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card) (hIq : I.card = q) :
    0 < orderedMinor (Mm * A * Mn) I J hIJ := by
  rcases exists_orderedMinor_ne_zero_of_le_rank A hqr with ⟨I₁, J₁, hI₁J₁, hI₁q, hne1⟩
  have hpos1 : 0 < orderedMinor A I₁ J₁ hI₁J₁ := lt_of_le_of_ne (hA I₁ J₁ hI₁J₁) hne1.symm
  have hIJ1 : I.card = J₁.card := by omega
  have hII1 : I.card = I₁.card := by omega
  have hinner : 0 < orderedMinor (Mm * A) I J₁ hIJ1 :=
    lt_of_lt_of_le (mul_pos (hMm I I₁ hII1 (Finset.card_pos.mp (by omega))) hpos1)
      (single_le_orderedMinor_mul Mm A I J₁ hIJ1 I₁ hII1 fun S hS =>
        mul_nonneg (hMm.isTotallyNonnegative I S hS) (hA S J₁ _))
  exact lt_of_lt_of_le (mul_pos hinner (hMn J₁ J _ (Finset.card_pos.mp (by omega))))
    (single_le_orderedMinor_mul (Mm * A) Mn I J hIJ J₁ hIJ1 fun T hT =>
      mul_nonneg ((hMm.isTotallyNonnegative.mul hA) I T hT) (hMn.isTotallyNonnegative T J _))

/-- If `At` has rank at most `r` (`1 ≤ r ≤ n`) and every `r × r` ordered minor of `At` is strictly
positive, then `strictSignChanges (At *ᵥ x) < r`. -/
private theorem strictSignChanges_mulVec_lt_of_rank_le {m n r : ℕ}
    {At : Matrix (Fin m) (Fin n) K} (x : Fin n → K)
    (hr1 : 1 ≤ r) (hrn : r ≤ n) (hrank : At.rank ≤ r)
    (hminors : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
      I.card = r → 0 < orderedMinor At I J hIJ) :
    strictSignChanges (At *ᵥ x) < r := by
  by_contra hge
  push Not at hge
  rcases exists_strict_alternating_of_strictSignChanges hge hr1 with ⟨idx, ε₀, _, hysgn⟩
  let T₀ : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hrn)
  have hT0_card : T₀.card = r := by simp [T₀]
  let eT0 : Fin r ↪o Fin n := T₀.orderEmbOfFin hT0_card
  let W : Matrix (Fin (r + 1)) (Fin r) K := At.submatrix idx eT0
  let N : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
    Matrix.of fun q c => Fin.cases ((At *ᵥ x) (idx q)) (fun j => W q j) c
  have hNZ : (At.submatrix idx id) *
      (Matrix.of fun k c => Fin.cases (x k) (fun j => if k = eT0 j then 1 else 0) c) = N :=
    Matrix.ext fun q c => Fin.cases
      (by simp [N, Matrix.mul_apply, Matrix.mulVec, dotProduct])
      (fun j => by
        rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (eT0 j) (Finset.mem_univ _)
          fun k _ hk => by simp [hk]]
        simp [N, W]) c
  have hNdet : N.det = 0 := by_contra fun hne => by
    have hfull := Matrix.rank_of_det_ne_zero hne
    have hNrank : N.rank ≤ r := hNZ ▸ (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_submatrix_le_of_finite_width At idx id).trans hrank)
    simp only [Fintype.card_fin] at hfull
    omega
  have hsum_zero := sum_alt_mul_det_borderCol_eq_zero ((At *ᵥ x) ∘ idx) W ε₀ hNdet
  have hsum_pos : 0 < ∑ q : Fin (r + 1),
      (ε₀ * (-1 : K) ^ q.val * (At *ᵥ x) (idx q)) * (W.submatrix q.succAbove id).det :=
    Finset.sum_pos (fun q _ => mul_pos (hysgn q) <| by
      have hmono : StrictMono (idx ∘ q.succAbove) :=
        idx.strictMono.comp (Fin.strictMono_succAbove q)
      rw [show W.submatrix q.succAbove id = At.submatrix (idx ∘ q.succAbove) eT0 from rfl,
        det_submatrix_eq_orderedMinor_image At hmono T₀ hT0_card
          (fun b => Finset.orderEmbOfFin_mem T₀ hT0_card b) eT0.strictMono]
      exact hminors _ T₀ _ (by
        rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]))
      Finset.univ_nonempty
  exact lt_irrefl 0 (hsum_zero ▸ hsum_pos)

/-- **Schoenberg–Gantmacher–Krein weak variation-diminishing theorem:** every totally nonnegative
matrix over an ordered field satisfies `strictSignChanges (A *ᵥ x) ≤ strictSignChanges x`. -/
theorem IsTotallyNonnegative.strictSignChanges_mulVec_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) K}
    (hA : IsTotallyNonnegative A) (x : Fin n → K) :
    strictSignChanges (A *ᵥ x) ≤ strictSignChanges x := by
  set r := A.rank
  by_cases hr0 : r = 0
  · rw [Matrix.rank_eq_zero_iff.mp hr0, Matrix.zero_mulVec, strictSignChanges_zero]
    exact Nat.zero_le _
  · by_contra hgt
    push Not at hgt
    set s := strictSignChanges x
    have hx_ne : x ≠ 0 := fun hx0 => by
      subst hx0
      rw [Matrix.mulVec_zero, strictSignChanges_zero] at hgt
      omega
    let y : Fin m → K := A *ᵥ x
    rcases exists_lipschitz_bilateral_lwConst_mulVec A x with ⟨C_all, hCall_nn, hdiff⟩
    let Snz : Finset (Fin m) := Finset.univ.filter fun i => y i ≠ 0
    have hSnz : Snz.Nonempty := by_contra fun hempty => by
      have hy0 : y = 0 := funext fun i => by_contra fun hi =>
        hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have h0 : strictSignChanges y = 0 := by rw [hy0, strictSignChanges_zero]
      change s < strictSignChanges y at hgt
      omega
    let δ : K := Snz.inf' hSnz fun i => |y i|
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hSnz).mpr fun _ hi =>
      abs_pos.mpr (Finset.mem_filter.mp hi).2
    let t₀ : K := min 1 (δ / (2 * (C_all + 1)))
    have ht0_pos : 0 < t₀ := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
    have hlw_tp (d : ℕ) : IsTotallyPositive (lwConst d t₀).toMatrix :=
      (isTotallyPositive_iff_loewnerWhitney _).mpr
        ⟨lwConst d t₀, ⟨fun _ _ => ht0_pos, fun _ => zero_lt_one, fun _ _ => ht0_pos⟩, rfl⟩
    let At := (lwConst m t₀).toMatrix * A * (lwConst n t₀).toMatrix
    set y₀ := At *ᵥ x
    have hsame (i : Fin m) (hi : y i ≠ 0) : y₀ i ≠ 0 ∧ (0 < y i ↔ 0 < y₀ i) := by
      have hclose : |y₀ i - y i| < |y i| := calc
        |y₀ i - y i| ≤ C_all * t₀ := hdiff t₀ ht0_pos.le (min_le_left _ _) i
        _ < (C_all + 1) * t₀ := by nlinarith
        _ ≤ (C_all + 1) * (δ / (2 * (C_all + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ_pos
        _ ≤ |y i| := Finset.inf'_le (fun j => |y j|) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      have habs := abs_lt.mp hclose
      rcases lt_or_gt_of_ne hi with h | h
      · rw [abs_of_neg h] at habs
        have h0 : y₀ i < 0 := by linarith
        exact ⟨h0.ne, by simp [h.not_gt, h0.not_gt]⟩
      · rw [abs_of_pos h] at habs
        have h0 : 0 < y₀ i := by linarith
        exact ⟨h0.ne', by simp [h, h0]⟩
    have hy0_sc : s + 1 ≤ strictSignChanges y₀ :=
      le_trans hgt (strictSignChanges_le_of_same_sign hsame)
    by_cases hsr : s + 1 ≤ r
    · have hle := (strictSignChanges_le_maxSignChanges y₀).trans
        (maxSignChanges_mulVec_le_of_minors_pos (A := At) hx_ne fun I J hIJ hc =>
          orderedMinor_bilateral_tp_pos (hlw_tp m) hA (hlw_tp n) (by omega) hsr I J hIJ hc)
      omega
    · have hlt_r : strictSignChanges y₀ < r := strictSignChanges_mulVec_lt_of_rank_le (At := At) x
        (by omega) (Matrix.rank_le_width A)
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ A))
        fun I J hIJ hc => orderedMinor_bilateral_tp_pos (hlw_tp m) hA (hlw_tp n) (by omega)
          le_rfl I J hIJ hc
      omega

end OrderedFieldPerturbation

end WeakVariationDiminishing

end Cslib.LinearAlgebra.TotalPositivity
