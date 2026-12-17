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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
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
  cases l with
  | nil => simp [boolSignFlips]
  | cons b rest =>
    simp only [boolSignFlips]
    omega

private theorem bool_tri (a b c : Bool) :
    (if a != b then 1 else 0) ≤ (if a != c then 1 else 0) + (if c != b then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem boolSignFlips_cons_le_of_sublist :
    ∀ {l₂ l₁ : List Bool} (a : Bool), List.Sublist l₁ l₂ →
      boolSignFlips (a :: l₁) ≤ boolSignFlips (a :: l₂)
  | [], l₁, a, h => by
    have hnil : l₁ = [] := List.sublist_nil.mp h
    subst hnil
    exact le_rfl
  | c :: t₂, l₁, a, h => by
    cases l₁ with
    | nil => simp [boolSignFlips]
    | cons b t₁ =>
      cases h with
      | cons _ hsub =>
        have ih := boolSignFlips_cons_le_of_sublist c hsub
        have htri := bool_tri a b c
        simp only [boolSignFlips] at ih ⊢
        omega
      | cons_cons _ hsub =>
        have ih := boolSignFlips_cons_le_of_sublist c hsub
        simp only [boolSignFlips]
        omega

private theorem boolSignFlips_le_of_sublist {l₁ l₂ : List Bool} (h : List.Sublist l₁ l₂) :
    boolSignFlips l₁ ≤ boolSignFlips l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => exact le_trans ih (boolSignFlips_le_cons a _)
  | cons_cons a hsub _ => exact boolSignFlips_cons_le_of_sublist a hsub

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R]

private theorem filter_map_sublist_sign (l : List R) :
    List.Sublist ((l.filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a)))
      (l.map fun a => if a = 0 then false else decide (0 < a)) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a rest ih =>
    by_cases ha : a = 0
    · rw [List.filter_cons, ite_eq_right (by simp [ha]), List.map_cons]
      exact List.Sublist.cons _ ih
    · rw [List.filter_cons, ite_eq_left (by simp [ha]), List.map_cons, List.map_cons,
        ite_eq_right ha]
      exact List.Sublist.cons_cons _ ih

/-- Strict sign changes never exceed maximum sign changes. -/
theorem strictSignChanges_le_maxSignChanges {n : ℕ} (x : Fin n → R) :
    strictSignChanges x ≤ maxSignChanges x := by
  unfold strictSignChanges maxSignChanges
  let s₀ : Fin n → Bool := fun _ => false
  have hsub :
      List.Sublist
        (((List.ofFn x).filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a)))
        (List.ofFn fun i => if x i = 0 then s₀ i else decide (0 < x i)) := by
    have h1 := filter_map_sublist_sign (List.ofFn x)
    rwa [List.map_ofFn] at h1
  exact le_trans (boolSignFlips_le_of_sublist hsub)
    (Finset.le_sup (f := fun s =>
      boolSignFlips (List.ofFn fun i => if x i = 0 then s i else decide (0 < x i)))
      (Finset.mem_univ s₀))

private theorem strictSignChanges_le_of_same_sign {m : ℕ} {y z : Fin m → R}
    (hsame : ∀ i : Fin m, y i ≠ 0 → z i ≠ 0 ∧ (0 < y i ↔ 0 < z i)) :
    strictSignChanges y ≤ strictSignChanges z := by
  unfold strictSignChanges
  have hsub : ∀ l : List (Fin m),
      List.Sublist
        (((l.map y).filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a)))
        (((l.map z).filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a))) := by
    intro l
    induction l with
    | nil => exact List.Sublist.slnil
    | cons i rest ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hy : y i = 0
      · rw [ite_eq_right (by simp [hy])]
        by_cases hz : z i = 0
        · rw [ite_eq_right (by simp [hz])]
          exact ih
        · rw [ite_eq_left (by simp [hz]), List.map_cons]
          exact List.Sublist.cons _ ih
      · have hz := (hsame i hy).left
        have hpos : decide (0 < y i) = decide (0 < z i) := by simp [(hsame i hy).right]
        rw [ite_eq_left (by simp [hy]), ite_eq_left (by simp [hz]), List.map_cons, List.map_cons,
          hpos]
        exact List.Sublist.cons_cons _ ih
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  exact boolSignFlips_le_of_sublist (hsub (List.finRange m))

private theorem strictSignChanges_zero (m : ℕ) :
    strictSignChanges (0 : Fin m → R) = 0 := by
  unfold strictSignChanges
  have hfil : ((List.ofFn (0 : Fin m → R)).filter fun a => decide (a ≠ 0)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
    simp
  rw [hfil, List.map_nil, boolSignFlips]

end OrderedRing

end SignChanges

/-! ### 2. Alternating subsequences and constant-sign block decompositions -/

section AlternatingAndBlocks

private theorem exists_alternating_sublist {α : Type*} :
    ∀ (rest : List (α × Bool)) (a : α) (b : Bool) (k : ℕ),
      k ≤ boolSignFlips (b :: rest.map Prod.snd) →
      ∃ (sub : List (α × Bool)),
        List.Sublist sub ((a, b) :: rest) ∧ ∃ (hlen : sub.length = k + 1),
          ∀ (r : Fin (k + 1)),
            (sub.get (Fin.cast hlen.symm r)).snd = if Even r.val then b else !b
  | [], a, b, k, hk => by
    simp only [List.map_nil, boolSignFlips, Nat.le_zero] at hk
    subst hk
    refine ⟨[(a, b)], List.Sublist.refl _, rfl, fun r => ?_⟩
    fin_cases r
    simp
  | (a', b') :: tail, a, b, k, hk => by
    cases k with
    | zero =>
      refine ⟨[(a, b)], List.Sublist.cons_cons _ (List.nil_sublist _), rfl, fun r => ?_⟩
      fin_cases r
      simp
    | succ k' =>
      simp only [List.map_cons, boolSignFlips] at hk
      by_cases hbb' : b = b'
      · subst hbb'
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add] at hk
        rcases exists_alternating_sublist tail a' b (k' + 1) hk with ⟨sub, hsub, hlen, halt⟩
        exact ⟨sub, List.Sublist.cons _ hsub, hlen, halt⟩
      · have hne : (b != b') = true := by cases b <;> cases b' <;> simp_all
        have hb'eq : b' = !b := by cases b <;> cases b' <;> simp_all
        simp only [hne, ↓reduceIte] at hk
        have hk' : k' ≤ boolSignFlips (b' :: tail.map Prod.snd) := by omega
        rcases exists_alternating_sublist tail a' b' k' hk' with ⟨sub', hsub', hlen', halt'⟩
        refine ⟨(a, b) :: sub', List.Sublist.cons_cons _ hsub', by simp [hlen'], fun r => ?_⟩
        refine Fin.cases ?_ (fun r' => ?_) r
        · simp
        · have hstep := halt' r'
          rw [hb'eq] at hstep
          have hget : (((a, b) :: sub').get (Fin.cast (by simp [hlen']) r'.succ)) =
              sub'.get (Fin.cast hlen'.symm r') := by
            simp [List.get_eq_getElem]
          rw [hget, hstep]
          by_cases he : Even r'.val
          · have ho : ¬ Even (r'.val + 1) := by
              rw [Nat.even_add_one]
              exact not_not.mpr he
            simp [he, ho, Fin.val_succ]
          · have he' : Even (r'.val + 1) := by
              rw [Nat.even_add_one]
              exact he
            simp [he, he', Fin.val_succ, Bool.not_not]

private theorem exists_alternating_orderEmb {m k : ℕ}
    {L : List (Fin m × Bool)} (hLne : L ≠ [])
    (hpair : (L.map Prod.fst).Pairwise (· < ·))
    (hk : k ≤ boolSignFlips (L.map Prod.snd)) :
    ∃ (idx : Fin (k + 1) ↪o Fin m) (b₀ : Bool),
      ∀ r : Fin (k + 1), (idx r, if Even r.val then b₀ else !b₀) ∈ L := by
  obtain ⟨⟨i₀, b₀⟩, rest, hLeq⟩ := List.exists_cons_of_ne_nil hLne
  have hk' : k ≤ boolSignFlips (b₀ :: rest.map Prod.snd) := by
    have hcons : b₀ :: rest.map Prod.snd = L.map Prod.snd := by
      rw [hLeq]
      rfl
    rwa [hcons]
  rcases exists_alternating_sublist rest i₀ b₀ k hk' with ⟨sub, hsub, hlen, halt⟩
  rw [← hLeq] at hsub
  have hpair_sub : (sub.map Prod.fst).Pairwise (· < ·) :=
    hpair.sublist (hsub.map Prod.fst)
  let idxFn : Fin (k + 1) → Fin m := fun r => (sub.get (Fin.cast hlen.symm r)).fst
  have hidx_mono : StrictMono idxFn := by
    intro r₁ r₂ hlt
    have hpw := List.pairwise_iff_getElem.mp hpair_sub
    have h1 := hpw r₁.val r₂.val (by rw [List.length_map, hlen]; exact r₁.isLt)
      (by rw [List.length_map, hlen]; exact r₂.isLt) hlt
    simpa [idxFn, List.get_eq_getElem] using h1
  refine ⟨OrderEmbedding.ofStrictMono idxFn hidx_mono, b₀, fun r => ?_⟩
  have hmem : sub.get (Fin.cast hlen.symm r) ∈ L := hsub.subset (List.get_mem sub _)
  have hpair_eq : (idxFn r, if Even r.val then b₀ else !b₀) = sub.get (Fin.cast hlen.symm r) := by
    ext
    · rfl
    · exact (halt r).symm
  simpa [OrderEmbedding.coe_ofStrictMono, hpair_eq] using hmem

private def groupBoolRuns {α : Type*} : List (α × Bool) → List (List α × Bool)
  | [] => []
  | (a, b) :: rest =>
    match groupBoolRuns rest with
    | [] => [([a], b)]
    | (xs, b') :: tail =>
      if b = b' then (a :: xs, b') :: tail
      else ([a], b) :: (xs, b') :: tail

/-- Specification of `groupBoolRuns ((a, b) :: rest)` as maximal constant-boolean runs. -/
private structure BoolRunSpec {α : Type*} (a : α) (b : Bool) (rest : List (α × Bool)) : Prop where
  length_eq : (groupBoolRuns ((a, b) :: rest)).length =
    boolSignFlips (b :: rest.map Prod.snd) + 1
  nonempty_runs : ∀ p ∈ groupBoolRuns ((a, b) :: rest), p.fst ≠ []
  flatten_eq : ((groupBoolRuns ((a, b) :: rest)).map Prod.fst).flatten = a :: rest.map Prod.fst
  alt_sign : ∀ (t : ℕ) (ht : t < (groupBoolRuns ((a, b) :: rest)).length),
    ((groupBoolRuns ((a, b) :: rest))[t]'ht).snd = if Even t then b else !b
  mem_source : ∀ p ∈ groupBoolRuns ((a, b) :: rest), ∀ x ∈ p.fst, (x, p.snd) ∈ (a, b) :: rest

private theorem groupBoolRuns_spec {α : Type*} :
    ∀ (rest : List (α × Bool)) (a : α) (b : Bool), BoolRunSpec a b rest
  | [], a, b => by
    refine ⟨rfl, ?_, rfl, ?_, ?_⟩
    · simp [groupBoolRuns]
    · intro t ht
      have ht0 : t = 0 := by
        simp only [groupBoolRuns, List.length_singleton] at ht
        omega
      subst ht0
      simp [groupBoolRuns]
    · simp [groupBoolRuns]
  | (a', b') :: tail, a, b => by
    have ih := groupBoolRuns_spec tail a' b'
    have hGne : groupBoolRuns ((a', b') :: tail) ≠ [] := fun h => by
      simpa [h] using ih.length_eq
    obtain ⟨⟨xs, b''⟩, gtail, hGeq⟩ := List.exists_cons_of_ne_nil hGne
    have hb'' : b'' = b' := by
      have h0 := ih.alt_sign 0 (by rw [hGeq]; simp)
      simp only [hGeq, List.getElem_cons_zero, Even.zero, ↓reduceIte] at h0
      exact h0
    subst b''
    by_cases hbb' : b = b'
    · -- Same boolean as the next run: prepend `a` to the head run without changing the run count.
      subst b'
      have hstep : groupBoolRuns ((a, b) :: (a', b) :: tail) = (a :: xs, b) :: gtail := by
        rw [groupBoolRuns, hGeq]
        simp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep, List.map_cons, boolSignFlips]
        simpa [hGeq] using ih.length_eq
      · intro p hp
        rw [hstep] at hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · simp
        · exact ih.nonempty_runs p (hGeq ▸ List.mem_cons_of_mem _ hpt)
      · rw [hstep, List.map_cons, List.flatten_cons]
        simpa [hGeq] using ih.flatten_eq
      · intro t ht
        have hlt : t < (groupBoolRuns ((a', b) :: tail)).length := by
          simpa [hGeq, hstep] using ht
        have hsame : ((groupBoolRuns ((a, b) :: (a', b) :: tail))[t]'ht).snd =
            ((groupBoolRuns ((a', b) :: tail))[t]'hlt).snd := by
          cases t <;> simp [hstep, hGeq]
        rw [hsame, ih.alt_sign t hlt]
      · intro p hp x hx
        rw [hstep] at hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · rcases List.mem_cons.mp hx with rfl | hxs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _
              (ih.mem_source (xs, b) (hGeq ▸ List.mem_cons_self) x hxs)
        · exact List.mem_cons_of_mem _
            (ih.mem_source p (hGeq ▸ List.mem_cons_of_mem _ hpt) x hx)
    · -- Opposite boolean: open a new singleton run `([a], b)` and increment the flip count by `1`.
      have hneB : (b != b') = true := by cases b <;> cases b' <;> simp_all
      have hb'eq : b' = !b := by cases b <;> cases b' <;> simp_all
      have hstep : groupBoolRuns ((a, b) :: (a', b') :: tail) =
          ([a], b) :: (xs, b') :: gtail := by
        rw [groupBoolRuns, hGeq]
        simp [hbb']
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep, List.map_cons, boolSignFlips, ite_eq_left hneB]
        have hlen := ih.length_eq
        rw [hGeq] at hlen
        simp only [List.length_cons] at hlen ⊢
        omega
      · intro p hp
        rw [hstep] at hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · simp
        · exact ih.nonempty_runs p (hGeq ▸ hpt)
      · rw [hstep, List.map_cons, List.flatten_cons, List.singleton_append]
        simpa [hGeq] using ih.flatten_eq
      · intro t ht
        cases t with
        | zero => simp [hstep]
        | succ v' =>
          have hlt : v' < (groupBoolRuns ((a', b') :: tail)).length := by
            simpa [hstep, hGeq] using ht
          have hsame : ((groupBoolRuns ((a, b) :: (a', b') :: tail))[v' + 1]'ht).snd =
              ((groupBoolRuns ((a', b') :: tail))[v']'hlt).snd := by
            simp [hstep, hGeq]
          rw [hsame, ih.alt_sign v' hlt, hb'eq]
          by_cases he : Even v' <;> simp [he, Nat.even_add_one]
      · intro p hp x hx
        rw [hstep] at hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · rw [List.mem_singleton.mp hx]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.mem_source p (hGeq ▸ hpt) x hx)

section OrderedFieldExtraction

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem altSign_mul_pos {b₀ : Bool} {k : ℕ} {a : K} (ha : a ≠ 0)
    (hsgn : decide (0 < a) = if Even k then b₀ else !b₀) :
    0 < (if b₀ then (1 : K) else -1) * (-1 : K) ^ k * a := by
  have hpow : (-1 : K) ^ k = if Even k then 1 else -1 := by
    by_cases he : Even k
    · simp [he, he.neg_one_pow]
    · simp [he, (Nat.not_even_iff_odd.mp he).neg_one_pow]
  rw [hpow]
  by_cases he : Even k <;> cases b₀
  · simp only [he, ↓reduceIte, Bool.false_eq_true, neg_mul, one_mul, mul_one]
    have hle : a ≤ 0 := by simpa [he] using hsgn
    exact neg_pos.mpr (lt_of_le_of_ne hle ha)
  · simpa [he] using hsgn
  · simpa [he] using hsgn
  · simp only [he, ↓reduceIte, one_mul, mul_neg, neg_mul]
    have hle : a ≤ 0 := by simpa [he] using hsgn
    exact neg_pos.mpr (lt_of_le_of_ne hle ha)

private theorem exists_alternating_of_maxSignChanges {m k : ℕ} {y : Fin m → K}
    (hk : k ≤ maxSignChanges y) (hkpos : 1 ≤ k) :
    ∃ (idx : Fin (k + 1) ↪o Fin m) (ε₀ : K), (ε₀ = 1 ∨ ε₀ = -1) ∧
      ∀ r : Fin (k + 1), 0 ≤ ε₀ * (-1 : K) ^ r.val * y (idx r) := by
  have hm : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    have h0 : maxSignChanges y = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ => by simp [boolSignFlips])
    omega
  obtain ⟨s, _, hs⟩ : ∃ s ∈ (Finset.univ : Finset (Fin m → Bool)),
      k ≤ boolSignFlips (List.ofFn fun i => if y i = 0 then s i else decide (0 < y i)) := by
    by_contra hall
    push Not at hall
    have hlt : maxSignChanges y < k := by
      unfold maxSignChanges
      rw [Finset.sup_lt_iff (by omega : 0 < k)]
      exact hall
    omega
  let f : Fin m → Bool := fun i => if y i = 0 then s i else decide (0 < y i)
  let L : List (Fin m × Bool) := (List.finRange m).map fun i => (i, f i)
  have hLmap : L.map Prod.snd = List.ofFn f := by
    rw [List.map_map, List.ofFn_eq_map]
    rfl
  have hLne : L ≠ [] := by
    intro h
    have hv := congrArg List.length h
    simp only [L, List.length_map, List.length_finRange, List.length_nil] at hv
    omega
  have hpair_L : (L.map Prod.fst).Pairwise (· < ·) := by
    have hfst : L.map Prod.fst = List.finRange m := by simp [L, List.map_map, Function.comp_def]
    rw [hfst]
    exact List.pairwise_lt_finRange m
  rcases exists_alternating_orderEmb hLne hpair_L (hLmap.symm ▸ hs) with ⟨idx, b₀, hmem⟩
  refine ⟨idx, if b₀ then 1 else -1, by cases b₀ <;> simp, fun r => ?_⟩
  rcases List.mem_map.mp (hmem r) with ⟨j, _, hj⟩
  have hj1 : j = idx r := congrArg Prod.fst hj
  have hsign : f (idx r) = if Even r.val then b₀ else !b₀ := by
    rw [← hj1]
    exact congrArg Prod.snd hj
  by_cases hy0 : y (idx r) = 0
  · simp [hy0]
  · simp only [f, hy0, ↓reduceIte] at hsign
    exact le_of_lt (altSign_mul_pos hy0 hsign)

private theorem exists_strict_alternating_of_strictSignChanges {m k : ℕ} {y : Fin m → K}
    (hk : k ≤ strictSignChanges y) (hkpos : 1 ≤ k) :
    ∃ (idx : Fin (k + 1) ↪o Fin m) (ε₀ : K), (ε₀ = 1 ∨ ε₀ = -1) ∧
      ∀ r : Fin (k + 1), 0 < ε₀ * (-1 : K) ^ r.val * y (idx r) := by
  let nz : List (Fin m) := (List.finRange m).filter fun i => decide (y i ≠ 0)
  let L : List (Fin m × Bool) := nz.map fun i => (i, decide (0 < y i))
  have hLmap : L.map Prod.snd =
      ((List.ofFn y).filter fun a => decide (a ≠ 0)).map (fun a => decide (0 < a)) := by
    rw [List.ofFn_eq_map, List.filter_map, List.map_map, List.map_map]
    rfl
  have hLne : L ≠ [] := by
    intro h
    have h0 : strictSignChanges y = 0 := by
      unfold strictSignChanges
      rw [← hLmap, h, List.map_nil, boolSignFlips]
    omega
  have hpair_L : (L.map Prod.fst).Pairwise (· < ·) := by
    have hfst : L.map Prod.fst = nz := by simp [L, List.map_map, Function.comp_def]
    rw [hfst]
    exact (List.pairwise_lt_finRange m).sublist List.filter_sublist
  have hkL : k ≤ boolSignFlips (L.map Prod.snd) := by
    rw [hLmap]
    exact hk
  rcases exists_alternating_orderEmb hLne hpair_L hkL with ⟨idx, b₀, hmem⟩
  refine ⟨idx, if b₀ then 1 else -1, by cases b₀ <;> simp, fun r => ?_⟩
  rcases List.mem_map.mp (hmem r) with ⟨j, hjnz, hj⟩
  have hj1 : j = idx r := congrArg Prod.fst hj
  have hy0 : y (idx r) ≠ 0 := by
    rw [← hj1]
    simpa using (List.mem_filter.mp hjnz).right
  have hsign : decide (0 < y (idx r)) = if Even r.val then b₀ else !b₀ := by
    rw [← hj1]
    exact congrArg Prod.snd hj
  exact altSign_mul_pos hy0 hsign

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
    Disjoint (D.blocks t₁) (D.blocks t₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact lt_irrefl j (D.ordered t₁ t₂ h1 j hj₁ j hj₂)
  · exact lt_irrefl j (D.ordered t₂ t₁ h2 j hj₂ j hj₁)

private theorem exists_signBlockDecomp_of_ne_zero {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    Nonempty (SignBlockDecomp x) := by
  set s := strictSignChanges x
  let nz : List (Fin n) := (List.finRange n).filter fun j => decide (x j ≠ 0)
  let L : List (Fin n × Bool) := nz.map fun j => (j, decide (0 < x j))
  have hLne : L ≠ [] := by
    intro h
    apply hx
    funext j
    by_contra hj
    have hmem : j ∈ nz := List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩
    have : (j, decide (0 < x j)) ∈ L := List.mem_map.mpr ⟨j, hmem, rfl⟩
    rw [h] at this
    exact List.not_mem_nil this
  obtain ⟨⟨j₀, b₀⟩, rest, hLeq⟩ := List.exists_cons_of_ne_nil hLne
  have hspec := groupBoolRuns_spec rest j₀ b₀
  have hs_eq : boolSignFlips (b₀ :: rest.map Prod.snd) = s := by
    have hcons : b₀ :: rest.map Prod.snd = L.map Prod.snd := by
      rw [hLeq]
      rfl
    rw [hcons]
    unfold s strictSignChanges
    rw [List.ofFn_eq_map, List.filter_map, List.map_map, List.map_map]
    rfl
  have hGlen : (groupBoolRuns L).length = s + 1 := by
    have hlen := hspec.length_eq
    rw [← hLeq] at hlen
    omega
  let B : Fin (s + 1) → Finset (Fin n) :=
    fun t => ((groupBoolRuns L)[t.val]'(by omega)).fst.toFinset
  let δ₀ : K := if b₀ then 1 else -1
  have hflat_nz : ((groupBoolRuns L).map Prod.fst).flatten = nz := by
    have hflat := hspec.flatten_eq
    rw [← hLeq] at hflat
    rw [hflat]
    have h1 : j₀ :: rest.map Prod.fst = L.map Prod.fst := by
      rw [hLeq]
      rfl
    rw [h1]
    simp [L, List.map_map, Function.comp_def]
  have hpair_flat : (((groupBoolRuns L).map Prod.fst).flatten).Pairwise (· < ·) := by
    rw [hflat_nz]
    exact (List.pairwise_lt_finRange n).sublist List.filter_sublist
  refine ⟨⟨B, δ₀, by cases b₀ <;> simp [δ₀], ?_, ?_, ?_, ?_⟩⟩
  · intro t₁ t₂ ht₁₂ j₁ hj₁ j₂ hj₂
    have hpw := (List.pairwise_flatten.mp hpair_flat).right
    have hpw_get := List.pairwise_iff_getElem.mp hpw
    have h1 := hpw_get t₁.val t₂.val (by rw [List.length_map, hGlen]; exact t₁.isLt)
      (by rw [List.length_map, hGlen]; exact t₂.isLt) ht₁₂
    have hj₁' : j₁ ∈ ((groupBoolRuns L)[t₁.val]'(by omega)).fst := List.mem_toFinset.mp hj₁
    have hj₂' : j₂ ∈ ((groupBoolRuns L)[t₂.val]'(by omega)).fst := List.mem_toFinset.mp hj₂
    exact h1 j₁ (by simpa using hj₁') j₂ (by simpa using hj₂')
  · intro j hj
    have hjnz : j ∈ nz := List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩
    have hmemFlat : j ∈ ((groupBoolRuns L).map Prod.fst).flatten := hflat_nz.symm ▸ hjnz
    rcases List.mem_flatten.mp hmemFlat with ⟨xs, hxs, hjxs⟩
    rcases List.mem_map.mp hxs with ⟨p, hp, rfl⟩
    rcases List.mem_iff_getElem.mp hp with ⟨t', ht', rfl⟩
    exact ⟨⟨t', by omega⟩, List.mem_toFinset.mpr hjxs⟩
  · intro t
    have hne := hspec.nonempty_runs
    rw [← hLeq] at hne
    have hne_list := hne _ (List.getElem_mem (l := groupBoolRuns L) (n := t.val)
      (by have := t.isLt; omega))
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne_list
    exact ⟨j, List.mem_toFinset.mpr hj⟩
  · intro t j hj
    have hj' : j ∈ ((groupBoolRuns L)[t.val]'(by omega)).fst := List.mem_toFinset.mp hj
    have hmem := hspec.mem_source
    rw [← hLeq] at hmem
    have hpair_mem := hmem _ (List.getElem_mem (l := groupBoolRuns L) (n := t.val)
      (by have := t.isLt; omega)) j hj'
    rcases List.mem_map.mp hpair_mem with ⟨j', hj'nz, hj'eq⟩
    have hjEq : j' = j := congrArg Prod.fst hj'eq
    subst j'
    have hjne : x j ≠ 0 := by
      have := (List.mem_filter.mp hj'nz).right
      simpa using this
    have hsgn_eq : decide (0 < x j) =
        ((groupBoolRuns L)[t.val]'(by omega)).snd := congrArg Prod.snd hj'eq
    have halt := hspec.alt_sign
    rw [← hLeq] at halt
    rw [halt t.val (by omega)] at hsgn_eq
    refine ⟨hjne, ?_⟩
    have hpos : 0 < (δ₀ * (-1 : K) ^ t.val) * x j := altSign_mul_pos hjne hsgn_eq
    have hu : δ₀ * (-1 : K) ^ t.val = 1 ∨ δ₀ * (-1 : K) ^ t.val = -1 := by
      rcases neg_one_pow_eq_or K t.val with h | h <;> cases b₀ <;> simp [δ₀, h]
    rcases hu with hu | hu
    · rw [hu, one_mul] at hpos ⊢
      exact (abs_of_pos hpos).symm
    · rw [hu] at hpos ⊢
      have hneg : x j < 0 := by linarith
      rw [abs_of_neg hneg]
      ring

end OrderedFieldExtraction

end AlternatingAndBlocks

/-! ### 3. Strong variation-diminishing theorem for totally positive matrices -/

section StrongVariationDiminishing

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every maximal minor of the sign-block column matrix `Xmat j t = if j ∈ D.blocks t then |x j|
else 0` is nonnegative (diagonal when `S` selects one index per block, and `0` otherwise). -/
private theorem orderedMinor_signBlockMatrix_nonneg {n : ℕ} {x : Fin n → K}
    (D : SignBlockDecomp x) (S : Finset (Fin n))
    (hS : S.card = (Finset.univ : Finset (Fin (strictSignChanges x + 1))).card) :
    0 ≤ orderedMinor
      (Matrix.of fun j t => if j ∈ D.blocks t then |x j| else 0) S Finset.univ hS := by
  set s := strictSignChanges x
  let Xmat : Matrix (Fin n) (Fin (s + 1)) K :=
    Matrix.of fun j t => if j ∈ D.blocks t then |x j| else 0
  have hScard : S.card = s + 1 := by simpa [Fintype.card_fin] using hS
  let eS : Fin (s + 1) ↪o Fin n := S.orderEmbOfFin hScard
  have hEq : orderedMinor Xmat S Finset.univ hS = (Xmat.submatrix eS id).det :=
    orderedMinor_eq_det_of_strictMono Xmat S Finset.univ hS hScard
      (fun a => Finset.orderEmbOfFin_mem S hScard a) eS.strictMono
      (fun _ => Finset.mem_univ _) strictMono_id
  rw [hEq]
  by_cases hall : ∀ t : Fin (s + 1), eS t ∈ D.blocks t
  · have hdiag : Xmat.submatrix eS id = Matrix.diagonal fun t => |x (eS t)| := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [Xmat, hall a]
      · have hnot : eS a ∉ D.blocks b := Finset.disjoint_left.mp (D.disjoint hab) (hall a)
        simp [Xmat, hnot, hab]
    rw [hdiag, Matrix.det_diagonal]
    exact Finset.prod_nonneg fun t _ => abs_nonneg _
  · push Not at hall
    have hzero : (Xmat.submatrix eS id).det = 0 := by
      by_cases hcov : ∀ a : Fin (s + 1), ∃ t : Fin (s + 1), eS a ∈ D.blocks t
      · choose φ hφ using hcov
        have hφ_mono : Monotone φ := by
          intro a₁ a₂ hle
          by_contra hgt
          push Not at hgt
          have hlt_e := D.ordered (φ a₂) (φ a₁) hgt (eS a₂) (hφ a₂) (eS a₁) (hφ a₁)
          exact not_lt_of_ge (eS.monotone hle) hlt_e
        have hnot_inj : ¬ Function.Injective φ := by
          intro hinj
          have hstrict : StrictMono φ := hφ_mono.strictMono_of_injective hinj
          have hφid : φ = id :=
            (Finset.orderEmbOfFin_unique (Fintype.card_fin (s + 1))
              (fun a => Finset.mem_univ (φ a)) hstrict).trans
              (Finset.orderEmbOfFin_unique (Fintype.card_fin (s + 1))
                (fun a => Finset.mem_univ a) strictMono_id).symm
          rcases hall with ⟨t, ht⟩
          exact ht (by simpa [hφid] using hφ t)
        have hnot_surj : ¬ Function.Surjective φ := fun hsurj =>
          hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
        unfold Function.Surjective at hnot_surj
        push Not at hnot_surj
        rcases hnot_surj with ⟨t₀, ht₀⟩
        rw [Matrix.det_eq_zero_of_column_eq_zero t₀]
        intro a
        have hnot : eS a ∉ D.blocks t₀ := Finset.disjoint_left.mp (D.disjoint (ht₀ a)) (hφ a)
        simp [Xmat, hnot]
      · push Not at hcov
        rcases hcov with ⟨a, ha⟩
        rw [Matrix.det_eq_zero_of_row_eq_zero a]
        intro t
        simp [Xmat, ha t]
    rw [hzero]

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
  -- Factor `x = Xmat *ᵥ v` with `Xmat` grouping columns by sign block and `v` alternating in sign.
  let Xmat : Matrix (Fin n) (Fin (s + 1)) K :=
    Matrix.of fun j t => if j ∈ D.blocks t then |x j| else 0
  let v : Fin (s + 1) → K := fun t => D.sign₀ * (-1 : K) ^ t.val
  have hXv : Xmat *ᵥ v = x := by
    funext j
    rw [Matrix.mulVec, dotProduct]
    by_cases hj : x j = 0
    · refine (Finset.sum_eq_zero fun t _ => ?_).trans hj.symm
      by_cases hm : j ∈ D.blocks t
      · exact absurd hj (D.entry_eq t j hm).left
      · simp [Xmat, hm]
    · rcases D.covers j hj with ⟨t₀, ht₀⟩
      rw [Finset.sum_eq_single t₀]
      · simp only [Xmat, Matrix.of_apply, ht₀, ↓reduceIte, v]
        rw [mul_comm, ← (D.entry_eq t₀ j ht₀).right]
      · intro t _ hne
        have hnot : j ∉ D.blocks t := Finset.disjoint_left.mp (D.disjoint hne.symm) ht₀
        simp [Xmat, hnot]
      · intro h
        exact absurd (Finset.mem_univ t₀) h
  let W : Matrix (Fin (s + 2)) (Fin (s + 1)) K := A.submatrix idx id * Xmat
  have hWv : W *ᵥ v = (A *ᵥ x) ∘ idx := by
    funext r
    have h1 : (W *ᵥ v) r = ((A.submatrix idx id) *ᵥ (Xmat *ᵥ v)) r := by
      simp [W, Matrix.mulVec_mulVec]
    rw [h1, hXv]
    simp [Matrix.mulVec, dotProduct]
  -- Every `(s + 1) × (s + 1)` minor of `W` is strictly positive by Cauchy–Binet.
  have hWminor_pos : ∀ r : Fin (s + 2), 0 < (W.submatrix r.succAbove id).det := by
    intro r
    let I_r : Finset (Fin m) := Finset.univ.image (idx ∘ r.succAbove)
    have hIr_mono : StrictMono (idx ∘ r.succAbove) :=
      fun _ _ h => idx.strictMono (Fin.strictMono_succAbove r h)
    have hIr_card : I_r.card = s + 1 := by
      rw [Finset.card_image_of_injective _ hIr_mono.injective, Finset.card_univ, Fintype.card_fin]
    have hminor_eq : (W.submatrix r.succAbove id).det =
        orderedMinor (A * Xmat) I_r Finset.univ (by simp [hIr_card]) := by
      symm
      refine orderedMinor_eq_det_of_strictMono (A * Xmat) I_r Finset.univ _ hIr_card
        (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)) hIr_mono
        (fun _ => Finset.mem_univ _) strictMono_id |>.trans ?_
      apply congrArg Matrix.det
      ext a b
      simp [W, Matrix.mul_apply]
    rw [hminor_eq]
    -- Pick a transversal `S₀` with one index `j0 t ∈ D.blocks t` per sign block.
    let j0 : Fin (s + 1) → Fin n := fun t => (D.nonempty t).choose
    have hj0 : ∀ t, j0 t ∈ D.blocks t := fun t => (D.nonempty t).choose_spec
    have hj0_mono : StrictMono j0 := fun t₁ t₂ h => D.ordered t₁ t₂ h _ (hj0 t₁) _ (hj0 t₂)
    let S₀ : Finset (Fin n) := Finset.univ.image j0
    have hS0_card : S₀.card = s + 1 := by
      rw [Finset.card_image_of_injective _ hj0_mono.injective, Finset.card_univ, Fintype.card_fin]
    have hS0_pos :
        0 < orderedMinor A I_r S₀ (hIr_card.trans hS0_card.symm) *
          orderedMinor Xmat S₀ Finset.univ ((hIr_card.trans hS0_card.symm).symm.trans
            (by simp [hIr_card])) := by
      refine mul_pos (hminors I_r S₀ _ hIr_card) ?_
      have hEq : orderedMinor Xmat S₀ Finset.univ
          ((hIr_card.trans hS0_card.symm).symm.trans (by simp [hIr_card])) =
          (Xmat.submatrix j0 id).det :=
        orderedMinor_eq_det_of_strictMono Xmat S₀ Finset.univ _ hS0_card
          (fun a => Finset.mem_image_of_mem j0 (Finset.mem_univ a)) hj0_mono
          (fun _ => Finset.mem_univ _) strictMono_id
      have hdiag : Xmat.submatrix j0 id = Matrix.diagonal fun t => |x (j0 t)| := by
        ext a b
        by_cases hab : a = b
        · subst hab
          simp [Xmat, hj0 a]
        · have hnot : j0 a ∉ D.blocks b := Finset.disjoint_left.mp (D.disjoint hab) (hj0 a)
          simp [Xmat, hnot, hab]
      rw [hEq, hdiag, Matrix.det_diagonal]
      exact Finset.prod_pos fun t _ => abs_pos.mpr (D.entry_eq t (j0 t) (hj0 t)).left
    have hsum_ge := single_le_orderedMinor_mul A Xmat I_r Finset.univ (by simp [hIr_card])
      S₀ (hIr_card.trans hS0_card.symm)
      (fun S hIS => mul_nonneg (le_of_lt (hminors I_r S hIS hIr_card))
        (orderedMinor_signBlockMatrix_nonneg D S _))
    exact lt_of_lt_of_le hS0_pos hsum_ge
  -- Border `W` with `(A *ᵥ x) ∘ idx`: singularity of `N` forces `(A *ᵥ x) ∘ idx = 0`.
  let N : Matrix (Fin (s + 2)) (Fin (s + 2)) K :=
    Matrix.of fun r c => Fin.cases ((A *ᵥ x) (idx r)) (fun t => W r t) c
  have hNdet : N.det = 0 := by
    let u : Fin (s + 2) → K := Fin.cons (-1 : K) v
    have hu_ne : u ≠ 0 := by
      intro h0
      have hv := congrFun h0 0
      simp [u] at hv
    have hNu : N *ᵥ u = 0 := by
      funext r
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      have hrow : ∑ t : Fin (s + 1), N r t.succ * u t.succ = (W *ᵥ v) r := rfl
      rw [hrow, hWv]
      simp [N, u]
    by_contra hdet
    have hinj := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det N).mpr (isUnit_iff_ne_zero.mpr hdet))
    exact hu_ne (hinj (by rw [hNu, Matrix.mulVec_zero]))
  have hexp := Matrix.det_succ_column N 0
  rw [hNdet] at hexp
  have hsum0 : ∑ r : Fin (s + 2),
      (ε₀ * (-1 : K) ^ r.val * (A *ᵥ x) (idx r)) * (W.submatrix r.succAbove id).det = 0 := by
    have hεmul := congrArg (fun z => ε₀ * z) hexp.symm
    rw [mul_zero, Finset.mul_sum] at hεmul
    rw [← hεmul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsub : N.submatrix r.succAbove (0 : Fin (s + 2)).succAbove =
        W.submatrix r.succAbove id := by
      ext a b
      simp [N, Fin.succAbove_zero]
    simp only [hsub, Fin.val_zero, add_zero, N, Matrix.of_apply, Fin.cases_zero]
    ring
  have hall_zero : ∀ r : Fin (s + 2), (A *ᵥ x) (idx r) = 0 := by
    have hterm0 : ∀ r ∈ (Finset.univ : Finset (Fin (s + 2))),
        (ε₀ * (-1 : K) ^ r.val * (A *ᵥ x) (idx r)) * (W.submatrix r.succAbove id).det = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        mul_nonneg (hysign r) (le_of_lt (hWminor_pos r))).mp hsum0
    intro r
    rcases mul_eq_zero.mp (hterm0 r (Finset.mem_univ r)) with h1 | h2
    · have hunit : ε₀ * (-1 : K) ^ r.val ≠ 0 := by
        refine mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))
        rcases hε₀ with rfl | rfl <;> norm_num
      exact (mul_eq_zero.mp h1).resolve_left hunit
    · exact absurd h2 (ne_of_gt (hWminor_pos r))
  -- Contradiction: `W` with its last row removed is nonsingular yet annihilates `v ≠ 0`.
  have hWlast : (W.submatrix (Fin.last (s + 1)).succAbove id) *ᵥ v = 0 := by
    funext q
    change (W *ᵥ v) ((Fin.last (s + 1)).succAbove q) = 0
    rw [hWv]
    exact hall_zero _
  have hv_ne : v ≠ 0 := by
    intro h0
    have hv := congrFun h0 0
    simp only [v, Fin.val_zero, pow_zero, mul_one, Pi.zero_apply] at hv
    rcases D.sign₀_eq with h1 | h1 <;> rw [h1] at hv <;> norm_num at hv
  have hinj := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (ne_of_gt (hWminor_pos (Fin.last (s + 1))))))
  exact hv_ne (hinj (by rw [hWlast, Matrix.mulVec_zero]))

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
  have hli_full : LinearIndependent K (A.submatrix r c).row :=
    Matrix.linearIndependent_row_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdet))
  let r₀ : Fin q → Fin m := r ∘ Fin.castLE hq
  let B : Matrix (Fin q) (Fin A.rank) K := A.submatrix r₀ c
  have hBrank : B.rank = q := by
    have hli : LinearIndependent K B.row :=
      hli_full.comp (Fin.castLE hq) (Fin.castLE_injective hq)
    simpa only [Fintype.card_fin] using hli.rank_matrix
  obtain ⟨r₁, c₁, hr₁, hc₁, hBdet⟩ := Matrix.exists_submatrix_det_ne_zero B
  let e : Fin B.rank ≃ Fin q := finCongr hBrank
  let f : Fin q → Fin m := r₀ ∘ r₁ ∘ e.symm
  let g : Fin q → Fin n := c ∘ c₁ ∘ e.symm
  have hf : Function.Injective f :=
    (hr.comp (Fin.castLE_injective hq)).comp (hr₁.comp e.symm.injective)
  have hg : Function.Injective g := hc.comp (hc₁.comp e.symm.injective)
  have hord : ∀ {d : ℕ} (u : Fin q → Fin d) (hu : Function.Injective u),
      ∃ (S : Finset (Fin d)) (hS : S.card = q) (π : Equiv.Perm (Fin q)),
        ∀ a, S.orderEmbOfFin hS (π a) = u a := fun {d} u hu => by
    let S : Finset (Fin d) := Finset.univ.image u
    have hS : S.card = q := by simpa using Finset.card_image_of_injective Finset.univ hu
    let eS : Fin q ≃ S :=
      Equiv.ofBijective (fun a => ⟨u a, Finset.mem_image_of_mem u (Finset.mem_univ a)⟩)
        ⟨fun _ _ h => hu (congrArg Subtype.val h), fun ⟨_, hx⟩ => by
          rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
          exact ⟨a, rfl⟩⟩
    exact ⟨S, hS, eS.trans (S.orderIsoOfFin hS).symm.toEquiv, fun a =>
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply (eS a))⟩
  rcases hord f hf with ⟨I, hI, σ, hσ⟩
  rcases hord g hg with ⟨J, hJ, τ, hτ⟩
  refine ⟨I, J, hI.trans hJ.symm, hI, ?_⟩
  have hfg_det : (A.submatrix f g).det ≠ 0 := by
    have hsub : A.submatrix f g = (B.submatrix r₁ c₁).submatrix e.symm e.symm := rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hBdet
  rw [orderedMinor_eq_det_of_strictMono A I J (hI.trans hJ.symm) hI
    (fun a => Finset.orderEmbOfFin_mem I hI a) (I.orderEmbOfFin hI).strictMono
    (fun b => Finset.orderEmbOfFin_mem J hJ b) (J.orderEmbOfFin hJ).strictMono]
  intro hzero
  apply hfg_det
  have hsub : A.submatrix f g =
      ((A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).submatrix σ id).submatrix id τ := by
    ext a b
    simp only [Matrix.submatrix_apply, id_eq, hσ, hτ]
  rw [hsub, Matrix.det_permute', Matrix.det_permute, hzero, mul_zero, mul_zero]

section OrderedFieldPerturbation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem abs_sum_mul_le {p : ℕ} {u v : Fin p → K} {Cu Cv : K} (hCu : 0 ≤ Cu)
    (hu : ∀ a, |u a| ≤ Cu) (hv : ∀ a, |v a| ≤ Cv) :
    |∑ a : Fin p, u a * v a| ≤ (p : K) * (Cu * Cv) := by
  calc
    |∑ a : Fin p, u a * v a| ≤ ∑ a : Fin p, |u a * v a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin p, (Cu * Cv) := Finset.sum_le_sum fun a _ => by
        rw [abs_mul]
        exact mul_le_mul (hu a) (hv a) (abs_nonneg _) hCu
    _ = (p : K) * (Cu * Cv) := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem exists_lipschitz_mat_mul {d : ℕ} {F G : K → Matrix (Fin d) (Fin d) K}
    (hF : ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j, |(F t - 1) i j| ≤ C * t)
    (hG : ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j, |(G t - 1) i j| ≤ C * t) :
    ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j, |(F t * G t - 1) i j| ≤ C * t := by
  rcases hF with ⟨C₁, hC₁, hF'⟩
  rcases hG with ⟨C₂, hC₂, hG'⟩
  refine ⟨C₁ + C₂ + (d : K) * (C₁ * C₂), by positivity, fun t ht0 ht1 i j => ?_⟩
  have hdec : F t * G t - 1 = (F t - 1) * (G t - 1) + (F t - 1) + (G t - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hdec]
  have h1 : |((F t - 1) * (G t - 1)) i j| ≤ (d : K) * (C₁ * C₂) * t := by
    rw [Matrix.mul_apply]
    calc
      |∑ x : Fin d, (F t - 1) i x * (G t - 1) x j|
          ≤ (d : K) * ((C₁ * t) * (C₂ * t)) :=
        abs_sum_mul_le (mul_nonneg hC₁ ht0) (fun x => hF' t ht0 ht1 i x)
          (fun x => hG' t ht0 ht1 x j)
      _ = (d : K) * (C₁ * C₂) * (t * t) := by ring
      _ ≤ (d : K) * (C₁ * C₂) * (1 * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht1 ht0) (by positivity)
      _ = (d : K) * (C₁ * C₂) * t := by ring
  have h2 := hF' t ht0 ht1 i j
  have h3 := hG' t ht0 ht1 i j
  calc
    |((F t - 1) * (G t - 1) + (F t - 1) + (G t - 1)) i j|
        ≤ |((F t - 1) * (G t - 1)) i j + (F t - 1) i j| + |(G t - 1) i j| := abs_add_le _ _
    _ ≤ (|((F t - 1) * (G t - 1)) i j| + |(F t - 1) i j|) + |(G t - 1) i j| :=
        add_le_add_left (abs_add_le _ _) _
    _ ≤ ((d : K) * (C₁ * C₂) * t + C₁ * t) + C₂ * t := by linarith
    _ = (C₁ + C₂ + (d : K) * (C₁ * C₂)) * t := by ring

private theorem exists_lipschitz_list_prod {d : ℕ} (L : List (K → Matrix (Fin d) (Fin d) K))
    (hL : ∀ F ∈ L, ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j, |(F t - 1) i j| ≤ C * t) :
    ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j,
      |((L.map fun F => F t).prod - 1) i j| ≤ C * t := by
  induction L with
  | nil =>
    refine ⟨0, le_rfl, fun t _ _ i j => ?_⟩
    simp
  | cons F rest ih =>
    have hF := hL F List.mem_cons_self
    have hR := ih fun G hG => hL G (List.mem_cons_of_mem F hG)
    simpa [List.map_cons, List.prod_cons] using exists_lipschitz_mat_mul hF hR

private theorem exists_lipschitz_lwConst (d : ℕ) :
    ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j,
      |((lwConst d t).toMatrix - 1) i j| ≤ C * t := by
  have hlowShear : ∀ idx : Fin (d - 1),
      ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j,
        |(lowerJacobiShear idx t - 1) i j| ≤ C * t := by
    intro idx
    refine ⟨1, zero_le_one, fun t ht0 _ i j => ?_⟩
    simp only [lowerJacobiShear, Matrix.transvection, add_sub_cancel_left, Matrix.single_apply,
      one_mul]
    split_ifs
    · rw [abs_of_nonneg ht0]
    · simp [ht0]
  let FL : List (K → Matrix (Fin d) (Fin d) K) :=
    (List.finRange d).map fun s t =>
      ((List.finRange (d - 1 - s.val)).map fun k =>
        lowerJacobiShear (n := d) ⟨d - 2 - k.val, by omega⟩ t).prod
  have hL : ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j,
      |((((List.finRange d).map fun s =>
        ((List.finRange (d - 1 - s.val)).map fun k =>
          lowerJacobiShear (n := d) ⟨d - 2 - k.val, by omega⟩
            t).prod).prod) - 1) i j| ≤ C * t := by
    have hFL := exists_lipschitz_list_prod FL fun F hF => by
      rcases List.mem_map.mp hF with ⟨s, _, rfl⟩
      let GList : List (K → Matrix (Fin d) (Fin d) K) :=
        (List.finRange (d - 1 - s.val)).map fun k t =>
          lowerJacobiShear (n := d) ⟨d - 2 - k.val, by omega⟩ t
      have hGL := exists_lipschitz_list_prod GList fun G hG => by
        rcases List.mem_map.mp hG with ⟨k, _, rfl⟩
        exact hlowShear _
      simpa [GList, List.map_map, Function.comp_def] using hGL
    simpa [FL, List.map_map, Function.comp_def] using hFL
  have hU : ∃ C : K, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ i j,
      |((((List.finRange d).reverse.map fun s =>
        ((List.finRange (d - 1 - s.val)).reverse.map fun k =>
          upperJacobiShear (n := d) ⟨d - 2 - k.val, by omega⟩
            t).prod).prod) - 1) i j| ≤ C * t := by
    rcases hL with ⟨C, hC, hbd⟩
    refine ⟨C, hC, fun t ht0 ht1 i j => ?_⟩
    rw [upperJacobiProd_eq_transpose (fun _ _ => t)]
    simpa [Matrix.transpose_apply, Matrix.one_apply, eq_comm] using hbd t ht0 ht1 j i
  rcases exists_lipschitz_mat_mul hL hU with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun t ht0 ht1 i j => ?_⟩
  have hdiag : Matrix.diagonal (lwConst d t).diag = (1 : Matrix (Fin d) (Fin d) K) := by
    simp [lwConst]
  have heq : (lwConst d t).toMatrix =
      (((List.finRange d).map fun s =>
        ((List.finRange (d - 1 - s.val)).map fun k =>
          lowerJacobiShear ⟨d - 2 - k.val, by omega⟩ t).prod).prod) *
      (((List.finRange d).reverse.map fun s =>
        ((List.finRange (d - 1 - s.val)).reverse.map fun k =>
          upperJacobiShear ⟨d - 2 - k.val, by omega⟩ t).prod).prod) := by
    unfold LoewnerWhitneyData.toMatrix
    rw [hdiag, Matrix.mul_one]
    rfl
  rw [heq]
  exact hbd t ht0 ht1 i j

/-- Uniform Lipschitz bound on the bilateral Loewner–Whitney perturbation `((lwConst m t) * A *
(lwConst n t)) *ᵥ x` near `t = 0`. -/
private theorem exists_lipschitz_bilateral_lwConst_mulVec {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (x : Fin n → K) :
    ∃ C : K, 0 ≤ C ∧ ∀ t : K, 0 ≤ t → t ≤ 1 → ∀ i : Fin m,
      |(((lwConst m t).toMatrix * A * (lwConst n t).toMatrix) *ᵥ x) i - (A *ᵥ x) i| ≤ C * t := by
  rcases exists_lipschitz_lwConst (K := K) m with ⟨Cm, hCm, hMm⟩
  rcases exists_lipschitz_lwConst (K := K) n with ⟨Cn, hCn, hMn⟩
  let M_A : K := ∑ i : Fin m, ∑ j : Fin n, |A i j|
  let M_x : K := ∑ j : Fin n, |x j|
  have hMA_nn : 0 ≤ M_A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMx_nn : 0 ≤ M_x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA_le : ∀ i j, |A i j| ≤ M_A := fun i j =>
    le_trans (Finset.single_le_sum (fun b _ => abs_nonneg (A i b)) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun a : Fin m => ∑ b : Fin n, |A a b|)
        (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hx_le : ∀ j, |x j| ≤ M_x := fun j =>
    Finset.single_le_sum (fun b _ => abs_nonneg (x b)) (Finset.mem_univ j)
  let C_all : K :=
    ((m : K) * (n : K) * (n : K) * Cm * M_A * Cn +
      (m : K) * (n : K) * Cm * M_A + (n : K) * (n : K) * M_A * Cn) * M_x
  refine ⟨C_all, by positivity, fun t ht0 ht1 i => ?_⟩
  let Em := (lwConst m t).toMatrix - 1
  let En := (lwConst n t).toMatrix - 1
  have hdecomp :
      (lwConst m t).toMatrix * A * (lwConst n t).toMatrix - A =
      Em * A * En + Em * A + A * En := by
    simp only [Em, En, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hentry : ∀ j : Fin n,
      |((lwConst m t).toMatrix * A * (lwConst n t).toMatrix - A) i j| ≤
      ((m : K) * (n : K) * Cm * M_A * Cn + (m : K) * Cm * M_A + (n : K) * M_A * Cn) * t := by
    intro j
    rw [hdecomp]
    have hEA : ∀ b : Fin n, |(Em * A) i b| ≤ (m : K) * (Cm * t * M_A) := fun b => by
      rw [Matrix.mul_apply]
      exact abs_sum_mul_le (mul_nonneg hCm ht0) (fun a => hMm t ht0 ht1 i a) (fun a => hA_le a b)
    have hb1 : |(Em * A * En) i j| ≤ (m : K) * (n : K) * Cm * M_A * Cn * t := by
      rw [Matrix.mul_apply]
      calc
        |∑ b : Fin n, (Em * A) i b * En b j|
            ≤ (n : K) * (((m : K) * (Cm * t * M_A)) * (Cn * t)) :=
          abs_sum_mul_le (by positivity) hEA (fun b => hMn t ht0 ht1 b j)
        _ = (m : K) * (n : K) * Cm * M_A * Cn * (t * t) := by ring
        _ ≤ (m : K) * (n : K) * Cm * M_A * Cn * (1 * t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht1 ht0) (by positivity)
        _ = (m : K) * (n : K) * Cm * M_A * Cn * t := by ring
    have hb2 : |(Em * A) i j| ≤ (m : K) * Cm * M_A * t := by
      calc |(Em * A) i j| ≤ (m : K) * (Cm * t * M_A) := hEA j
        _ = (m : K) * Cm * M_A * t := by ring
    have hb3 : |(A * En) i j| ≤ (n : K) * M_A * Cn * t := by
      rw [Matrix.mul_apply]
      calc |∑ b : Fin n, A i b * En b j| ≤ (n : K) * (M_A * (Cn * t)) :=
            abs_sum_mul_le hMA_nn (fun b => hA_le i b) (fun b => hMn t ht0 ht1 b j)
        _ = (n : K) * M_A * Cn * t := by ring
    calc
      |(Em * A * En + Em * A + A * En) i j|
          ≤ |(Em * A * En) i j + (Em * A) i j| + |(A * En) i j| := abs_add_le _ _
      _ ≤ (|(Em * A * En) i j| + |(Em * A) i j|) + |(A * En) i j| :=
          add_le_add_left (abs_add_le _ _) _
      _ ≤ ((m : K) * (n : K) * Cm * M_A * Cn * t + (m : K) * Cm * M_A * t) +
            (n : K) * M_A * Cn * t := by linarith
      _ = ((m : K) * (n : K) * Cm * M_A * Cn + (m : K) * Cm * M_A +
            (n : K) * M_A * Cn) * t := by ring
  have hvec : (((lwConst m t).toMatrix * A * (lwConst n t).toMatrix) *ᵥ x) i - (A *ᵥ x) i =
      (((lwConst m t).toMatrix * A * (lwConst n t).toMatrix - A) *ᵥ x) i := by
    simp [Matrix.sub_mulVec]
  rw [hvec, Matrix.mulVec, dotProduct]
  calc
    |∑ j : Fin n, ((lwConst m t).toMatrix * A * (lwConst n t).toMatrix - A) i j * x j|
        ≤ (n : K) * (((m : K) * (n : K) * Cm * M_A * Cn + (m : K) * Cm * M_A +
            (n : K) * M_A * Cn) * t * M_x) :=
      abs_sum_mul_le (by positivity) hentry hx_le
    _ = C_all * t := by
      dsimp only [C_all]
      ring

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
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hJ1ne : J₁.Nonempty := Finset.card_pos.mp (by omega)
  have hIJ1 : I.card = J₁.card := by omega
  have hII1 : I.card = I₁.card := by omega
  have hterm_pos :
      0 < orderedMinor (Mm * A) I J₁ hIJ1 * orderedMinor Mn J₁ J (hIJ1.symm.trans hIJ) := by
    refine mul_pos ?_ (hMn J₁ J _ hJ1ne)
    have hinner_pos :
        0 < orderedMinor Mm I I₁ hII1 * orderedMinor A I₁ J₁ (hII1.symm.trans hIJ1) :=
      mul_pos (hMm I I₁ hII1 hIne) hpos1
    have hinner_le := single_le_orderedMinor_mul Mm A I J₁ hIJ1 I₁ hII1
      (fun S hS => mul_nonneg (hMm.isTotallyNonnegative I S hS) (hA S J₁ _))
    exact lt_of_lt_of_le hinner_pos hinner_le
  have houter_le := single_le_orderedMinor_mul (Mm * A) Mn I J hIJ J₁ hIJ1
    (fun T hT => mul_nonneg ((hMm.isTotallyNonnegative.mul hA) I T hT)
      (hMn.isTotallyNonnegative T J _))
  exact lt_of_lt_of_le hterm_pos houter_le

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
  rcases exists_strict_alternating_of_strictSignChanges hge hr1 with ⟨idx, ε₀, hε₀, hysgn⟩
  let T₀ : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hrn)
  have hT0_card : T₀.card = r := by simp [T₀]
  let eT0 : Fin r ↪o Fin n := T₀.orderEmbOfFin hT0_card
  -- Form the `(r + 1) × (r + 1)` matrix `N = [At *ᵥ x | At_{*, T₀}]` on the alternating rows.
  let N : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
    Matrix.of fun q c => Fin.cases ((At *ᵥ x) (idx q)) (fun j => At (idx q) (eT0 j)) c
  let Z : Matrix (Fin n) (Fin (r + 1)) K :=
    Matrix.of fun k c => Fin.cases (x k) (fun j => if k = eT0 j then 1 else 0) c
  have hNZ : (At.submatrix idx id) * Z = N := by
    ext q c
    refine Fin.cases ?_ (fun j => ?_) c
    · simp [N, Z, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (eT0 j)]
      · simp [N, Z]
      · intro k _ hk
        simp [Z, hk]
      · intro h
        exact absurd (Finset.mem_univ _) h
  have hNrank : N.rank ≤ r := by
    rw [← hNZ]
    exact le_trans (Matrix.rank_mul_le_left _ _)
      (le_trans (Matrix.rank_submatrix_le At idx id) hrank)
  have hNdet : N.det = 0 := by
    by_contra hne
    have hfull := Matrix.rank_of_det_ne_zero hne
    simp only [Fintype.card_fin] at hfull
    omega
  -- Laplace expansion along column `0` gives a strictly positive sum equal to `0`.
  have hexp := Matrix.det_succ_column N 0
  rw [hNdet] at hexp
  have hsum_pos :
      0 < ∑ q : Fin (r + 1),
        (ε₀ * (-1 : K) ^ q.val * (At *ᵥ x) (idx q)) *
          (N.submatrix q.succAbove (0 : Fin (r + 1)).succAbove).det := by
    refine Finset.sum_pos (fun q _ => ?_) Finset.univ_nonempty
    refine mul_pos (hysgn q) ?_
    let I_q : Finset (Fin m) := Finset.univ.image (idx ∘ q.succAbove)
    have hIq_mono : StrictMono (idx ∘ q.succAbove) :=
      fun _ _ h => idx.strictMono (Fin.strictMono_succAbove q h)
    have hIq_card : I_q.card = r := by
      rw [Finset.card_image_of_injective _ hIq_mono.injective, Finset.card_univ, Fintype.card_fin]
    have hEq : (N.submatrix q.succAbove (0 : Fin (r + 1)).succAbove).det =
        orderedMinor At I_q T₀ (hIq_card.trans hT0_card.symm) := by
      symm
      refine orderedMinor_eq_det_of_strictMono At I_q T₀ _ hIq_card
        (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)) hIq_mono
        (fun b => Finset.orderEmbOfFin_mem T₀ hT0_card b) eT0.strictMono |>.trans ?_
      apply congrArg Matrix.det
      ext a b
      simp only [N, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, Fin.cases_succ,
        Function.comp_apply]
      rfl
    rw [hEq]
    exact hminors I_q T₀ _ hIq_card
  have hsum_zero :
      ∑ q : Fin (r + 1),
        (ε₀ * (-1 : K) ^ q.val * (At *ᵥ x) (idx q)) *
          (N.submatrix q.succAbove (0 : Fin (r + 1)).succAbove).det = 0 := by
    have hεmul := congrArg (fun z => ε₀ * z) hexp.symm
    rw [mul_zero, Finset.mul_sum] at hεmul
    rw [← hεmul]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Fin.val_zero, add_zero, N, Matrix.of_apply, Fin.cases_zero]
    ring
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
    have hx_ne : x ≠ 0 := by
      intro hx0
      subst hx0
      rw [Matrix.mulVec_zero, strictSignChanges_zero] at hgt
      omega
    let y : Fin m → K := A *ᵥ x
    -- Choose a small positive perturbation parameter `t₀` preserving all nonzero signs of `y`.
    rcases exists_lipschitz_bilateral_lwConst_mulVec A x with ⟨C_all, hCall_nn, hdiff⟩
    let Snz : Finset (Fin m) := Finset.univ.filter fun i => y i ≠ 0
    have hSnz : Snz.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hy0 : y = 0 := by
        funext i
        by_contra hi
        have : i ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hempty] at this
        exact Finset.notMem_empty i this
      have h0 : strictSignChanges y = 0 := by rw [hy0, strictSignChanges_zero]
      change s < strictSignChanges y at hgt
      omega
    let δ : K := Snz.inf' hSnz fun i => |y i|
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact abs_pos.mpr (Finset.mem_filter.mp hi).right
    let t₀ : K := min 1 (δ / (2 * (C_all + 1)))
    have ht0_pos : 0 < t₀ := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
    have ht0_le1 : t₀ ≤ 1 := min_le_left _ _
    let Mm := (lwConst m t₀).toMatrix
    let Mn := (lwConst n t₀).toMatrix
    let At := Mm * A * Mn
    set y₀ := At *ᵥ x
    have hMm_tp : IsTotallyPositive Mm :=
      (isTotallyPositive_iff_loewnerWhitney Mm).mpr
        ⟨lwConst m t₀, ⟨fun _ _ => ht0_pos, fun _ => zero_lt_one, fun _ _ => ht0_pos⟩, rfl⟩
    have hMn_tp : IsTotallyPositive Mn :=
      (isTotallyPositive_iff_loewnerWhitney Mn).mpr
        ⟨lwConst n t₀, ⟨fun _ _ => ht0_pos, fun _ => zero_lt_one, fun _ _ => ht0_pos⟩, rfl⟩
    have hsame : ∀ i : Fin m, y i ≠ 0 → y₀ i ≠ 0 ∧ (0 < y i ↔ 0 < y₀ i) := by
      intro i hi
      have hδle : δ ≤ |y i| := Finset.inf'_le (fun j => |y j|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      have hclose : |y₀ i - y i| < |y i| := by
        calc
          |y₀ i - y i| ≤ C_all * t₀ := hdiff t₀ (le_of_lt ht0_pos) ht0_le1 i
          _ < (C_all + 1) * t₀ := by nlinarith
          _ ≤ (C_all + 1) * (δ / (2 * (C_all + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = δ / 2 := by field_simp
          _ < δ := half_lt_self hδ_pos
          _ ≤ |y i| := hδle
      have h1 : y i - |y i| < y₀ i ∧ y₀ i < y i + |y i| := by
        have habs := abs_lt.mp hclose
        constructor <;> linarith
      rcases lt_or_gt_of_ne hi with hneg | hpos
      · rw [abs_of_neg hneg] at h1
        have hy0neg : y₀ i < 0 := by linarith
        exact ⟨ne_of_lt hy0neg, ⟨fun h => absurd h (not_lt_of_gt hneg),
          fun h => absurd h (not_lt_of_gt hy0neg)⟩⟩
      · rw [abs_of_pos hpos] at h1
        have hy0pos : 0 < y₀ i := by linarith
        exact ⟨ne_of_gt hy0pos, ⟨fun _ => hy0pos, fun _ => hpos⟩⟩
    have hy0_sc : s + 1 ≤ strictSignChanges y₀ :=
      le_trans hgt (strictSignChanges_le_of_same_sign hsame)
    -- Split on whether `s + 1 ≤ A.rank` (strong bound) or `A.rank ≤ s` (rank-ceiling bound).
    by_cases hsr : s + 1 ≤ r
    · have hle := maxSignChanges_mulVec_le_of_minors_pos (A := At) hx_ne
        (fun I J hIJ hc => orderedMinor_bilateral_tp_pos hMm_tp hA hMn_tp (by omega) hsr I J hIJ hc)
      have hle2 := le_trans (strictSignChanges_le_maxSignChanges y₀) hle
      omega
    · have hAt_rank : At.rank ≤ r :=
        le_trans (Matrix.rank_mul_le_left (Mm * A) Mn) (Matrix.rank_mul_le_right Mm A)
      have hlt_r : strictSignChanges y₀ < r :=
        strictSignChanges_mulVec_lt_of_rank_le (At := At) x (by omega)
          (Matrix.rank_le_width A) hAt_rank
          (fun I J hIJ hc => orderedMinor_bilateral_tp_pos hMm_tp hA hMn_tp (by omega) le_rfl I J
            hIJ hc)
      omega

end OrderedFieldPerturbation

end WeakVariationDiminishing

end Cslib.LinearAlgebra.TotalPositivity
