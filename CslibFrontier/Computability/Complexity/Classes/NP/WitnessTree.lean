/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lex

/-!
# Binary witness trees, prefix sets and left sets

A **binary witness tree** (`Cslib.Complexity.WitnessTree`) for a problem `A : Set α` encoded by
`enc` gives each instance `x` a polynomial-time unary witness length `len x` and a polynomial-time
verifier `verify` such that `x ∈ A` iff some bit string of length `len x` is accepted. Every
witness set in `P` whose witnesses have polynomial length `p (enc x).length` induces a binary
witness tree (`Cslib.Complexity.WitnessTree.ofWitnessSet`).

The binary prefixes of length at most `len x` form a depth-`len x` search tree ordered
lexicographically (`false < true`). Two canonical derived sets live on `α × List Bool`:

* **`prefixSet`** (`Cslib.Complexity.WitnessTree.prefixSet`): pairs `(x, u)` with
  `u.length ≤ len x` such that `u` extends to a witness of `x`. A problem whose prefix set reduces
  to a P-selective set (in particular, any prefix self-reducible P-selective set) lies in `P`
  (`CslibFrontier/Computability/Complexity/Classes/Selective/Selman.lean`).
* **`leftSet`** (`Cslib.Complexity.WitnessTree.leftSet`): pairs `(x, w)` of length `len x`
  lexicographically at most some witness of `x`, i.e., at most the lexicographically largest
  witness [Arvind, Köbler and Mundhenk, Definition 2.3][ArvindKoblerMundhenk1992]. At any level
  `k ≤ len x`, padding a prefix `u` of length `k` with `false` bits (`pad`) belongs to `leftSet`
  exactly when `u` is at most the largest valid prefix of that level
  (`Cslib.Complexity.WitnessTree.pad_mem_leftSet_iff_le`).

Searching the tree level by level in decreasing lexicographic order (`expand`, `searchWith`,
`acceptsWith`) with a polynomial-time pruning rule that keeps the largest valid prefix of every
level and polynomially many nodes decides `A` in polynomial time
(`Cslib.Complexity.WitnessTree.acceptsWith_iff_of_isLargest_mem_prune`,
`Cslib.Complexity.WitnessTree.computableInPolyTime_acceptsWith`), powering
Arvind–Köbler–Mundhenk's bounded truth-table theorem
(`CslibFrontier/Computability/Complexity/Classes/Sparse/BoundedTruthTable.lean`).

## Main definitions

* `Cslib.Complexity.WitnessTree`: polynomial-time fixed-length binary witness tree for a problem.
* `Cslib.Complexity.WitnessTree.ofWitnessSet`: the witness tree of a witness set in `P` with
  witnesses of polynomial length.
* `Cslib.Complexity.WitnessTree.prefixSet`, `Cslib.Complexity.WitnessTree.leftSet`: prefix-extension
  and left sets.
* `Cslib.Complexity.WitnessTree.pad`: padding a prefix with `false` to witness length.
* `Cslib.Complexity.WitnessTree.IsLargestPrefix`: lexicographically largest valid prefix at its
  depth.
* `Cslib.Complexity.WitnessTree.expand`, `Cslib.Complexity.WitnessTree.searchWith`,
  `Cslib.Complexity.WitnessTree.acceptsWith`: level-by-level pruned binary-tree search.

## Main results

* `Cslib.Complexity.WitnessTree.append_replicate_false_le_iff`: lexicographic padding law.
* `Cslib.Complexity.WitnessTree.pad_mem_leftSet_iff_le`: left-set membership on a level is an
  initial segment ending at the largest valid prefix.
* `Cslib.Complexity.WitnessTree.acceptsWith_iff_of_exists_mem_prune`: a pruning rule keeping a
  valid prefix of every level decides `A`.
* `Cslib.Complexity.WitnessTree.acceptsWith_iff_of_isLargest_mem_prune`: a pruning rule keeping the
  largest valid prefix of every level decides `A`.
* `Cslib.Complexity.WitnessTree.computableInPolyTime_acceptsWith`: a pruned search with
  polynomial-time levels of polynomial width runs in polynomial time.

## References

* [V. Arvind, J. Köbler, M. Mundhenk, *On Bounded Truth-Table, Conjunctive, and Randomized
  Reductions to Sparse Sets*][ArvindKoblerMundhenk1992]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM
open Cslib.ForMathlib.List (cons_le_cons_iff' append_lt_append_of_lt_of_length_eq
  replicate_false_le)

/-- A **binary witness tree** for a problem `A : Set α` encoded by `enc`: each instance `x` has
binary witnesses of polynomial-time unary length `len x`, checked by a polynomial-time verifier
`verify`. -/
structure WitnessTree {α : Type} (enc : α ↪ List Bool) (A : Set α) where
  /-- The common bit length of witnesses of an instance. -/
  len : α → ℕ
  /-- The verifier checking a candidate witness of length `len x`. -/
  verify : α × List Bool → Bool
  /-- The witness length is computable in polynomial time, in unary. -/
  len_polytime : ComputableInPolyTime len enc encUnary
  /-- The verifier is computable in polynomial time. -/
  verify_polytime : ComputableInPolyTime verify (encProd enc encBits) encBool
  /-- `x ∈ A` iff some bit string of length `len x` is accepted by `verify`. -/
  mem_iff : ∀ x, x ∈ A ↔ ∃ w : List Bool, w.length = len x ∧ verify (x, w) = true

namespace WitnessTree

/-! ### Lexicographic padding -/

/-- A word padded with `false` is lexicographically at most a word `v` of the same length exactly
when it is at most the prefix of `v` of its own length. -/
theorem append_replicate_false_le_iff :
    ∀ {y v : List Bool}, y.length ≤ v.length →
      (y ++ List.replicate (v.length - y.length) false ≤ v ↔ y ≤ v.take y.length)
  | [], v, _ => by simpa using replicate_false_le (w := v)
  | _ :: _, [], h => by simp at h
  | b :: y, c :: v, h => by
    simp only [List.length_cons, Nat.add_sub_add_right, List.cons_append, List.take_succ_cons,
      cons_le_cons_iff']
    rw [append_replicate_false_le_iff (by simpa using h)]

/-! ### Construction from a witness set -/

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

open Classical in
/-- The witness tree of a witness set `W` in `P` with projection `A` whose witnesses have length
exactly `p (enc x).length`: the witnesses of `x` in the tree are those in `W`. The normal form
`mem_NP_iff_exists_length_eq` provides such a set for every problem in `NP`. -/
noncomputable def ofWitnessSet {p : Polynomial ℕ} {W : Set (α × List Bool)}
    (hW : W ∈ P (encProd enc encBits)) (hlen : ∀ x ∈ W, x.2.length = p.eval (enc x.1).length)
    (hA : Prod.fst '' W = A) : WitnessTree enc A where
  len x := p.eval (enc x).length
  verify x := decide (x ∈ W)
  len_polytime :=
    (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc)
  verify_polytime := computableInPolyTime_decide_of_mem_P hW
  mem_iff x := by simp only [← hA, mem_image_fst_iff_of_length_eq hlen, decide_eq_true_eq]

variable {p : Polynomial ℕ} {W : Set (α × List Bool)} (hW : W ∈ P (encProd enc encBits))
  (hlen : ∀ x ∈ W, x.2.length = p.eval (enc x.1).length) (hA : Prod.fst '' W = A)

@[simp] theorem ofWitnessSet_len (x : α) :
    (ofWitnessSet hW hlen hA).len x = p.eval (enc x).length := by rfl

@[simp] theorem ofWitnessSet_verify (x : α × List Bool) :
    (ofWitnessSet hW hlen hA).verify x = true ↔ x ∈ W := by
  simp [ofWitnessSet]

/-! ### Prefix sets and left sets -/

/-- The **prefix set** of `T`: pairs `(x, u)` with `u.length ≤ T.len x` such that `u` is a prefix
of some witness of `x`. -/
@[expose] def prefixSet (T : WitnessTree enc A) : Set (α × List Bool) :=
  {p | p.2.length ≤ T.len p.1 ∧
    ∃ w : List Bool, w.length = T.len p.1 ∧ T.verify (p.1, w) = true ∧ p.2 <+: w}

/-- The **left set** of `T` [Arvind, Köbler and Mundhenk, Definition 2.3]
[ArvindKoblerMundhenk1992]: pairs `(x, w)` of length `T.len x` lexicographically at most some
witness of `x`. -/
@[expose] def leftSet (T : WitnessTree enc A) : Set (α × List Bool) :=
  {p | p.2.length = T.len p.1 ∧
    ∃ w : List Bool, w.length = T.len p.1 ∧ T.verify (p.1, w) = true ∧ p.2 ≤ w}

/-- Pad a prefix `u` with `false` bits to length `n`. -/
@[expose] def pad (n : ℕ) (u : List Bool) : List Bool :=
  u ++ List.replicate (n - u.length) false

/-- Padding a prefix to witness length is polynomial-time. -/
theorem computableInPolyTime_pad (T : WitnessTree enc A) :
    ComputableInPolyTime (fun p : α × List Bool => pad (T.len p.1) p.2)
      (encProd enc encBits) encBits := by
  have hlen : ComputableInPolyTime (fun p : α × List Bool => T.len p.1)
      (encProd enc encBits) encUnary :=
    T.len_polytime.comp (ComputableInPolyTime.fst enc encBits)
  unfold pad
  fun_prop

/-- `c` is the lexicographically largest prefix of `x` at its depth that extends to a witness. -/
def IsLargestPrefix (T : WitnessTree enc A) (x : α) (c : List Bool) : Prop :=
  (x, c) ∈ T.prefixSet ∧ ∀ u : List Bool, u.length = c.length → (x, u) ∈ T.prefixSet → u ≤ c

/-- **Left-set membership on a level.** For a level containing the largest valid prefix `c`, the
padded nodes in `T.leftSet` are exactly those lexicographically at most `c`. -/
theorem pad_mem_leftSet_iff_le (T : WitnessTree enc A) {x : α} {c u : List Bool}
    (hc : T.IsLargestPrefix x c) (hu : u.length = c.length) :
    (x, pad (T.len x) u) ∈ T.leftSet ↔ u ≤ c := by
  have hlen : u.length ≤ T.len x := hu ▸ hc.1.1
  constructor
  · rintro ⟨-, w, hw, hV, hle⟩
    have htake : u ≤ w.take u.length :=
      (append_replicate_false_le_iff (hw.symm ▸ hlen)).1 (hw.symm ▸ hle)
    refine htake.trans (hc.2 (w.take u.length) ?_ ⟨?_, w, hw, hV, List.take_prefix _ _⟩)
    · rw [List.length_take, hw, min_eq_left hlen, hu]
    · rw [List.length_take, hw, min_eq_left hlen]; exact hlen
  · intro hle
    obtain ⟨-, w, hw, hV, hpref⟩ := hc.1
    obtain ⟨t, rfl⟩ := hpref
    refine ⟨by simp [pad, Nat.add_sub_cancel' hlen], c ++ t, hw, hV, ?_⟩
    have htake : (c ++ t).take u.length = c := by rw [hu, List.take_left]
    rw [pad, ← hw, append_replicate_false_le_iff (hw.symm ▸ hlen), htake]
    exact hle

/-- A valid prefix below witness length has a valid one-bit child. -/
theorem exists_child_mem_prefixSet (T : WitnessTree enc A) {x : α} {u : List Bool}
    (hu : (x, u) ∈ T.prefixSet) (hlt : u.length < T.len x) :
    ∃ b : Bool, (x, u ++ [b]) ∈ T.prefixSet := by
  obtain ⟨-, w, hw, hV, t, rfl⟩ := hu
  cases t with
  | nil => simp at hw; omega
  | cons b t =>
    exact ⟨b, by simp; omega, u ++ b :: t, hw, hV, t, by simp⟩

/-- Some child of the largest valid prefix at depth `< T.len x` is the largest valid prefix at the
next depth. -/
private theorem exists_isLargestPrefix_child (T : WitnessTree enc A) {x : α} {c : List Bool}
    (hc : T.IsLargestPrefix x c) (hlt : c.length < T.len x) :
    ∃ b : Bool, T.IsLargestPrefix x (c ++ [b]) := by
  have hext : ∀ u : List Bool, u.length = c.length + 1 → (x, u) ∈ T.prefixSet →
      (∀ y, u < c ++ [y]) ∨ ∃ y, u = c ++ [y] := by
    intro u hulen ⟨_, w, hw, hV, hpref⟩
    rcases List.eq_nil_or_concat u with rfl | ⟨u', d, rfl⟩
    · simp at hulen
    rw [List.concat_eq_append] at hulen hpref ⊢
    have hu'len : u'.length = c.length := by simp at hulen; omega
    have hu'pref : u' <+: w := (List.prefix_append u' [d]).trans hpref
    have hu' : (x, u') ∈ T.prefixSet := ⟨hu'len ▸ hc.1.1, w, hw, hV, hu'pref⟩
    rcases lt_or_eq_of_le (hc.2 u' hu'len hu') with hlt' | rfl
    · exact .inl fun y => append_lt_append_of_lt_of_length_eq hlt' hu'len [d] [y]
    · exact .inr ⟨d, rfl⟩
  have hle_true : ∀ y : Bool, c ++ [y] ≤ c ++ [true]
    | false => le_of_lt (List.Lex.append_left _ (List.Lex.rel (by decide)) _)
    | true => le_rfl
  by_cases htrue : (x, c ++ [true]) ∈ T.prefixSet
  · refine ⟨true, htrue, fun u hulen hu => ?_⟩
    rw [List.length_append, List.length_singleton] at hulen
    exact (hext u hulen hu).elim (fun h => (h true).le) fun ⟨y, hy⟩ => hy ▸ hle_true y
  · obtain ⟨_ | _, hb⟩ := T.exists_child_mem_prefixSet hc.1 hlt
    · refine ⟨false, hb, fun u hulen hu => ?_⟩
      rw [List.length_append, List.length_singleton] at hulen
      rcases hext u hulen hu with h | ⟨_ | _, rfl⟩
      exacts [(h false).le, le_rfl, absurd hu htrue]
    · exact absurd hb htrue

/-! ### Level-by-level pruned binary-tree search -/

/-- Expand a level of prefixes in decreasing lexicographic order: each node `u` is followed by
`u ++ [true]` and `u ++ [false]`. -/
@[expose] def expand (nodes : List (List Bool)) : List (List Bool) :=
  nodes.flatMap fun u => [u ++ [true], u ++ [false]]

/-- Search the binary prefix tree for `n` levels, pruning each expanded level with `prune`. -/
@[expose] def searchWith (prune : List (List Bool) → List (List Bool)) (n : ℕ) : List (List Bool) :=
  (fun nodes => prune (expand nodes))^[n] [[]]

/-- Search the witness tree of `x` of depth `len x` with the pruning rule `prune`, and accept when
a surviving leaf is accepted by `verify`. -/
@[expose] def acceptsWith (len : α → ℕ) (verify : α × List Bool → Bool)
    (prune : List (List Bool) → List (List Bool)) (x : α) : Bool :=
  (searchWith prune (len x)).any fun w => verify (x, w)

/-- Expanding a level of equal-length prefixes in decreasing order preserves decreasing order. -/
private theorem pairwise_expand {k : ℕ} {nodes : List (List Bool)}
    (hlen : ∀ u ∈ nodes, u.length = k) (hsort : nodes.Pairwise fun a b => b < a) :
    (expand nodes).Pairwise fun a b => b < a := by
  rw [expand, List.pairwise_flatMap]
  refine ⟨fun u _ => ?_, hsort.imp_of_mem fun ha hb hlt => ?_⟩
  · rw [List.pairwise_pair]
    exact List.Lex.append_left _ (List.Lex.rel (by decide : false < true)) u
  · rename_i a b
    have heq : b.length = a.length := (hlen b hb).trans (hlen a ha).symm
    intro x hx y hy
    rcases List.mem_pair.1 hx with rfl | rfl <;> rcases List.mem_pair.1 hy with rfl | rfl <;>
      exact append_lt_append_of_lt_of_length_eq hlt heq _ _

private theorem length_of_mem_expand {k : ℕ} {nodes : List (List Bool)}
    (hlen : ∀ u ∈ nodes, u.length = k) {u : List Bool} (hu : u ∈ expand nodes) :
    u.length = k + 1 := by
  simp only [expand, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
  obtain ⟨a, ha, rfl | rfl⟩ := hu <;> simp [hlen a ha]

/-- **Correctness of a pruned search that keeps a valid prefix.** If `prune` returns a subset of
every level and keeps at least one valid prefix whenever a level of depth `k ≤ T.len x` has one,
then `acceptsWith T.len T.verify prune x = true ↔ x ∈ A`. -/
theorem acceptsWith_iff_of_exists_mem_prune (T : WitnessTree enc A)
    {prune : List (List Bool) → List (List Bool)} {x : α}
    (hsub : ∀ l, ∀ u ∈ prune l, u ∈ l)
    (hkeep : ∀ {k : ℕ}, k ≤ T.len x → ∀ {l : List (List Bool)},
      (∀ u ∈ l, u.length = k) →
        (∃ u ∈ l, (x, u) ∈ T.prefixSet) → ∃ u ∈ prune l, (x, u) ∈ T.prefixSet) :
    acceptsWith T.len T.verify prune x = true ↔ x ∈ A := by
  have hinv : ∀ k ≤ T.len x,
      (∀ u ∈ searchWith prune k, u.length = k) ∧
      (x ∈ A → ∃ u ∈ searchWith prune k, (x, u) ∈ T.prefixSet) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp [searchWith], fun hx => ?_⟩
      obtain ⟨w, hw, hV⟩ := (T.mem_iff x).1 hx
      exact ⟨[], by simp [searchWith], Nat.zero_le _, w, hw, hV, List.nil_prefix⟩
    | succ k ih =>
      obtain ⟨hlen, hex⟩ := ih (Nat.le_of_succ_le hk)
      have hexp_len : ∀ u ∈ expand (searchWith prune k), u.length = k + 1 :=
        fun _ hu => length_of_mem_expand hlen hu
      simp only [searchWith, Function.iterate_succ_apply']
      refine ⟨fun u hu => hexp_len u (hsub _ u hu), fun hx => ?_⟩
      obtain ⟨u, hu, hupref⟩ := hex hx
      obtain ⟨b, hb⟩ := T.exists_child_mem_prefixSet hupref (hlen u hu ▸ hk)
      refine hkeep hk hexp_len ⟨u ++ [b], ?_, hb⟩
      simp only [expand, List.mem_flatMap]
      exact ⟨u, hu, by cases b <;> simp⟩
  obtain ⟨hlen, hex⟩ := hinv (T.len x) le_rfl
  rw [acceptsWith, List.any_eq_true]
  refine ⟨fun ⟨w, hw, hV⟩ => (T.mem_iff x).2 ⟨w, hlen w hw, hV⟩, fun hx => ?_⟩
  obtain ⟨u, hu, -, w, hw, hV, t, rfl⟩ := hex hx
  have ht : t = [] := List.eq_nil_of_length_eq_zero (by have := hlen u hu; simp at hw; omega)
  exact ⟨u, hu, by simpa [ht] using hV⟩

/-- **Correctness of a pruned search that keeps the largest valid prefix.** If `prune` returns a
sublist of every level and keeps the largest valid prefix of every decreasing level of depth
`k ≤ T.len x`, then `acceptsWith T.len T.verify prune` decides `A`. -/
theorem acceptsWith_iff_of_isLargest_mem_prune (T : WitnessTree enc A)
    {prune : List (List Bool) → List (List Bool)} {x : α}
    (hsub : ∀ l, (prune l).Sublist l)
    (hkeep : ∀ {k : ℕ}, k ≤ T.len x → ∀ {l : List (List Bool)},
      (∀ u ∈ l, u.length = k) → (l.Pairwise fun a b => b < a) →
        ∀ {c : List Bool}, c ∈ l → T.IsLargestPrefix x c → c ∈ prune l) :
    acceptsWith T.len T.verify prune x = true ↔ x ∈ A := by
  have hinv : ∀ k ≤ T.len x,
      (∀ u ∈ searchWith prune k, u.length = k) ∧
      (searchWith prune k).Pairwise (fun a b => b < a) ∧
      (x ∈ A → ∃ c ∈ searchWith prune k, T.IsLargestPrefix x c) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp [searchWith], by simp [searchWith], fun hx => ?_⟩
      obtain ⟨w, hw, hV⟩ := (T.mem_iff x).1 hx
      refine ⟨[], by simp [searchWith],
        ⟨Nat.zero_le _, w, hw, hV, List.nil_prefix⟩, fun u hu _ => ?_⟩
      simp [List.eq_nil_of_length_eq_zero hu]
    | succ k ih =>
      obtain ⟨hlen, hsort, hlarge⟩ := ih (Nat.le_of_succ_le hk)
      have hexp_len : ∀ u ∈ expand (searchWith prune k), u.length = k + 1 :=
        fun _ hu => length_of_mem_expand hlen hu
      have hexp_sort := pairwise_expand hlen hsort
      simp only [searchWith, Function.iterate_succ_apply']
      refine ⟨fun u hu => hexp_len u ((hsub _).subset hu), hexp_sort.sublist (hsub _), fun hx => ?_⟩
      obtain ⟨c, hc, hclarge⟩ := hlarge hx
      have hclen : c.length = k := hlen c hc
      obtain ⟨b, hb⟩ := T.exists_isLargestPrefix_child hclarge (hclen ▸ hk)
      refine ⟨c ++ [b], hkeep hk hexp_len hexp_sort ?_ hb, hb⟩
      simp only [expand, List.mem_flatMap]
      exact ⟨c, hc, by cases b <;> simp⟩
  obtain ⟨hlen, -, hlarge⟩ := hinv (T.len x) le_rfl
  rw [acceptsWith, List.any_eq_true]
  refine ⟨fun ⟨w, hw, hV⟩ => (T.mem_iff x).2 ⟨w, hlen w hw, hV⟩, fun hx => ?_⟩
  obtain ⟨c, hc, ⟨-, w, hw, hV, t, rfl⟩, -⟩ := hlarge hx
  have ht : t = [] := List.eq_nil_of_length_eq_zero (by have := hlen c hc; simp at hw; omega)
  exact ⟨c, hc, by simpa [ht] using hV⟩

/-! ### Polynomial time -/

open ComputableInPolyTime

/-- **A pruned search is polynomial-time** when expanding and pruning one level is polynomial-time
uniformly in a polynomial-time parameter `par x`, the pruning rule keeps a subset of its input, and
each pruned level has at most `width x` nodes for a polynomially bounded `width`. -/
theorem computableInPolyTime_acceptsWith (T : WitnessTree enc A) {π : Type} {encP : π ↪ List Bool}
    {par : α → π} (hpar : ComputableInPolyTime par enc encP)
    {prune : π → List (List Bool) → List (List Bool)}
    (hprune : ComputableInPolyTime (fun q : π × List (List Bool) => prune q.1 (expand q.2))
      (encProd encP (encList encBits)) (encList encBits))
    (hsub : ∀ p l, ∀ u ∈ prune p l, u ∈ l) {width : α → ℕ}
    (hwidth : PolyBounded (fun x => (enc x).length) width)
    (hlen : ∀ x l, (prune (par x) l).length ≤ width x) :
    ComputableInPolyTime (fun x => acceptsWith T.len T.verify (prune (par x)) x) enc encBool := by
  have hstate : ∀ x i,
      (∀ u ∈ searchWith (prune (par x)) i, u.length = i) ∧
      (searchWith (prune (par x)) i).length ≤ width x + 1 := by
    intro x i
    induction i with
    | zero => simp [searchWith]
    | succ i ih =>
      simp only [searchWith, Function.iterate_succ_apply']
      exact ⟨fun u hu => length_of_mem_expand ih.1 (hsub _ _ u hu),
        (hlen x _).trans (Nat.le_succ _)⟩
  have hsearch : ComputableInPolyTime (fun x => searchWith (prune (par x)) (T.len x))
      enc (encList encBits) :=
    iterateWith (par := par) (count := T.len) (init := fun _ => [[]])
      (step := fun p nodes => prune p (expand nodes)) hpar T.len_polytime (const [[]]) hprune
      (bound := fun x => (width x + 1) * (2 * T.len x + 1)) (by growth_poly [T.len_polytime])
      fun x i hi => by
        obtain ⟨hilen, hicard⟩ := hstate x i
        refine (length_encList_le encBits _ (b := T.len x) fun u hu => ?_).trans
          (Nat.mul_le_mul_right _ hicard)
        simpa [encBits_apply, hilen u hu] using hi
  exact anyWithInput hsearch T.verify_polytime

end WitnessTree

end Cslib.Complexity
