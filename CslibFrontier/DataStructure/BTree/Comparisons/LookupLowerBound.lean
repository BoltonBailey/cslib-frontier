/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.BTree.Comparisons.KeyOracle
import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.QueriedPairs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Order

/-!
# Comparison lower bound for B-tree lookup

A `⌈log₂(2 * n + 1)⌉` comparison lower bound for lookup on B-trees of `n` entries over an infinite
key type, in CSLib's `FreeM (LEQuery α)` query-complexity framework. Nothing is assumed of the
values, so maps with repeated values and sets (`β = Unit`) are covered. The formulation through
oracles with ties is original to this library.

`IsLookup prog` requires that, under the comparison oracle `LEQuery.keyOracle key` of any key
function `key : α → W` into a linear order under which the keys of `tree.toList` are strictly
increasing, `prog k tree` returns the value stored under the key that `key` identifies with
`k`, or `none`. Both B-tree lookup implementations, `lookupQ` (linear in-node scan) and
`lookupBinQ` (binary in-node search), satisfy `IsLookup` (`lookupQ_isLookup`,
`lookupBinQ_isLookup`).

The statement deviates in two ways from the plain claim that lookup needs `⌈log₂(n + 1)⌉`
comparisons, stated in the shape of the rank bound of
`CslibFrontier.DataStructure.BTree.Comparisons.LowerBound`.

1. **Oracles with ties instead of linear orders.** Under a linear order two keys are equivalent
   only when they are equal, so a correctness predicate quantified over linear-order oracles
   leaves equality outside the oracle: for `α = ℕ` the program
   `fun k tree => pure (tree.toList.lookup k)` is correct under every linear-order oracle and asks
   nothing, and no lower bound holds. A lower bound needs equality to be the oracle's business,
   so the oracle must be able to answer both `k ≤ x` and `x ≤ k` for `k ≠ x`. `IsLookup`
   therefore quantifies over the key oracles `LEQuery.keyOracle key`, which have ties: every
   total preorder on `α` is the comparison of such a key function (its quotient by ties).
2. **`2 * n + 1` positions instead of `n + 1`.** The query key can sit in any of the `n + 1` gaps
   between the stored keys or be tied with any of the `n` stored keys, and a `≤` comparison has
   two answers, so telling the `2 * n + 1` positions apart takes `⌈log₂(2 * n + 1)⌉` comparisons.
   For `n ≥ 1` this is exactly one comparison more than the rank bound: finding the gap does not
   settle whether the key is present.

The proof counts comparison paths, not results, since the results need not be distinct (for a set
there are only two). Given a tree of size `n` with distinct keys `xs` and a fresh key `k ∉ xs`,
the `2 * n + 1` key functions send `xs[j]` to `2 * j + 1` and `k` to `c ∈ {0, …, 2 * n}`; all keep
`xs` strictly increasing. The lookup of `k` returns `none` exactly when `c` is even. Each
comparison's answer is monotone in `c`, so if the oracles at `c` and `c'` answered every
comparison on the path at `c` alike, so would the neighbor of `c` towards `c'`; that neighbor
would then return the same result as `c` (`LEQuery.eval_eq_of_agree`), although its position has
the other parity. Hence any two of the oracles are separated by a comparison the program asks,
and `LEQuery.exists_countQueries_ge_clog_of_separated` shows that one of them forces
`⌈log₂(2 * n + 1)⌉` comparisons (`lookup_lowerBound_infinite`). Bulk-loading `n` distinct keys via
`exists_isWF_toList_map_snd_eq` lifts this to `Cslib.Query.LowerBound` over arbitrary inputs
`BTree α β × α` (`IsLookup.lowerBound_infinite`) and over well-formed trees `WFInput α β t` of
minimum degree `t ≥ 2` (`IsLookup.lowerBound_wfInput_infinite`).

This module covers comparisons in `FreeM (LEQuery α)`, not machine-instruction lower bounds.

## Main definitions

* `Cslib.DataStructure.BTree.IsLookup`: correctness predicate for comparison-based B-tree lookup
  programs against the comparison oracles of key functions into linear orders.

## Main results

* `Cslib.DataStructure.BTree.lookupQ_isLookup`, `Cslib.DataStructure.BTree.lookupBinQ_isLookup`:
  linear and binary in-node B-tree lookup satisfy `IsLookup`.
* `Cslib.DataStructure.BTree.lookup_lowerBound_infinite`: on any tree of size `n` with distinct
  keys over an infinite key type, any `IsLookup` program makes at least `⌈log₂(2 * n + 1)⌉`
  comparisons on some query key and comparison oracle.
* `Cslib.DataStructure.BTree.IsLookup.lowerBound_infinite`: for `[Infinite α] [Nonempty β]`,
  `Cslib.Query.LowerBound` of `⌈log₂(2 * n + 1)⌉` over `BTree α β × α` with size `p.1.size`.
* `Cslib.DataStructure.BTree.IsLookup.lowerBound_wfInput_infinite`: for
  `[Infinite α] [Nonempty β]`, `Cslib.Query.LowerBound` of `⌈log₂(2 * n + 1)⌉` over well-formed
  inputs `WFInput α β t` (`2 ≤ t`) with size `p.val.1.size`.
-/

public section

namespace Cslib.DataStructure.BTree

open Cslib (FreeM)
open Cslib.Query (LEQuery LowerBound)

variable {α β : Type}

section Specification

/-- `IsLookup prog` asserts that against the comparison oracle `LEQuery.keyOracle key` of every key
function `key : α → W` into a linear order under which the keys of `tree.toList` are strictly
increasing, `prog k tree` evaluates to the lookup of `key k` in the entries of `tree` with keys
mapped by `key`: the value of the entry whose key `key` identifies with `k`, or `none`.

The key oracles have ties: every total preorder on `α` is the comparison of such a key function
(its quotient by ties). Quantifying over linear orders instead, as `IsRank` does, would leave
equality outside the oracle: for `α = ℕ` the program `fun k tree => pure (tree.toList.lookup k)`
would be correct and ask nothing. With ties the oracle can answer both `k ≤ x` and `x ≤ k` for
`k ≠ x`, so whether the query key is present is decided by comparisons, and the lower bound
`lookup_lowerBound_infinite` holds, whatever the values. -/
structure IsLookup (prog : α → BTree α β → FreeM (LEQuery α) (Option β)) : Prop where
  /-- Under the oracle of a key function that strictly orders `tree.toList`'s keys, `prog k tree`
  is the lookup of `key k` among the entries with mapped keys. -/
  correct : ∀ {W : Type} [LinearOrder W] (key : α → W) (k : α) (tree : BTree α β),
    (tree.toList.map fun x => key x.1).Pairwise (· < ·) →
    (prog k tree).eval (LEQuery.keyOracle key) =
      (tree.toList.map fun x => (key x.1, x.2)).lookup (key k)

/-- A tree whose keys are strictly increasing under `key` has sorted entries once its keys are
mapped by `key`. -/
private theorem isSortedAssoc_mapKeys {W : Type} [LinearOrder W] (key : α → W)
    (tree : BTree α β) (h : (tree.toList.map fun x => key x.1).Pairwise (· < ·)) :
    (tree.mapKeys key).toList.IsSortedAssoc := by
  rw [toList_mapKeys, List.isSortedAssoc_iff_pairwise, List.map_map]
  exact h

/-- `lookupQ` (linear in-node search) is a correct comparison-based lookup program. -/
theorem lookupQ_isLookup : IsLookup (lookupQ (α := α) (β := β)) where
  correct key k tree h := by
    rw [eval_lookupQ_keyOracle, lookup_eq_of_isSortedAssoc (isSortedAssoc_mapKeys key tree h),
      toList_mapKeys]

/-- `lookupBinQ` (binary in-node search) is a correct comparison-based lookup program. -/
theorem lookupBinQ_isLookup : IsLookup (lookupBinQ (α := α) (β := β)) where
  correct key k tree h := by
    have hs := isSortedAssoc_mapKeys key tree h
    rw [eval_lookupBinQ_keyOracle, lookupBin_eq_lookup hs, lookup_eq_of_isSortedAssoc hs,
      toList_mapKeys]

end Specification

section LowerBound

/-- **Per-tree comparison lower bound for lookup.** On any B-tree `tree` with distinct keys over an
infinite key type `α`, any `IsLookup` program makes at least `⌈log₂(2 * tree.size + 1)⌉`
comparisons for some query key `k` and comparison oracle. Nothing is assumed of the values, so
sets (`β = Unit`) are covered. -/
theorem lookup_lowerBound_infinite [Infinite α]
    {prog : α → BTree α β → FreeM (LEQuery α) (Option β)} (h : IsLookup prog)
    (tree : BTree α β) (hkeys : (tree.toList.map Prod.fst).Nodup) :
    ∃ (k : α) (oracle : {ι : Type} → LEQuery α ι → ι),
      Nat.clog 2 (2 * tree.size + 1) ≤ (prog k tree).countQueries oracle := by
  classical
  let l := tree.toList
  let xs := l.map Prod.fst
  let n := tree.size
  have hn : l.length = n := length_toList
  obtain ⟨k, hk⟩ : ∃ k : α, k ∉ xs := by
    simpa using Infinite.exists_notMem_finset xs.toFinset
  -- Stored key `j` sits at `2 * j + 1`; the query key `k` sits at `c`, in a gap when `c` is even
  -- and tied with stored key `(c - 1) / 2` when `c` is odd.
  let key (c : ℕ) (a : α) := if a = k then c else 2 * xs.idxOf a + 1
  have key_getElem (c : ℕ) (j : ℕ) (hj : j < l.length) : key c l[j].1 = 2 * j + 1 := by
    have hxs : xs[j]'(by rwa [List.length_map]) = l[j].1 := List.getElem_map ..
    have hne : l[j].1 ≠ k := fun he => hk (he ▸ hxs ▸ List.getElem_mem _)
    simp only [key, hne, ↓reduceIte]
    rw [← hxs, hkeys.idxOf_getElem j _]
  have hsorted (c : ℕ) : (l.map fun x => key c x.1).Pairwise (· < ·) := by
    refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
    simp only [List.length_map] at ha hb
    simp only [List.getElem_map, key_getElem]
    omega
  -- The answer is absence exactly at the even positions.
  have heval (c : ℕ) (hc : c ≤ 2 * n) :
      (prog k tree).eval (LEQuery.keyOracle (key c)) = none ↔ c % 2 = 0 := by
    rw [h.correct (key c) k tree (hsorted c)]
    have hkc : key c k = c := by simp [key]
    change (l.map fun x => (key c x.1, x.2)).lookup (key c k) = none ↔ _
    rw [hkc]
    constructor
    · intro hnone
      by_contra hodd
      have hj : c / 2 < l.length := by omega
      refine absurd hnone (ne_of_eq_of_ne
        ((List.lookup_eq_some_iff_mem (by
          rw [List.map_map]
          exact (hsorted c).imp Nat.ne_of_lt)).mpr
          (List.mem_map.mpr ⟨l[c / 2], List.getElem_mem _, by
            rw [key_getElem c _ hj, show 2 * (c / 2) + 1 = c by omega]⟩)) (Option.some_ne_none _))
    · intro heven
      refine List.lookup_eq_none_of_forall_ne fun p hp => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      exact (key_getElem c j hj).trans_ne (by omega)
  -- As `c` moves towards `c'`, an answer that has changed at the first step is still changed at
  -- `c'`: each comparison's answer is monotone in the position of `k`.
  have hmono (a b : α) (c c₁ c' : ℕ) (hbetween : c ≤ c₁ ∧ c₁ ≤ c' ∨ c' ≤ c₁ ∧ c₁ ≤ c)
      (hne : LEQuery.keyOracle (key c) (.le a b) ≠ LEQuery.keyOracle (key c₁) (.le a b)) :
      LEQuery.keyOracle (key c) (.le a b) ≠ LEQuery.keyOracle (key c') (.le a b) := by
    simp only [LEQuery.keyOracle_le, key, ne_eq, decide_eq_decide] at hne ⊢
    split_ifs at hne ⊢ <;> omega
  obtain ⟨i, hi⟩ := LEQuery.exists_countQueries_ge_clog_of_separated (prog k tree)
    (fun c : Fin (2 * n + 1) => LEQuery.keyOracle (key c)) (by omega) fun c c' hcc' => by
      by_contra hno
      push Not at hno
      -- The neighbor of `c` towards `c'` answers the comparisons on `c`'s path as `c` does, so it
      -- returns the same result; but its position has the other parity.
      obtain ⟨c₁, hc₁, hbetween, hpar⟩ : ∃ c₁ : ℕ, c₁ ≤ 2 * n ∧
          ((c : ℕ) ≤ c₁ ∧ c₁ ≤ c' ∨ (c' : ℕ) ≤ c₁ ∧ c₁ ≤ c) ∧ c₁ % 2 ≠ (c : ℕ) % 2 := by
        have := c.isLt
        have := c'.isLt
        have : (c : ℕ) ≠ c' := fun he => hcc' (Fin.ext he)
        by_cases hlt : (c : ℕ) < c'
        · exact ⟨c + 1, by omega, by omega, by omega⟩
        · exact ⟨c - 1, by omega, by omega, by omega⟩
      have hagree := LEQuery.eval_eq_of_agree (LEQuery.keyOracle (key c))
        (LEQuery.keyOracle (key c₁)) (prog k tree) fun a b hab => by
          by_contra hne
          exact hmono a b c c₁ c' hbetween hne (hno a b hab)
      have h₁ := heval c₁ hc₁
      have h₀ := heval c c.is_le
      rw [hagree] at h₁
      have hiff := h₁.symm.trans h₀
      omega
  exact ⟨k, LEQuery.keyOracle (key i), hi⟩

/-- **Comparison lower bound for B-tree lookup over well-formed inputs (`WFInput`).** When
`2 ≤ t`, any `IsLookup` program restricted to well-formed B-trees of minimum degree `t`
(`WFInput α β t`) on an infinite key type `α` still has worst-case comparison query complexity at
least `⌈log₂(2 * n + 1)⌉` at every input size `n`, whatever the value type. -/
theorem IsLookup.lowerBound_wfInput_infinite [LinearOrder α] [Infinite α] [Nonempty β]
    {t : ℕ} (ht : 2 ≤ t) {prog : α → BTree α β → FreeM (LEQuery α) (Option β)}
    (h : IsLookup prog) :
    LowerBound (fun p : WFInput α β t => prog p.val.2 p.val.1) (fun p => p.val.1.size)
      (fun n => Nat.clog 2 (2 * n + 1)) := by
  intro n
  obtain ⟨tree, hwf, hsize, hkeys, -⟩ :=
    exists_isWF_toList_map_snd_eq (α := α) ht (List.replicate n (Classical.arbitrary β))
  rw [List.length_replicate] at hsize
  obtain ⟨k, oracle, hi⟩ := lookup_lowerBound_infinite h tree hkeys
  exact ⟨⟨(tree, k), hwf⟩, hsize.le, oracle, hsize ▸ hi⟩

/-- **Comparison lower bound for B-tree lookup (`Cslib.Query.LowerBound`).** Any `IsLookup` program
on an infinite key type `α` has worst-case comparison query complexity at least
`⌈log₂(2 * n + 1)⌉` on trees of size at most `n`, whatever the value type. -/
theorem IsLookup.lowerBound_infinite [Infinite α] [Nonempty β]
    {prog : α → BTree α β → FreeM (LEQuery α) (Option β)} (h : IsLookup prog) :
    LowerBound (fun p : BTree α β × α => prog p.2 p.1) (fun p => p.1.size)
      (fun n => Nat.clog 2 (2 * n + 1)) :=
  -- Forget well-formedness under some linear order on `α`.
  letI := IsWellOrder.linearOrder (α := α) WellOrderingRel
  fun n =>
    let ⟨x, hx, oracle, hi⟩ := h.lowerBound_wfInput_infinite (t := 2) le_rfl n
    ⟨x.val, hx, oracle, hi⟩

end LowerBound

end Cslib.DataStructure.BTree
