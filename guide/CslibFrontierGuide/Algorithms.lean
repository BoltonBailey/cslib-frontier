/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import VersoManual
import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound
import CslibFrontier.Algorithms.Lean.StableMatching.Blocking
import CslibFrontier.Algorithms.WordRAM.BinarySearch

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Verified Algorithms" =>
%%%
tag := "verified-algorithms"
%%%

An algorithm formalization answers two distinct questions: _what_ does the program compute, and
_how much_ does it cost? `cslib-frontier` keeps those questions cleanly separated across three
models under `CslibFrontier.Algorithms`:

1. *Pure executable functions* (`Algorithms/Lean`) run directly in `#eval` and carry clean
   correctness, optimality and structural theorems with zero machine noise.
2. *Query trees* (`Algorithms/Lean/Query`, built on CSLib's `FreeM`) evaluate against any oracle
   while counting exact comparisons or probes when the theorem itself is an oracle bound.
3. *Word-RAM programs* (`Algorithms/WordRAM`) execute real register-and-memory instructions at an
   explicit word width `w`, proving concrete instruction-count and memory-layout bounds without
   ever trusting author-placed cost annotations.

This chapter walks through Gale–Shapley deferred acceptance in the pure layer, then follows binary
search across all three layers—pure specification, threshold-probe query complexity, and certified
Word-RAM execution—alongside comparison bounds for merge sort.

```
import CslibFrontier.Algorithms.Lean.StableMatching.Blocking
import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound
import CslibFrontier.Algorithms.WordRAM.BinarySearch
```

# Pure Executable Algorithms: Gale–Shapley Stable Matching
%%%
tag := "algorithms-pure"
%%%

In `CslibFrontier.Algorithms.Lean.StableMatching`, a two-sided market
{name}`Cslib.Algorithms.Lean.StableMatching.Instance` `n` gives each proposer `p : Fin n` and each
receiver `r : Fin n` a strict preference list encoded as a permutation `Equiv.Perm (Fin n)` from
most preferred (rank `0`) to least preferred (rank `n - 1`). A matching is a bijection `μ` pairing
proposer `p` with receiver `μ p`, and `(p, r)` blocks `μ` when both prefer each other to their
assigned partners.

Proposer-proposing deferred acceptance
({name}`Cslib.Algorithms.Lean.StableMatching.Instance.deferredAcceptance`) is a total, computable
function that executes directly on concrete markets. In the `3 × 3` market below, proposers and
receivers have cyclically opposing top choices, so proposer-proposing and receiver-proposing
deferred acceptance produce two distinct stable matchings:

```lean (name := gsEval)
open Cslib.Algorithms.Lean.StableMatching in
/-- A 3×3 market with multiple stable matchings. -/
def cyclicMarket : Instance 3 where
  propPref
    | 0 => permOfInjective ![0, 1, 2]
    | 1 => permOfInjective ![1, 2, 0]
    | 2 => permOfInjective ![2, 0, 1]
  recvPref
    | 0 => permOfInjective ![1, 2, 0]
    | 1 => permOfInjective ![2, 0, 1]
    | 2 => permOfInjective ![0, 1, 2]

-- Proposer-proposing gives every proposer its top choice `[0, 1, 2]`.
#eval List.ofFn cyclicMarket.deferredAcceptance
```
```leanOutput gsEval
[0, 1, 2]
```

```lean (name := gsRecvEval)
-- Receiver-proposing gives every receiver its top proposer `[2, 0, 1]`.
#eval List.ofFn cyclicMarket.receiverDeferredAcceptance
```
```leanOutput gsRecvEval
[2, 0, 1]
```

Every market enjoys stability, proposer-optimality (smallest preference rank among all stable
matchings), the tight `n ^ 2 - n + 1` proposal bound, and the Dubins–Freedman–Roth theorem that no
proposer can get a strictly better partner by misreporting its preference list:

```lean
open Cslib.Algorithms.Lean.StableMatching in
section
variable {n : ℕ} (I : Instance n)

example : I.IsStable I.deferredAcceptance :=
  I.isStable_deferredAcceptance

example : I.IsProposerOptimal I.deferredAcceptance :=
  I.isProposerOptimal_deferredAcceptance

example : I.proposals ≤ n ^ 2 - n + 1 :=
  I.proposals_le

/-- Strategyproofness: misreporting `π` never lowers proposer `p`'s rank. -/
example (p : Fin n) (π : Equiv.Perm (Fin n)) :
    I.propRank p (I.deferredAcceptance p) ≤
      I.propRank p ((I.updatePropPref p π).deferredAcceptance p) :=
  I.propRank_deferredAcceptance_le_updatePropPref p π

end
```

Other pure executable families under `Algorithms/Lean` cover Bellman–Ford shortest paths, Dinitz
maximum flow, depth-first search and strongly connected components, CDCL SAT solving, Knuth–Morris–
Pratt and Aho–Corasick string search, Chu–Liu–Edmonds minimum arborescences, Gomory–Hu cut trees,
and approximation algorithms for knapsack, bin packing and maximum cut.

# Pure Bisection and a Step-by-Step Correctness Proof
%%%
tag := "algorithms-bisection-pure"
%%%

Before measuring cost, {name}`Cslib.Algorithms.Lean.lowerBound` `t lo hi` writes binary search in
its simplest pure form: given a Boolean test `t : ℕ → Bool` that is `true` on a prefix of
`[lo, hi)` and `false` on the rest, it returns the first index in `[lo, hi)` where `t` turns
`false` (or `hi` if `t` holds everywhere on `[lo, hi)`):

```lean (name := evalSqrt)
-- Integer square root of `50`: last `m` with `m² ≤ 50` is `8 - 1 = 7`.
open Cslib.Algorithms.Lean in
#eval lowerBound (fun m => decide (m * m ≤ 50)) 0 51 - 1
```
```leanOutput evalSqrt
7
```

Let us prove step by step that for any `n : ℕ`, searching `m ↦ decide (m * m ≤ n)` on `[0, n + 2)`
finds the exact transition `k` satisfying `(k - 1) ^ 2 ≤ n < k ^ 2`:

```lean
open Cslib.Algorithms.Lean in
/-- Computing `⌊√n⌋ + 1` via `lowerBound` and verifying both inequalities. -/
theorem isqrt_succ_spec (n : ℕ) :
    let k := lowerBound (fun m => decide (m * m ≤ n)) 0 (n + 2)
    1 ≤ k ∧ (k - 1) * (k - 1) ≤ n ∧ n < k * k := by
  intro k
  -- Step 1: Discharge antitonicity of `m ↦ decide (m * m ≤ n)`.
  have hanti : ∀ m m', 0 ≤ m → m ≤ m' → m' < n + 2 →
      decide (m' * m' ≤ n) = true → decide (m * m ≤ n) = true := by
    intro m m' _ hmm' _ hm'
    simp only [decide_eq_true_eq] at hm' ⊢
    exact (Nat.mul_le_mul hmm' hmm').trans hm'
  -- Step 2: Apply `lowerBound_spec` to get range, left-true and right-false.
  obtain ⟨_, hk_hi, htrue, hfalse⟩ := lowerBound_spec _ hanti
  -- Step 3: Since `0 * 0 ≤ n`, index `0` cannot lie in `[k, n + 2)`.
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hf := hfalse 0 (by omega) (by omega)
    simp at hf
  -- Step 4: Since `(n + 1)² > n`, index `n + 1` cannot be in `[0, k)`.
  have hk_lt : k < n + 2 := by
    by_contra hge
    have ht := htrue (n + 1) (by omega) (by omega)
    simp only [decide_eq_true_eq] at ht
    nlinarith
  -- Step 5: Read `(k - 1)² ≤ n` from `htrue` and `n < k²` from `hfalse`.
  have hlo := htrue (k - 1) (by omega) (by omega)
  have hhi := hfalse k (le_refl k) hk_lt
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le] at hlo hhi
  exact ⟨hk_pos, hlo, hhi⟩
```

# Exact Query and Comparison Counting with `FreeM`
%%%
tag := "algorithms-query"
%%%

When a theorem is about how many oracle probes or pairwise comparisons an algorithm makes,
`Algorithms/Lean/Query` lifts each probe into the free monad {name}`Cslib.FreeM` `Q`. Pure index
arithmetic uses `pure` and costs nothing; every oracle interaction passes through `FreeM.lift`, so
the interpreter counts the exact probes performed along any execution.

For binary search, {name}`Cslib.Query.ProbeQuery` has one constructor `probe (m : ℕ)`, and
{name}`Cslib.Query.lowerBoundQ` `lo hi : FreeM ProbeQuery ℕ` runs the same bisection as above.
Evaluating it against {name}`Cslib.Query.ProbeQuery.oracleOf` `t` recovers pure
`lowerBound t lo hi` ({name}`Cslib.Query.eval_lowerBoundQ`), while `countQueries` is guaranteed to
be at most `Nat.log 2 (hi - lo) + 1` on every oracle ({name}`Cslib.Query.countQueries_lowerBoundQ_le`):

```lean (name := evalProbes)
open Cslib.Query in
/-- Oracle testing whether `m² ≤ 50`, paired with its exact probe count. -/
def sqOracle : {ι : Type} → ProbeQuery ι → ι :=
  ProbeQuery.oracleOf (fun m => decide (m * m ≤ 50))

open Cslib.Query in
#eval ((lowerBoundQ 0 51).eval sqOracle,
  (lowerBoundQ 0 51).countQueries sqOracle)
```
```leanOutput evalProbes
(8, 6)
```

```lean
open Cslib.Algorithms.Lean Cslib.Query in
section

example (t : ℕ → Bool) (lo hi : ℕ) :
    (lowerBoundQ lo hi).eval (ProbeQuery.oracleOf t) =
      lowerBound t lo hi :=
  eval_lowerBoundQ (ProbeQuery.oracleOf t) lo hi

example (oracle : {ι : Type} → ProbeQuery ι → ι) (lo hi : ℕ) :
    (lowerBoundQ lo hi).countQueries oracle ≤
      Nat.log 2 (hi - lo) + 1 :=
  countQueries_lowerBoundQ_le oracle lo hi

end
```

Comparison-based sorting uses the same mechanism with CSLib's pairwise comparison signature
{name}`Cslib.Query.LEQuery`. Because merging two nonempty lists of lengths `a` and `b` places the
final element without a comparison, {name}`Cslib.Query.mergeSort_countQueries_le_countBound` proves
Knuth's recurrence `C(n) = C(⌈n/2⌉) + C(⌊n/2⌋) + n - 1` ({name}`Cslib.Query.mergeSortCountBound`),
bounded above by `n * ⌈log₂ n⌉`:

```lean
open Cslib.Query in
section

/-- Sorting any 5 elements with merge sort uses at most 8 comparisons. -/
example {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (xs : List α) (h : xs.length = 5) :
    (mergeSort xs).countQueries oracle ≤ 8 := by
  calc (mergeSort xs).countQueries oracle
      ≤ mergeSortCountBound xs.length :=
        mergeSort_countQueries_le_countBound oracle xs
    _ = mergeSortCountBound 5 := by rw [h]
    _ = 8 := mergeSortCountBound_five

end
```

A `FreeM` bound says nothing about index arithmetic, memory allocation or pointer chasing—and never
pretends to. For machine running time, we move to the Word-RAM.

# Machine-Certified Running Time on the Word-RAM
%%%
tag := "algorithms-wordram"
%%%

In `CslibFrontier.Algorithms.WordRAM`, an algorithm is a finite Word-RAM program operating on
fixed registers and `w`-bit memory words. The word-width predicate {name}`Cslib.WordRAM.Fits` `w n`
states that `n < 2 ^ w`, preventing silent integer overflow, while
{name}`Cslib.WordRAM.ExecWithin` `w code x y T` asserts that executing `code` from machine
state `x` halts in state `y` within at most `T` machine instructions.

For sorted-array binary search,
{name}`Cslib.Algorithms.WordRAM.BinarySearch.LowerBoundInput` packs a search `key : ℕ` and word
array `arr : List ℕ` into initial memory (`mem[0] = |arr| + 1`, `mem[1] = key`, and `arr` across
cells `[2, 2 + |arr|)`). The machine theorem
{name}`Cslib.Algorithms.WordRAM.BinarySearch.lowerBoundCode_exec` connects all three aspects at
once: an exact `13 * (Nat.log 2 |arr| + 1) + 13` instruction bound, agreement of the output cell
with the pure specification `I.result = lowerBound I.ltKey 0 |arr|`, and a frame guarantee
({name}`Cslib.WordRAM.Block.HoldsList`) that the input array in memory is preserved intact:

```lean
open Cslib.WordRAM Cslib.Algorithms.WordRAM.BinarySearch in
example :
    lowerBoundProgram.ComputesListInTime
      (fun _ (I : LowerBoundInput) => I.encode)
      (fun I _ => 13 * (Nat.log 2 I.arr.length + 1) + 14)
      (fun I w => Fits w (I.arr.length + 3))
      (fun I => [I.result]) :=
  lowerBoundProgram_computesListInTime
```

Here is a step-by-step client combining the Word-RAM execution certificate with the pure sortedness
specification {name}`Cslib.Algorithms.WordRAM.BinarySearch.lowerBound_sorted_spec` at word width
`w = 64`:

```lean
open Cslib.WordRAM Cslib.Algorithms.WordRAM.BinarySearch in
/-- End-to-end 64-bit Word-RAM binary search on a sorted array. -/
example (key : ℕ) (arr : List ℕ)
    (hsort : arr.Pairwise (· ≤ ·))
    (hlen : arr.length + 3 < 2 ^ 64) :
    let I : LowerBoundInput := ⟨key, arr⟩
    ∃ y, ExecWithin 64 lowerBoundCode (Data.init I.encode) y
        (13 * (Nat.log 2 arr.length + 1) + 13) ∧
      outputList y.mem (y.regs Reg.out) = [I.result] ∧
      (∀ (i : ℕ) (hi : i < arr.length), I.result ≤ i → key ≤ arr[i]'hi) := by
  intro I
  -- Step 1: Turn the length bound into `Fits 64 (I.arr.length + 3)`.
  have hfit : Fits 64 (I.arr.length + 3) := hlen
  -- Step 2: Run the machine specification to get final state `y` and runtime.
  obtain ⟨y, hexec, hout, _, _, _⟩ := lowerBoundCode_exec I hfit
  -- Step 3: Read the sorted-array postcondition for `I.result`.
  obtain ⟨_, _, hge⟩ := lowerBound_sorted_spec I hsort
  -- Step 4: Assemble the combined machine-and-semantics guarantee.
  exact ⟨y, hexec, hout, hge⟩
```

The same Word-RAM discipline scales across `CslibFrontier.Algorithms.WordRAM` to counting sort,
Kosaraju's strongly connected components, linear-time 2-SAT, Dijkstra's algorithm with binary and
Fibonacci heaps, Aho–Corasick multi-pattern matching, Edmonds–Karp and push-relabel maximum flow,
Hopcroft–Karp bipartite matching, and AKS primality testing—and bridges to Turing-machine
`ComputableInPolyTime` when needed for complexity-class membership.
