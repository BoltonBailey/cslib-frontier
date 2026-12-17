/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PolyTime.PacketPacking

/-! Regression tests for `CslibFrontier.Computability.PolyTime.PacketPacking`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.PacketPackingNative

open Cslib.PacketPacking Cslib.BalancedSchedules

/-! ### A perfect matching with two edges

With `a = 1` and `r = 2`, the pass gives row `0` the first label (all labels tie) and row `1` the
other one, and the columns keep the first label, as `Cslib.PacketPacking.rowLabels` does. The two
edges have class number `0`, so there is one block of `2 ^ 1` slots and `1 * 4 ^ 1` packets. Edge
`0` has equal symbols and slot `0`; edge `1` has row symbol `1 > 0` and slot `1`. -/

example : nativePacking 2 2 1 2 [(0, 0), (1, 1)] =
    (([[0], [1]], [[0], [0]]), 4, [(0, 0), (1, 1)]) := by
  decide +kernel

/-! ### Two labels per vertex: the complete bipartite graph `K₂,₂`

With `a = 2` and `r = 2` there are `r ^ a = 4` candidate labels for the four edges, streamed in
radix order `00, 10, 01, 11` (digit `0` first). Row `1` takes `10`, the first label that avoids
row `0`'s pairs; in lexicographic order it would take `01`. Edges `1` and `2` have the same
unordered pairs of symbols, oriented oppositely in coordinate `0`, so they share packet `1` in
slots `0` and `1`. The native output is `packing` by `nativePacking_eq`. -/

private def k22Row (e : Fin 4) : Fin 2 := ⟨e.val / 2, by omega⟩
private def k22Col (e : Fin 4) : Fin 2 := ⟨e.val % 2, Nat.mod_lt _ (by omega)⟩

example : edgeList k22Row k22Col = [(0, 0), (0, 1), (1, 0), (1, 1)] := by decide +kernel

example : nativePacking 2 2 2 2 [(0, 0), (0, 1), (1, 0), (1, 1)] =
    (([[0, 0], [1, 0]], [[0, 0], [1, 0]]), 16, [(0, 0), (1, 0), (1, 1), (3, 0)]) := by
  decide +kernel

/-- Packet `1` pairs the symbols `0` and `1` in coordinate `0`, and `0` with itself in
coordinate `1`; packet `3` pairs `1` with itself. -/
example : packetSymbols 2 2 1 0 = (0, 1) ∧ packetSymbols 2 2 1 1 = (0, 0) ∧
    packetSymbols 2 2 3 0 = (1, 1) := by
  decide +kernel

/-- Active-regime witness on `K₂,₂`: `0 < 2 ∧ 2 ^ 2 ≤ 4`, `cappedLength` stays `2`, and
`labelWords_eq` bridges the concrete pass to `rowLabels` / `colLabels` with full-length words. -/
example :
    cappedLength 2 2 4 = 2 ∧
    labelWords 2 2 2 2 (edgeList k22Row k22Col) =
      (List.ofFn fun v => scheduleToWord (rowLabels k22Row k22Col 2 2 v),
        List.ofFn fun w => scheduleToWord (colLabels k22Row k22Col 2 2 w)) :=
  ⟨by decide +kernel, labelWords_eq k22Row k22Col (by decide)⟩

/-! ### Boundary and clamped-regime tests (`r = 0`, `r = 1`, `edges = []`, `r ^ a > m`) -/

/-- Empty alphabet (`r = 0`): `cappedLength` clamps to `0` for `a ≥ 1` both at `m = 0` and at
`m > 0`, never passing a nonzero word length with alphabet `0` into `streamBestSlotLabel`. -/
example :
    cappedLength 1 0 0 = 0 ∧ cappedLength 3 0 0 = 0 ∧
    cappedLength 1 0 5 = 0 ∧ cappedLength 3 0 10 = 0 := by
  decide +kernel

/-- With `r = 0` and `a = 2`, `bestLabel`, `labelPass`, and `labelWords` clamp to empty words
both on empty and nonempty edge lists. -/
example :
    bestLabel ⟨⟨2, 0⟩, [(0, 0), (1, 1)]⟩ ⟨[none, none], [none, none]⟩ (false, 0) = [] ∧
    (labelPass 2 2 2 0 [(0, 0), (1, 1)]).varSched = [some [], some []] ∧
    (labelPass 2 2 2 0 [(0, 0), (1, 1)]).facSched = [some [], some []] ∧
    labelWords 2 2 2 0 [(0, 0), (1, 1)] = ([[], []], [[], []]) ∧
    labelWords 2 2 2 0 [] = ([[], []], [[], []]) := by
  decide +kernel

/-- Singleton alphabet (`r = 1`): active when `edges` is nonempty (`1 ^ a = 1 ≤ m`) and clamped to
`0` when `edges = []` (`m = 0`). -/
example :
    cappedLength 2 1 0 = 0 ∧ cappedLength 2 1 2 = 2 ∧
    labelWords 2 2 2 1 [] = ([[], []], [[], []]) ∧
    labelWords 2 2 2 1 [(0, 0), (1, 1)] = ([[0, 0], [0, 0]], [[0, 0], [0, 0]]) ∧
    nativePacking 2 2 2 1 [(0, 0), (1, 1)] =
      (([[0, 0], [0, 0]], [[0, 0], [0, 0]]), 1, [(0, 0), (0, 1)]) := by
  decide +kernel

/-- Empty edge list (`edges = []`): `cappedLength` clamps to `0` for every positive alphabet, and
`labelPass` / `labelWords` / `nativePacking` return empty words and `0` packets. -/
example :
    cappedLength 2 2 0 = 0 ∧
    (labelPass 2 2 2 2 []).varSched = [some [], some []] ∧
    (labelPass 2 2 2 2 []).facSched = [some [], some []] ∧
    labelWords 2 2 2 2 [] = ([[], []], [[], []]) ∧
    nativePacking 2 2 2 2 [] = (([[], []], [[], []]), 0, []) := by
  decide +kernel

/-- Clamped regime `r ^ a > m` (`r = 2, a = 3, m = 4`, where `2 ^ 3 = 8 > 4`): `cappedLength`
clamps to `0`, `labelStep` stores `some []` at visited slots, and `labelWords` returns uniform
length-`0` empty words (matching the clamped fallback length). -/
example :
    cappedLength 3 2 4 = 0 ∧
    (labelStep ⟨⟨3, 2⟩, [(0, 0), (1, 0), (0, 1), (1, 1)]⟩
      ⟨[none, none], [none, none]⟩ (false, 0)).varSched = [some [], none] ∧
    (labelStep ⟨⟨3, 2⟩, [(0, 0), (1, 0), (0, 1), (1, 1)]⟩
      ⟨[none, none], [none, none]⟩ (false, 0)).facSched = [none, none] ∧
    (labelPass 2 2 3 2 [(0, 0), (0, 1), (1, 0), (1, 1)]).varSched = [some [], some []] ∧
    (labelPass 2 2 3 2 [(0, 0), (0, 1), (1, 0), (1, 1)]).facSched = [some [], some []] ∧
    labelWords 2 2 3 2 [(0, 0), (0, 1), (1, 0), (1, 1)] = ([[], []], [[], []]) ∧
    nativePacking 2 2 3 2 [(0, 0), (0, 1), (1, 0), (1, 1)] =
      (([[], []], [[], []]), 64, [(0, 0), (0, 1), (0, 2), (0, 3)]) := by
  decide +kernel

/-- Symbolic checks of the `cappedLength` `simp`/`grind` API and clamped-regime theorems. -/
example (a m : ℕ) :
    cappedLength a 0 m = 0 ∧ cappedLength 0 a m = 0 ∧ cappedLength a m 0 = 0 := by
  simp only [cappedLength_zero_base, cappedLength_zero_left, cappedLength_zero_right, and_self]

example (nR nC a : ℕ) (edges : List (ℕ × ℕ)) :
    labelPass nR nC a 0 edges = ⟨List.replicate nR (some []), List.replicate nC (some [])⟩ ∧
    labelWords nR nC a 0 edges = (List.replicate nR [], List.replicate nC []) :=
  ⟨labelPass_eq_of_not_active (by omega), labelWords_eq_of_not_active (by omega)⟩

example (nR nC a r : ℕ) (edges : List (ℕ × ℕ)) (hgt : edges.length < r ^ a) :
    cappedLength a r edges.length = 0 ∧
    labelWords nR nC a r edges = (List.replicate nR [], List.replicate nC []) :=
  ⟨cappedLength_of_gt hgt, labelWords_eq_of_not_active (by omega)⟩

/-! ### Encoding word-preservation checks (#4385, Rule 5) -/

section Encodings

open Turing.MultiTapeTM

example (a r : ℕ) :
    encWordParams ⟨a, r⟩ = encProd encUnary encNat (a, r) := rfl

example (a r : ℕ) (inc : List (ℕ × ℕ)) :
    encLabelParams ⟨⟨a, r⟩, inc⟩ =
      encProd (encProd encUnary encNat) (encList (encProd encNat encNat)) ((a, r), inc) := rfl

example (nR nC a : ℕ) :
    encPackingDims ⟨nR, nC, a⟩ =
      encProd encUnary (encProd encUnary encUnary) (nR, (nC, a)) := rfl

example (nR nC a r : ℕ) (edges : List (ℕ × ℕ)) :
    encPackingInput ⟨⟨nR, nC, a⟩, r, edges⟩ =
      encProd (encProd encUnary (encProd encUnary encUnary))
        (encProd encNat (encList (encProd encNat encNat)))
        ((nR, (nC, a)), (r, edges)) := rfl

example (a r : ℕ) (rowWords colWords : List (List ℕ)) :
    encWordsHeader ⟨⟨a, r⟩, rowWords, colWords⟩ =
      encProd (encProd encUnary encNat)
        (encProd (encList (encList encNat)) (encList (encList encNat)))
        ((a, r), (rowWords, colWords)) := rfl

example (a r : ℕ) (rowWords colWords : List (List ℕ)) (edges : List (ℕ × ℕ)) :
    encWordsInput ⟨⟨⟨a, r⟩, rowWords, colWords⟩, edges⟩ =
      encProd
        (encProd (encProd encUnary encNat)
          (encProd (encList (encList encNat)) (encList (encList encNat))))
        (encList (encProd encNat encNat))
        (((a, r), (rowWords, colWords)), edges) := rfl

example (a r : ℕ) (inc : List (ℕ × ℕ)) (vs fs : List (Option (List ℕ)))
    (isCol : Bool) (idx : ℕ) :
    encStepIn ((⟨⟨a, r⟩, inc⟩, ⟨vs, fs⟩), (isCol, idx)) =
      encProd
        (encProd (encProd (encProd encUnary encNat) (encList (encProd encNat encNat)))
          (encProd (encList (encSilentOption (encList encNat)))
            (encList (encSilentOption (encList encNat)))))
        (encProd encBool encUnary)
        ((((a, r), inc), (vs, fs)), (isCol, idx)) := rfl

end Encodings

end CslibFrontierTests.PacketPackingNative
