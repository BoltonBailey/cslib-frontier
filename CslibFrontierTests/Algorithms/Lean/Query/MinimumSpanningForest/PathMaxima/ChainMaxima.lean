/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.PathMaxima.ChainMaxima
import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.KeyOracle

/-!
# Tests: chain maxima on a nested hierarchy of blocks

Concrete witnesses for `Cslib.Query.chainMaxima`, `Cslib.Query.IsChainMax`,
`Cslib.Query.chainMaxima_correct`, `Cslib.Query.countQueries_chainMaxima_le`, and
`Cslib.FreeM.tabulateList` on a three-level nested hierarchy with halving block counts:

* `level = 1` queries answered by the level-0 parent edge alone (even when higher levels carry
  heavier edges);
* two queries in the same level-0 block at different levels (`level = 2` and `level = 3`), one
  overtaken by the level-0 edge and the other keeping the heavier level-2 edge;
* negative witnesses for `IsChainMax` (out-of-range level, dominated edge, empty range);
* the comparison bound `4 * N 0 + 2 * qs.length` against every oracle.
-/

namespace CslibFrontierTests.Algorithms.Query.MinimumSpanningForest.PathMaxima.ChainMaxima

open Cslib Query

/-- Block labels on `Fin 5` across three levels:
* level `0`: four blocks `{0, 1} ↦ 0`, `{2} ↦ 1`, `{3} ↦ 2`, `{4} ↦ 3`;
* level `1`: two blocks `{0, 1, 2} ↦ 0`, `{3, 4} ↦ 1`;
* levels `≥ 2`: one block `0`. -/
private def lab : ℕ → Fin 5 → ℕ
  | 0, x => x.val - 1
  | 1, x => (x.val - 1) / 2
  | _ + 2, _ => 0

private theorem lab_nested :
    ∀ l (x y : Fin 5), lab l x = lab l y → lab (l + 1) x = lab (l + 1) y
  | 0, _, _, h => by simp only [lab] at h ⊢; rw [h]
  | _ + 1, _, _, _ => rfl

/-- Parent edges per `(level, block)`, using edge values directly as weights (`w = id`):
* level `0`: blocks `0, 1, 2, 3` have parent edges `5, 2, 9, 1`;
* level `1`: blocks `0, 1` have parent edges `3, 6`;
* level `2`: block `0` has parent edge `7`. -/
private def sel : ℕ → ℕ → Option ℕ
  | 0, 0 => some 5
  | 0, 1 => some 2
  | 0, 2 => some 9
  | 0, 3 => some 1
  | 1, 0 => some 3
  | 1, 1 => some 6
  | 2, 0 => some 7
  | _, _ => none

private def qs : List (ChainQuery (Fin 5)) :=
  [⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨1, 3⟩, ⟨3, 3⟩, ⟨4, 2⟩]

private theorem hK : ∀ h ∈ qs, h.level ≤ 3 := by
  intro h hq
  simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem hdef : ∀ h ∈ qs, ∀ l < h.level, (sel l (lab l h.point)).isSome := by
  intro h hq l hl
  simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only at hl
    (repeat (cases l with | zero => rfl | succ l => ?_))
    omega

private theorem eval_eq_of_unique {x : Fin 5} {j e₀ : ℕ} (hq : ⟨x, j⟩ ∈ qs) (hj : 0 < j)
    (huniq : ∀ e, IsChainMax lab sel id x 0 j e → e = e₀) :
    (chainMaxima lab sel qs 3).eval (LEQuery.keyOracle id) ⟨x, j⟩ = some e₀ := by
  obtain ⟨e, he, hmax⟩ :=
    chainMaxima_correct (LEQuery.keyOracle id) (LEQuery.keyOracle_le id) lab_nested hK hdef hq hj
  rwa [huniq e hmax] at he

/-- `level = 1` queries are answered by their level-0 parent edge alone (`2` for point `2`, not the
heavier higher-level edges `3` and `7`; `5` for point `0`, sharing block `0` with higher-level
queries). -/
example :
    (chainMaxima lab sel qs 3).eval (LEQuery.keyOracle id) ⟨2, 1⟩ = some 2 ∧
      (chainMaxima lab sel qs 3).eval (LEQuery.keyOracle id) ⟨0, 1⟩ = some 5 := by
  refine ⟨eval_eq_of_unique (by simp [qs]) (by omega) ?_,
    eval_eq_of_unique (by simp [qs]) (by omega) ?_⟩
  · rintro e ⟨⟨l, _, hl, hsel⟩, -⟩
    obtain rfl : l = 0 := by omega
    simpa [lab, sel] using hsel.symm
  · rintro e ⟨⟨l, _, hl, hsel⟩, -⟩
    obtain rfl : l = 0 := by omega
    simpa [lab, sel] using hsel.symm

/-- Two queries in the same level-0 block (`0`) at different levels: `⟨0, 2⟩` is overtaken by the
level-0 edge `5` (`5 > 3`), while `⟨1, 3⟩` keeps the heavier level-2 edge `7` (`7 > 5`). -/
example :
    (chainMaxima lab sel qs 3).eval (LEQuery.keyOracle id) ⟨0, 2⟩ = some 5 ∧
      (chainMaxima lab sel qs 3).eval (LEQuery.keyOracle id) ⟨1, 3⟩ = some 7 := by
  refine ⟨eval_eq_of_unique (by simp [qs]) (by omega) ?_,
    eval_eq_of_unique (by simp [qs]) (by omega) ?_⟩
  · rintro e ⟨⟨l, _, hl, hsel⟩, hmax⟩
    have hge : 5 ≤ e := hmax 0 (by omega) (by omega) 5 rfl
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> (simp [lab, sel] at hsel; omega)
  · rintro e ⟨⟨l, _, hl, hsel⟩, hmax⟩
    have hge : 7 ≤ e := hmax 2 (by omega) (by omega) 7 rfl
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
      (simp [lab, sel] at hsel; omega)

/-- A `level = 3` query where the level-0 edge (`9`) overtakes higher levels (`6`, `7`), and a
`level = 2` query where the level-1 edge (`6`) beats the level-0 edge (`1`). -/
example :
    (chainMaxima lab sel qs 3).eval (LEQuery.keyOracle id) ⟨3, 3⟩ = some 9 ∧
      (chainMaxima lab sel qs 3).eval (LEQuery.keyOracle id) ⟨4, 2⟩ = some 6 := by
  refine ⟨eval_eq_of_unique (by simp [qs]) (by omega) ?_,
    eval_eq_of_unique (by simp [qs]) (by omega) ?_⟩
  · rintro e ⟨⟨l, _, hl, hsel⟩, hmax⟩
    have hge : 9 ≤ e := hmax 0 (by omega) (by omega) 9 rfl
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
      (simp [lab, sel] at hsel; omega)
  · rintro e ⟨⟨l, _, hl, hsel⟩, hmax⟩
    have hge : 6 ≤ e := hmax 1 (by omega) (by omega) 6 rfl
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> (simp [lab, sel] at hsel; omega)

/-- Negative witnesses for `IsChainMax`: an edge from level `1` does not witness a `level = 1`
query, a dominated edge does not witness a `level = 3` query, and an empty range has no maximum. -/
example :
    ¬ IsChainMax lab sel id 2 0 1 3 ∧
      ¬ IsChainMax lab sel id 1 0 3 5 ∧
      ¬ ∃ e, IsChainMax lab sel id 0 0 0 e := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨l, _, hl, hsel⟩, -⟩
    obtain rfl : l = 0 := by omega
    simp [lab, sel] at hsel
  · rintro ⟨-, hmax⟩
    have : 7 ≤ 5 := hmax 2 (by omega) (by omega) 7 rfl
    omega
  · rintro ⟨e, ⟨l, _, hl, -⟩, -⟩
    omega

/-- The halving comparison bound applies against every oracle: with `N l = 4 / 2 ^ l`, at most
`4 * 4 + 2 * 6 = 28` comparisons are made. -/
example (oracle : {ι : Type} → LEQuery ℕ ι → ι) :
    (chainMaxima lab sel qs 3).countQueries oracle ≤ 28 := by
  let N : ℕ → ℕ := fun l => 4 / 2 ^ l
  have hN : ∀ l < 3, ∃ s : Finset ℕ, s.card ≤ N l ∧
      ∀ h ∈ qs, l + 1 < h.level → lab l h.point ∈ s := by
    intro l hl
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
    · refine ⟨{0, 1, 2, 3}, by decide, fun h _ _ => ?_⟩
      have := h.point.isLt
      simp only [lab, Finset.mem_insert, Finset.mem_singleton]
      omega
    · refine ⟨{0, 1}, by decide, fun h _ _ => ?_⟩
      have := h.point.isLt
      simp only [lab, Finset.mem_insert, Finset.mem_singleton]
      omega
    · refine ⟨∅, by decide, fun h hq hlev => ?_⟩
      have := hK h hq
      omega
  have hhalf : ∀ l, 2 * N (l + 1) ≤ N l := fun l => by
    dsimp only [N]
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ 2
  exact (countQueries_chainMaxima_le lab sel qs oracle hN hhalf).trans (by decide)

/-- `FreeM.tabulateList` records results on keys in the list, returns `none` off the list, and sums
the per-key query counts. -/
example (oracle : {ι : Type} → LEQuery ℕ ι → ι) :
    let prog := FreeM.tabulateList (fun k : ℕ => LEQuery.ask k (k + 1)) [2, 5]
    prog.eval oracle 2 = some (oracle (.le 2 3)) ∧
      prog.eval oracle 4 = none ∧
      prog.countQueries oracle = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [FreeM.eval_tabulateList]
  · simp [FreeM.eval_tabulateList]
  · simp [FreeM.countQueries_eq_cost_one, FreeM.cost_tabulateList]

end CslibFrontierTests.Algorithms.Query.MinimumSpanningForest.PathMaxima.ChainMaxima
