/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Pebbling.BinaryTree
import CslibFrontier.Computability.Pebbling.BlackWhiteSliding
import CslibFrontier.Computability.Pebbling.BlackWhitePyramid
import CslibFrontier.Computability.Pebbling.Reversible
import CslibFrontier.Computability.Pebbling.Descending
import Mathlib.Tactic.FinCases

/-!
# Black pebbling: pyramids, binary trees, descending walks, and Savitch words

Concrete instances of the pebbling prices for pyramids and complete binary trees (meeting prices
and failing with one pebble fewer), an explicit run, evaluating a descending computation along a
pebbling walk via `tableStep`, and Savitch's midpoint recursion on indicator words.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Pebbling

open Cslib Cslib.Pebbling

/-- Cook's theorem at height `2`: four pebbles suffice for the sink of `Π_2`. -/
example : BlackPebblable (pyramid 2) 4 (PyramidVertex.top 2) :=
  blackPebblable_pyramid (PyramidVertex.top 2)

/-- Three pebbles do not suffice for the sink of `Π_2`. -/
example : ¬ BlackPebblable (pyramid 2) 3 (PyramidVertex.top 2) := fun h =>
  absurd (PyramidVertex.le_of_blackPebblable (by decide) h) (by decide)

example : blackPebblingPrice (pyramid 2) (PyramidVertex.top 2) = 4 :=
  blackPebblingPrice_pyramid_top (by decide)

/-- A middle vertex of `Π_5` at level `3` has price `5`. -/
example : blackPebblingPrice (pyramid 5) ⟨3, 1, by decide⟩ = 5 :=
  blackPebblingPrice_pyramid _ (by decide)

/-- The sources of a pyramid have price `1`. -/
example : blackPebblingPrice (pyramid 4) ⟨0, 2, by decide⟩ = 1 :=
  blackPebblingPrice_eq_one_of_source fun u hu => by
    simp only [pyramid_adj] at hu
    omega

/-- The complete binary tree of height `3` has price `5`. -/
example : blackPebblingPrice (completeBinaryTree 3) (BinaryTreeVertex.root 3) = 5 :=
  blackPebblingPrice_completeBinaryTree_root (by decide)

/-- Four pebbles do not suffice for the root of `T_3`. -/
example : ¬ BlackPebblable (completeBinaryTree 3) 4 (BinaryTreeVertex.root 3) := fun h =>
  absurd ((forcesPebbles_completeBinaryTree _ (by decide)).le_of_blackPebblable
    (unblocked_completeBinaryTree_empty _) h) (by decide)

/-- The right child of the root of `T_3` has price `4`. -/
example : blackPebblingPrice (completeBinaryTree 3) ⟨[true], by decide⟩ = 4 :=
  blackPebblingPrice_completeBinaryTree _ (by decide)

/-- The two sources of `Π_1`. -/
private def left : PyramidVertex 1 := ⟨0, 0, by decide⟩

/-- The right source of `Π_1`. -/
private def right : PyramidVertex 1 := ⟨0, 1, by decide⟩

/-- An explicit three-pebble run on `Π_1`: pebble both sources, then the sink. -/
example : (blackPebbleGame (pyramid 1) 3).MTr ∅
    [.place left, .place right, .place (PyramidVertex.top 1)]
    {PyramidVertex.top 1, right, left} := by
  refine .stepL ⟨.place fun u hu => ?_, by decide⟩ <|
    .stepL ⟨.place fun u hu => ?_, (Finset.card_insert_le _ _).trans (by simp)⟩ <|
    .stepL ⟨.place fun u hu => ?_,
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))⟩ .refl
  all_goals simp only [pyramid_adj, left, right, PyramidVertex.top] at hu
  · omega
  · omega
  · simp only [Finset.mem_insert, PyramidVertex.ext_iff, left, right]
    omega

/-- The self-loop graph on `Unit`: `()` is its own predecessor, so no finite black or reversible
pebble budget ever places a pebble on `()`. -/
private def selfLoopDigraph : Digraph Unit where
  Adj _ _ := True

private theorem not_blackPebblable_selfLoop (s : ℕ) : ¬ BlackPebblable selfLoopDigraph s () := by
  rintro ⟨ms, C, htr, hmem⟩
  have hinv : ∀ {A B : Finset Unit} {ms : List (Move Unit)},
      (blackPebbleGame selfLoopDigraph s).MTr A ms B → () ∉ A → () ∉ B := by
    intro A B ms h
    induction h with
    | refl => exact id
    | stepL hstep _ ih =>
      intro hA
      apply ih
      cases hstep.1 with
      | place hpred => exact absurd (hpred () trivial) hA
      | remove => exact fun h => hA (Finset.mem_of_mem_erase h)
  exact hinv htr (Finset.notMem_empty ()) hmem

/-- On a self-loop, black, reversible, and persistent reversible pebbling prices are all `⊤`. -/
example : blackPebblingPrice selfLoopDigraph () = ⊤ ∧
    reversiblePebblingPrice selfLoopDigraph () = ⊤ ∧
    persistentReversiblePebblingPrice selfLoopDigraph () = ⊤ := by
  have hb : blackPebblingPrice selfLoopDigraph () = ⊤ :=
    blackPebblingPrice_eq_top_iff.2 not_blackPebblable_selfLoop
  have hr : reversiblePebblingPrice selfLoopDigraph () = ⊤ :=
    top_unique (hb ▸ blackPebblingPrice_le_reversiblePebblingPrice)
  have hpr : persistentReversiblePebblingPrice selfLoopDigraph () = ⊤ :=
    top_unique (hr ▸ reversiblePebblingPrice_le_persistentReversiblePebblingPrice)
  exact ⟨hb, hr, hpr⟩

/-- The complete digraph on `ℕ`: every vertex has infinitely many predecessors, so no finite
configuration covers all predecessors of `0` and all five pebbling prices of `0` are `⊤`. -/
private def completeNatDigraph : Digraph ℕ where
  Adj _ _ := True

private theorem not_blackWhitePebblable_completeNat (s : ℕ) :
    ¬ BlackWhitePebblable completeNatDigraph s 0 := by
  rintro ⟨ms₁, ms₂, C, h₁, hmem, h₂⟩
  have hnoBlack : ∀ {A B : BWConfig ℕ} {ms : List (BWMove ℕ)},
      (blackWhitePebbleGame completeNatDigraph s).MTr A ms B → 0 ∉ A.black → 0 ∉ B.black := by
    intro A B ms h
    induction h with
    | refl => exact id
    | @stepL C' _ _ _ _ hstep _ ih =>
      intro hA
      apply ih
      cases hstep.1 with
      | placeBlack hpred =>
        obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset C'.pebbles
        exact absurd (hpred u trivial) hu
      | removeBlack => exact fun h => hA (Finset.mem_of_mem_erase h)
      | placeWhite => exact hA
      | removeWhite => exact hA
  have hkeepWhite : ∀ {A B : BWConfig ℕ} {ms : List (BWMove ℕ)},
      (blackWhitePebbleGame completeNatDigraph s).MTr A ms B → 0 ∈ A.white → 0 ∈ B.white := by
    intro A B ms h
    induction h with
    | refl => exact id
    | @stepL C' _ _ _ _ hstep _ ih =>
      intro hA
      apply ih
      cases hstep.1 with
      | placeBlack => exact hA
      | removeBlack => exact hA
      | placeWhite => exact Finset.mem_insert_of_mem hA
      | removeWhite hpred =>
        obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset C'.pebbles
        exact absurd (hpred u trivial) hu
  have hnotB : 0 ∉ C.black := hnoBlack h₁ (Finset.notMem_empty 0)
  have hW : 0 ∈ C.white := (Finset.mem_union.1 hmem).resolve_left hnotB
  exact Finset.notMem_empty 0 (hkeepWhite h₂ hW)

/-- On an infinite-in-degree vertex, all five pebbling prices equal `⊤`. -/
example : blackWhitePebblingPrice completeNatDigraph 0 = ⊤ ∧
    persistentBlackWhitePebblingPrice completeNatDigraph 0 = ⊤ ∧
    blackPebblingPrice completeNatDigraph 0 = ⊤ ∧
    reversiblePebblingPrice completeNatDigraph 0 = ⊤ ∧
    persistentReversiblePebblingPrice completeNatDigraph 0 = ⊤ := by
  have hbw : blackWhitePebblingPrice completeNatDigraph 0 = ⊤ :=
    blackWhitePebblingPrice_eq_top_iff.2 not_blackWhitePebblable_completeNat
  have hpbw : persistentBlackWhitePebblingPrice completeNatDigraph 0 = ⊤ :=
    top_unique (hbw ▸ blackWhitePebblingPrice_le_persistentBlackWhitePebblingPrice)
  have hb : blackPebblingPrice completeNatDigraph 0 = ⊤ :=
    top_unique (hpbw ▸ persistentBlackWhitePebblingPrice_le_blackPebblingPrice)
  have hr : reversiblePebblingPrice completeNatDigraph 0 = ⊤ :=
    top_unique (hb ▸ blackPebblingPrice_le_reversiblePebblingPrice)
  have hpr : persistentReversiblePebblingPrice completeNatDigraph 0 = ⊤ :=
    top_unique (hr ▸ reversiblePebblingPrice_le_persistentReversiblePebblingPrice)
  exact ⟨hbw, hpbw, hb, hr, hpr⟩

/-- Positive visiting-compression witness: `Π_2` has non-sliding visiting price `3`, so
`blackWhitePebblable_to_sliding` yields a `2`-pebble sliding visiting pebbling of its sink
even though `2` non-sliding pebbles do not suffice. -/
example : SlidingBlackWhitePebblable (pyramid 2) 2 (PyramidVertex.top 2) ∧
    ¬ BlackWhitePebblable (pyramid 2) 2 (PyramidVertex.top 2) := by
  have hAcyc : ∀ x : PyramidVertex 2, ¬ Relation.TransGen (pyramid 2).Adj x x := by
    have hlt : ∀ {a b : PyramidVertex 2},
        Relation.TransGen (pyramid 2).Adj a b → a.level < b.level := by
      intro a b hab
      induction hab with
      | single h =>
        have := (pyramid_adj.1 h).1
        omega
      | tail _ h ih =>
        have := (pyramid_adj.1 h).1
        omega
    exact fun x hx => Nat.lt_irrefl _ (hlt hx)
  have hpred : ∃ u, (pyramid 2).Adj u (PyramidVertex.top 2) :=
    ⟨⟨1, 0, by decide⟩, pyramid_adj.2 ⟨rfl, .inl rfl⟩⟩
  exact ⟨blackWhitePebblable_to_sliding hAcyc hpred
      (blackWhitePebblable_pyramid (PyramidVertex.top 2) (by decide)),
    fun h => absurd (PyramidVertex.le_of_blackWhitePebblable (by decide) h) (by decide)⟩

/-- Negative witness for the non-source hypothesis: on the 1-vertex source DAG, the unique
vertex has a `1`-pebble non-sliding visiting pebbling (`s + 1 = 1`) but cannot be
sliding-visited with `s = 0` pebbles. -/
example : BlackWhitePebblable ({ Adj := fun _ _ => False } : Digraph Unit) 1 () ∧
    ¬ SlidingBlackWhitePebblable ({ Adj := fun _ _ => False } : Digraph Unit) 0 () := by
  refine ⟨?_, fun h => absurd h.one_le (by decide)⟩
  refine ⟨[.placeBlack ()], [.removeBlack ()], ⟨{()}, ∅⟩,
    .stepL ⟨.placeBlack fun _ h => h.elim, by simp [BWConfig.card]⟩ .refl,
    by simp [BWConfig.pebbles],
    .stepL ⟨by
      simpa [BWConfig.empty] using
        (BlackWhiteStep.removeBlack (G := ({ Adj := fun _ _ => False } : Digraph Unit))
          (C := ⟨{()}, ∅⟩) (v := ())),
      by simp [BWConfig.card]⟩ .refl⟩

end CslibFrontierTests.Pebbling

namespace CslibFrontierTests.PebblingDescending

open Cslib.BitString Cslib.Pebbling Cslib.Pebbling.Descending

/-- Children `i - 1` and `i - 2`. -/
private def child (i : ℕ) (a : Fin 2) : ℕ := if a = 0 then i - 1 else i - 2

/-- Each gate adds its two arguments. -/
private def gates (_ : ℕ) (x : Fin 2 → ℕ) : ℕ := x 0 + x 1

/-- The values of the computation. -/
private def value (i : ℕ) : ℕ := [1, 2, 3, 5].getD i 0

/-- The walk of indicator words. -/
private def walk (j : ℕ) : List Bool :=
  [[false, false, false, false], [true, false, false, false], [true, true, false, false],
    [true, true, true, false], [false, true, true, false], [false, true, true, true],
    [false, false, true, true], [false, false, false, true]].getD j []

/-- The tables along the walk, with room for three entries. -/
private def tables : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 => tableStep child gates 1 3 (walk j) (walk (j + 1)) (tables j)

private theorem child_lt : ∀ i, 0 < i → ∀ a, child i a < i := by
  intro i hi a
  unfold child
  split_ifs <;> omega

private theorem value_succ :
    ∀ i, 0 < i → i < 4 → value i = gates i fun a => value (child i a) := by
  have h : ∀ i < 4, 0 < i → value i = gates i fun a => value (child i a) := by decide
  exact fun i hi h4 => h i h4 hi

-- Every step of the walk is a legal move with at most three pebbles, and it ends at `{3}`.
private theorem walk_legal : ∀ j < 7, walk j = walk (j + 1) ∨
    wordStep (ready child) 3 (walk j) (walk (j + 1)) = true := by
  decide

private theorem walk_end : walk 7 = indicatorList ({3} : Finset (Fin 4)) := by
  rw [indicatorList_singleton]
  decide

-- The correctness theorem returns the value of index `3`.
example : (tables 7).lookup 3 = some 5 :=
  lookup_eq_of_tableStep (N := 4) child gates 1 child_lt rfl value_succ walk tables 7
    (by decide) rfl walk_legal rfl (fun _ _ => rfl) (v := 3) walk_end

-- The same value, computed directly; the table never holds more than three entries.
example : (tables 7).lookup 3 = some 5 ∧ ∀ j ≤ 7, (tables j).length ≤ 3 := by
  decide

-- The dependency graph is a DAG of in-degree at most two.
example : WellFounded (graph (N := 4) child).Adj ∧
    ∀ v : Fin 4, {u | (graph child).Adj u v}.ncard ≤ 2 :=
  ⟨wellFounded_graph child child_lt, ncard_graph_adj_le child⟩

end CslibFrontierTests.PebblingDescending

namespace CslibFrontierTests.PebblingWords

open Cslib.BitString Cslib.Pebbling Cslib.Reachability

/-- The path `0 → 1`. -/
private def path : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

/-- Vertex `1` is ready when bit `0` is set; vertex `0` is a source. -/
private def ready (w : List Bool) (i : ℕ) : Bool := i != 1 || w.getD 0 false

private theorem ready_iff (C : Finset (Fin 2)) (i : Fin 2) :
    ready (indicatorList C) i = true ↔ ∀ u, path.Adj u i → u ∈ C := by
  have h0 := getD_indicatorList C 0
  simp only [Fin.val_zero] at h0
  simp only [ready, h0]
  fin_cases i <;> simp [path]

-- Two pebbles suffice for vertex `1`.
example : BlackPebblable path 2 1 :=
  (reach_wordStep_iff_blackPebblable ready_iff).1 (by rw [indicatorList_singleton]; decide)

-- One pebble does not.
example : ¬ BlackPebblable path 1 1 := fun h => by
  have := (reach_wordStep_iff_blackPebblable ready_iff).2 h
  rw [indicatorList_singleton] at this
  revert this
  decide

end CslibFrontierTests.PebblingWords
