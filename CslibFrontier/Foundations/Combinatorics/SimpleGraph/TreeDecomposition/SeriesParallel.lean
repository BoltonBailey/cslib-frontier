/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
import CslibFrontier.Tactic.FinsetCard

/-!
# Two-terminal series-parallel (TTSP) graphs and treewidth at most 2

Defines Duffin two-terminal series-parallel (TTSP) graph specifications
(`Cslib.ForMathlib.SimpleGraph.SeriesParallelSpec`) built inductively from a single edge by series
and parallel composition, proves that every TTSP graph admits a nice tree decomposition of width at
most `2` (`Cslib.ForMathlib.SimpleGraph.SeriesParallelSpec.treewidth_le_two`), and defines
Duffin-TTSP embeddability (`Cslib.ForMathlib.SimpleGraph.IsSeriesParallel`) with
`Cslib.ForMathlib.SimpleGraph.IsSeriesParallel.treewidth_le_two`.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.SeriesParallelSpec`: syntax tree of a two-terminal series-parallel
  graph with source `0` and sink `1`.
* `Cslib.ForMathlib.SimpleGraph.SeriesParallelSpec.seriesLeftMap`, `seriesRightMap`,
  `parallelLeftMap`, `parallelRightMap`: canonical vertex embeddings for series and parallel
  composition.
* `Cslib.ForMathlib.SimpleGraph.SeriesParallelSpec.toSimpleGraph`: underlying undirected simple
  graph on `Fin (sp.internalCount + 2)`, characterized by `toSimpleGraph_edge_adj`,
  `toSimpleGraph_series_adj`, and `toSimpleGraph_parallel_adj`.
* `Cslib.ForMathlib.SimpleGraph.IsSeriesParallel`: predicate that a simple graph admits an injective
  graph homomorphism into some `SeriesParallelSpec.toSimpleGraph`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.SeriesParallelSpec.treewidth_le_two`: every TTSP graph has
  `treewidth ≤ 2`.
* `Cslib.ForMathlib.SimpleGraph.IsSeriesParallel.treewidth_le_two`: every Duffin-TTSP graph has
  `treewidth ≤ 2`.
-/

public section

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

/-- Syntax tree of a two-terminal series-parallel (TTSP) graph with designated source `0` and
sink `1`. -/
inductive SeriesParallelSpec : Type where
  /-- A single edge connecting source `0` to sink `1`. -/
  | edge : SeriesParallelSpec
  /-- Series composition identifying the sink of `left` with the source of `right`. -/
  | series (left right : SeriesParallelSpec) : SeriesParallelSpec
  /-- Parallel composition identifying both terminals of `left` and `right`. -/
  | parallel (left right : SeriesParallelSpec) : SeriesParallelSpec
  deriving DecidableEq, Repr

namespace SeriesParallelSpec

/-- Number of non-terminal (internal) vertices of a TTSP graph. Total vertex count is
`internalCount + 2`, with `0` the source and `1` the sink. -/
@[expose] def internalCount : SeriesParallelSpec → ℕ
  | .edge => 0
  | .series left right => left.internalCount + 1 + right.internalCount
  | .parallel left right => left.internalCount + right.internalCount

/-- Left embedding for series composition: `0 ↦ 0`, `1 ↦ 2 + left.internalCount`, internal
vertex `2 + i ↦ 2 + i`. -/
@[expose] def seriesLeftMap (left right : SeriesParallelSpec) :
    Fin (left.internalCount + 2) → Fin ((series left right).internalCount + 2) := fun v =>
  if v.val = 0 then ⟨0, by simp [internalCount]⟩
  else if v.val = 1 then ⟨2 + left.internalCount, by simp [internalCount]; omega⟩
  else ⟨v.val, by have := v.isLt; simp [internalCount]; omega⟩

/-- Right embedding for series composition: `0 ↦ 2 + left.internalCount`, `1 ↦ 1`, internal
vertex `2 + j ↦ 3 + left.internalCount + j`. -/
@[expose] def seriesRightMap (left right : SeriesParallelSpec) :
    Fin (right.internalCount + 2) → Fin ((series left right).internalCount + 2) := fun v =>
  if v.val = 0 then ⟨2 + left.internalCount, by simp [internalCount]; omega⟩
  else if v.val = 1 then ⟨1, by simp [internalCount]⟩
  else ⟨left.internalCount + 1 + v.val, by have := v.isLt; simp [internalCount]; omega⟩

/-- Left embedding for parallel composition: `v ↦ v`. -/
@[expose] def parallelLeftMap (left right : SeriesParallelSpec) :
    Fin (left.internalCount + 2) → Fin ((parallel left right).internalCount + 2) := fun v =>
  ⟨v.val, by have := v.isLt; simp [internalCount]; omega⟩

/-- Right embedding for parallel composition: `0 ↦ 0`, `1 ↦ 1`, internal vertex
`2 + j ↦ 2 + left.internalCount + j`. -/
@[expose] def parallelRightMap (left right : SeriesParallelSpec) :
    Fin (right.internalCount + 2) → Fin ((parallel left right).internalCount + 2) := fun v =>
  if v.val = 0 then ⟨0, by simp [internalCount]⟩
  else if v.val = 1 then ⟨1, by simp [internalCount]⟩
  else ⟨left.internalCount + v.val, by have := v.isLt; simp [internalCount]; omega⟩

private theorem seriesLeftMap_injective (left right : SeriesParallelSpec) :
    Function.Injective (seriesLeftMap left right) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [seriesLeftMap] at hv
  split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)

private theorem seriesRightMap_injective (left right : SeriesParallelSpec) :
    Function.Injective (seriesRightMap left right) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [seriesRightMap] at hv
  split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)

private theorem parallelLeftMap_injective (left right : SeriesParallelSpec) :
    Function.Injective (parallelLeftMap left right) := fun _ _ h =>
  Fin.ext (congrArg Fin.val h : _)

private theorem parallelRightMap_injective (left right : SeriesParallelSpec) :
    Function.Injective (parallelRightMap left right) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [parallelRightMap] at hv
  split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)

/-- Adjacency relation of a TTSP specification on `Fin (sp.internalCount + 2)`. -/
private def toAdj : (sp : SeriesParallelSpec) →
    Fin (sp.internalCount + 2) → Fin (sp.internalCount + 2) → Prop
  | .edge, u, v => (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)
  | .series left right, u, v =>
      (∃ a b, left.toAdj a b ∧
        seriesLeftMap left right a = u ∧ seriesLeftMap left right b = v) ∨
      (∃ a b, right.toAdj a b ∧
        seriesRightMap left right a = u ∧ seriesRightMap left right b = v)
  | .parallel left right, u, v =>
      (∃ a b, left.toAdj a b ∧
        parallelLeftMap left right a = u ∧ parallelLeftMap left right b = v) ∨
      (∃ a b, right.toAdj a b ∧
        parallelRightMap left right a = u ∧ parallelRightMap left right b = v)

private theorem toAdj_symm (sp : SeriesParallelSpec) {u v : Fin (sp.internalCount + 2)}
    (h : sp.toAdj u v) : sp.toAdj v u := by
  induction sp with
  | edge => exact h.symm.imp And.symm And.symm
  | series _ _ ihL ihR | parallel _ _ ihL ihR =>
    exact h.imp
      (fun ⟨a, b, hab, ha, hb⟩ => ⟨b, a, ihL hab, hb, ha⟩)
      (fun ⟨a, b, hab, ha, hb⟩ => ⟨b, a, ihR hab, hb, ha⟩)

private theorem toAdj_irrefl (sp : SeriesParallelSpec) (u : Fin (sp.internalCount + 2)) :
    ¬sp.toAdj u u := by
  induction sp with
  | edge => rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
  | series left right ihL ihR =>
    rintro (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩)
    · exact ihL a (seriesLeftMap_injective left right (ha.trans hb.symm) ▸ hab)
    · exact ihR a (seriesRightMap_injective left right (ha.trans hb.symm) ▸ hab)
  | parallel left right ihL ihR =>
    rintro (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩)
    · exact ihL a (parallelLeftMap_injective left right (ha.trans hb.symm) ▸ hab)
    · exact ihR a (parallelRightMap_injective left right (ha.trans hb.symm) ▸ hab)

/-- Underlying undirected simple graph of a TTSP specification on `Fin (sp.internalCount + 2)`,
with `0` as source and `1` as sink. -/
def toSimpleGraph (sp : SeriesParallelSpec) :
    SimpleGraph (Fin (sp.internalCount + 2)) where
  Adj := sp.toAdj
  symm := ⟨fun _ _ h => toAdj_symm sp h⟩
  loopless := ⟨fun u h => toAdj_irrefl sp u h⟩

/-- Adjacency characterization for the single-edge TTSP graph `.edge`: source `0` and sink `1` are
adjacent and no other pair is adjacent. -/
@[simp] theorem toSimpleGraph_edge_adj {u v : Fin (edge.internalCount + 2)} :
    edge.toSimpleGraph.Adj u v ↔ (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) :=
  Iff.rfl

/-- Adjacency characterization for series composition `.series left right`: two vertices are
adjacent iff they are images of an adjacent pair under `seriesLeftMap` or `seriesRightMap`. -/
@[simp] theorem toSimpleGraph_series_adj {left right : SeriesParallelSpec}
    {u v : Fin ((series left right).internalCount + 2)} :
    (series left right).toSimpleGraph.Adj u v ↔
      (∃ a b, left.toSimpleGraph.Adj a b ∧
        seriesLeftMap left right a = u ∧ seriesLeftMap left right b = v) ∨
      (∃ a b, right.toSimpleGraph.Adj a b ∧
        seriesRightMap left right a = u ∧ seriesRightMap left right b = v) :=
  Iff.rfl

/-- Adjacency characterization for parallel composition `.parallel left right`: two vertices are
adjacent iff they are images of an adjacent pair under `parallelLeftMap` or `parallelRightMap`. -/
@[simp] theorem toSimpleGraph_parallel_adj {left right : SeriesParallelSpec}
    {u v : Fin ((parallel left right).internalCount + 2)} :
    (parallel left right).toSimpleGraph.Adj u v ↔
      (∃ a b, left.toSimpleGraph.Adj a b ∧
        parallelLeftMap left right a = u ∧ parallelLeftMap left right b = v) ∨
      (∃ a b, right.toSimpleGraph.Adj a b ∧
        parallelRightMap left right a = u ∧ parallelRightMap left right b = v) :=
  Iff.rfl

/-- Core `NiceTree` for a TTSP graph whose root bag is `{0, 1}` and whose maximum bag size is at
most `3` (width at most `2`). -/
private def toNiceTreeCore : (sp : SeriesParallelSpec) → NiceTree (Fin (sp.internalCount + 2))
  | .edge => .introduce ⟨0, by decide⟩ (.introduce ⟨1, by decide⟩ .leaf)
  | .series left right =>
    let mid : Fin ((series left right).internalCount + 2) :=
      ⟨2 + left.internalCount, by simp [internalCount]; omega⟩
    let src : Fin ((series left right).internalCount + 2) := ⟨0, by simp [internalCount]⟩
    let snk : Fin ((series left right).internalCount + 2) := ⟨1, by simp [internalCount]⟩
    let tL := left.toNiceTreeCore.map (seriesLeftMap left right)
    let tR := right.toNiceTreeCore.map (seriesRightMap left right)
    .forget mid (.join (.introduce snk tL) (.introduce src tR))
  | .parallel left right =>
    let tL := left.toNiceTreeCore.map (parallelLeftMap left right)
    let tR := right.toNiceTreeCore.map (parallelRightMap left right)
    .join tL tR

private theorem bag_map_pair {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : NiceTree α} {f : α → β} (hf : Function.Injective f) {a b : α}
    (hbag : t.bag = {a, b}) : (t.map f).bag = {f a, f b} := by
  rw [NiceTree.bag_map hf, hbag, Finset.image_insert, Finset.image_singleton]

private theorem coversFinset_map_pair {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : NiceTree α} {f : α → β} (hf : Function.Injective f) {a b : α}
    (hc : t.CoversFinset {a, b}) : (t.map f).CoversFinset {f a, f b} := by
  simpa only [Finset.image_insert, Finset.image_singleton] using NiceTree.coversFinset_map hf hc

private theorem bag_toNiceTreeCore (sp : SeriesParallelSpec) :
    sp.toNiceTreeCore.bag =
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (sp.internalCount + 2))) := by
  induction sp with
  | edge => rfl
  | series left right ihL _ =>
    ext w
    simp only [toNiceTreeCore, NiceTree.bag,
      bag_map_pair (seriesLeftMap_injective left right) ihL,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, ne_eq, Fin.ext_iff,
      seriesLeftMap, Nat.one_ne_zero, ↓reduceIte]
    exact ⟨by tauto, fun h => ⟨by rcases h with h | h <;> omega, by tauto⟩⟩
  | parallel left right ihL _ =>
    rw [toNiceTreeCore, NiceTree.bag, bag_map_pair (parallelLeftMap_injective left right) ihL]
    rfl

private theorem maxBagCard_toNiceTreeCore (sp : SeriesParallelSpec) :
    sp.toNiceTreeCore.maxBagCard ≤ 3 := by
  have hbag_le {sp' : SeriesParallelSpec} {β : Type} [DecidableEq β]
      {f : Fin (sp'.internalCount + 2) → β} (hf : Function.Injective f) :
      (sp'.toNiceTreeCore.map f).bag.card ≤ 2 :=
    bag_map_pair hf sp'.bag_toNiceTreeCore ▸ Finset.card_le_two
  induction sp with
  | edge => decide
  | series left right ihL ihR =>
    have hL := hbag_le (seriesLeftMap_injective left right)
    have hR := hbag_le (seriesRightMap_injective left right)
    simp only [toNiceTreeCore, NiceTree.maxBagCard, NiceTree.bag,
      NiceTree.maxBagCard_map (seriesLeftMap_injective left right),
      NiceTree.maxBagCard_map (seriesRightMap_injective left right), max_le_iff]
    exact ⟨by finset_card, by finset_card, ⟨by finset_card, ihL⟩, by finset_card, ihR⟩
  | parallel left right ihL ihR =>
    have hL := hbag_le (parallelLeftMap_injective left right)
    simp only [toNiceTreeCore, NiceTree.maxBagCard,
      NiceTree.maxBagCard_map (parallelLeftMap_injective left right),
      NiceTree.maxBagCard_map (parallelRightMap_injective left right), max_le_iff]
    exact ⟨by omega, ihL, ihR⟩

private theorem mem_subtreeVerts_toNiceTreeCore (sp : SeriesParallelSpec)
    (v : Fin (sp.internalCount + 2)) : v ∈ sp.toNiceTreeCore.subtreeVerts := by
  induction sp with
  | edge => fin_cases v <;> simp [toNiceTreeCore, NiceTree.subtreeVerts]
  | series left right ihL ihR =>
    simp only [toNiceTreeCore, NiceTree.subtreeVerts, Finset.mem_union, Finset.mem_insert,
      NiceTree.subtreeVerts_map, Finset.mem_image]
    by_cases h1 : v.val = 1
    · exact Or.inl (Or.inl (Fin.ext h1))
    by_cases hL : v.val < left.internalCount + 2
    · refine Or.inl (Or.inr ⟨⟨v.val, hL⟩, ihL _, Fin.ext ?_⟩)
      by_cases h0 : v.val = 0 <;> simp [seriesLeftMap, h0, h1]
    by_cases hm : v.val = left.internalCount + 2
    · refine Or.inl (Or.inr ⟨⟨1, by omega⟩, ihL _, Fin.ext ?_⟩)
      simp only [seriesLeftMap, Nat.one_ne_zero, ↓reduceIte]
      omega
    · have hv : v.val < left.internalCount + 1 + right.internalCount + 2 := v.isLt
      refine Or.inr (Or.inr ⟨⟨v.val - (left.internalCount + 1), by omega⟩, ihR _, Fin.ext ?_⟩)
      dsimp only [seriesRightMap]
      split_ifs <;> dsimp only <;> omega
  | parallel left right ihL ihR =>
    simp only [toNiceTreeCore, NiceTree.subtreeVerts, Finset.mem_union,
      NiceTree.subtreeVerts_map, Finset.mem_image]
    by_cases hL : v.val < left.internalCount + 2
    · exact Or.inl ⟨⟨v.val, hL⟩, ihL _, Fin.ext rfl⟩
    · have hv : v.val < left.internalCount + right.internalCount + 2 := v.isLt
      refine Or.inr ⟨⟨v.val - left.internalCount, by omega⟩, ihR _, Fin.ext ?_⟩
      dsimp only [parallelRightMap]
      split_ifs <;> dsimp only <;> omega

private theorem coversFinset_toNiceTreeCore (sp : SeriesParallelSpec)
    {u v : Fin (sp.internalCount + 2)} (huv : sp.toSimpleGraph.Adj u v) :
    sp.toNiceTreeCore.CoversFinset {u, v} := by
  induction sp with
  | edge =>
    exact NiceTree.coversFinset_of_subset_bag fun w _ => by
      fin_cases w <;> simp [toNiceTreeCore, NiceTree.bag]
  | series left right ihL ihR =>
    rcases huv with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl (Or.inr
        (coversFinset_map_pair (seriesLeftMap_injective left right) (ihL hab)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (coversFinset_map_pair (seriesRightMap_injective left right) (ihR hab)))))
  | parallel left right ihL ihR =>
    rcases huv with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
    · exact Or.inr (Or.inl
        (coversFinset_map_pair (parallelLeftMap_injective left right) (ihL hab)))
    · exact Or.inr (Or.inr
        (coversFinset_map_pair (parallelRightMap_injective left right) (ihR hab)))

private theorem seriesLeftMap_val_ne_one (left right : SeriesParallelSpec)
    (a : Fin (left.internalCount + 2)) : (seriesLeftMap left right a).val ≠ 1 := by
  dsimp only [seriesLeftMap]
  split_ifs <;> dsimp only <;> omega

private theorem seriesRightMap_val_ne_zero (left right : SeriesParallelSpec)
    (a : Fin (right.internalCount + 2)) : (seriesRightMap left right a).val ≠ 0 := by
  dsimp only [seriesRightMap]
  split_ifs <;> dsimp only <;> omega

private theorem seriesLeftMap_ne_seriesRightMap (left right : SeriesParallelSpec)
    {a : Fin (left.internalCount + 2)} (ha0 : a.val ≠ 0) (ha1 : a.val ≠ 1)
    (b : Fin (right.internalCount + 2)) :
    seriesLeftMap left right a ≠ seriesRightMap left right b := by
  intro hEq
  have hv := congrArg Fin.val hEq
  simp only [seriesLeftMap, ha0, ha1, ↓reduceIte, seriesRightMap] at hv
  split_ifs at hv <;> dsimp only at hv <;> omega

private theorem parallelLeftMap_ne_parallelRightMap (left right : SeriesParallelSpec)
    {a : Fin (left.internalCount + 2)} (ha0 : a.val ≠ 0) (ha1 : a.val ≠ 1)
    (b : Fin (right.internalCount + 2)) :
    parallelLeftMap left right a ≠ parallelRightMap left right b := by
  intro hEq
  have hv := congrArg Fin.val hEq
  dsimp only [parallelLeftMap, parallelRightMap] at hv
  split_ifs at hv <;> dsimp only at hv <;> omega

private theorem localValid_toNiceTreeCore (sp : SeriesParallelSpec) :
    sp.toNiceTreeCore.LocalValid := by
  induction sp with
  | edge => simp [toNiceTreeCore, NiceTree.LocalValid, NiceTree.subtreeVerts]
  | series left right ihL ihR =>
    let mid : Fin ((series left right).internalCount + 2) :=
      ⟨2 + left.internalCount,
        show _ < left.internalCount + 1 + right.internalCount + 2 by omega⟩
    let src : Fin ((series left right).internalCount + 2) := ⟨0, Nat.zero_lt_succ _⟩
    let snk : Fin ((series left right).internalCount + 2) :=
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    have hbagL : (left.toNiceTreeCore.map (seriesLeftMap left right)).bag = {src, mid} :=
      bag_map_pair (seriesLeftMap_injective left right) left.bag_toNiceTreeCore
    have hbagR : (right.toNiceTreeCore.map (seriesRightMap left right)).bag = {mid, snk} :=
      bag_map_pair (seriesRightMap_injective left right) right.bag_toNiceTreeCore
    have hsnk : snk ∉ (left.toNiceTreeCore.map (seriesLeftMap left right)).subtreeVerts := by
      rw [NiceTree.subtreeVerts_map, Finset.mem_image]
      exact fun ⟨a, _, ha⟩ => seriesLeftMap_val_ne_one left right a (congrArg Fin.val ha)
    have hsrc : src ∉ (right.toNiceTreeCore.map (seriesRightMap left right)).subtreeVerts := by
      rw [NiceTree.subtreeVerts_map, Finset.mem_image]
      exact fun ⟨a, _, ha⟩ => seriesRightMap_val_ne_zero left right a (congrArg Fin.val ha)
    refine ⟨Finset.mem_insert_of_mem (hbagL ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)),
      ?_, Finset.disjoint_left.mpr fun w hwL hwR => ?_,
      ⟨hsnk, NiceTree.localValid_map (seriesLeftMap_injective left right) ihL⟩,
      ⟨hsrc, NiceTree.localValid_map (seriesRightMap_injective left right) ihR⟩⟩
    · ext w
      simp only [NiceTree.bag, hbagL, hbagR, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · simp only [Finset.mem_sdiff, NiceTree.bag, hbagL, NiceTree.subtreeVerts, Finset.mem_insert,
        Finset.mem_singleton, NiceTree.subtreeVerts_map, Finset.mem_image] at hwL hwR
      rcases hwL.1 with rfl | ⟨a, -, rfl⟩
      · exact hwL.2 (Or.inl rfl)
      · rcases hwR with hEq | ⟨b, -, hEq⟩
        · exact hwL.2 (Or.inr (Or.inl hEq))
        · exact seriesLeftMap_ne_seriesRightMap left right
            (fun h => hwL.2 (Or.inr (Or.inl (Fin.ext (by simp [seriesLeftMap, src, h])))))
            (fun h => hwL.2 (Or.inr (Or.inr (Fin.ext (by simp [seriesLeftMap, mid, h])))))
            b hEq.symm
  | parallel left right ihL ihR =>
    have hbagL := bag_map_pair (parallelLeftMap_injective left right) left.bag_toNiceTreeCore
    have hbagR := bag_map_pair (parallelRightMap_injective left right) right.bag_toNiceTreeCore
    refine ⟨hbagL.trans hbagR.symm, Finset.disjoint_left.mpr fun w hwL hwR => ?_,
      NiceTree.localValid_map (parallelLeftMap_injective left right) ihL,
      NiceTree.localValid_map (parallelRightMap_injective left right) ihR⟩
    simp only [Finset.mem_sdiff, hbagL, Finset.mem_insert, Finset.mem_singleton,
      NiceTree.subtreeVerts_map, Finset.mem_image] at hwL hwR
    rcases hwL.1 with ⟨a, -, rfl⟩
    rcases hwR with ⟨b, -, hEq⟩
    exact parallelLeftMap_ne_parallelRightMap left right
      (fun h => hwL.2 (Or.inl (Fin.ext h))) (fun h => hwL.2 (Or.inr (Fin.ext h))) b hEq.symm

/-- **Every two-terminal series-parallel graph has canonical `SimpleGraph.treewidth` at most
`2`.** -/
theorem treewidth_le_two (sp : SeriesParallelSpec) : sp.toSimpleGraph.treewidth ≤ 2 := by
  have hbag := sp.bag_toNiceTreeCore
  let src : Fin (sp.internalCount + 2) := ⟨0, by omega⟩
  let snk : Fin (sp.internalCount + 2) := ⟨1, by omega⟩
  let T : NiceTree (Fin (sp.internalCount + 2)) := .forget src (.forget snk sp.toNiceTreeCore)
  have hT_bag : T.bag = ∅ := by
    ext w
    simp only [T, NiceTree.bag, hbag, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    tauto
  let N : sp.toSimpleGraph.NiceTreeDecomposition :=
    { tree := T
      localValid := ⟨by simp [NiceTree.bag, hbag, src, snk],
        by simp [hbag, snk], sp.localValid_toNiceTreeCore⟩
      bag_root := hT_bag
      exists_mem_bag := sp.mem_subtreeVerts_toNiceTreeCore
      exists_adj_mem_bag := fun _ _ huv => Or.inr (Or.inr (sp.coversFinset_toNiceTreeCore huv)) }
  refine treewidth_le_iff_exists_rooted.mpr ⟨_, N.toRootedTreeDecomposition,
    N.toRootedTreeDecomposition_width.trans_le (N.width_le_iff.mpr ?_)⟩
  have h2 : (sp.toNiceTreeCore.bag.erase snk).card ≤ 2 :=
    Finset.card_erase_le.trans (hbag ▸ Finset.card_le_two)
  have hmax := sp.maxBagCard_toNiceTreeCore
  change max T.bag.card
    (max (sp.toNiceTreeCore.bag.erase snk).card sp.toNiceTreeCore.maxBagCard) ≤ 3
  simp only [hT_bag, Finset.card_empty]
  omega

end SeriesParallelSpec

/-- A simple graph `G` is **Duffin two-terminal series-parallel (TTSP) embeddable** when it admits
an injective graph homomorphism into some two-terminal series-parallel graph (`SeriesParallelSpec`,
which has undirected `SimpleGraph.treewidth ≤ 2`). -/
@[expose] def IsSeriesParallel {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (sp : SeriesParallelSpec) (f : G →g sp.toSimpleGraph), Function.Injective f

/-- **Every Duffin-TTSP subgraph has canonical `SimpleGraph.treewidth` at most `2`.** -/
theorem IsSeriesParallel.treewidth_le_two {V : Type*} {G : SimpleGraph V}
    (h : IsSeriesParallel G) : G.treewidth ≤ 2 := by
  obtain ⟨sp, f, hf⟩ := h
  exact (treewidth_le_of_hom f hf).trans sp.treewidth_le_two

/-! ### Non-vacuity and boundary witnesses -/

private example : SeriesParallelSpec.edge.toSimpleGraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  Or.inl ⟨rfl, rfl⟩

private example :
    IsSeriesParallel (SeriesParallelSpec.parallel (.series .edge .edge) .edge).toSimpleGraph :=
  ⟨.parallel (.series .edge .edge) .edge, SimpleGraph.Hom.id, Function.injective_id⟩

private example : ¬IsSeriesParallel (⊤ : SimpleGraph (Fin 4)) := by
  intro h
  have htw := h.treewidth_le_two
  rw [treewidth_top, Fintype.card_fin] at htw
  omega

end Cslib.ForMathlib.SimpleGraph
