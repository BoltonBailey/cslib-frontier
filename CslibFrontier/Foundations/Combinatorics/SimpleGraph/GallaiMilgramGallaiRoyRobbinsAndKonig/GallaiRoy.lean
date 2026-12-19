/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.List.Chain

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GallaiMilgramGallaiRoyRobbinsAndKonig.GallaiMilgram
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset

/-!
# Gallai–Roy–Hasse–Vitaver Chromatic–Longest-Path Theorem

Develops the Gallai–Roy–Hasse–Vitaver (1962–1968) theorem: every orientation `D` of a finite
simple graph `G` (including cyclic orientations) certifies `G.Colorable (maxDirPathVertices D)`,
yielding the exact min-max characterization `gallai_roy_colorable_iff_exists_orientation`.

## Main definitions

* `Cslib.Combinatorics.GallaiMilgramRobbins.IsGraphOrientation`
* `Cslib.Combinatorics.GallaiMilgramRobbins.maxDirPathVertices`

## Main results

* `Cslib.Combinatorics.GallaiMilgramRobbins.maxDirPathVertices_spec`
* `Cslib.Combinatorics.GallaiMilgramRobbins.gallai_roy_colorable_maxDirPathVertices`
* `Cslib.Combinatorics.GallaiMilgramRobbins.gallai_roy_colorable_iff_exists_orientation`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.GallaiMilgramRobbins

universe u

/-- An orientation of simple graph `G`: each undirected edge of `G` receives a unique direction. -/
@[expose] def IsGraphOrientation {V : Type u} (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  (∀ u v : V, G.Adj u v ↔ D u v ∨ D v u) ∧ ∀ u v : V, ¬ (D u v ∧ D v u)

/-- Maximum number of vertices in any simple directed path of `D` (`0` on an empty vertex set). -/
@[nospecialize, noinline] def maxDirPathVertices {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : ℕ :=
  (allDirPaths D).sup List.length

/-- `maxDirPathVertices D` upper-bounds and is attained by the length of simple directed paths. -/
theorem maxDirPathVertices_spec {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] :
    (∀ l : List V, l.Nodup → l.IsChain D → l.length ≤ maxDirPathVertices D) ∧
      ∃ l : List V, l.Nodup ∧ l.IsChain D ∧ l.length = maxDirPathVertices D := by
  constructor
  · intro l hnod hch
    cases l with
    | nil => simp
    | cons a r =>
      exact Finset.le_sup (f := List.length)
        ((mem_allDirPaths_iff D (a :: r)).mpr ⟨List.cons_ne_nil _ _, hnod, hch⟩)
  · by_cases hne : (allDirPaths D).Nonempty
    · obtain ⟨l, hl, hlen⟩ := Finset.exists_mem_eq_sup (allDirPaths D) hne List.length
      rcases (mem_allDirPaths_iff D l).mp hl with ⟨_, hnod, hch⟩
      exact ⟨l, hnod, hch, hlen.symm⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨[], List.nodup_nil, List.isChain_nil, by simp [maxDirPathVertices, hne]⟩

private theorem transGen_insert_dichotomy {V : Type u} {R : V → V → Prop} {u v a b : V}
    (h : Relation.TransGen (fun x y => (x = u ∧ y = v) ∨ R x y) a b) :
    Relation.TransGen R a b ∨ (Relation.ReflTransGen R a u ∧ Relation.ReflTransGen R v b) := by
  induction h with
  | single h =>
    rcases h with ⟨rfl, rfl⟩ | hR
    · exact Or.inr ⟨.refl, .refl⟩
    · exact Or.inl (.single hR)
  | tail _ hbc ih =>
    rcases hbc with ⟨rfl, rfl⟩ | hR
    · exact Or.inr ⟨ih.elim (fun h => h.to_reflTransGen) (fun h => h.left), .refl⟩
    · exact ih.elim (fun h => Or.inl (h.tail hR)) (fun ⟨ha, hb⟩ => Or.inr ⟨ha, hb.tail hR⟩)

private theorem transGen_rev_of_insert_cycle {V : Type u} {R : V → V → Prop} {u v w₀ : V}
    (hacyc : ∀ x : V, ¬ Relation.TransGen R x x) (huv : u ≠ v)
    (hcyc : Relation.TransGen (fun x y => (x = u ∧ y = v) ∨ R x y) w₀ w₀) :
    Relation.TransGen R v u := by
  rcases transGen_insert_dichotomy hcyc with hR | ⟨hwu, hvw⟩
  · exact absurd hR (hacyc w₀)
  · exact (Relation.reflTransGen_iff_eq_or_transGen.mp (hvw.trans hwu)).resolve_left huv

private theorem exists_max_acyclic_sub {V : Type u} [Finite V]
    (D : V → V → Prop) :
    ∃ A : Finset (V × V), (∀ x y : V, (x, y) ∈ A → D x y) ∧
      (∀ v : V, ¬ Relation.TransGen (fun x y => (x, y) ∈ A) v v) ∧
      ∀ u v : V, D u v → u ≠ v →
        (u, v) ∈ A ∨ Relation.TransGen (fun x y => (x, y) ∈ A) v u := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let Arcs : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun e => D e.fst e.snd
  let IsAcyc (A : Finset (V × V)) : Prop :=
    ∀ v : V, ¬ Relation.TransGen (fun x y => (x, y) ∈ A) v v
  let Acycs : Finset (Finset (V × V)) := Arcs.powerset.filter IsAcyc
  have hne : Acycs.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
    fun _ h => by cases h with | single h0 | tail _ h0 => exact Finset.notMem_empty _ h0⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image Acycs Finset.card hne
  rcases Finset.mem_filter.mp hA_mem with ⟨hA_pow, hA_acyc⟩
  have hA_sub : A ⊆ Arcs := Finset.mem_powerset.mp hA_pow
  refine ⟨A, fun _ _ h => (Finset.mem_filter.mp (hA_sub h)).right, hA_acyc, fun u v hDuv huv => ?_⟩
  by_cases hmemA : (u, v) ∈ A
  · exact Or.inl hmemA
  · obtain ⟨w₀, hw₀⟩ : ∃ w₀, Relation.TransGen (fun x y => (x, y) ∈ insert (u, v) A) w₀ w₀ :=
      by_contra fun h => by
        push Not at h
        have hle := hA_max _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hDuv⟩) hA_sub), h⟩)
        rw [Finset.card_insert_of_notMem hmemA] at hle
        omega
    exact Or.inr (transGen_rev_of_insert_cycle hA_acyc huv
      (Relation.TransGen.mono (fun _ _ h => (Finset.mem_insert.mp h).elim
        (fun heq => Or.inl (Prod.mk.inj heq)) Or.inr) w₀ w₀ hw₀))

/-- **Gallai–Roy–Hasse–Vitaver upper bound (1962–1968):** every orientation `D` of `G` (even with
directed cycles) certifies `G.Colorable (maxDirPathVertices D)`. -/
theorem gallai_roy_colorable_maxDirPathVertices {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : V → V → Prop) [DecidableRel D] (hor : IsGraphOrientation G D) :
    G.Colorable (maxDirPathVertices D) := by
  classical
  obtain ⟨A, hA_sub, hA_acyc, hA_max⟩ := exists_max_acyclic_sub D
  let D' (x y : V) : Prop := (x, y) ∈ A
  let L (v : V) : ℕ := ((allDirPaths D').filter fun p => p.head? = some v).sup List.length
  have hsing (v : V) : [v] ∈ (allDirPaths D').filter fun p => p.head? = some v :=
    Finset.mem_filter.mpr ⟨(mem_allDirPaths_iff D' [v]).mpr
      ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v⟩, rfl⟩
  have hL_pos (v : V) : 1 ≤ L v := Finset.le_sup (f := List.length) (hsing v)
  have hL_le (v : V) : L v ≤ maxDirPathVertices D := Finset.sup_le fun p hp => by
    rcases (mem_allDirPaths_iff D' p).mp (Finset.mem_filter.mp hp).left with ⟨_, hnod, hch⟩
    exact (maxDirPathVertices_spec D).left p hnod (hch.imp hA_sub)
  have hL_step : ∀ {a b : V}, D' a b → L b < L a := fun {a b} hab => by
    obtain ⟨p, hp, hlen⟩ := Finset.exists_mem_eq_sup _ ⟨[b], hsing b⟩ List.length
    rcases (mem_allDirPaths_iff D' p).mp (Finset.mem_filter.mp hp).left with ⟨h_ne, h_nod, h_ch⟩
    rcases p with _ | ⟨b', r⟩
    · exact absurd rfl h_ne
    · have hb' : b' = b := Option.some.inj (by simpa using (Finset.mem_filter.mp hp).right)
      subst b'
      have ha_not : a ∉ b :: r := fun hap => (List.mem_cons.mp hap).elim
        (fun h => hA_acyc b (.single (h ▸ hab)))
        (fun har => hA_acyc a (.head hab ((List.pairwise_cons.mp
          (List.isChain_iff_pairwise.mp (h_ch.imp fun _ _ => .single))).left a har)))
      have hle : (a :: b :: r).length ≤ L a := Finset.le_sup (f := List.length)
        (Finset.mem_filter.mpr ⟨(mem_allDirPaths_iff D' _).mpr ⟨List.cons_ne_nil _ _,
          List.nodup_cons.mpr ⟨ha_not, h_nod⟩, List.isChain_cons_cons.mpr ⟨hab, h_ch⟩⟩, rfl⟩)
      change L b = _ at hlen
      simp only [List.length_cons] at hle hlen
      omega
  have hL_trans : ∀ {a b : V}, Relation.TransGen D' a b → L b < L a := fun h => by
    induction h with
    | single hab => exact hL_step hab
    | tail _ hbc ih => exact lt_trans (hL_step hbc) ih
  have hL_ne (u v : V) (hDuv : D u v) : L u ≠ L v :=
    (hA_max u v hDuv (G.ne_of_adj ((hor.left u v).mpr (Or.inl hDuv)))).elim
      (fun h => (hL_step h).ne') (fun h => (hL_trans h).ne)
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => ⟨L v - 1, Nat.sub_one_lt_of_le (hL_pos v) (hL_le v)⟩) fun {u v} huv heq => ?_⟩
  have hLuLv : L u = L v := by
    have hval : L u - 1 = L v - 1 := congrArg Fin.val heq
    have := hL_pos u
    have := hL_pos v
    omega
  exact ((hor.left u v).mp huv).elim (fun h => hL_ne u v h hLuLv)
    (fun h => hL_ne v u h hLuLv.symm)

/-- **Gallai–Roy–Hasse–Vitaver min-max equivalence (1962–1968):** `G` is `k`-colorable iff it
admits an orientation whose longest simple directed path has at most `k` vertices. -/
theorem gallai_roy_colorable_iff_exists_orientation {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    G.Colorable k ↔
      ∃ (D : V → V → Prop) (_ : DecidableRel D),
        IsGraphOrientation G D ∧ maxDirPathVertices D ≤ k := by
  constructor
  · rintro ⟨χ⟩
    classical
    let D : V → V → Prop := fun u v => G.Adj u v ∧ (χ u).val < (χ v).val
    refine ⟨D, inferInstance, ⟨fun u v => ?_, fun u v ⟨h1, h2⟩ => by omega⟩, ?_⟩
    · constructor
      · intro huv
        rcases lt_or_gt_of_ne (fun h => χ.valid huv (Fin.ext h)) with hlt | hgt
        · exact Or.inl ⟨huv, hlt⟩
        · exact Or.inr ⟨huv.symm, hgt⟩
      · rintro (⟨huv, _⟩ | ⟨hvu, _⟩)
        · exact huv
        · exact hvu.symm
    · rcases (maxDirPathVertices_spec D).right with ⟨l, _, hch, hlen⟩
      have : Trans (fun u v : V => (χ u).val < (χ v).val)
          (fun u v : V => (χ u).val < (χ v).val) (fun u v : V => (χ u).val < (χ v).val) :=
        ⟨fun h1 h2 => lt_trans h1 h2⟩
      have hpw : l.Pairwise (fun u v => (χ u).val < (χ v).val) :=
        List.isChain_iff_pairwise.mp (hch.imp fun _ _ h => h.right)
      have hnod : (l.map χ).Nodup := List.nodup_iff_pairwise_ne.mpr
        (List.pairwise_map.mpr (hpw.imp fun h heq => Nat.ne_of_lt h (congrArg Fin.val heq)))
      calc maxDirPathVertices D = (l.map χ).length := by rw [← hlen, List.length_map]
        _ ≤ Fintype.card (Fin k) := hnod.length_le_card
        _ = k := Fintype.card_fin k
  · rintro ⟨D, _, hor, hle⟩
    exact (gallai_roy_colorable_maxDirPathVertices G D hor).mono hle

end Cslib.Combinatorics.GallaiMilgramRobbins
