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
      ∃ l : List V, l.Nodup ∧ l.IsChain D ∧ l.length = maxDirPathVertices D :=
  ⟨fun l hnod hch => match l with
    | [] => Nat.zero_le _
    | a :: r => Finset.le_sup (f := List.length)
        ((mem_allDirPaths_iff D _).2 ⟨List.cons_ne_nil _ _, hnod, hch⟩),
   if hne : (allDirPaths D).Nonempty then
     let ⟨l, hl, hlen⟩ := Finset.exists_mem_eq_sup _ hne List.length
     ⟨l, ((mem_allDirPaths_iff D l).1 hl).2.1, ((mem_allDirPaths_iff D l).1 hl).2.2, hlen.symm⟩
   else ⟨[], List.nodup_nil, List.isChain_nil, by
     simp [maxDirPathVertices, Finset.not_nonempty_iff_eq_empty.1 hne]⟩⟩

private theorem transGen_insert_dichotomy {V : Type u} {R : V → V → Prop} {u v a b : V}
    (h : Relation.TransGen (fun x y => (x = u ∧ y = v) ∨ R x y) a b) :
    Relation.TransGen R a b ∨ (Relation.ReflTransGen R a u ∧ Relation.ReflTransGen R v b) :=
  h.rec
    (fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h1 ▸ .refl, h2 ▸ .refl⟩) (Or.inl ∘ .single))
    fun _ hbc ih => hbc.elim
      (fun ⟨h1, h2⟩ => Or.inr ⟨ih.elim (fun h => h1 ▸ h.to_reflTransGen) And.left, h2 ▸ .refl⟩)
      (fun hR => ih.elim (fun h => Or.inl (h.tail hR)) (fun ⟨ha, hb⟩ => Or.inr ⟨ha, hb.tail hR⟩))

private theorem exists_max_acyclic_sub {V : Type u} [Finite V]
    (D : V → V → Prop) :
    ∃ A : Finset (V × V), (∀ x y : V, (x, y) ∈ A → D x y) ∧
      (∀ v : V, ¬ Relation.TransGen (fun x y => (x, y) ∈ A) v v) ∧
      ∀ u v : V, D u v → u ≠ v →
        (u, v) ∈ A ∨ Relation.TransGen (fun x y => (x, y) ∈ A) v u := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let Acycs := (Finset.univ.filter fun e : V × V => D e.1 e.2).powerset.filter
    fun A => ∀ v, ¬ Relation.TransGen (fun x y => (x, y) ∈ A) v v
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image Acycs Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _,
      fun _ h => by cases h with | single h0 | tail _ h0 => exact Finset.notMem_empty _ h0⟩⟩
  obtain ⟨hA_sub, hA_acyc⟩ := by
    simpa only [Acycs, Finset.mem_filter, Finset.mem_powerset] using hA_mem
  refine ⟨A, fun _ _ h => (Finset.mem_filter.1 (hA_sub h)).2, hA_acyc, fun u v hDuv huv =>
    or_iff_not_imp_left.2 fun hmemA => ?_⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, Relation.TransGen (fun x y => (x, y) ∈ insert (u, v) A) w₀ w₀ :=
    by_contra fun h => (Nat.lt_succ_self A.card).not_ge <| by
      simpa only [Finset.card_insert_of_notMem hmemA] using hA_max (insert (u, v) A)
        (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
          (Finset.insert_subset (Finset.mem_filter.2 ⟨Finset.mem_univ _, hDuv⟩) hA_sub),
          by simpa only [not_exists] using h⟩)
  exact (transGen_insert_dichotomy (Relation.TransGen.mono (fun _ _ h =>
      (Finset.mem_insert.1 h).elim (Or.inl ∘ Prod.mk.inj) Or.inr) _ _ hw₀)).elim
    (fun hR => absurd hR (hA_acyc w₀))
    fun ⟨hwu, hvw⟩ => (Relation.reflTransGen_iff_eq_or_transGen.1 (hvw.trans hwu)).resolve_left huv

/-- **Gallai–Roy–Hasse–Vitaver upper bound (1962–1968):** every orientation `D` of `G` (even with
directed cycles) certifies `G.Colorable (maxDirPathVertices D)`. -/
theorem gallai_roy_colorable_maxDirPathVertices {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : V → V → Prop) [DecidableRel D] (hor : IsGraphOrientation G D) :
    G.Colorable (maxDirPathVertices D) := by
  classical
  obtain ⟨A, hA_sub, hA_acyc, hA_max⟩ := exists_max_acyclic_sub D
  let D' (x y : V) : Prop := (x, y) ∈ A
  let L (v : V) : ℕ := ((allDirPaths D').filter (·.head? = some v)).sup List.length
  have hsing (v : V) : [v] ∈ (allDirPaths D').filter (·.head? = some v) :=
    Finset.mem_filter.2 ⟨(mem_allDirPaths_iff D' _).2
      ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v⟩, rfl⟩
  have hL_pos (v : V) : 1 ≤ L v := Finset.le_sup (f := List.length) (hsing v)
  have hL_le (v : V) : L v ≤ maxDirPathVertices D := Finset.sup_le fun p hp =>
    let ⟨_, hnod, hch⟩ := (mem_allDirPaths_iff D' p).1 (Finset.mem_filter.1 hp).1
    (maxDirPathVertices_spec D).1 p hnod (hch.imp hA_sub)
  have hL_step {a b : V} (hab : D' a b) : L b < L a := by
    obtain ⟨_ | ⟨b', r⟩, hp, hlen⟩ := Finset.exists_mem_eq_sup _ ⟨[b], hsing b⟩ List.length
    · cases (Finset.mem_filter.1 hp).2
    · obtain rfl : b = b' := (Option.some.inj (Finset.mem_filter.1 hp).2).symm
      have ⟨_, h_nod, h_ch⟩ := (mem_allDirPaths_iff D' _).1 (Finset.mem_filter.1 hp).1
      have ha : a ∉ b :: r := fun hap => (List.mem_cons.1 hap).elim
        (fun h => hA_acyc b (.single (h ▸ hab)))
        (fun har => hA_acyc a (.head hab ((List.pairwise_cons.1
          (List.isChain_iff_pairwise.1 (h_ch.imp fun _ _ => .single))).1 a har)))
      exact (hlen.trans_lt (Nat.lt_succ_self _)).trans_le
        (Finset.le_sup (s := (allDirPaths D').filter (·.head? = some a)) (f := List.length)
          (Finset.mem_filter.2 ⟨(mem_allDirPaths_iff D' _).2
            ⟨List.cons_ne_nil _ _, List.nodup_cons.2 ⟨ha, h_nod⟩,
              List.isChain_cons_cons.2 ⟨hab, h_ch⟩⟩, rfl⟩))
  have hL_ne (u v : V) (hDuv : D u v) : L u ≠ L v :=
    (hA_max u v hDuv (G.ne_of_adj ((hor.1 u v).2 (Or.inl hDuv)))).elim
      (fun h => (hL_step h).ne')
      (fun h => (h.rec (motive := fun x _ => L x < L v) (fun h => hL_step h)
        fun _ hbc ih => lt_trans (hL_step hbc) ih).ne)
  exact ⟨SimpleGraph.Coloring.mk
    (fun v => ⟨L v - 1, Nat.sub_one_lt_of_le (hL_pos v) (hL_le v)⟩) fun {u v} huv heq =>
    let hEq : L u = L v := Nat.sub_one_cancel (hL_pos u) (hL_pos v) (congrArg Fin.val heq)
    ((hor.1 u v).1 huv).elim (fun h => hL_ne u v h hEq) (fun h => hL_ne v u h hEq.symm)⟩

/-- **Gallai–Roy–Hasse–Vitaver min-max equivalence (1962–1968):** `G` is `k`-colorable iff it
admits an orientation whose longest simple directed path has at most `k` vertices. -/
theorem gallai_roy_colorable_iff_exists_orientation {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    G.Colorable k ↔
      ∃ (D : V → V → Prop) (_ : DecidableRel D),
        IsGraphOrientation G D ∧ maxDirPathVertices D ≤ k := by
  refine ⟨fun ⟨χ⟩ => ?_, fun ⟨D, _, hor, hle⟩ =>
    (gallai_roy_colorable_maxDirPathVertices G D hor).mono hle⟩
  classical
  let D (u v : V) : Prop := G.Adj u v ∧ (χ u).val < (χ v).val
  refine ⟨D, inferInstance, ⟨fun u v => ⟨fun huv =>
      (lt_or_gt_of_ne fun h => χ.valid huv (Fin.ext h)).imp (⟨huv, ·⟩) (⟨huv.symm, ·⟩),
    fun h => h.elim And.left (And.left · |>.symm)⟩, fun _ _ ⟨h1, h2⟩ => by omega⟩, ?_⟩
  rcases (maxDirPathVertices_spec D).2 with ⟨l, _, hch, hlen⟩
  have hnod : (l.map χ).Nodup :=
    ((List.isChain_iff_pairwise.1
      (List.isChain_map_of_isChain χ (fun _ _ h => (h.2 : χ _ < χ _)) hch)).imp ne_of_lt).nodup
  simpa only [← hlen, List.length_map, Fintype.card_fin] using hnod.length_le_card

end Cslib.Combinatorics.GallaiMilgramRobbins
