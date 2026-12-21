/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.ReduceOption

/-!
# Counting connected vertex sets in graphs of bounded degree

In a finite graph of maximum degree at most `κ`, at most `(4 κ) ^ (j - 1)` sets of `j` vertices
containing a given vertex induce a connected subgraph
(`Cslib.ForMathlib.SimpleGraph.card_le_of_forall_connected_induce_mem`), so at most
`|V| (4 κ) ^ (j - 1)` sets of `j` vertices do
(`Cslib.ForMathlib.SimpleGraph.card_le_of_forall_connected_induce`).

The proof encodes a connected set containing `r` by a depth-first walk from `r` along a spanning
tree: `j - 1` steps to a new vertex, each naming one of at most `κ` neighbours of the current
vertex, and `j - 1` steps back. The `2 (j - 1)` up-or-down bits and the `j - 1` neighbour labels
determine the walk, so there are at most `4 ^ (j - 1) κ ^ (j - 1)` codes. Every connected set has a
code: it grows from `{r}` one neighbour at a time, and a step to the new vertex and back is inserted
into the code where the walk visits its neighbour.

A set induces a connected subgraph if and only if it is nonempty and every nonempty proper part has
a neighbour in the rest (`Cslib.ForMathlib.SimpleGraph.exists_adj_of_connected_induce`,
`Cslib.ForMathlib.SimpleGraph.connected_induce_of_forall_exists_adj`).

## Main results

* `Cslib.ForMathlib.SimpleGraph.card_le_of_forall_connected_induce_mem`: the count for a fixed
  vertex.
* `Cslib.ForMathlib.SimpleGraph.card_le_of_forall_connected_induce`: the count over all vertices.

## References

This is the count used in the proof of Theorem 5.4 of
[Alekseev et al.][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], which encodes a connected set
by a rooted ordered spanning tree.
-/

public section

open Finset

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- In a connected induced subgraph, every nonempty proper part of the vertex set has a neighbour
in the rest. -/
theorem exists_adj_of_connected_induce {S P : Finset V} (h : (G.induce (S : Set V)).Connected)
    (hPS : P ⊆ S) (hP : P.Nonempty) (hPne : P ≠ S) : ∃ x ∈ P, ∃ y ∈ S, y ∉ P ∧ G.Adj x y := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hbS, hbP⟩ : ∃ b ∈ S, b ∉ P := by
    by_contra! hb
    exact hPne (Subset.antisymm hPS hb)
  obtain ⟨w⟩ := h.preconnected ⟨a, hPS ha⟩ ⟨b, hbS⟩
  obtain ⟨d, -, hd₁, hd₂⟩ := w.exists_boundary_dart {x | x.val ∈ P} ha hbP
  exact ⟨d.fst.val, hd₁, d.snd.val, d.snd.property, hd₂, d.adj⟩

/-- A nonempty set induces a connected subgraph if every nonempty proper part has a neighbour in the
rest. -/
theorem connected_induce_of_forall_exists_adj {S : Finset V} (hS : S.Nonempty)
    (h : ∀ P ⊆ S, P.Nonempty → P ≠ S → ∃ x ∈ P, ∃ y ∈ S, y ∉ P ∧ G.Adj x y) :
    (G.induce (S : Set V)).Connected := by
  classical
  have : Nonempty (S : Set V) := hS.coe_sort
  by_contra hc
  obtain ⟨T, hT₁, hT₂, hT⟩ := exists_forall_not_adj_of_not_connected hc
  have hTne : T ≠ univ := (card_lt_iff_ne_univ T).1 (by omega)
  obtain ⟨x, hx, y, hyS, hyP, hxy⟩ := h (T.map (Function.Embedding.subtype _))
    (fun x hx => by
      obtain ⟨a, -, rfl⟩ := mem_map.1 hx
      exact a.property)
    (map_nonempty.2 (card_pos.1 (by omega)))
    (fun hP => hTne (eq_univ_of_forall fun a => by
      have : a.val ∈ T.map (Function.Embedding.subtype _) := by
        rw [hP]
        exact a.property
      obtain ⟨b, hb, hba⟩ := mem_map.1 this
      rwa [← Subtype.ext hba]))
  obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
  exact hT a ha ⟨y, hyS⟩ (fun hy => hyP (mem_map.2 ⟨_, hy, rfl⟩)) hxy

/-! ### Depth-first codes -/

section Count

variable [Fintype V] [DecidableRel G.Adj] {κ : ℕ}

/-- The `i`-th neighbour of `x` in a fixed enumeration, or `x` itself past the end. -/
private noncomputable def nbr (x : V) (i : Fin κ) : V :=
  (G.neighborFinset x).toList.getD i x

private theorem exists_nbr_eq (hdeg : ∀ x, G.degree x ≤ κ) {x y : V} (h : G.Adj x y) :
    ∃ i : Fin κ, nbr G x i = y := by
  have hy : y ∈ (G.neighborFinset x).toList := by simpa using h
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hy
  refine ⟨⟨n, hn.trans_le ?_⟩, ?_⟩
  · rw [length_toList, card_neighborFinset_eq_degree]
    exact hdeg x
  · change (G.neighborFinset x).toList.getD n x = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    rfl

section Walk

variable [DecidableEq V]

/-- One move of a depth-first walk on a stack of vertices and a set of visited vertices: `some i`
goes to the `i`-th neighbour of the current vertex and records it, `none` goes back. -/
private noncomputable def step : Option (Fin κ) → List V × Finset V → List V × Finset V
  | some i, (x :: st, S) => (nbr G x i :: x :: st, insert (nbr G x i) S)
  | none, (_ :: st, S) => (st, S)
  | _, ([], S) => ([], S)

/-- The walk of a code. -/
private noncomputable def run (c : List (Option (Fin κ))) (s : List V × Finset V) :
    List V × Finset V :=
  c.foldl (fun s m => step G m s) s

private theorem run_cons (m : Option (Fin κ)) (c : List (Option (Fin κ))) (s : List V × Finset V) :
    run G (m :: c) s = run G c (step G m s) :=
  rfl

private theorem run_append (c₁ c₂ : List (Option (Fin κ))) (s : List V × Finset V) :
    run G (c₁ ++ c₂) s = run G c₂ (run G c₁ s) :=
  List.foldl_append

private theorem step_union (m : Option (Fin κ)) (st : List V) (S T : Finset V) :
    step G m (st, T ∪ S) = ((step G m (st, S)).1, T ∪ (step G m (st, S)).2) := by
  rcases m with _ | i <;> rcases st with _ | ⟨x, st⟩ <;> simp [step, union_insert]

/-- Visited vertices that are already recorded do not change the walk. -/
private theorem run_union (c : List (Option (Fin κ))) (st : List V) (S T : Finset V) :
    run G c (st, T ∪ S) = ((run G c (st, S)).1, T ∪ (run G c (st, S)).2) := by
  induction c generalizing st S with
  | nil => rfl
  | cons m c ih =>
    rw [run_cons, run_cons, step_union, ih]

/-- Every vertex visited by a walk was recorded at the start or was the current vertex after some
prefix of the code. -/
private theorem exists_prefix_of_mem_run {c : List (Option (Fin κ))} {st : List V}
    {S : Finset V} {y : V} (hy : y ∈ (run G c (st, S)).2) :
    y ∈ S ∨ ∃ c₁ c₂ st', c = c₁ ++ c₂ ∧ (run G c₁ (st, S)).1 = y :: st' := by
  induction c generalizing st S with
  | nil => exact Or.inl hy
  | cons m c ih =>
    rw [run_cons] at hy
    rcases ih (st := (step G m (st, S)).1) (S := (step G m (st, S)).2) hy with h | h
    · rcases m with _ | i <;> rcases st with _ | ⟨x, st⟩
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inl h
      · rcases mem_insert.1 h with rfl | h
        · exact Or.inr ⟨[some i], c, x :: st, rfl, rfl⟩
        · exact Or.inl h
    · obtain ⟨c₁, c₂, st', rfl, h⟩ := h
      exact Or.inr ⟨m :: c₁, c₂, st', rfl, h⟩

/-- Inserting a step to a neighbour and back at a point where the walk is at `x` adds that
neighbour to the visited vertices. -/
private theorem run_insert {c₁ c₂ : List (Option (Fin κ))} {s : List V × Finset V} {x : V}
    {st : List V} (h : (run G c₁ s).1 = x :: st) (i : Fin κ) :
    (run G (c₁ ++ some i :: none :: c₂) s).2 = insert (nbr G x i) (run G (c₁ ++ c₂) s).2 := by
  rw [run_append, run_append]
  generalize run G c₁ s = s' at h ⊢
  obtain ⟨st', S'⟩ := s'
  simp only at h
  subst h
  rw [run_cons, run_cons]
  change (run G c₂ (x :: st, insert (nbr G x i) S')).2 = _
  rw [insert_eq, run_union, insert_eq]

/-- Every set that induces a connected subgraph and contains `r` is the set visited by a code of
`2 (j - 1)` moves, `j - 1` of them steps to a new vertex. -/
private theorem exists_code (hdeg : ∀ x, G.degree x ≤ κ) {S : Finset V} {r : V} (hr : r ∈ S)
    (hS : ∀ P ⊆ S, P.Nonempty → P ≠ S → ∃ x ∈ P, ∃ y ∈ S, y ∉ P ∧ G.Adj x y) :
    ∃ c : List (Option (Fin κ)), c.length = 2 * (#S - 1) ∧ c.reduceOption.length = #S - 1 ∧
      (run G c ([r], {r})).2 = S := by
  have key (n : ℕ) (hn : n + 1 ≤ #S) : ∃ c : List (Option (Fin κ)), c.length = 2 * n ∧
      c.reduceOption.length = n ∧ (run G c ([r], {r})).2 ⊆ S ∧
      #(run G c ([r], {r})).2 = n + 1 := by
    induction n with
    | zero => exact ⟨[], rfl, rfl, singleton_subset_iff.2 hr, card_singleton r⟩
    | succ n ih =>
      obtain ⟨c, hlen, hred, hsub, hcard⟩ := ih (by omega)
      obtain ⟨x, hx, y, hyS, hyP, hxy⟩ := hS _ hsub (card_pos.1 (by omega))
        (fun h => by rw [h] at hcard; omega)
      obtain ⟨i, rfl⟩ := exists_nbr_eq G hdeg hxy
      obtain ⟨c₁, c₂, st, rfl, htop⟩ : ∃ c₁ c₂ st, c = c₁ ++ c₂ ∧
          (run G c₁ ([r], {r})).1 = x :: st := by
        rcases exists_prefix_of_mem_run G hx with h | h
        · exact ⟨[], c, [], rfl, by rw [mem_singleton.1 h]; rfl⟩
        · exact h
      refine ⟨c₁ ++ some i :: none :: c₂, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      · simp only [List.reduceOption_append, List.reduceOption_cons_of_some,
          List.reduceOption_cons_of_none, List.length_append, List.length_cons] at hred ⊢
        omega
      · rw [run_insert G htop]
        exact insert_subset hyS hsub
      · rw [run_insert G htop, card_insert_of_notMem hyP, hcard]
  obtain ⟨c, hlen, hred, hsub, hcard⟩ := key (#S - 1) (by have := card_pos.2 ⟨r, hr⟩; omega)
  exact ⟨c, hlen, hred, eq_of_subset_of_card_le hsub (by omega)⟩

end Walk

/-- A list of options is determined by which entries are present and by the present values. -/
private theorem eq_of_map_isSome_eq {α : Type*} : ∀ {l l' : List (Option α)},
    l.map Option.isSome = l'.map Option.isSome → l.reduceOption = l'.reduceOption → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: l', h₁, h₂ => by
    simp only [List.map_cons, List.cons.injEq] at h₁
    rcases a with _ | a <;> rcases b with _ | b
    · simp only [List.reduceOption_cons_of_none] at h₂
      rw [eq_of_map_isSome_eq h₁.2 h₂]
    · simp at h₁
    · simp at h₁
    · simp only [List.reduceOption_cons_of_some, List.cons.injEq] at h₂
      rw [h₂.1, eq_of_map_isSome_eq h₁.2 h₂.2]

/-- There are at most `2 ^ n κ ^ m` codes of length `n` with `m` steps to a new vertex. -/
private theorem card_codes_le (n m : ℕ) :
    #({c : List.Vector (Option (Fin κ)) n | c.toList.reduceOption.length = m} :
      Finset (List.Vector (Option (Fin κ)) n)) ≤ 2 ^ n * κ ^ m := by
  calc _ ≤ #((univ : Finset (List.Vector Bool n)) ×ˢ
        (univ : Finset (List.Vector (Fin κ) m)).image List.Vector.toList) := by
        refine card_le_card_of_injOn (fun c => (c.map Option.isSome, c.toList.reduceOption))
          (fun c hc => mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_image.2
            ⟨(⟨c.toList.reduceOption, (mem_filter.1 (mem_coe.1 hc)).2⟩ : List.Vector (Fin κ) m),
              mem_univ _, rfl⟩⟩)) fun c _ c' _ h => ?_
        simp only [Prod.mk.injEq] at h
        refine List.Vector.toList_injective (eq_of_map_isSome_eq ?_ h.2)
        rw [← List.Vector.toList_map, ← List.Vector.toList_map, h.1]
    _ = 2 ^ n * κ ^ m := by
        rw [card_product, card_image_of_injective _ List.Vector.toList_injective, card_univ,
          card_univ,
          card_vector, card_vector, Fintype.card_bool, Fintype.card_fin]

/-- **Connected sets through a vertex**: in a graph of maximum degree at most `κ`, at most
`(4 κ) ^ (j - 1)` sets of `j` vertices containing `r` induce a connected subgraph. -/
theorem card_le_of_forall_connected_induce_mem (hdeg : ∀ x, G.degree x ≤ κ) {r : V} {j : ℕ}
    {𝒮 : Finset (Finset V)} (h𝒮 : ∀ S ∈ 𝒮, #S = j ∧ r ∈ S ∧ (G.induce (S : Set V)).Connected) :
    #𝒮 ≤ (4 * κ) ^ (j - 1) := by
  classical
  let codes : Finset (List.Vector (Option (Fin κ)) (2 * (j - 1))) :=
    {c | c.toList.reduceOption.length = j - 1}
  calc #𝒮 ≤ #(codes.image fun c => (run G c.toList ([r], {r})).2) := by
        refine card_le_card fun S hS => ?_
        obtain ⟨hSj, hr, hconn⟩ := h𝒮 S hS
        obtain ⟨c, hlen, hred, hc⟩ := exists_code G hdeg hr fun P hPS hP hPne =>
          exists_adj_of_connected_induce G hconn hPS hP hPne
        subst hSj
        exact mem_image.2 ⟨⟨c, hlen⟩, mem_filter.2 ⟨mem_univ _, hred⟩, hc⟩
    _ ≤ #codes := card_image_le
    _ ≤ 2 ^ (2 * (j - 1)) * κ ^ (j - 1) := card_codes_le _ _
    _ = (4 * κ) ^ (j - 1) := by rw [pow_mul, mul_pow]; rfl

/-- **Connected sets**: in a graph on `|V|` vertices of maximum degree at most `κ`, at most
`|V| (4 κ) ^ (j - 1)` sets of `j` vertices induce a connected subgraph. -/
theorem card_le_of_forall_connected_induce (hdeg : ∀ x, G.degree x ≤ κ) {j : ℕ}
    {𝒮 : Finset (Finset V)} (h𝒮 : ∀ S ∈ 𝒮, #S = j ∧ (G.induce (S : Set V)).Connected) :
    #𝒮 ≤ Fintype.card V * (4 * κ) ^ (j - 1) := by
  classical
  calc #𝒮 ≤ #(univ.biUnion fun r => 𝒮.filter (r ∈ ·)) := by
        refine card_le_card fun S hS => ?_
        obtain ⟨⟨r, hr⟩⟩ := (h𝒮 S hS).2.nonempty
        exact mem_biUnion.2 ⟨r, mem_univ r, mem_filter.2 ⟨hS, hr⟩⟩
    _ ≤ ∑ r, #(𝒮.filter (r ∈ ·)) := card_biUnion_le
    _ ≤ ∑ _r : V, (4 * κ) ^ (j - 1) := sum_le_sum fun r _ =>
        card_le_of_forall_connected_induce_mem G hdeg fun S hS =>
          ⟨(h𝒮 S (mem_filter.1 hS).1).1, (mem_filter.1 hS).2, (h𝒮 S (mem_filter.1 hS).1).2⟩
    _ = Fintype.card V * (4 * κ) ^ (j - 1) := by rw [sum_const, card_univ, smul_eq_mul]

end Count

/-! ### Non-vacuity witness -/

/-- In the empty graph on three vertices, `{0, 1}` does not induce a connected subgraph. -/
example : ¬((⊥ : SimpleGraph (Fin 3)).induce ((({0, 1} : Finset (Fin 3))) : Set (Fin 3))).Connected
    := by
  intro h
  have := card_le_of_forall_connected_induce_mem (⊥ : SimpleGraph (Fin 3)) (κ := 0) (by simp)
    (r := 0) (j := 2) (𝒮 := {{0, 1}}) fun S hS => by
      rw [mem_singleton.1 hS]
      exact ⟨by decide, by simp, h⟩
  simp at this

end Cslib.ForMathlib.SimpleGraph
