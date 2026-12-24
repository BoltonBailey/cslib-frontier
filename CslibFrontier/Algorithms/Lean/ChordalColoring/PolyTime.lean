/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.ChordalColoring.Basic
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Algorithms.Lean.LexBFS.Chordal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.AllDistinctPairs
public import CslibFrontier.Computability.Complexity.Problems.ChromaticNumber
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.Enum

/-!
# Polynomial-time chordal recognition and coloring

Original multi-tape Turing-machine certificates for LexBFS, greedy coloring, and their deciders,
using `encGraph` and `encChromaticNumber` with binary vertex identifiers and color bounds.
The implementation recomputes labels and refines the existing algorithms; no linear-time bound
is claimed.
Graphs are induced on declared vertices: duplicates and loops are ignored, edges are undirected,
and empty graphs and zero color bounds are allowed.

## Main results

* `Cslib.Algorithms.Lean.ChordalColoring.chordalGraphs_mem_P`: chordal recognition is in `P`.
* `Cslib.Algorithms.Lean.ChordalColoring.chordalKColoring_mem_P`: chordal `k`-colorability
  is in `P`.
-/

public section

namespace Cslib.Algorithms.Lean.ChordalColoring

open SimpleGraph Cslib.ForMathlib.SimpleGraph Cslib.Complexity
  Cslib.Algorithms.Lean.LexBFS Turing.MultiTapeTM
open Cslib.ForMathlib.Finset (firstMissing firstMissing_lt firstMissing_notMem
  mem_of_lt_firstMissing)

attribute [local instance 2000] LinearOrder.toDecidableLT

/-- The graphs whose declared vertices induce a chordal graph. -/
@[expose] def ChordalGraphs : Set Graph :=
  {G | IsChordal G.induced}

/-- Chordal instances of `ChromaticNumber`. -/
@[expose] def ChordalKColoring : Set ChromaticNumberInstance :=
  {x | x.graph ∈ ChordalGraphs ∧ x ∈ ChromaticNumber}

private def pickStep (p : Graph × List ℕ) (b u : ℕ) : ℕ :=
  if Cslib.BitString.binaryValue (label p.1.adjBool p.2 b) <
    Cslib.BitString.binaryValue (label p.1.adjBool p.2 u) then u else b

private def pick (G : Graph) (vis rem : List ℕ) : ℕ :=
  rem.tail.foldl (pickStep (G, vis)) (rem.headD 0)

private theorem pick_cons (G : Graph) (vis : List ℕ) (r : ℕ) (rs : List ℕ) :
    pick G vis (r :: rs) = select G.adjBool vis r rs := by
  have hfold : ∀ (rs : List ℕ) (b : ℕ),
      rs.foldl (List.argAux (fun u b => label G.adjBool vis b < label G.adjBool vis u))
        (some b) = some (rs.foldl (pickStep (G, vis)) b) := by
    intro rs
    induction rs with
    | nil =>
      intro b
      rfl
    | cons u rs ih =>
      intro b
      simp only [List.foldl_cons, List.argAux, pickStep]
      have hlt := Cslib.BitString.binaryValue_lt_iff_lt
        (x := label G.adjBool vis b) (y := label G.adjBool vis u)
        (by simp only [label, List.length_map])
      simp only [hlt]
      split_ifs <;> exact ih _
  have harg : (r :: rs).argmax (label G.adjBool vis) = some (pick G vis (r :: rs)) := by
    simpa only [List.argmax, List.foldl_cons, List.argAux, pick, List.tail_cons,
      List.headD_cons] using hfold rs r
  have hsel : select G.adjBool vis r rs ∈ (r :: rs).argmax (label G.adjBool vis) :=
    Option.get_mem _
  rw [harg] at hsel
  exact Option.mem_some_iff.mp hsel

/-- LexBFS state. -/
private structure SearchState where
  /-- Selected vertices, in visiting order. -/
  visited : List ℕ
  /-- Unselected vertices, in input order. -/
  remaining : List ℕ

/-- Framed visited and remaining lists of binary vertex identifiers, in that order. -/
private enc_structure encSearchState : SearchState where
  visited : (encList encNat),
  remaining : (encList encNat)

attribute [local fun_prop] encSearchState_visited_polyTime encSearchState_remaining_polyTime
  encSearchState_mk_polyTime

private def lexStep (G : Graph) (s : SearchState) : SearchState :=
  if s.remaining.isEmpty then s else
    let v := pick G s.visited s.remaining
    ⟨s.visited ++ [v], s.remaining.filter fun w => w != v⟩

/-- LexBFS on the distinct declared vertices of an encoded graph. -/
def lexBFSGraph (G : Graph) : List ℕ :=
  ((lexStep G)^[G.distinctVertices.length] ⟨[], G.distinctVertices⟩).visited

/-- Agreement with the existing LexBFS implementation. -/
theorem lexBFSGraph_eq (G : Graph) :
    lexBFSGraph G = lexBFS G.adjBool G.distinctVertices := by
  have h := iterate_eq_lexBFS G.adjBool SearchState.mk (lexStep G)
    (fun vis r rs hnd => by
      rw [hnd.erase_eq_filter]
      simp [lexStep, pick_cons]) (Graph.nodup_distinctVertices G)
  exact congrArg SearchState.visited h

private def unusedColor (l : List ℕ) : ℕ :=
  firstMissing l.length l.toFinset

private theorem unusedColor_eq (l : List ℕ) :
    unusedColor l = firstMissing l.toFinset.card l.toFinset := by
  unfold unusedColor
  have h₁ := firstMissing_notMem l.toFinset_card_le
  have h₂ := firstMissing_notMem (le_refl l.toFinset.card)
  apply Nat.le_antisymm
  · by_contra h
    exact h₂ (mem_of_lt_firstMissing (Nat.lt_of_not_ge h))
  · by_contra h
    exact h₁ (mem_of_lt_firstMissing (Nat.lt_of_not_ge h))

private theorem unusedColor_le_length (l : List ℕ) : unusedColor l ≤ l.length :=
  Nat.le_of_lt_succ (firstMissing_lt _ _)

private def colorStep (G : Graph) (acc : List (ℕ × ℕ)) (v : ℕ) : List (ℕ × ℕ) :=
  (v, unusedColor ((acc.filter fun e => G.adjBool v e.1).map Prod.snd)) :: acc

private theorem foldl_colorStep (G : Graph) {σ : List ℕ} (hnd : σ.Nodup) :
    σ.reverse.foldl (colorStep G) [] = σ.map fun w => (w, GreedyColoring.greedy G.adjBool σ w) := by
  induction σ with
  | nil => rfl
  | cons v rest ih =>
    obtain ⟨hv, hnd⟩ := List.nodup_cons.mp hnd
    rw [List.reverse_cons, List.foldl_append, ih hnd, List.foldl_cons, List.foldl_nil, colorStep,
      List.map_cons, GreedyColoring.greedy_cons, Function.update_self, List.filter_map,
      List.map_map]
    have hset : ((rest.filter (G.adjBool v)).map
        (GreedyColoring.greedy G.adjBool rest)).toFinset =
        (rest.toFinset.filter fun w => G.adjBool v w).image
          (GreedyColoring.greedy G.adjBool rest) := by
      ext c
      simp
    simp only [Function.comp_def]
    rw [unusedColor_eq, hset]
    congr 1
    apply List.map_congr_left
    intro w hw
    simp only [Function.update_of_ne (show w ≠ v from fun h => hv (h ▸ hw))]

private def colorsOfOrder (G : Graph) (order : List ℕ) : List (ℕ × ℕ) :=
  order.foldl (colorStep G) []

/-- Vertex-color pairs in reverse LexBFS order, colored in visiting order. -/
def chordalColorsGraph (G : Graph) : List (ℕ × ℕ) :=
  colorsOfOrder G (lexBFSGraph G)

/-- Agreement with the existing chordal coloring. -/
theorem chordalColorsGraph_eq (G : Graph) :
    chordalColorsGraph G = (lexBFS G.adjBool G.distinctVertices).reverse.map
      fun w => (w, chordalColoring G.adjBool G.distinctVertices w) := by
  have h := foldl_colorStep G (σ := (lexBFS G.adjBool G.distinctVertices).reverse)
    (List.nodup_reverse.mpr (nodup_lexBFS (Graph.nodup_distinctVertices G)))
  rw [List.reverse_reverse] at h
  rw [chordalColorsGraph, colorsOfOrder, lexBFSGraph_eq, h]
  rfl

private def laterNeighbors (G : Graph) (σ : List ℕ) (p : ℕ × ℕ) : List ℕ :=
  (σ.drop (p.2 + 1)).filter (G.adjBool p.1)

private def peoCheck (G : Graph) (σ : List ℕ) : Bool :=
  σ.zipIdx.all fun p => (laterNeighbors G σ p).allDistinctPairs G.adjBool

private theorem mem_drop_succ {σ : List ℕ} {i : ℕ} {a : ℕ} :
    a ∈ σ.drop (i + 1) ↔ ∃ j, ∃ hj : j < σ.length, i < j ∧ σ[j] = a := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨i + 1 + m, by omega, by omega, rfl⟩
  · rintro ⟨j, hj, hij, rfl⟩
    exact ⟨j - (i + 1), by omega, by
      congr 1
      omega⟩

private theorem peoCheck_eq_true_iff (G : Graph) {σ : List ℕ} (hnd : σ.Nodup) :
    peoCheck G σ = true ↔ IsPerfectEliminationOrder G.toSimpleGraph σ := by
  have hset (i : Fin σ.length) :
      {v | v ∈ laterNeighbors G σ (σ[i], i)} =
        {v | ∃ j : Fin σ.length, i < j ∧ σ[j] = v ∧ G.toSimpleGraph.Adj σ[i] v} := by
    ext v
    simp only [laterNeighbors, List.mem_filter, Graph.adjBool_eq_true_iff, mem_drop_succ]
    constructor
    · rintro ⟨⟨j, hj, hij, hjv⟩, hadj⟩
      exact ⟨⟨j, hj⟩, hij, hjv, hadj⟩
    · rintro ⟨j, hij, hjv, hadj⟩
      exact ⟨⟨j, j.isLt, hij, hjv⟩, hadj⟩
  simp only [peoCheck, List.all_eq_true, List.forall_mem_zipIdx',
    List.allDistinctPairs_eq_true_iff]
  constructor
  · intro h
    refine ⟨hnd, fun i => ?_⟩
    rw [← hset i]
    simpa only [Fin.getElem_fin, Graph.adjBool_eq_true_iff] using h i i.isLt
  · intro h i hi
    have hs := hset ⟨i, hi⟩
    simp only [Fin.getElem_fin] at hs
    rw [hs]
    simpa only [Fin.getElem_fin, Graph.adjBool_eq_true_iff] using h.clique ⟨i, hi⟩

/-- Recognize chordality by checking the reversed LexBFS order. -/
def isChordalDecide (G : Graph) : Bool :=
  peoCheck G (lexBFSGraph G).reverse

/-- Decide chordality and colorability within the given bound. -/
def chordalKColoringDecide (x : ChromaticNumberInstance) : Bool :=
  let order := lexBFSGraph x.graph
  peoCheck x.graph order.reverse &&
    (colorsOfOrder x.graph order).all fun e => decide (e.2 < x.colors)

private theorem setOf_mem_distinctVertices (G : Graph) :
    {v | v ∈ G.distinctVertices} = {v | v ∈ G.vertices} :=
  Set.ext fun _ => Graph.mem_distinctVertices

theorem mem_chordalGraphs_iff (G : Graph) : G ∈ ChordalGraphs ↔ isChordalDecide G = true := by
  rw [isChordalDecide, lexBFSGraph_eq, peoCheck_eq_true_iff G
    (List.nodup_reverse.mpr (nodup_lexBFS (Graph.nodup_distinctVertices G))),
    ← isChordal_induce_iff (fun u _ v _ => Graph.adjBool_eq_true_iff G u v)
      (Graph.nodup_distinctVertices G),
    setOf_mem_distinctVertices]
  rfl

theorem mem_chordalKColoring_iff (x : ChromaticNumberInstance) :
    x ∈ ChordalKColoring ↔ chordalKColoringDecide x = true := by
  obtain ⟨G, k⟩ := x
  change _ ↔ (isChordalDecide G &&
    (chordalColorsGraph G).all fun e => decide (e.2 < k)) = true
  rw [Bool.and_eq_true, ← mem_chordalGraphs_iff]
  simp only [ChordalKColoring, Set.mem_ofPred_eq, mem_ChromaticNumber_iff]
  refine and_congr_right fun hG => ?_
  have hG' : IsChordal (G.toSimpleGraph.induce {v | v ∈ G.distinctVertices}) := by
    rw [setOf_mem_distinctVertices]
    exact hG
  simp only [chordalColorsGraph_eq, List.all_eq_true, List.mem_map, List.mem_reverse, mem_lexBFS,
    Graph.mem_distinctVertices, decide_eq_true_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  rw [mem_KColoring_iff]
  constructor
  · rintro ⟨c, hck, hc⟩ w hw
    let c' : (G.toSimpleGraph.induce {v | v ∈ G.distinctVertices}).Coloring (Fin k) :=
      SimpleGraph.Coloring.mk (fun v => ⟨c v, hck v (Graph.mem_distinctVertices.mp v.property)⟩)
        (fun {u v} huv he => hc u (Graph.mem_distinctVertices.mp u.property)
          v (Graph.mem_distinctVertices.mp v.property) huv (congrArg Fin.val he))
    exact lt_of_coloring (fun u _ v _ => Graph.adjBool_eq_true_iff G u v) hG' c'
      (Graph.mem_distinctVertices.mpr hw)
  · intro h
    let c := coloring G.distinctVertices
      (fun u _ v _ => Graph.adjBool_eq_true_iff G u v)
    exact ⟨chordalColoring G.adjBool G.distinctVertices, h,
      fun u hu v hv huv => c.valid (v := ⟨u, Graph.mem_distinctVertices.mpr hu⟩)
        (w := ⟨v, Graph.mem_distinctVertices.mpr hv⟩) huv⟩

/-- A framed `encGraph` followed by a framed list of binary vertex identifiers. -/
private abbrev encGraphWithVertices : Graph × List ℕ ↪ List Bool :=
  encProd encGraph (encList encNat)

/-- Framed pairs of a framed binary vertex identifier followed by a binary color. -/
abbrev encVertexColors : List (ℕ × ℕ) ↪ List Bool := encList (encProd encNat encNat)

private theorem computableInPolyTime_pickStep :
    ComputableInPolyTime (fun | ((p, b), u) => pickStep p b u)
      (encProd (encProd encGraphWithVertices encNat) encNat) encNat := by
  unfold pickStep label
  fun_prop

private theorem computableInPolyTime_pick :
    ComputableInPolyTime (fun | ((G, vis), rem) => pick G vis rem)
      (encProd encGraphWithVertices (encList encNat)) encNat := by
  unfold pick
  have hpar : ComputableInPolyTime (Prod.fst : (Graph × List ℕ) × List ℕ → Graph × List ℕ)
      (encProd encGraphWithVertices (encList encNat))
      (encProd encGraph (encList encNat)) := by fun_prop
  have hlist : ComputableInPolyTime (fun x : (Graph × List ℕ) × List ℕ => x.2.tail)
      (encProd encGraphWithVertices (encList encNat)) (encList encNat) := by
    fun_prop
  have hinit : ComputableInPolyTime (fun x : (Graph × List ℕ) × List ℕ => x.2.headD 0)
      (encProd encGraphWithVertices (encList encNat)) encNat := by fun_prop
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (step := pickStep)
    hpar hlist hinit computableInPolyTime_pickStep PolyBounded.self ?_
  intro x b u hu
  have hu' := (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
    x.2 _ (List.mem_of_mem_tail hu))
  have hx := length_encProd (enc₁ := encGraphWithVertices) (enc₂ := encList encNat) x
  unfold pickStep
  split_ifs <;> omega

@[local fun_prop]
private theorem computableInPolyTime_pick_comp {γ : Type} {enc : γ ↪ List Bool} {G : γ → Graph}
    {vis rem : γ → List ℕ} (hG : ComputableInPolyTime G enc encGraph)
    (hvis : ComputableInPolyTime vis enc (encList encNat))
    (hrem : ComputableInPolyTime rem enc (encList encNat)) :
    ComputableInPolyTime (fun x => pick (G x) (vis x) (rem x)) enc encNat := by
  exact computableInPolyTime_pick.comp ((hG.prod hvis).prod hrem)

private theorem computableInPolyTime_lexStep :
    ComputableInPolyTime (fun p : Graph × SearchState => lexStep p.1 p.2)
      (encProd encGraph encSearchState) encSearchState := by
  unfold lexStep
  fun_prop

private theorem lexStep_invariant (G : Graph) {s : SearchState}
    (h : (s.visited ++ s.remaining).Perm G.distinctVertices ∧ s.remaining.Nodup) :
    ((lexStep G s).visited ++ (lexStep G s).remaining).Perm G.distinctVertices ∧
      (lexStep G s).remaining.Nodup := by
  obtain ⟨vis, rem⟩ := s
  obtain ⟨hperm, hnd⟩ := h
  obtain _ | ⟨r, rs⟩ := rem
  · exact ⟨hperm, hnd⟩
  have hmem : pick G vis (r :: rs) ∈ r :: rs := by
    rw [pick_cons]
    exact select_mem _ _ _ _
  have hfilter : (r :: rs).filter (fun v => v != pick G vis (r :: rs)) =
      (r :: rs).erase (pick G vis (r :: rs)) := by
    rw [hnd.erase_eq_filter]
  simp only [lexStep, List.isEmpty_cons, Bool.false_eq_true, ite_false, hfilter]
  refine ⟨?_, hnd.erase _⟩
  refine List.Perm.trans ?_ hperm
  rw [List.append_assoc]
  exact List.Perm.append_left _ (List.perm_cons_erase hmem).symm

/-- LexBFS is polynomial time. -/
theorem computableInPolyTime_lexBFSGraph :
    ComputableInPolyTime lexBFSGraph encGraph (encList encNat) := by
  have hcount : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph
      encUnary := by
    have := Graph.computableInPolyTime_distinctVertices
    fun_prop
  have hinit : ComputableInPolyTime (fun G : Graph => (⟨[], G.distinctVertices⟩ : SearchState))
      encGraph encSearchState := by
    have := Graph.computableInPolyTime_distinctVertices
    fun_prop
  have hE := ComputableInPolyTime.polyBounded_length Graph.computableInPolyTime_distinctVertices
  obtain ⟨hloop, -⟩ := ComputableInPolyTime.iterateWith_spec (par := id) (step := lexStep)
    ComputableInPolyTime.id' hcount hinit computableInPolyTime_lexStep
    (fun G _ s => (s.visited ++ s.remaining).Perm G.distinctVertices ∧ s.remaining.Nodup)
    (fun G => ⟨List.Perm.refl _, Graph.nodup_distinctVertices G⟩)
    (fun G _ _ _ h => lexStep_invariant G h)
    (size := fun G => 2 * (encList encNat G.distinctVertices).length + 1)
    (by growth_poly)
    (fun G _ s _ h => by
      have hlen := (h.1.map (fun v => 2 * (encNat v).length + 1)).sum_eq
      rw [encSearchState_apply, length_encProd]
      dsimp only
      simp only [length_encList, List.map_append, List.sum_append] at hlen ⊢
      omega)
  exact encSearchState_visited_polyTime hloop

@[local fun_prop]
private theorem computableInPolyTime_lexBFSGraph_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Graph}
    (hG : ComputableInPolyTime G enc encGraph) :
    ComputableInPolyTime (fun x => lexBFSGraph (G x)) enc (encList encNat) :=
  computableInPolyTime_lexBFSGraph.comp hG

private theorem computableInPolyTime_unusedColor :
    ComputableInPolyTime unusedColor (encList encNat) encNat := by
  unfold unusedColor firstMissing
  simp only [List.mem_toFinset]
  have hr : ComputableInPolyTime (fun l : List ℕ => List.range (l.length + 1)) (encList encNat)
      (encList encUnary) := by fun_prop
  have hc : ComputableInPolyTime (fun l : List ℕ => l.map fun i => i) (encList encUnary)
      (encList encNat) := by fun_prop
  have hb : ComputableInPolyTime (fun l : List ℕ => List.range (l.length + 1)) (encList encNat)
      (encList encNat) := by
    simpa only [Function.comp_def, List.map_id'] using hc.comp hr
  have ht : ComputableInPolyTime (fun p : List ℕ × ℕ => decide (p.2 ∉ p.1))
      (encProd (encList encNat) encNat) encBool := by fun_prop
  have hf := ComputableInPolyTime.findWithInput (test := fun l n => decide (n ∉ l)) hb ht
  exact ComputableInPolyTime.optionGetDWithInput hf (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_unusedColor_comp {γ : Type} {enc : γ ↪ List Bool}
    {l : γ → List ℕ}
    (hl : ComputableInPolyTime l enc (encList encNat)) :
    ComputableInPolyTime (fun x => unusedColor (l x)) enc encNat :=
  computableInPolyTime_unusedColor.comp hl

private theorem computableInPolyTime_colorStep :
    ComputableInPolyTime
      (fun | ((G, acc), v) => colorStep G acc v)
      (encProd (encProd encGraph encVertexColors) encNat)
      encVertexColors := by
  unfold colorStep
  fun_prop

private theorem computableInPolyTime_colorsOfOrder :
    ComputableInPolyTime (fun p : Graph × List ℕ => colorsOfOrder p.1 p.2)
      encGraphWithVertices encVertexColors := by
  unfold colorsOfOrder
  have hinit : ComputableInPolyTime (fun _ : Graph × List ℕ => ([] : List (ℕ × ℕ)))
      encGraphWithVertices encVertexColors := by fun_prop
  have hE := ComputableInPolyTime.polyBounded_length
    (ComputableInPolyTime.snd encGraph (encList encNat))
  obtain ⟨hfold, -⟩ := ComputableInPolyTime.foldlWith_spec
    (par := Prod.fst) (list := Prod.snd) (step := colorStep)
    (by fun_prop) (by fun_prop) hinit
    computableInPolyTime_colorStep
    (fun _ consumed state => state.length = consumed.length ∧
      ∀ e ∈ state, e.1 ∈ consumed ∧ e.2 ≤ consumed.length)
    (fun _ => ⟨rfl, by simp⟩)
    (fun G consumed state v _ ⟨hlen, hst⟩ => by
      refine ⟨by simp [colorStep, hlen], fun e he => ?_⟩
      simp only [colorStep, List.mem_cons] at he
      rcases he with rfl | he
      · refine ⟨by simp, ?_⟩
        have := unusedColor_le_length ((state.filter fun e => G.1.adjBool v e.1).map Prod.snd)
        have := List.length_filter_le (fun e => G.1.adjBool v e.1) state
        simp only [List.length_map, List.length_append, List.length_singleton] at *
        omega
      · obtain ⟨h₁, h₂⟩ := hst e he
        exact ⟨List.mem_append_left _ h₁, by
          simp
          omega⟩)
    (size := fun G => (encList encNat G.2).length *
      (2 * (3 * (encList encNat G.2).length + 1) + 1))
    (by growth_poly)
    (fun G consumed state hpre ⟨hlen, hst⟩ => by
      have hsub : consumed.length ≤ G.2.length := hpre.length_le
      have hvs := length_le_length_encList encNat G.2
      refine (length_encList_le _ state (b := 3 * (encList encNat G.2).length + 1)
        fun e he => ?_).trans (Nat.mul_le_mul_right _ (by omega))
      obtain ⟨h₁, h₂⟩ := hst e he
      have h₁' := (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
        G.2 _ (hpre.subset h₁))
      have h₂' := length_encNat_le_self e.2
      rw [length_encProd]
      omega)
  exact hfold

@[local fun_prop]
private theorem computableInPolyTime_colorsOfOrder_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Graph} {order : γ → List ℕ} (hG : ComputableInPolyTime G enc encGraph)
    (horder : ComputableInPolyTime order enc (encList encNat)) :
    ComputableInPolyTime (fun x => colorsOfOrder (G x) (order x)) enc encVertexColors :=
  computableInPolyTime_colorsOfOrder.comp (g := fun x => (G x, order x)) (hG.prod horder)

/-- The greedy coloring is polynomial time. -/
theorem computableInPolyTime_chordalColorsGraph :
    ComputableInPolyTime chordalColorsGraph encGraph encVertexColors := by
  unfold chordalColorsGraph
  fun_prop

private theorem computableInPolyTime_laterNeighbors :
    ComputableInPolyTime
      (fun | ((G, order), p) => laterNeighbors G order p)
      (encProd encGraphWithVertices (encProd encNat encUnary)) (encList encNat) := by
  unfold laterNeighbors
  fun_prop

private theorem computableInPolyTime_peoCheck :
    ComputableInPolyTime (fun p : Graph × List ℕ => peoCheck p.1 p.2)
      encGraphWithVertices encBool := by
  have hl : ComputableInPolyTime (fun p : Graph × List ℕ => p.2.zipIdx)
      encGraphWithVertices (encList (encProd encNat encUnary)) := by fun_prop
  apply ComputableInPolyTime.allWithInput hl
  exact ComputableInPolyTime.allDistinctPairsWithInput
    computableInPolyTime_laterNeighbors (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_peoCheck_comp {γ : Type} {enc : γ ↪ List Bool} {G : γ → Graph}
    {σ : γ → List ℕ} (hG : ComputableInPolyTime G enc encGraph)
    (hσ : ComputableInPolyTime σ enc (encList encNat)) :
    ComputableInPolyTime (fun x => peoCheck (G x) (σ x)) enc encBool :=
  computableInPolyTime_peoCheck.comp (hG.prod hσ)

theorem computableInPolyTime_isChordalDecide :
    ComputableInPolyTime isChordalDecide encGraph encBool := by
  unfold isChordalDecide
  fun_prop

theorem computableInPolyTime_chordalKColoringDecide :
    ComputableInPolyTime chordalKColoringDecide encChromaticNumber encBool := by
  have hinput := ComputableInPolyTime.fst encChromaticNumber (encList encNat)
  have hgraph := encChromaticNumber_graph_polyTime hinput
  have hbound := encChromaticNumber_colors_polyTime hinput
  have horder := ComputableInPolyTime.snd encChromaticNumber (encList encNat)
  have hchecks : ComputableInPolyTime (fun p : ChromaticNumberInstance × List ℕ =>
      peoCheck p.1.graph p.2.reverse &&
        (colorsOfOrder p.1.graph p.2).all fun e => decide (e.2 < p.1.colors))
      (encProd encChromaticNumber (encList encNat)) encBool := by
    apply ComputableInPolyTime.bool_and'
    · exact computableInPolyTime_peoCheck_comp hgraph (by fun_prop)
    · apply ComputableInPolyTime.allWithInput
        (computableInPolyTime_colorsOfOrder_comp hgraph horder)
      exact ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd _ _).snd'
        (hbound.comp (ComputableInPolyTime.fst _ _))
  have hprepare : ComputableInPolyTime (fun x : ChromaticNumberInstance =>
      (x, lexBFSGraph x.graph)) encChromaticNumber
      (encProd encChromaticNumber (encList encNat)) :=
    ComputableInPolyTime.id'.prod (computableInPolyTime_lexBFSGraph.comp
      (encChromaticNumber_graph_polyTime ComputableInPolyTime.id'))
  have h := hchecks.comp hprepare
  unfold chordalKColoringDecide
  simpa only [Function.comp_def] using h

/-- Chordal recognition is in `P`. -/
theorem chordalGraphs_mem_P : ChordalGraphs ∈ P encGraph :=
  mem_P.mpr ⟨isChordalDecide, computableInPolyTime_isChordalDecide, mem_chordalGraphs_iff⟩

/-- Chordal colorability with a binary color bound is in `P`. -/
theorem chordalKColoring_mem_P : ChordalKColoring ∈ P encChromaticNumber :=
  mem_P.mpr ⟨chordalKColoringDecide, computableInPolyTime_chordalKColoringDecide,
    mem_chordalKColoring_iff⟩

private def fan : Graph :=
  ⟨[0, 1, 2, 3, 4], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4)]⟩

private def square : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]⟩

private example : lexBFSGraph fan = [0, 1, 2, 3, 4] := by decide

private example : chordalColorsGraph fan = [(4, 2), (3, 1), (2, 2), (1, 1), (0, 0)] := by decide

private example : isChordalDecide fan = true ∧
    chordalKColoringDecide ⟨fan, 3⟩ = true ∧
    chordalKColoringDecide ⟨fan, 2⟩ = false := by decide

-- Colorability does not imply chordality.
private example : isChordalDecide square = false ∧
    chordalKColoringDecide ⟨square, 4⟩ = false := by decide

private example : chordalKColoringDecide ⟨⟨[], []⟩, 0⟩ = true ∧
    chordalKColoringDecide ⟨⟨[7], []⟩, 0⟩ = false ∧
    chordalKColoringDecide ⟨⟨[7], []⟩, 1⟩ = true := by decide

-- Duplicate vertices, loops, and reversed edges.
private example : chordalKColoringDecide ⟨⟨[0, 1, 0], [(0, 0), (1, 0)]⟩, 2⟩ = true ∧
    chordalKColoringDecide ⟨⟨[0, 1, 0], [(0, 0), (1, 0)]⟩, 1⟩ = false := by decide

-- Undeclared endpoints are ignored.
private example : chordalKColoringDecide ⟨⟨[0, 1], [(0, 8), (8, 1)]⟩, 1⟩ = true := by decide

-- Binary color bounds are not enumerated.
private example : chordalKColoringDecide ⟨fan, 2 ^ 80⟩ = true := by decide

-- Binary vertex identifiers are not enumerated.
private example : chordalKColoringDecide ⟨⟨[0, 2 ^ 80], [(0, 2 ^ 80)]⟩, 2⟩ = true := by decide

end Cslib.Algorithms.Lean.ChordalColoring
