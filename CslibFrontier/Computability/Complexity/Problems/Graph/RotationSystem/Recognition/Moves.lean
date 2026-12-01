/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.Bounds
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.GetD

/-!
# Finite move assignments for frozen sparse equations

Assignments have one bit per segment/vertex pair in the finite frame. Frozen segments contribute
zero, including when the unused assignment bit is true. The sparse solver's arbitrary binary
label assignment and this finite move semantics are equivalent; neither direction assumes any
recognizer or topological theorem.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open Cslib.Logic.PL

/-- The finite rectangle of potential segment/vertex moves. -/
abbrev Moves (F : Frame) := Fin F.segments.length → Fin F.vertexCount → Bool

/-- Total lookup of a finite move table, returning zero outside the rectangle. -/
@[expose] def readMove (F : Frame) (moves : Moves F) (e v : ℕ) : Bool :=
  if he : e < F.segments.length then
    if hv : v < F.vertexCount then moves ⟨e, he⟩ ⟨v, hv⟩ else false
  else false

/-- Frozen edges contribute zero; all other entries are read from the finite move rectangle. -/
@[expose] def finiteMoveValue (F : Frame) (moves : Moves F) (e : Segment × ℕ) (v : ℕ) : Bool :=
  if e.1.frozen then false else readMove F moves e.2 v

/-- The literal independent-pair switch equations, with all frozen contributions zero. -/
@[expose] def MoveEquations (F : Frame) (moves : Moves F) : Prop :=
  ∀ e ∈ F.segments.zipIdx, ∀ f ∈ F.segments.zipIdx,
    f.2 < e.2 → independent e.1.endpoints f.1.endpoints = true →
      finiteMoveValue F moves e f.1.source + finiteMoveValue F moves e f.1.target +
        (finiteMoveValue F moves f e.1.source + finiteMoveValue F moves f e.1.target) =
          crossing F.order e.1.endpoints f.1.endpoints

/-- Decode a binary move label by quotient and remainder, with a total zero fallback. -/
@[expose] def assignmentOfMoves (F : Frame) (moves : Moves F) (label : ℕ) : Bool :=
  readMove F moves (label / F.vertexCount) (label % F.vertexCount)

private theorem entry_bounds {F : Frame} (hF : BoundedEndpoints F)
    {e : Segment × ℕ} (he : e ∈ F.segments.zipIdx) :
    e.2 < F.segments.length ∧ e.1.source < F.vertexCount ∧ e.1.target < F.vertexCount := by
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
  exact ⟨hi, hF e.1 (hv ▸ List.getElem_mem hi)⟩

/-- Binary label decoding is exact throughout the finite move rectangle. -/
theorem assignmentOfMoves_label (F : Frame) (moves : Moves F) {e v : ℕ}
    (hv : v < F.vertexCount) :
    assignmentOfMoves F moves (moveLabel F.vertexCount e v) = readMove F moves e v := by
  simp only [assignmentOfMoves, moveLabel, Nat.mul_comm e F.vertexCount,
    Nat.mul_add_div (by omega : 0 < F.vertexCount), Nat.div_eq_of_lt hv,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

/-- Every finite move table evaluates the sparse rows exactly as the frozen switch equations. -/
theorem holds_assignmentOfMoves_iff {F : Frame} (hF : BoundedEndpoints F) (moves : Moves F) :
    (compileFrame F).Holds (assignmentOfMoves F moves) ↔ MoveEquations F moves := by
  rw [holds_compileFrame_iff]
  have value (e : Segment × ℕ) (v : ℕ) (hv : v < F.vertexCount) :
      moveValue F (assignmentOfMoves F moves) e v = finiteMoveValue F moves e v := by
    simp only [moveValue, finiteMoveValue, assignmentOfMoves_label F moves hv]
  refine forall₂_congr fun e he => forall₂_congr fun f hf => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  obtain ⟨_, es, et⟩ := entry_bounds hF he
  obtain ⟨_, fs, ft⟩ := entry_bounds hF hf
  rw [row_holds_iff, value e _ fs, value e _ ft, value f _ es, value f _ et]

/-- Sparse satisfiability is precisely existence of finitely many move bits with frozen zeros.
Unused and out-of-range labels in the solver's assignment have no effect. -/
theorem satisfiable_iff_exists_moves {F : Frame} (hF : BoundedEndpoints F) :
    XORSAT.Satisfiable (compileFrame F) ↔ ∃ moves : Moves F, MoveEquations F moves := by
  constructor
  · rintro ⟨assignment, ha⟩
    let moves : Moves F := fun e v => assignment (moveLabel F.vertexCount e.val v.val)
    refine ⟨moves, fun e he f hf hlt hind => ?_⟩
    obtain ⟨el, es, et⟩ := entry_bounds hF he
    obtain ⟨fl, fs, ft⟩ := entry_bounds hF hf
    have value (x : Segment × ℕ) (v : ℕ) (hx : x.2 < F.segments.length)
        (hv : v < F.vertexCount) :
        finiteMoveValue F moves x v = moveValue F assignment x v := by
      simp only [finiteMoveValue, readMove, hx, hv, dite_true, moves, moveValue]
    simpa only [value e _ el fs, value e _ el ft, value f _ fl es, value f _ fl et] using
      (row_holds_iff F assignment e f).mp ((holds_compileFrame_iff F assignment).mp ha
        e he f hf hlt hind)
  · rintro ⟨moves, hm⟩
    exact ⟨assignmentOfMoves F moves, (holds_assignmentOfMoves_iff hF moves).mpr hm⟩

/-- Every stored bit at a frozen segment is literally zero. -/
@[expose] def FrozenMoves (F : Frame) (moves : Moves F) : Prop :=
  ∀ e v, (F.segments.getD e.val ((0, 0), false)).2 = true → moves e v = false

/-- Explicitly set every frozen-edge entry of the finite rectangle to zero. -/
@[expose] def freezeMoves (F : Frame) (moves : Moves F) : Moves F := fun e v =>
  if (F.segments.getD e.val ((0, 0), false)).2 then false else moves e v

/-- With literal zero moves on frozen segments, the sparse rows are exactly the four
stored endpoint bits for each unordered independent pair of subdivision edges. -/
theorem moveEquations_iff_subdivision_edges {I : FixedRotationInput} {moves : Moves (frame I)}
    (hfrozen : FrozenMoves (frame I) moves) :
    MoveEquations (frame I) moves ↔
      ∀ e f : Fin (subdivisionGraph I).edges.length, f < e →
        independent ((subdivisionGraph I).edges[e]) ((subdivisionGraph I).edges[f]) = true →
          readMove (frame I) moves e.val (Dart.vertex (f, false)) +
            readMove (frame I) moves e.val (Dart.vertex (f, true)) +
            (readMove (frame I) moves f.val (Dart.vertex (e, false)) +
              readMove (frame I) moves f.val (Dart.vertex (e, true))) =
            crossing (referenceOrder I) ((subdivisionGraph I).edges[e])
              ((subdivisionGraph I).edges[f]) := by
  let F := frame I
  let G := subdivisionGraph I
  have hlength : G.edges.length = F.segments.length := by
    simp only [G, F, subdivisionGraph, frame, List.length_map]
  let edge (i : Fin F.segments.length) : Fin G.edges.length :=
    ⟨i.val, by simpa only [hlength] using i.isLt⟩
  have hedge (i : Fin F.segments.length) : G.edges[edge i] = (F.segments[i]).endpoints := by
    change ((subdivide I).map Segment.endpoints)[i.val]'
      (by simpa only [List.length_map, F, frame] using i.isLt) = _
    rw [List.getElem_map]
    rfl
  have hstart (i : Fin F.segments.length) : Dart.vertex (edge i, false) = F.segments[i].source :=
    congrArg Prod.fst ((Dart.edge_eq_vertices (edge i)).symm.trans (hedge i))
  have hfinish (i : Fin F.segments.length) : Dart.vertex (edge i, true) = F.segments[i].target :=
    congrArg Prod.snd ((Dart.edge_eq_vertices (edge i)).symm.trans (hedge i))
  have hentry (i : Fin F.segments.length) : (F.segments[i], i.val) ∈ F.segments.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨i.isLt, rfl⟩)
  have hvalue (i : Fin F.segments.length) (v : ℕ) :
      finiteMoveValue F moves (F.segments[i], i.val) v = readMove F moves i.val v := by
    by_cases h : F.segments[i].frozen = true
    · have hstored : (F.segments.getD i.val ((0, 0), false)).2 = true := by
        rw [List.getD_eq_getElem _ _ i.isLt]
        exact h
      have hz : readMove F moves i.val v = false := by
        by_cases hv : v < F.vertexCount
        · simp only [readMove, i.isLt, hv, dite_true]
          exact hfrozen i ⟨v, hv⟩ hstored
        · simp only [readMove, i.isLt, hv, dite_true, dite_false]
      simp only [finiteMoveValue, h, ↓reduceIte, hz]
    · have hfalse : F.segments[i].frozen = false := Bool.eq_false_iff.mpr h
      simp only [finiteMoveValue, hfalse, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h e f hlt hind
    change MoveEquations F moves at h
    let i : Fin F.segments.length := ⟨e.val, hlength ▸ e.isLt⟩
    let j : Fin F.segments.length := ⟨f.val, hlength ▸ f.isLt⟩
    have hei : edge i = e := Fin.ext rfl
    have hfj : edge j = f := Fin.ext rfl
    have hInd : independent (F.segments[i]).endpoints (F.segments[j]).endpoints = true := by
      rwa [← hedge i, ← hedge j, hei, hfj]
    have heq := h (F.segments[i], i.val) (hentry i) (F.segments[j], j.val) (hentry j) hlt hInd
    rw [← hei, ← hfj, hstart, hfinish, hstart, hfinish, hedge, hedge]
    rw [hvalue i _, hvalue i _, hvalue j _, hvalue j _] at heq
    exact heq
  · rintro h ⟨x, i⟩ hi ⟨y, j⟩ hj hlt hind
    change (x, i) ∈ F.segments.zipIdx at hi
    change (y, j) ∈ F.segments.zipIdx at hj
    obtain ⟨hi', hx⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hi)
    obtain ⟨hj', hy⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hj)
    let e : Fin F.segments.length := ⟨i, hi'⟩
    let f : Fin F.segments.length := ⟨j, hj'⟩
    have hx' : F.segments[e] = x := hx
    have hy' : F.segments[f] = y := hy
    have hInd : independent (G.edges[edge e]) (G.edges[edge f]) = true := by
      simpa only [hedge, hx', hy'] using hind
    have heq := h (edge e) (edge f) hlt hInd
    rw [hstart, hfinish, hstart, hfinish, hedge, hedge] at heq
    change readMove F moves e.val (F.segments[f]).source +
      readMove F moves e.val (F.segments[f]).target +
      (readMove F moves f.val (F.segments[e]).source +
        readMove F moves f.val (F.segments[e]).target) = _ at heq
    rw [← hvalue e _, ← hvalue e _, ← hvalue f _, ← hvalue f _, hx', hy'] at heq
    exact heq

/-- Frozen coordinates can actually be zero in the finite witness, not merely omitted from
its sparse variable list. No value of an unused solver label is treated as a permitted move. -/
theorem satisfiable_iff_exists_frozen_moves {F : Frame} (hF : BoundedEndpoints F) :
    XORSAT.Satisfiable (compileFrame F) ↔
      ∃ moves : Moves F, FrozenMoves F moves ∧ MoveEquations F moves := by
  constructor
  · intro h
    obtain ⟨moves, hm⟩ := (satisfiable_iff_exists_moves hF).mp h
    refine ⟨freezeMoves F moves, fun e v he => by simp only [freezeMoves, he, ↓reduceIte],
      fun e he f hf hlt hind => ?_⟩
    have value (x : Segment × ℕ) (hx : x ∈ F.segments.zipIdx) (v : ℕ)
        (hv : v < F.vertexCount) :
        finiteMoveValue F (freezeMoves F moves) x v = finiteMoveValue F moves x v := by
      obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hx)
      have hread : F.segments.getD x.2 ((0, 0), false) = x.1 := by
        rw [List.getD_eq_getElem _ _ hi, hval]
      simp only [finiteMoveValue, readMove, hi, hv, dite_true, freezeMoves, hread]
      split <;> rfl
    obtain ⟨_, es, et⟩ := entry_bounds hF he
    obtain ⟨_, fs, ft⟩ := entry_bounds hF hf
    simpa only [value e he _ fs, value e he _ ft, value f hf _ es, value f hf _ et] using
      hm e he f hf hlt hind
  · rintro ⟨moves, _, hm⟩
    exact (satisfiable_iff_exists_moves hF).mpr ⟨moves, hm⟩

/-- The actual validated native query decides exactly existence of finite frozen move bits. -/
theorem query_eq_true_iff_exists_moves (I : FixedRotationInput) :
    query I = true ↔ Valid I ∧ ∃ moves : Moves (frame I), MoveEquations (frame I) moves := by
  rw [query_eq_true_iff]
  exact and_congr_right fun hI => satisfiable_iff_exists_moves (boundedEndpoints_frame hI)

/-- Finite query semantics with literal zeros on every coordinate of every fixed segment. -/
theorem query_eq_true_iff_exists_frozen_moves (I : FixedRotationInput) :
    query I = true ↔ Valid I ∧ ∃ moves : Moves (frame I),
      FrozenMoves (frame I) moves ∧ MoveEquations (frame I) moves := by
  rw [query_eq_true_iff]
  exact and_congr_right fun hI => satisfiable_iff_exists_frozen_moves (boundedEndpoints_frame hI)

end Cslib.Complexity.Graph.RotationRecognition
