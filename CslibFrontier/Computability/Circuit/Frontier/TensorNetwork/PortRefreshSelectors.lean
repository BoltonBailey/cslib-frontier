/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyGrouping
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Checking selector copies locally at the refresh ports

Every incident dart carries the same public sequence header in a valid grouped term.
Connectivity forces local agreement to pick one sequence throughout the graph. Its
payload slices then supply exactly the selected base-map arguments.
This rotation-map version of selector grouping uses the incident darts at each
vertex, including separate slots for parallel edges. Only the optional numbering
by two copies of the port labels needs a loopless vertex.

## Main definitions

`PortArcs` indexes the incident darts. `readPortSelectors` decodes the local data and
`packedPortEntries` slices the payload for each selected term. `portMap` evaluates the
resulting entries when the selectors agree.

## Main results

* `portArcNumbers` identifies the two local banks with the incident directed arcs.
* `readPortSelectors_iff` separates header comparison, decoding and width checks.
* `contract_portMap` counts each selector sequence and its shared fields once.
-/

public section

namespace Cslib.RotationMap

open Finset Circuits.Frontier.SixPartyLayout

variable {V D : Type*} (G : RotationMap V D)

/-- Arcs incident to the port, indexed by their original outgoing darts. -/
abbrev PortArcs (v : V) := {e : V × D // e.1 = v ∨ (G.rot e).1 = v}

/-- Read an incident refresh field from either an outgoing or an incoming local slot.
Looplessness keeps the two records distinct even when several arcs share endpoints. -/
@[expose] def portArcNumbers [DecidableEq V] (v : V) (loopless : ∀ i, G.neighbor v i ≠ v) :
    D ⊕ D ≃ G.PortArcs v where
  toFun
    | .inl i => ⟨(v, i), Or.inl rfl⟩
    | .inr i => ⟨G.rot (v, i), Or.inr (congrArg Prod.fst (G.rot_rot (v, i)))⟩
  invFun e := if e.val.1 = v then .inl e.val.2 else .inr (G.rot e.val).2
  left_inv := by
    rintro (i | i)
    · simp
    · have h : (G.rot (v, i)).1 ≠ v := loopless i
      simp [h, G.rot_rot]
  right_inv := by
    rintro ⟨⟨x, i⟩, hx⟩
    by_cases h : x = v
    · subst x
      simp
    · simp only [h, ↓reduceIte]
      apply Subtype.ext
      have hdst := hx.resolve_left h
      have he : (v, (G.rot (x, i)).2) = G.rot (x, i) := Prod.ext hdst.symm rfl
      exact (congrArg G.rot he).trans (G.rot_rot (x, i))

private theorem common_header {A : Type*} (conn : G.toSimpleGraph.Connected) (i₀ : D)
    (h : V × D → A) (agree : ∀ v (e : G.PortArcs v), h e.val = h (v, i₀)) :
    ∀ e e', h e = h e' := by
  have hedge {v w : V} (ha : G.toSimpleGraph.Adj v w) : h (v, i₀) = h (w, i₀) := by
    obtain ⟨_, i, hi⟩ := ha
    exact (agree v ⟨(v, i), Or.inl rfl⟩).symm.trans (agree w ⟨(v, i), Or.inr hi⟩)
  have hwalk {v w : V} (path : G.toSimpleGraph.Walk v w) : h (v, i₀) = h (w, i₀) := by
    induction path with
    | nil => rfl
    | cons ha _ ih => exact (hedge ha).trans ih
  intro e e'
  exact (agree e.1 ⟨e, Or.inl rfl⟩).trans <|
    (hwalk (conn e.1 e'.1).some).trans (agree e'.1 ⟨e', Or.inl rfl⟩).symm

variable [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {N u s : ℕ}

/-- Decode the locally agreed selector sequence and check its announced total widths. -/
@[expose] def readPortSelectors (i₀ : D) (w : Fin N → V × D → ℕ) (payload : V × D → ℕ) (v : V)
    (z : (e : G.PortArcs v) → SelectorField u s (payload e.val)) :
    Option (Sequences (u := u) w payload) :=
  let base := (z ⟨(v, i₀), Or.inl rfl⟩).header
  if ∀ e, (z e).header = base then
    (decodeSelectors N base).bind fun seq =>
      if h : payloadWidth w seq = payload then some ⟨seq, h⟩ else none
  else none

section

variable (v : V) (i₀ : D) (width : Fin N → V × D → ℕ) (payload : V × D → ℕ)
  (fields : (e : G.PortArcs v) → SelectorField u s (payload e.val))

/-- The selector header at the distinguished outgoing incident arc. -/
@[expose] def anchorHeader : Fin u → BitString s := (fields ⟨(v, i₀), Or.inl rfl⟩).header

omit [DecidableEq D] in
/-- Local decoding succeeds exactly when headers agree, the anchor decodes and the
selected sequence has the declared payload widths. -/
theorem readPortSelectors_iff :
    (G.readPortSelectors i₀ width payload v fields).isSome ↔
      (∀ e, (fields e).header = anchorHeader G v i₀ payload fields) ∧
        ∃ selector, decodeSelectors N (anchorHeader G v i₀ payload fields) = some selector ∧
          payloadWidth width selector = payload := by
  unfold readPortSelectors anchorHeader
  dsimp only
  split
  next agrees =>
    cases hs : decodeSelectors N (fields ⟨(v, i₀), Or.inl rfl⟩).header with
    | none => simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true,
        reduceCtorEq, false_and, exists_false, and_false]
    | some selector =>
      by_cases valid : payloadWidth width selector = payload
      · simp only [Option.bind_some, dite_eq_left valid, Option.isSome_some,
          Option.some.injEq, true_iff]
        exact ⟨agrees, selector, rfl, valid⟩
      · simp only [Option.bind_some, dite_eq_right valid, Option.isSome_none,
          Bool.false_eq_true, Option.some.injEq, false_iff]
        rintro ⟨_, q, rfl, h⟩
        exact valid h
  next disagrees => simp only [Option.isSome_none, Bool.false_eq_true, disagrees, false_and]

end

omit [DecidableEq D] in
private theorem read_packed (i₀ : D) (w : Fin N → V × D → ℕ) (p : V × D → ℕ)
    (hN : N ≤ 2 ^ s) (x : SequenceFields (u := u) w p) (v : V) :
    G.readPortSelectors i₀ w p v (fun e => packSequence w p hN x e.val) = some x.1 := by
  simp [readPortSelectors, packSequence, decode_encodeSelectors, x.1.property]

omit [DecidableEq D] in
private theorem valid_of_reads (conn : G.toSimpleGraph.Connected) (i₀ : D)
    (w : Fin N → V × D → ℕ) (p : V × D → ℕ) (hN : N ≤ 2 ^ s)
    (x : (e : V × D) → SelectorField u s (p e))
    (hx : ∀ v, (G.readPortSelectors i₀ w p v (fun e => x e.val)).isSome) :
    ValidPacked w p hN x := by
  have hl (v) : (∀ e : G.PortArcs v, (x e.val).header = (x (v, i₀)).header) ∧
      ∃ seq : Sequences (u := u) w p, decodeSelectors N (x (v, i₀)).header = some seq.val := by
    obtain ⟨agree, seq, dec, fits⟩ := (G.readPortSelectors_iff v i₀ w p _).mp (hx v)
    exact ⟨agree, ⟨seq, fits⟩, dec⟩
  obtain ⟨root⟩ := conn.nonempty
  obtain ⟨seq, hs⟩ := (hl root).2
  refine ⟨seq, fun e => ?_⟩
  exact (common_header G conn i₀ (fun e => (x e).header) (fun v => (hl v).1) e (root, i₀)).trans
    (encode_of_decodeSelectors hN hs).symm

/-- The selected term and its supply bits on the arcs incident to a port. -/
structure PortSlice (w : Fin N → V × D → ℕ) (v : V) where
  /-- The term selected for this copy. -/
  term : Fin N
  /-- Each arc supplies the number of bits prescribed by the selected term. -/
  supply : (e : G.PortArcs v) → BitString (w term e.val)

/-- Decode the packed words once per port and slice their payloads in copy order.
A failed header or width check rejects the entire port. -/
@[expose] def packedPortEntries (i₀ : D) (w : Fin N → V × D → ℕ) (p : V × D → ℕ)
    (v : V) (z : (e : G.PortArcs v) → BitString (u * s + p e.val)) :
    Option (Fin u → G.PortSlice w v) :=
  let x (e : G.PortArcs v) := (SelectorField.equivBits u s (p e.val)).symm (z e)
  (G.readPortSelectors i₀ w p v x).map fun seq i =>
    ⟨seq.val i, fun e => sliceAtWidth (fun j => w (seq.val j) e.val)
      (congrFun seq.property e.val) (x e).bits i⟩

variable {R : Type*}

/-- A port's grouped coefficient. The fixed demand coordinates of each slice may be included
in `L`. On success it multiplies exactly one scalar per selected base copy. -/
@[expose] def portMap [CommMonoid R] [Zero R] (i₀ : D) (w : Fin N → V × D → ℕ) (p : V × D → ℕ)
    (L : (i : Fin u) → (k : Fin N) → (v : V) → ((e : G.PortArcs v) → BitString (w k e.val)) → R)
    (v : V) (z : (e : G.PortArcs v) → BitString (u * s + p e.val)) : R :=
  match G.packedPortEntries i₀ w p v z with
  | none => 0
  | some entries => ∏ i, L i (entries i).term v (entries i).supply

/-- Contracting the physical port maps sums exactly once over each selector sequence of the
announced width and its array of shared per-edge strings. -/
theorem contract_portMap [CommSemiring R] (conn : G.toSimpleGraph.Connected) (i₀ : D)
    (w : Fin N → V × D → ℕ) (p : V × D → ℕ) (hN : N ≤ 2 ^ s)
    (L : (i : Fin u) → (k : Fin N) → (v : V) → ((e : G.PortArcs v) → BitString (w k e.val)) → R) :
    (∑ z : (e : V × D) → BitString (u * s + p e),
      ∏ v, G.portMap (s := s) i₀ w p L v (fun e => z e.val)) =
      ∑ x : SequenceFields (u := u) w p, ∏ v, ∏ i, L i (x.1.val i) v (fun e => x.2 e.val i) := by
  classical
  have : Nonempty (V × D) := ⟨conn.nonempty.some, i₀⟩
  let pack := packedSequenceEquiv w p hN (u := u)
  let weight (x : (e : V × D) → SelectorField u s (p e)) :=
    ∏ v, G.portMap (s := s) i₀ w p L v (fun e => (SelectorField.equivBits u s (p e.val)) (x e.val))
  calc
    _ = ∑ x, weight x := by
      symm
      exact Fintype.sum_equiv (Equiv.piCongrRight fun e => SelectorField.equivBits u s (p e))
        _ _ fun _ => rfl
    _ = _ := by
      symm
      refine Fintype.sum_of_injective (Subtype.val ∘ pack)
        (Subtype.val_injective.comp pack.injective) _ _ ?_ fun x => ?_
      · intro y hy
        have hn : ¬ ValidPacked w p hN y := fun h =>
          hy ⟨pack.symm ⟨y, h⟩, congrArg Subtype.val (pack.apply_symm_apply _)⟩
        obtain ⟨v, h⟩ := not_forall.mp (mt (valid_of_reads G conn i₀ w p hN y) hn)
        apply prod_eq_zero (mem_univ v)
        simp [portMap, packedPortEntries, Option.not_isSome_iff_eq_none.mp h]
      · change _ = weight (packSequence w p hN x)
        refine prod_congr rfl fun v _ => ?_
        simp only [portMap, packedPortEntries, Equiv.symm_apply_apply]
        rw [read_packed]
        simp only [Option.map_some, packSequence, Equiv.apply_symm_apply]

end Cslib.RotationMap
