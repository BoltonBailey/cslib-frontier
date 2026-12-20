/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.Split
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.Declarations
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Equality
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.ContractionGenus
import Mathlib.Data.List.GetD

/-!
# Feasibility of a directed consecutive-block split

The appended connector is contracted in its literal direction, from the fresh hub to the
original vertex. Splitting and contracting retain the direction of the selected block,
including a full fiber, a singleton block, and separate ends of loops. The connector need
not be a bridge. This is an original finite recovery prerequisite, not a parity-query
criterion or a Hanani–Tutte theorem.

## Main results

* `Cslib.Complexity.Graph.RotationRecognition.feasible_split_iff`: exact directed block
  feasibility on the original graph and its fresh-hub split.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open Equiv RotationSystem
open Equiv.Perm.Insertion Equiv.Perm.CycleSurgery

private theorem mem_successor_block {α : Type} (f : Perm α) (L : List α)
    (hn : 0 < L.length) (hnd : L.Nodup)
    (hs : ∀ i, (hi : i + 1 < L.length) → f L[i] = L[i + 1]) (a : α) :
    f a ∈ L ↔ a = f.symm L[0] ∨ (a ∈ L ∧ a ≠ L[L.length - 1]) := by
  refine ⟨fun ha => ?_, ?_⟩
  · obtain ⟨_ | i, hi, he⟩ := List.mem_iff_getElem.mp ha
    · exact Or.inl (f.eq_symm_apply.mpr he.symm)
    · obtain rfl : a = L[i] := f.injective ((hs i hi).trans he).symm
      exact Or.inr ⟨List.getElem_mem _, fun h => absurd (hnd.getElem_inj_iff.mp h) (by omega)⟩
  · rintro (rfl | ⟨ha, hlast⟩)
    · simp [List.getElem_mem hn]
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact hs i (by grind) ▸ List.getElem_mem _

private theorem block_boundary {α : Type} (f : Perm α) (L : List α)
    (hn : 0 < L.length) (hnd : L.Nodup)
    (hs : ∀ i, (hi : i + 1 < L.length) → f L[i] = L[i + 1]) :
    (f.symm L[0] ∈ L ↔ f.symm L[0] = L[L.length - 1]) ∧
      (f L[L.length - 1] ∈ L ↔ f.symm L[0] = L[L.length - 1]) := by
  refine ⟨⟨fun ha => by_contra fun hne => ?_, fun h => h ▸ List.getElem_mem (by omega)⟩,
    by simp [mem_successor_block f L hn hnd hs, eq_comm]⟩
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
  exact absurd (hnd.getElem_inj_iff.mp
    (show L[i + 1]'(by grind) = L[0] by simpa [he] using (hs i (by grind)).symm)) (by omega)

private def splitBase (I : FixedRotationInput) (block : List ℕ) : Graph :=
  ⟨List.range (I.graph.vertices.length + 1),
    I.graph.edges.zipIdx.map fun ((source, target), index) =>
      (redirectEnd I.graph.vertices.length block (2 * index) source,
        redirectEnd I.graph.vertices.length block (2 * index + 1) target)⟩

private theorem contract_split_graph {I : FixedRotationInput} (hI : Valid I) {v : ℕ}
    {block : List ℕ} (hb : ∀ d ∈ block, d ∈ fiber I.graph v) :
    contractLastEdgeGraph (splitBase I block) I.graph.vertices.length v =
      ⟨I.graph.vertices ++ [v], I.graph.edges⟩ := by
  refine Graph.ext (by simpa [contractLastEdgeGraph, Graph.relabel, splitBase,
      map_range_update_fresh] using congrArg (· ++ [v]) hI.1.symm) <|
    List.ext_getElem (by simp [contractLastEdgeGraph, Graph.relabel, splitBase]) fun i _ hi' => ?_
  have he := hI.edge_endpoints_lt (List.getElem_mem hi')
  have restore {d old : ℕ} (hold : old < I.graph.vertices.length)
      (h : I.graph.incidenceVertices.getD d 0 = old) :
      Function.update id I.graph.vertices.length v
        (redirectEnd I.graph.vertices.length block d old) = old := by
    by_cases hd : d ∈ block <;> simp [redirectEnd, List.any_eq_true, hd,
      Function.update_of_ne hold.ne, fun hm => h.symm.trans (mem_fiber.mp (hb _ hm)).2]
  simpa [contractLastEdgeGraph, Graph.relabel, splitBase] using Prod.ext
    (restore he.1 (List.getD_eq_getElem _ _ hi' ▸ getD_incidenceVertices_even I.graph i))
    (restore he.2 (List.getD_eq_getElem _ _ hi' ▸ getD_incidenceVertices_odd I.graph i))

private def splitCoordinates (I : FixedRotationInput) (v : ℕ) (block : List ℕ) :
    Dart (split I v block).graph ≃ Option (Option (Dart I.graph)) :=
  (finCongr (show (split I v block).graph.edges.length = I.graph.edges.length + 1 by
    simp)).prodCongr (Equiv.refl Bool) |>.trans (appendedDartEquiv I.graph.edges.length)

@[local simp] private theorem splitCoordinates_vertex {I : FixedRotationInput} (v : ℕ)
    (block : List ℕ) (z : Option (Option (Dart I.graph))) :
    ((splitCoordinates I v block).symm z).vertex =
      match z with
      | none => v
      | some none => I.graph.vertices.length
      | some (some d) => if d.index ∈ block then I.graph.vertices.length else d.vertex := by
  rcases z with _ | (_ | d)
  · exact edgeEndpoint_split_connector I v block true
  · exact edgeEndpoint_split_connector I v block false
  · change (split I v block).graph.edgeEndpoint d.1.val d.2 = _
    rw [edgeEndpoint_split_old I v block d.1.val d.1.isLt d.2]
    by_cases h : 2 * d.1.val + d.2.toNat ∈ block <;>
      simp [h, redirectEnd, List.any_eq_true, Dart.index, Dart.vertex]

private def blockDarts {G : Graph} {v : ℕ} (block : List ℕ)
    (hb : ∀ d ∈ block, d ∈ fiber G v) : List (Dart G) :=
  block.attach.map fun d => (Dart.indexEquiv G).symm
    ⟨d.val, (mem_fiber.mp (hb d.val d.property)).1⟩

@[local simp] private theorem length_blockDarts {G : Graph} {v : ℕ} (block : List ℕ)
    (hb : ∀ d ∈ block, d ∈ fiber G v) :
    (blockDarts block hb).length = block.length := by
  simp [blockDarts]

private theorem indices_blockDarts {G : Graph} {v : ℕ} (block : List ℕ)
    (hb : ∀ d ∈ block, d ∈ fiber G v) :
    (blockDarts block hb).map Dart.index = block := by
  rw [blockDarts, List.map_map]
  exact (List.map_congr_left fun _ _ =>
    congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply _)).trans
    block.attach_map_subtype_val

@[local simp] private theorem mem_blockDarts {G : Graph} {v : ℕ} (block : List ℕ)
    (hb : ∀ d ∈ block, d ∈ fiber G v) (d : Dart G) :
    d ∈ blockDarts block hb ↔ d.index ∈ block := by
  rw [← List.mem_map_of_injective (f := Dart.index) fun _ _ h =>
    (Dart.indexEquiv G).injective (Fin.ext h), indices_blockDarts]

private theorem vertex_blockDarts {G : Graph} {v : ℕ} (block : List ℕ)
    (hb : ∀ d ∈ block, d ∈ fiber G v) {d : Dart G}
    (hd : d ∈ blockDarts block hb) : d.vertex = v :=
  d.vertex_index ▸ (mem_fiber.mp (hb d.index ((mem_blockDarts block hb d).mp hd))).2

@[local simp] private theorem get_blockDarts_index {G : Graph} {v : ℕ} (block : List ℕ)
    (hb : ∀ d ∈ block, d ∈ fiber G v) (i : ℕ)
    (hi : i < (blockDarts block hb).length) :
    ((blockDarts block hb)[i]).index = block.getD i 0 := by
  have h := congrArg (fun L : List ℕ => L.getD i 0) (indices_blockDarts block hb)
  rwa [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at h

private theorem successive_blockDarts {G : Graph} {v : ℕ} (block : List ℕ)
    (hb : ∀ d ∈ block, d ∈ fiber G v) (r : RotationSystem G) (hc : Consecutive r block) :
    ∀ i, (hi : i + 1 < (blockDarts block hb).length) →
      r.rotate (blockDarts block hb)[i] = (blockDarts block hb)[i + 1] := fun i hi =>
  (Dart.indexEquiv G).injective <| Fin.ext <|
    (hc i (by simpa using hi) _ (get_blockDarts_index block hb i (by omega))).trans
      (get_blockDarts_index block hb (i + 1) hi).symm

/-- An incomplete nonempty consecutive block in a vertex rotation can be extended by
the successor of its last dart. If that successor returned to the block, the block
would be closed under rotation and would contain the whole vertex cycle. -/
theorem Consecutive.exists_append {G : Graph} {r : RotationSystem G}
    {v : ℕ} {block : List ℕ} (h : Consecutive r block) (hne : block ≠ [])
    (hb : ∀ d ∈ block, d ∈ fiber G v)
    (hmissing : ∃ d ∈ fiber G v, d ∉ block) :
    ∃ d ∈ fiber G v, d ∉ block ∧ Consecutive r (block ++ [d]) := by
  let L := blockDarts block hb
  have hpos : 0 < L.length := (length_blockDarts block hb).symm ▸ List.length_pos_iff.mpr hne
  let last := L[L.length - 1]'(Nat.sub_lt hpos Nat.one_pos)
  have hlastv : last.vertex = v := vertex_blockDarts block hb (List.getElem_mem _)
  refine ⟨(r.rotate last).index, ((r.vertex_rotate last).trans hlastv) ▸ index_mem_fiber _, ?_, ?_⟩
  · intro hinside
    have hclosed (d : Dart G) (hd : d ∈ L) : r.rotate d ∈ L := by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
      exact if hsucc : j + 1 < L.length then
          successive_blockDarts block hb r h j hsucc ▸ List.getElem_mem hsucc
        else (show L[j] = last by grind) ▸ (mem_blockDarts block hb _).mpr hinside
    have horbit (i : ℕ) : (r.rotate ^ i) last ∈ L :=
      Nat.rec (List.getElem_mem _) (fun _ ih => (pow_succ' r.rotate _).symm ▸ hclosed _ ih) i
    obtain ⟨_, hdf, hdb⟩ := hmissing
    obtain ⟨a, rfl, hav⟩ := exists_dart_of_mem_fiber hdf
    obtain ⟨i, hi⟩ := ((r.sameCycle_iff _ _).mpr (hlastv.trans hav.symm)).exists_nat_pow_eq
    exact hdb ((mem_blockDarts block hb a).mp (hi ▸ horbit i))
  · intro i hi a ha
    rw [List.getD_append _ _ _ _ (by simp at hi; omega)] at ha
    by_cases hnext : i + 1 < block.length
    · exact (List.getD_append _ _ _ _ hnext).symm ▸ h i hnext a ha
    · have hae : a = last := (Dart.indexEquiv G).injective <| Fin.ext <|
        show a.index = last.index by
          simpa [last, L, show i = block.length - 1 by simp at hi; omega] using ha
      simp [hae, show i + 1 = block.length by simp at hi; omega]

/-- A consecutive block that enumerates its vertex fiber also has the prescribed closing step. -/
theorem Consecutive.index_rotate_eq_nextInWord {G : Graph}
    {r : RotationSystem G} {v : ℕ} {word : List ℕ}
    (h : Consecutive r word) (hnd : word.Nodup)
    (hwords : ∀ d, d ∈ word ↔ d ∈ fiber G v)
    (i : ℕ) (hi : i < word.length) (d : Dart G) (hd : d.index = word.getD i 0) :
    (r.rotate d).index = nextInWord word i := by
  by_cases hnext : i + 1 < word.length
  · simpa only [nextInWord, ite_eq_left hnext] using h i hnext d hd
  let hb := fun a ha => (hwords a).mp ha
  let L := blockDarts word hb
  have hpos : 0 < L.length := (length_blockDarts word hb).symm ▸ Nat.zero_lt_of_lt hi
  have hm : r.rotate (L[L.length - 1]'(Nat.sub_lt hpos Nat.one_pos)) ∈ L :=
    (mem_blockDarts word hb _).mpr <| (hwords _).mpr <|
      ((r.vertex_rotate _).trans (vertex_blockDarts word hb (List.getElem_mem _))) ▸
        index_mem_fiber _
  rw [show d = L[L.length - 1]'(Nat.sub_lt hpos Nat.one_pos) from (Dart.indexEquiv G).injective <|
      Fin.ext <| show d.index = (L[L.length - 1]'(Nat.sub_lt hpos Nat.one_pos)).index by
        simpa [L, show i = word.length - 1 by omega] using hd,
    r.rotate.eq_symm_apply.mp ((block_boundary r.rotate L hpos
      (List.Nodup.of_map Dart.index ((indices_blockDarts word hb).symm ▸ hnd))
      (successive_blockDarts word hb r h)).2.mp hm).symm]
  simp [nextInWord, hnext, L]

private def cutPermutation {α : Type} [DecidableEq α] (f : Perm α)
    (first last : α) : Perm (Option (Option α)) :=
  insertAfter (insertAfter f last)
    (if f.symm first = last then none else some (f.symm first)) * swap (some none) none

@[local simp] private theorem cutPermutation_none {α : Type} [DecidableEq α] (f : Perm α)
    (first last : α) :
    cutPermutation f first last none =
      if f.symm first = last then none else some (some (f last)) := by
  by_cases h : f.symm first = last <;> simp [cutPermutation, h, insertAfter_other]

@[local simp] private theorem cutPermutation_hub {α : Type} [DecidableEq α] (f : Perm α)
    (first last : α) : cutPermutation f first last (some none) = some (some first) := by
  rcases eq_or_ne (f.symm first) last with rfl | h <;> simp [cutPermutation, insertAfter_other, *]

@[local simp] private theorem cutPermutation_old {α : Type} [DecidableEq α] (f : Perm α)
    (first last d : α) :
    cutPermutation f first last (some (some d)) =
      if d = last then some none else
        if d = f.symm first then none else some (some (f d)) := by
  rcases eq_or_ne (f.symm first) last with rfl | h
  · by_cases hd : d = f.symm first <;> simp_all [cutPermutation, swap_apply_def, insertAfter_other]
  · by_cases hd : d = last <;> by_cases ha : d = f.symm first <;>
      simp_all [cutPermutation, swap_apply_def, insertAfter_other, Ne.symm h]

private theorem cutPermutation_orbits {α : Type} [DecidableEq α] [Finite α]
    (f : Perm α) (first last : α) (hs : f.SameCycle last first) :
    Nat.card (Quotient (Perm.SameCycle.setoid (cutPermutation f first last))) =
      Nat.card (Quotient (Perm.SameCycle.setoid f)) + 1 := by
  rw [cutPermutation, (card_orbits_mul_swap _ (some none) none (by simp)).1
      (by
        rw [Equiv.Perm.Insertion.sameCycle_iff, Equiv.Perm.Insertion.sameCycle_iff]
        split_ifs
        · exact .rfl
        · exact Equiv.Perm.sameCycle_apply_right.mp (by simpa [collapse] using hs)),
    card_orbits_insertAfter, card_orbits_insertAfter]

private theorem declared_of_valid {I : FixedRotationInput} (hI : Valid I) :
    ∀ w ∈ I.graph.incidenceVertices, w ∈ I.graph.vertices :=
  fun w hw => hI.1 ▸ List.mem_range.mpr (hI.2.1 w hw)

private theorem dart_vertex_lt {I : FixedRotationInput} (hI : Valid I) (d : Dart I.graph) :
    d.vertex < I.graph.vertices.length :=
  List.mem_range.mp (hI.1 ▸ RotationSystem.vertex_mem (declared_of_valid hI) d)

private theorem split_incident_iff {I : FixedRotationInput} {v : ℕ}
    {block : List ℕ} (hne : block ≠ []) (hb : ∀ d ∈ block, d ∈ fiber I.graph v) (w : ℕ) :
    (∃ d : Dart (split I v block).graph, d.vertex = w) ↔
      (∃ d : Dart I.graph, d.vertex = w) ∨ w = I.graph.vertices.length := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨_ | _ | a, rfl⟩ := (splitCoordinates I v block).symm.surjective d
    · obtain ⟨a, ha⟩ :=
        List.exists_mem_of_ne_nil (blockDarts block hb) (by simpa [blockDarts] using hne)
      exact Or.inl ⟨a, by simpa using vertex_blockDarts block hb ha⟩
    · simp
    · by_cases ha : a.index ∈ block <;> simp [ha]
  · rintro (⟨d, rfl⟩ | rfl)
    · by_cases hw : d.vertex = v
      · exact ⟨(splitCoordinates I v block).symm none, by simpa using hw.symm⟩
      · exact ⟨(splitCoordinates I v block).symm (some (some d)),
          by simp [show d.index ∉ block from
            fun hm => hw (vertex_blockDarts block hb (by simpa using hm))]⟩
    · exact ⟨(splitCoordinates I v block).symm (some none), by simp⟩

private noncomputable def splitIncidentEquiv {I : FixedRotationInput} (hI : Valid I) {v : ℕ}
    {block : List ℕ} (hne : block ≠ []) (hb : ∀ d ∈ block, d ∈ fiber I.graph v) :
    Option (IncidentVertex I.graph) ≃ IncidentVertex (split I v block).graph :=
  Equiv.ofBijective (fun x => match x with
    | none => ⟨I.graph.vertices.length, (split_incident_iff hne hb _).mpr (Or.inr rfl)⟩
    | some x => ⟨x.val, (split_incident_iff hne hb _).mpr (Or.inl x.property)⟩) ⟨by
      intro a b hab
      have hval := congrArg Subtype.val hab
      have hne (x : IncidentVertex I.graph) : x.val ≠ I.graph.vertices.length :=
        let ⟨d, hd⟩ := x.property; hd ▸ (dart_vertex_lt hI d).ne
      rcases a with _ | a <;> rcases b with _ | b
      · rfl
      · exact absurd hval.symm (hne b)
      · exact absurd hval (hne a)
      · exact congrArg some (Subtype.ext hval), by
      intro x
      rcases (split_incident_iff hne hb x.val).mp x.property with hx | hx
      · exact ⟨some ⟨x.val, hx⟩, Subtype.ext rfl⟩
      · exact ⟨none, Subtype.ext hx.symm⟩⟩

private theorem cut_preserves_vertex {I : FixedRotationInput} {v : ℕ} {block : List ℕ}
    (hb : ∀ d ∈ block, d ∈ fiber I.graph v) (r : RotationSystem I.graph)
    (hn : 0 < (blockDarts block hb).length) (hnd : (blockDarts block hb).Nodup)
    (hc : Consecutive r block) (z : Option (Option (Dart I.graph))) :
    ((splitCoordinates I v block).symm
      (cutPermutation r.rotate (blockDarts block hb)[0]
        (blockDarts block hb)[(blockDarts block hb).length - 1] z)).vertex =
      ((splitCoordinates I v block).symm z).vertex := by
  let L := blockDarts block hb
  let first := L[0]
  let last := L[L.length - 1]'(Nat.sub_lt hn Nat.one_pos)
  have hboundary := block_boundary r.rotate L hn hnd (successive_blockDarts block hb r hc)
  change ((splitCoordinates I v block).symm (cutPermutation r.rotate first last z)).vertex = _
  rcases z with _ | (_ | d)
  · by_cases ha : r.rotate.symm first = last
    · simp [ha]
    · simpa [ha, show (r.rotate last).index ∉ block from fun h =>
          ha (hboundary.2.mp (by simpa [L, last] using h)), r.vertex_rotate] using
        (vertex_blockDarts block hb (List.getElem_mem (Nat.sub_lt hn Nat.one_pos)) :
          last.vertex = v)
  · simp [(mem_blockDarts block hb first).mp (List.getElem_mem hn)]
  · simp only [cutPermutation_old]
    split_ifs with hd ha
    · simp [hd, (mem_blockDarts block hb last).mp (List.getElem_mem (Nat.sub_lt hn Nat.one_pos))]
    · simpa [ha, r.vertex_rotate_symm, show (r.rotate.symm first).index ∉ block from fun hm =>
          hd (ha.trans (hboundary.1.mp (by simpa [L] using hm)))] using
        (vertex_blockDarts block hb (List.getElem_mem hn)).symm
    · have hi : (r.rotate d).index ∈ block ↔ d.index ∈ block := by
        simp only [← mem_blockDarts block hb]
        grind [mem_successor_block r.rotate L hn hnd (successive_blockDarts block hb r hc)]
      simp [r.vertex_rotate, hi]

private theorem exists_cut_rotation {I : FixedRotationInput} (hI : Valid I) {v : ℕ}
    {block : List ℕ} (hne : block ≠ []) (hnd : block.Nodup)
    (hb : ∀ d ∈ block, d ∈ fiber I.graph v) (r : RotationSystem I.graph)
    (hc : Consecutive r block) :
    ∃ s : RotationSystem (split I v block).graph,
      let L := blockDarts block hb
      let hn : 0 < L.length := (length_blockDarts block hb).symm ▸ List.length_pos_iff.mpr hne
      (splitCoordinates I v block).permCongr s.rotate =
        cutPermutation r.rotate (L[0]'hn) (L[L.length - 1]'(Nat.sub_lt hn Nat.one_pos)) := by
  classical
  let L := blockDarts block hb
  have hn : 0 < L.length := (length_blockDarts block hb).symm ▸ List.length_pos_iff.mpr hne
  let f := (splitCoordinates I v block).symm.permCongr
    (cutPermutation r.rotate (L[0]'hn) (L[L.length - 1]'(Nat.sub_lt hn Nat.one_pos)))
  let _ : Finite (IncidentVertex I.graph) := Finite.of_surjective _ r.rotateOrbitEquiv.surjective
  refine ⟨ofOrbitCount f (fun d => by
    obtain ⟨z, rfl⟩ := (splitCoordinates I v block).symm.surjective d
    simpa [f, L] using cut_preserves_vertex hb r hn
      (List.Nodup.of_map Dart.index ((indices_blockDarts block hb).symm ▸ hnd)) hc z) ?_,
    Equiv.ext fun z => by simp [ofOrbitCount_rotate, f, L]⟩
  rw [card_orbits_permCongr, cutPermutation_orbits r.rotate _ _ ((r.sameCycle_iff _ _).mpr <|
      (vertex_blockDarts block hb (List.getElem_mem _)).trans
        (vertex_blockDarts block hb (List.getElem_mem hn)).symm),
    ← Nat.card_congr (splitIncidentEquiv hI hne hb), Finite.card_option,
    Nat.card_congr r.rotateOrbitEquiv]

private theorem exists_contract_rotation {I : FixedRotationInput} (hI : Valid I) {v : ℕ}
    (hv : v < I.graph.vertices.length) (hfree : I.orders.getD v none = none)
    {block : List ℕ} (hnd : block.Nodup) (hb : ∀ d ∈ block, d ∈ fiber I.graph v)
    (s : RotationSystem (split I v block).graph) :
    ∃ r : RotationSystem I.graph,
      (r.NumericalGenusZero ↔ s.NumericalGenusZero) ∧
      r.rotate = removeNone (removeNone
        ((splitCoordinates I v block).permCongr s.rotate * swap (some none) none)) := by
  let H := splitBase I block
  let s' : RotationSystem (lastEdgeGraph H I.graph.vertices.length v) := s
  have hgraph := contract_split_graph hI hb
  let e : Dart (contractLastEdgeGraph H I.graph.vertices.length v) ≃ Dart I.graph :=
    graphEqDartEquiv (H := ⟨I.graph.vertices ++ [v], I.graph.edges⟩) hgraph
  let q' : RotationSystem ⟨I.graph.vertices ++ [v], I.graph.edges⟩ :=
    (s'.contractLastEdge hv.ne').transport e fun _ _ => by simp [e, vertex_graphEqDartEquiv]
  refine ⟨q'.redeclare I.graph.vertices,
    (numericalGenusZero_append_duplicate_iff (hI.1 ▸ List.mem_range.mpr hv) q').trans
      ((numericalGenusZero_graphEqDartEquiv _ hgraph).trans
        (s'.numericalGenusZero_contractLastEdge_iff hv.ne'
          (declared_of_valid (valid_split hI hv hfree hnd hb)))), ?_⟩
  have hlen : H.edges.length = I.graph.edges.length := by simp [H, splitBase]
  let E : Dart (split I v block).graph ≃ _ :=
    (contractLastEdgeDartEquiv H I.graph.vertices.length v).trans
      (lastEdgeDartEquiv (contractLastEdgeGraph H I.graph.vertices.length v) v v)
  let E' := splitCoordinates I v block
  have hcoord : E.trans e.optionCongr.optionCongr = E' := by
    dsimp only [E]
    rw [contractLastEdge_coordinates]
    exact Equiv.symm_bijective.injective <| Equiv.ext fun z => by
      rcases z with _ | (_ | d) <;> apply Prod.ext <;> first | rfl | exact Fin.ext hlen
  change e.permCongr (s'.contractLastEdge hv.ne').rotate = _
  rw [rotate_contractLastEdge, ← removeNone_permCongr_option e,
    ← removeNone_permCongr_option e.optionCongr]
  congr 2
  let sw : Perm (Dart (split I v block).graph) :=
    swap (lastEdgeDart H I.graph.vertices.length v true)
      (lastEdgeDart H I.graph.vertices.length v false)
  change (E.trans e.optionCongr.optionCongr).permCongr (s.rotate * sw) = _
  rw [hcoord, Equiv.permCongr_mul, show sw = swap (E'.symm none) (E'.symm (some none)) from
    congrArg₂ swap (Prod.ext (Fin.ext hlen) rfl) (Prod.ext (Fin.ext hlen) rfl)]
  exact congrArg (E'.permCongr s.rotate * ·) <|
    Equiv.ext fun z => by simp [Equiv.permCongr_apply, E'.injective.map_swap, swap_comm]

private def coordinateIndex (m : ℕ) {α : Type} (index : α → ℕ) : Option (Option α) → ℕ
  | none => 2 * m + 1
  | some none => 2 * m
  | some (some d) => index d

@[local simp] private theorem index_splitCoordinates (I : FixedRotationInput) (v : ℕ)
    (block : List ℕ) (z : Option (Option (Dart I.graph))) :
    ((splitCoordinates I v block).symm z).index =
      coordinateIndex I.graph.edges.length Dart.index z := by
  rcases z with _ | (_ | d) <;> rfl

private theorem contract_index {I : FixedRotationInput} {v : ℕ} {block : List ℕ}
    (s : RotationSystem (split I v block).graph) (r : RotationSystem I.graph)
    (hr : r.rotate = removeNone (removeNone
      ((splitCoordinates I v block).permCongr s.rotate * swap (some none) none)))
    (d : Dart I.graph) {k : ℕ} (hk : k < 2 * I.graph.edges.length)
    (hs : (s.rotate ((splitCoordinates I v block).symm (some (some d)))).index = k) :
    (r.rotate d).index = k := by
  let E := splitCoordinates I v block
  have hz := (index_splitCoordinates I v block (E (s.rotate (E.symm (some (some d)))))).symm.trans
    (by simpa [E] using hs)
  rcases he : E (s.rotate (E.symm (some (some d)))) with _ | _ | e
  iterate 2 · simp [he, coordinateIndex] at hz; omega
  simpa [hr, E, Equiv.removeNone, Equiv.removeNoneAux, Equiv.Perm.mul_apply, swap_apply_def, he,
    coordinateIndex] using hz

private theorem split_order_old {I : FixedRotationInput} (hI : Valid I) (v : ℕ)
    (block : List ℕ) {u : ℕ} (hu : u < I.graph.vertices.length) :
    (split I v block).orders.getD u none = I.orders.getD u none :=
  List.getD_append _ _ _ _ (hI.2.2.1 ▸ hu)

private theorem split_order_hub {I : FixedRotationInput} (hI : Valid I) (v : ℕ)
    (block : List ℕ) :
    (split I v block).orders.getD I.graph.vertices.length none =
      some (block ++ [2 * I.graph.edges.length]) := by
  simp [split, ← hI.2.2.1]

private theorem contract_realizes {I : FixedRotationInput} (hI : Valid I) {v : ℕ}
    {block : List ℕ} (s : RotationSystem (split I v block).graph)
    (r : RotationSystem I.graph)
    (hr : r.rotate = removeNone (removeNone
      ((splitCoordinates I v block).permCongr s.rotate * swap (some none) none)))
    (hs : Realizes (split I v block) s) : Realizes I r := fun u word hu i hi d hd => by
  have hul : u < I.graph.vertices.length := by_contra fun h =>
    nomatch (List.getD_eq_default I.orders none (n := u)
      (hI.2.2.1.symm ▸ Nat.le_of_not_lt h)).symm.trans hu
  have hmem : nextInWord word i ∈ word := if h : i + 1 < word.length then
      by simp [nextInWord, h]
    else by simp [nextInWord, h, Nat.zero_lt_of_lt hi]
  exact contract_index s r hr d (mem_fiber.mp ((hI.2.2.2 u word hu).2 _ |>.mp hmem)).1 <|
    hs u word ((split_order_old hI v block hul).trans hu) i hi _
      (by simpa [coordinateIndex] using hd)

private theorem contract_consecutive {I : FixedRotationInput} (hI : Valid I) {v : ℕ}
    {block : List ℕ} (hb : ∀ d ∈ block, d ∈ fiber I.graph v)
    (s : RotationSystem (split I v block).graph) (r : RotationSystem I.graph)
    (hr : r.rotate = removeNone (removeNone
      ((splitCoordinates I v block).permCongr s.rotate * swap (some none) none)))
    (hs : Realizes (split I v block) s) : Consecutive r block := fun i hi d hd =>
  contract_index s r hr d
    (mem_fiber.mp (hb _ (List.getD_eq_getElem _ _ hi ▸ List.getElem_mem hi))).1 <| by
    simpa only [nextInWord, List.length_append, List.length_singleton, Nat.lt_succ_of_lt hi,
      ↓reduceIte, List.getD_append _ _ _ _ hi] using
      hs I.graph.vertices.length (block ++ [2 * I.graph.edges.length])
        (split_order_hub hI v block) i (by simp; omega)
        ((splitCoordinates I v block).symm (some (some d)))
        (by simpa only [index_splitCoordinates, coordinateIndex,
          List.getD_append _ _ _ _ (Nat.lt_of_succ_lt hi)] using hd)

private theorem cut_realizes {I : FixedRotationInput} (hI : Valid I) {v : ℕ}
    (hfree : I.orders.getD v none = none) {block : List ℕ}
    (hne : block ≠ []) (hnd : block.Nodup)
    (hb : ∀ d ∈ block, d ∈ fiber I.graph v) (r : RotationSystem I.graph)
    (hR : Realizes I r) (hc : Consecutive r block)
    (s : RotationSystem (split I v block).graph)
    (hcut : let L := blockDarts block hb
      let hn : 0 < L.length := (length_blockDarts block hb).symm ▸ List.length_pos_iff.mpr hne
      (splitCoordinates I v block).permCongr s.rotate =
        cutPermutation r.rotate (L[0]'hn) (L[L.length - 1]'(Nat.sub_lt hn Nat.one_pos))) :
    Realizes (split I v block) s := by
  let L := blockDarts block hb
  have hn : 0 < L.length := (length_blockDarts block hb).symm ▸ List.length_pos_iff.mpr hne
  have hL : L.Nodup := List.Nodup.of_map Dart.index ((indices_blockDarts block hb).symm ▸ hnd)
  let first := L[0]'hn
  let last := L[L.length - 1]'(Nat.sub_lt hn Nat.one_pos)
  have step {d : Dart (split I v block).graph} {z}
      (h : d.index = coordinateIndex I.graph.edges.length Dart.index z) :
      (s.rotate d).index =
        coordinateIndex I.graph.edges.length Dart.index (cutPermutation r.rotate first last z) := by
    obtain rfl : d = (splitCoordinates I v block).symm z :=
      (Dart.indexEquiv _).injective (Fin.ext (h.trans (index_splitCoordinates ..).symm))
    simpa [Equiv.permCongr_apply, first, last, L] using
      congrArg (fun w => ((splitCoordinates I v block).symm w).index) (congrArg (· z) hcut)
  intro u word hu i hi d hd
  rcases lt_trichotomy u I.graph.vertices.length with hou | rfl | hou
  · have ho := (split_order_old hI v block hou).symm.trans hu
    obtain ⟨e, hei, hev⟩ := exists_dart_of_mem_fiber
      ((hI.2.2.2 u word ho).2 (word.getD i 0) |>.mp
        (List.getD_eq_getElem _ _ hi ▸ List.getElem_mem hi))
    have hne_v {x : Dart I.graph} (hx : x.vertex = v) : e ≠ x := fun h =>
      nomatch ((hev.symm.trans (h ▸ hx) ▸ ho).symm.trans hfree)
    rw [step (z := some (some e)) (hd.trans hei.symm)]
    simpa [hne_v (x := last) (vertex_blockDarts block hb (List.getElem_mem _)),
      hne_v (x := r.rotate.symm first) ((r.vertex_rotate_symm first).trans
        (vertex_blockDarts block hb (List.getElem_mem hn))), coordinateIndex] using
      hR u word ho i hi e hei
  · obtain rfl : word = block ++ [2 * I.graph.edges.length] :=
      Option.some.inj (hu.symm.trans (split_order_hub hI v block))
    by_cases hilt : i < block.length
    · have hiL : i < L.length := by simpa [L] using hilt
      rw [step (z := some (some L[i]))
        (hd.trans ((List.getD_append _ _ _ _ hilt).trans
          (get_blockDarts_index block hb i hiL).symm))]
      by_cases hi' : i + 1 < block.length
      · have hel : L[i] ≠ last := fun h => absurd (hL.getElem_inj_iff.mp h) (by simp [L]; omega)
        have hea : L[i] ≠ r.rotate.symm first := fun h =>
          hel (h.trans ((block_boundary r.rotate L hn hL (successive_blockDarts block hb r hc)).1.mp
            (h ▸ List.getElem_mem hiL)))
        rw [cutPermutation_old, ite_eq_right hel, ite_eq_right hea, coordinateIndex,
          successive_blockDarts block hb r hc i (by simpa [L] using hi'),
          get_blockDarts_index block hb (i + 1) (by simpa [L] using hi'),
          nextInWord, ite_eq_left (by simp; omega), List.getD_append _ _ _ _ hi']
      · simp [show L[i] = last by grind [length_blockDarts], coordinateIndex, nextInWord,
          show i + 1 = block.length by omega]
    · obtain rfl : i = block.length := by simp at hi; omega
      rw [step (z := some none) (by simpa [coordinateIndex] using hd), cutPermutation_hub,
        coordinateIndex, get_blockDarts_index block hb 0 hn, nextInWord, ite_eq_right (by simp),
        List.getD_append _ _ _ _ (List.length_pos_iff.mpr hne)]
  · exact nomatch (List.getD_eq_default (split I v block).orders none (n := u)
      (by simp [split, hI.2.2.1]; omega)).symm.trans hu

/-- Splitting a nonempty directed block at a free vertex is feasible exactly when some
original genus-zero rotation realizes the fixed words and contains that consecutive block.
The block may be the whole fiber; loops, parallel occurrences and isolates are retained.
No parity-query, bridge, geometric provider or Hanani–Tutte hypothesis is needed. -/
theorem feasible_split_iff {I : FixedRotationInput} (hI : Valid I) {v : ℕ}
    (hv : v < I.graph.vertices.length) (hfree : I.orders.getD v none = none)
    {block : List ℕ} (hne : block ≠ []) (hnd : block.Nodup)
    (hb : ∀ d ∈ block, d ∈ fiber I.graph v) :
    Feasible (split I v block) ↔
      ∃ r : RotationSystem I.graph, r.NumericalGenusZero ∧ Realizes I r ∧ Consecutive r block :=
  ⟨fun ⟨s, hg, hs⟩ =>
    let ⟨r, hgenus, hr⟩ := exists_contract_rotation hI hv hfree hnd hb s
    ⟨r, hgenus.mpr hg, contract_realizes hI s r hr hs, contract_consecutive hI hb s r hr hs⟩,
  fun ⟨r, hg, hR, hc⟩ =>
    let ⟨s, hs⟩ := exists_cut_rotation hI hne hnd hb r hc
    let ⟨t, hgenus, ht⟩ := exists_contract_rotation hI hv hfree hnd hb s
    ⟨s, hgenus.mp ((show t = r from RotationSystem.ext_rotate (by
      rw [ht, hs, cutPermutation, mul_assoc, swap_mul_self, mul_one,
        removeNone_insertAfter, removeNone_insertAfter])).symm ▸ hg),
      cut_realizes hI hfree hne hnd hb r hR hc s hs⟩⟩

end Cslib.Complexity.Graph.RotationRecognition
