/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
public import CslibFrontier.Computability.Complexity.Problems.Graph.SeparatorSide
public import Mathlib.GroupTheory.Perm.List
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeEndJoin
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Transport
import CslibFrontier.Foundations.GroupTheory.Perm.ListCycles

/-!
# Reassembling rotations of separator pieces

Each piece has a local rotation with an extra nonloop marker between the two terminals.
Glue along the markers in the specified piece order, delete the remaining marker, and
read each surviving dart as its original indexed edge end.
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

open Cslib.ForMathlib.List (formPerm_filterMap_apply_of_injOn formPerm_skip_letter)

/-- Cutting out the rooted dart keeps the other source darts in the same cyclic order. -/
private theorem sourceTail_formPerm_skip {G : Graph} (r : RotationSystem G) (o : Dart G) :
    (r.sourceTail o).Nodup ∧
      ∀ {a b : Dart G}, a.vertex = o.vertex → a ≠ o → b ≠ o →
        ((r.sourceTail o).formPerm a = b ↔
          r.rotate a = b ∨ r.rotate a = o ∧ r.rotate o = b) := by
  have cycle : (o :: r.sourceTail o).Nodup ∧ ∀ a : Dart G, a.vertex = o.vertex →
      (o :: r.sourceTail o).formPerm a = r.rotate a := by
    simpa only [id_eq, List.map_id] using r.formPerm_map_sourceTail o id (Set.injOn_id _)
  refine ⟨(List.nodup_cons.mp cycle.1).2, fun {a b} ha hao hbo => ?_⟩
  simpa only [List.nil_append, cycle.2 a ha, cycle.2 o rfl] using
    formPerm_skip_letter [] (r.sourceTail o) o a b cycle.1 hao hbo

/-- At a terminal, deleting a nonloop edge removes the rooted dart from its source cycle.
A partial readout agreeing with the surviving-dart embedding transports that cycle. -/
private theorem formPerm_at_deleted_terminal {G H : Graph} {β : Type*} [DecidableEq β]
    (r : RotationSystem G) (s : RotationSystem H) (lift : Dart H ↪ Dart G)
    (o : Dart G) (hon : o.vertex ≠ o.reverse.vertex)
    (range : ∀ d, d ∈ Set.range lift ↔ d.1 ≠ o.1)
    (step : ∀ a b, s.rotate a = b ↔ r.rotate (lift a) = lift b ∨
      ∃ tag, r.rotate (lift a) = (o.1, tag) ∧ r.rotate (o.1, tag) = lift b)
    (e : Dart H ↪ β) (read : Dart G → Option β) (hread : ∀ a, read (lift a) = some (e a))
    (a : Dart H) (ha : (lift a).vertex = o.vertex) :
    ((r.sourceTail o).filterMap read).formPerm (e a) = e (s.rotate a) := by
  have removed {x : Dart G} (hv : x.vertex = o.vertex) (hi : x.1 = o.1) : x = o :=
    (Dart.eq_or_eq_reverse_of_edge_eq hi).elim id
      (fun h => (hon (hv.symm.trans (congrArg Dart.vertex h))).elim)
  have survives (x) (hx : x ∈ r.sourceTail o) : x ∈ Set.range lift := by
    obtain ⟨hv, hne⟩ := (r.mem_sourceTail_iff o x).mp hx
    exact (range x).mpr (fun hi => hne (removed hv hi))
  have defined (x) (hx : x ∈ r.sourceTail o) : (read x).isSome = true := by
    obtain ⟨b, rfl⟩ := survives x hx
    simp [hread]
  have hinj : Set.InjOn read {x | x ∈ r.sourceTail o} := by
    intro x hx y hy he
    obtain ⟨b, rfl⟩ := survives x hx
    obtain ⟨c, rfl⟩ := survives y hy
    rw [hread, hread] at he
    exact congrArg lift (e.injective (Option.some.inj he))
  have hne (b : Dart H) : lift b ≠ o := fun he =>
    ((range (lift b)).mp ⟨b, rfl⟩) (congrArg Prod.fst he)
  obtain ⟨hn, hskip⟩ := sourceTail_formPerm_skip r o
  have hcycle : (r.sourceTail o).formPerm (lift a) = lift (s.rotate a) := by
    apply (hskip ha (hne a) (hne (s.rotate a))).mpr
    rcases (step a (s.rotate a)).mp rfl with h | ⟨tag, h, h'⟩
    · exact Or.inl h
    · have hz : (o.1, tag) = o := removed
        ((congrArg Dart.vertex h).symm.trans ((r.vertex_rotate (lift a)).trans ha)) rfl
      exact Or.inr ⟨h.trans hz, hz ▸ h'⟩
  have hmap := formPerm_filterMap_apply_of_injOn _ hn read defined hinj
    ((r.mem_sourceTail_iff _ _).mpr ⟨ha, hne a⟩) (hread a)
  rw [hcycle, hread] at hmap
  exact Option.some.inj hmap

/-- Trimming the root marker leaves exactly the nonmarker darts of all joined pieces. -/
private theorem MarkerListJoin.mem_range_trim_liftDart {ι : Type*} {Q : ι → Graph}
    {r : ∀ i, RotationSystem (Q i)} {marker : ∀ i, Dart (Q i)} {root : ι} {order : List ι}
    (glued : MarkerListJoin r marker root order) {L : Graph}
    (trim : Dart L ↪ Dart glued.graph)
    (trimRange : ∀ d, d ∈ Set.range trim ↔ d.1 ≠ glued.rootDart.1)
    (hmem : ∀ i, i ∈ root :: order) (x : Σ i, Dart (Q i)) :
    x ∈ Set.range (trim.trans glued.liftDart) ↔ x.2.1 ≠ (marker x.1).1 := by
  have avoids {J : Graph} (a b : Dart J) : a.1 ≠ b.1 ↔ a ≠ b ∧ a ≠ b.reverse :=
    ⟨fun h => ⟨fun e => h (congrArg Prod.fst e),
      fun e => h (show a.1 = b.reverse.1 from congrArg Prod.fst e)⟩,
      fun h e => (Dart.eq_or_eq_reverse_of_edge_eq e).elim h.1 h.2⟩
  have hsurvive : x ∈ Set.range (trim.trans glued.liftDart) ↔
      x ∈ Set.range glued.liftDart ∧ x ≠ glued.liftDart glued.rootDart ∧
        x ≠ glued.liftDart glued.rootDart.reverse := by
    change x ∈ Set.range (glued.liftDart ∘ trim) ↔ _
    rw [Set.range_comp]
    simp only [Set.mem_image, trimRange, avoids, ← glued.liftDart.injective.ne_iff]
    constructor
    · rintro ⟨d, ⟨hf, hb⟩, rfl⟩
      exact ⟨⟨d, rfl⟩, hf, hb⟩
    · rintro ⟨⟨d, rfl⟩, hf, hb⟩
      exact ⟨d, ⟨hf, hb⟩, rfl⟩
  rw [hsurvive, glued.mem_range_liftDart, glued.lift_reverse, glued.lift_root]
  rcases x with ⟨i, a⟩
  by_cases hi : i = root
  · subst i
    simp [hmem root, avoids]
  · simp [hmem i, hi, avoids]

/-- After trimming the root marker, read the glued darts as original edge ends. The
readout respects endpoint fibers and reversal and identifies the two terminal fibers. -/
private theorem MarkerListJoin.exists_trimDartEquiv {G L : Graph} {u : ℕ}
    {v : {w : ℕ // w ≠ u}} (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices)
    {Q : ↥(G.separatorPieces u v) → Graph} {r : ∀ i, RotationSystem (Q i)}
    {marker : ∀ i, Dart (Q i)} {root : ↥(G.separatorPieces u v)}
    {order : List ↥(G.separatorPieces u v)} (glued : MarkerListJoin r marker root order)
    (hends : ∀ i, (marker i).vertex = u ∧ (marker i).reverse.vertex = v.val)
    (payload : ∀ i, {d : Dart (Q i) // d.1 ≠ (marker i).1} ≃
      {d : Dart G // d.1 ∈ G.separatorPieceEdges u v i.val})
    (hvertex : ∀ i d, (payload i d).val.vertex = d.val.vertex)
    (hreverse : ∀ i d, (payload i ⟨d.val.reverse, d.property⟩).val = (payload i d).val.reverse)
    (trim : Dart L ↪ Dart glued.graph) (coords : ∀ a, (trim a).vertex = a.vertex)
    (trimRev : ∀ a, trim a.reverse = (trim a).reverse)
    (trimRange : ∀ d, d ∈ Set.range trim ↔ d.1 ≠ glued.rootDart.1)
    (hmem : ∀ i, i ∈ root :: order) :
    let lift := trim.trans glued.liftDart
    ∃ e : Dart L ≃ Dart G,
      (∀ a b, (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex) ∧
      (∀ a, e a.reverse = (e a).reverse) ∧
      (∀ a, (a.vertex = glued.rootDart.vertex ↔ (e a).vertex = u) ∧
        (a.vertex = glued.rootDart.reverse.vertex ↔ (e a).vertex = v.val)) ∧
      ∀ a, (if h : (lift a).2.1 ≠ (marker (lift a).1).1 then
        some (payload (lift a).1 ⟨(lift a).2, h⟩).val else none) = some (e a) := by
  intro lift
  let I := ↥(G.separatorPieces u v)
  let read := (Equiv.sigmaCongrRight payload).trans (G.separatorPieceDartEquiv u v hG)
  let m := glued.rootDart
  have range := glued.mem_range_trim_liftDart trim trimRange hmem
  have keep (a : Dart L) : (lift a).2.1 ≠ (marker (lift a).1).1 :=
    (range (lift a)).mp ⟨a, rfl⟩
  let pack (a : Dart L) : Σ i, {d : Dart (Q i) // d.1 ≠ (marker i).1} :=
    ⟨(lift a).1, ⟨(lift a).2, keep a⟩⟩
  let forget : (Σ i, {d : Dart (Q i) // d.1 ≠ (marker i).1}) ↪ (Σ i, Dart (Q i)) :=
    (Function.Embedding.refl I).sigmaMap fun i => Function.Embedding.subtype _
  have pack_inj : Function.Injective pack := fun a b h => lift.injective (congrArg forget h)
  have pack_surj : Function.Surjective pack := by
    rintro ⟨i, a⟩
    obtain ⟨d, hd⟩ := (range ⟨i, a.val⟩).mpr a.property
    exact ⟨d, forget.injective hd⟩
  let e := (Equiv.ofBijective pack ⟨pack_inj, pack_surj⟩).trans read
  have readVertex (a : Dart L) : (e a).vertex = (lift a).2.vertex := hvertex _ _
  have joinedEnds (a : Dart L) :
      (a.vertex = m.vertex ↔ (e a).vertex = u) ∧
        (a.vertex = m.reverse.vertex ↔ (e a).vertex = v.val) := by
    rw [← coords a, readVertex]
    have ht := glued.vertex_at_terminals (trim a)
    rwa [(hends _).1, (hends _).2] at ht
  refine ⟨e, ?_, ?_, joinedEnds, fun a => dite_eq_left (keep a)⟩
  · intro a b
    by_cases hf : a.vertex = m.vertex
    · rw [hf, (joinedEnds a).1.mp hf]
      exact eq_comm.trans ((joinedEnds b).1.symm.trans eq_comm)
    by_cases hb : a.vertex = m.reverse.vertex
    · rw [hb, (joinedEnds a).2.mp hb]
      exact eq_comm.trans ((joinedEnds b).2.symm.trans eq_comm)
    · have hf' := fun h => hf ((joinedEnds a).1.mpr h)
      have hb' := fun h => hb ((joinedEnds a).2.mpr h)
      have h := glued.vertex_interior (trim a) (trim b) (by rwa [coords]) (by rwa [coords])
      rw [coords, coords] at h
      constructor
      · intro he
        have hi : (lift a).1 = (lift b).1 := Subtype.ext
          (separatorPiece_eq_of_common_interior v (lift a).1.property (lift b).1.property
            (payload _ (pack a).2).property (payload _ (pack b).2).property he hf' hb')
        exact h.mpr (Prod.ext hi ((readVertex a).symm.trans (he.trans (readVertex b))))
      · intro he
        rw [readVertex, readVertex]
        exact congrArg Prod.snd (h.mp he)
  · intro a
    have h : pack a.reverse = ⟨(lift a).1, ⟨(lift a).2.reverse, keep a⟩⟩ :=
      forget.injective (by
        change glued.liftDart (trim a.reverse) = ⟨(lift a).1, (lift a).2.reverse⟩
        rw [trimRev, glued.lift_reverse]
        rfl)
    change read (pack a.reverse) = (e a).reverse
    rw [h]
    exact hreverse (lift a).1 (pack a).2

/-- Glue genus-zero rotations of the enumerated pieces, each with an auxiliary edge
between the terminals. The nonmarker darts of each piece correspond exactly to its
original darts, including endpoints and reversal. The resulting rotation is on the
original graph and keeps each piece's clockwise successor at its interior vertices.
At the terminals its cyclic successors concatenate the local tails in opposite block
orders, retaining the order within each block. -/
theorem exists_numericalGenusZero_glueSeparatorPieces {G : Graph} {u : ℕ}
    (v : {w : ℕ // w ≠ u}) (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices)
    (Q : ↥(G.separatorPieces u v) → Graph)
    (r : ∀ i, RotationSystem (Q i)) (marker : ∀ i, Dart (Q i))
    (hQ : ∀ i, ∀ w ∈ (Q i).incidenceVertices, w ∈ (Q i).vertices)
    (hr : ∀ i, (r i).NumericalGenusZero)
    (hends : ∀ i, (marker i).vertex = u ∧ (marker i).reverse.vertex = v.val)
    (payload : ∀ i, {d : Dart (Q i) // d.1 ≠ (marker i).1} ≃
      {d : Dart G // d.1 ∈ G.separatorPieceEdges u v i.val})
    (hvertex : ∀ i d, (payload i d).val.vertex = d.val.vertex)
    (hreverse : ∀ i d, (payload i ⟨d.val.reverse, d.property⟩).val =
      (payload i d).val.reverse)
    (root : ↥(G.separatorPieces u v)) (order : List ↥(G.separatorPieces u v))
    (horder : (root :: order).Nodup) (hmem : ∀ i, i ∈ root :: order) :
    let readDart (i : ↥(G.separatorPieces u v)) (d : Dart (Q i)) : Option (Dart G) :=
      if h : d.1 ≠ (marker i).1 then some (payload i ⟨d, h⟩).val else none
    let front := (root :: order).flatMap fun i =>
      ((r i).sourceTail (marker i)).filterMap (readDart i)
    let back := (root :: order).reverse.flatMap fun i =>
      ((r i).sourceTail (marker i).reverse).filterMap (readDart i)
    ∃ s : RotationSystem G, s.NumericalGenusZero ∧
      (∀ d, d.vertex = u → front.formPerm d = s.rotate d) ∧
      (∀ d, d.vertex = v.val → back.formPerm d = s.rotate d) ∧
      ∀ i (d : {d : Dart (Q i) // d.1 ≠ (marker i).1}),
        d.val.vertex ≠ u → d.val.vertex ≠ v.val →
        ∃ h : ((r i).rotate d.val).1 ≠ (marker i).1,
          s.rotate (payload i d).val = (payload i ⟨(r i).rotate d.val, h⟩).val := by
  intro readDart front back
  let I := ↥(G.separatorPieces u v)
  have nonloop (i : I) : (marker i).vertex ≠ (marker i).reverse.vertex := by
    rw [(hends i).1, (hends i).2]
    exact v.property.symm
  obtain ⟨glued⟩ :=
    exists_numericalGenusZero_glueMarkerList Q r marker root order
      (fun i _ => hQ i) (fun i _ => hr i) (fun i _ => nonloop i) horder
  let K := glued.graph
  let t := glued.rotation
  let join := glued.liftDart
  let m := glued.rootDart
  have hne : Dart.vertex (G := K) (m.1, false) ≠ Dart.vertex (m.1, true) := by
    intro he
    apply glued.terminals_ne
    change m.vertex = m.reverse.vertex
    rcases m with ⟨_, _ | _⟩
    exacts [he, he.symm]
  obtain ⟨L, q, trim, hV, hE, hq, coords, trimRange, step⟩ :=
    t.exists_numericalGenusZero_deleteNonloopEdge glued.endpointsDeclared glued.genusZero m.1 hne
  have hL := endpoints_declared_of_edge_sublist glued.endpointsDeclared hV
    (hE.symm ▸ List.eraseIdx_sublist _ _)
  have trimRev := lift_reverse_of_index_and_tag trim (fun i => if i < m.1.val then i else i + 1)
    (fun d => (coords d).2.2) (fun d => (coords d).2.1)
  let lift := trim.trans join
  have range := glued.mem_range_trim_liftDart trim trimRange hmem
  obtain ⟨e, labels, flip, ends, read_trim⟩ :=
    glued.exists_trimDartEquiv hG hends payload hvertex hreverse trim
      (fun d => (coords d).1) trimRev trimRange hmem
  let s := q.transport e labels
  let reader (d : Dart K) := readDart (join d).1 (join d).2
  have read_piece {a : Dart L} {i : I} {d : {d : Dart (Q i) // d.1 ≠ (marker i).1}}
      (ha : lift a = ⟨i, d.val⟩) : e a = (payload i d).val := by
    have h := read_trim a
    change readDart (lift a).1 (lift a).2 = _ at h
    rw [ha] at h
    exact (Option.some.inj ((dite_eq_left d.property).symm.trans h)).symm
  have s_rotate (a : Dart L) : s.rotate (e a) = e (q.rotate a) := by simp [s, transport]
  have terminal (o : Dart K) (ho : o.1 = m.1) (hon : o.vertex ≠ o.reverse.vertex)
      (word : List (Dart G)) (hw : (t.sourceTail o).filterMap reader = word) (w : ℕ)
      (hv : ∀ a, (e a).vertex = w → (trim a).vertex = o.vertex) :
      ∀ d, d.vertex = w → word.formPerm d = s.rotate d := by
    intro d hd
    obtain ⟨a, rfl⟩ := e.surjective d
    rw [← hw, s_rotate]
    exact formPerm_at_deleted_terminal t q trim o hon (fun x => by rw [ho]; exact trimRange x)
      (fun a b => by rw [ho]; exact step a b) e.toEmbedding reader read_trim a (hv a hd)
  have frontWord : (t.sourceTail m).filterMap reader = front := by
    have h := congrArg (List.filterMap (fun x : Σ i, Dart (Q i) => readDart x.1 x.2))
      glued.tail_forward
    simpa only [front, List.filterMap_flatMap, List.filterMap_map, Function.comp_def] using h
  have backWord : (t.sourceTail m.reverse).filterMap reader = back := by
    have h := congrArg (List.filterMap (fun x : Σ i, Dart (Q i) => readDart x.1 x.2))
      glued.tail_reverse
    simpa only [back, List.filterMap_flatMap, List.filterMap_map, Function.comp_def] using h
  have back_nonloop : m.reverse.vertex ≠ m.reverse.reverse.vertex := by
    simpa only [Dart.reverse_reverse] using glued.terminals_ne.symm
  refine ⟨s, q.numericalGenusZero_transport e labels flip hL hG hq,
    terminal m rfl glued.terminals_ne front frontWord u
      (fun a hd => (coords a).1.trans ((ends a).1.mpr hd)),
    terminal m.reverse rfl back_nonloop back backWord v.val
      (fun a hd => (coords a).1.trans ((ends a).2.mpr hd)), ?_⟩
  intro i d hf hb
  obtain ⟨a, ha⟩ := (range ⟨i, d.val⟩).mpr d.property
  have hread := read_piece ha
  have hn₁ : (trim a).vertex ≠ m.vertex := by
    rw [(coords a).1]
    exact fun h => hf (by simpa only [hread, hvertex] using (ends a).1.mp h)
  have hn₂ : (trim a).vertex ≠ m.reverse.vertex := by
    rw [(coords a).1]
    exact fun h => hb (by simpa only [hread, hvertex] using (ends a).2.mp h)
  have direct := rotate_eq_of_skip_step m ((step a (q.rotate a)).mp rfl)
    (fun h => hn₁ ((t.vertex_rotate _).symm.trans h))
    (fun h => hn₂ ((t.vertex_rotate _).symm.trans h))
  have he : lift (q.rotate a) = ⟨i, (r i).rotate d.val⟩ := by
    change join (trim (q.rotate a)) = _
    rw [← direct, glued.rotate_interior (trim a) hn₁ hn₂]
    change (⟨(lift a).1, (r (lift a).1).rotate (lift a).2⟩ : Σ i, Dart (Q i)) = _
    rw [ha]
  have hp : ((r i).rotate d.val).1 ≠ (marker i).1 :=
    (range ⟨i, (r i).rotate d.val⟩).mp ⟨q.rotate a, he⟩
  refine ⟨hp, ?_⟩
  rw [← hread, s_rotate]
  exact read_piece (d := ⟨(r i).rotate d.val, hp⟩) he

end Cslib.Complexity.Graph.RotationSystem
