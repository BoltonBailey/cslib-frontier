/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.Recovery
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.HananiTutte
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.EmbeddingNecessity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.RecoveryInvariants
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.ReferenceMovePerturbation
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.SubdivisionContraction
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.SplitFeasibility
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateLookup
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import Mathlib.Data.List.GetD

/-!
# Correctness of the fixed-rotation query

Accepted parity equations yield a regular independently even drawing of the indexed
subdivision. Hanani–Tutte preserves the rotation at every prescribed center. Contracting the
subdivision gives a genus-zero rotation satisfying the original complete clockwise orders.
The query criterion also proves that the finite recovery scan completes every feasible
input and that its assembled certificate passes both executable guards.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open PolygonalDrawing

private theorem reference_next {I : FixedRotationInput} (hI : Valid I)
    (hdecl : ∀ w ∈ I.graph.incidenceVertices, w ∈ I.graph.vertices)
    {D : PolygonalDrawing (subdivisionGraph I)} {r : RotationSystem (subdivisionGraph I)}
    (hr : D.Realizes r) (hdir : ∀ d, D.direction d = (referenceDrawing I).direction d)
    {v : ℕ} {word : List ℕ} (hw : I.orders.getD v none = some word)
    (i : ℕ) (hi : i < word.length) (a : Dart I.graph) (ha : a.index = word.getD i 0) :
    ∃ b : Dart I.graph, b.index = nextInWord word i ∧
      r.rotate (subdivisionDart I a) = subdivisionDart I b := by
  classical
  let j := if i + 1 < word.length then i + 1 else 0
  have hj : j < word.length := by grind
  obtain ⟨hnodup, hword⟩ := hI.2.2.2 v word hw
  obtain ⟨b, hb, _⟩ := exists_dart_of_mem_fiber ((hword _).mp (List.getElem_mem hj))
  have ham : a.index ∈ word := ha ▸ List.getD_eq_getElem _ _ hi ▸ List.getElem_mem hi
  have hbm : b.index ∈ word := hb ▸ List.getElem_mem hj
  have hvlt := List.mem_range.mp
    (hI.1 ▸ fixedWord_dart_vertex hI hw ham ▸ RotationSystem.vertex_mem hdecl a)
  have center (d : Dart I.graph) (hd : d.index ∈ word) : (subdivisionDart I d).vertex = v :=
    (subdivisionDart_endpoints I d).1.trans (fixedWord_dart_vertex hI hw hd)
  have lift (d : Dart (subdivisionGraph I)) (hd : d.vertex = (subdivisionDart I a).vertex) :
      ∃ c : Dart I.graph, subdivisionDart I c = d ∧ c.index ∈ word :=
    let c := (subdivisionDartEquiv I v hvlt).symm ⟨d, hd.trans (center a ham)⟩
    ⟨c.val, subdivisionDart_subdivisionDartEquiv_symm I v hvlt _,
      (hword _).mpr (by simpa only [c.property] using index_mem_fiber c.val)⟩
  have idxA : word.idxOf a.index = i := ha ▸ List.getD_eq_getElem _ _ hi ▸ hnodup.idxOf_getElem _ hi
  have idxB : word.idxOf b.index = j := hb ▸ hnodup.idxOf_getElem _ hj
  refine ⟨b, hb.trans (List.getD_eq_getElem _ _ hj).symm, ?_⟩
  by_cases hab : a = b
  · obtain ⟨c, hc, hcm⟩ := lift _ (r.vertex_rotate _)
    exact hc.symm.trans (congrArg _ ((Dart.indexEquiv I.graph).injective
      (Fin.ext ((List.idxOf_inj hcm).mp (show word.idxOf c.index = word.idxOf b.index by
        grind [List.idxOf_lt_length_of_mem hcm])))))
  · refine (r.rotate_eq_iff_no_intermediate _ _ ((center a ham).trans (center b hbm).symm)
      ((subdivisionDart_injective I).ne hab)).mpr fun d hd hda hdb hint => ?_
    obtain ⟨c, rfl, hcm⟩ := lift d hd
    have hord := (referenceDrawing_fixedWord_clockwise_iff hI hw ham hcm hbm
      (mt (congrArg _) hda.symm) (mt (congrArg _) hdb) hab).mp <| by
      simpa only [hdir] using (hr.clockwise _ _ _ ((center a ham).trans (center c hcm).symm)
        ((center c hcm).trans (center b hbm).symm) hda.symm hdb
        ((subdivisionDart_injective I).ne hab)).mpr hint
    grind [List.idxOf_lt_length_of_mem hcm]

/-- The native parity query accepts precisely the valid listed graphs admitting a genus-zero
rotation with every prescribed indexed word. Subdividing each indexed occurrence twice
allows the input to include loops, parallel edges and isolated vertices. -/
theorem query_eq_true_iff_feasible (I : FixedRotationInput) :
    query I = true ↔ Valid I ∧ Feasible I :=
  let declared (hI : Valid I) : ∀ w ∈ I.graph.incidenceVertices, w ∈ I.graph.vertices :=
    fun w hw => hI.1 ▸ List.mem_range.mpr (hI.2.1 w hw)
  ⟨fun hquery => by
    have hI := ((query_eq_true_iff I).mp hquery).1
    obtain ⟨D, r, hV, _, hdir, hreg, hsimple, hR, heven⟩ :=
      exists_independently_even_reference_drawing hquery
    obtain ⟨E, s, hE, hS, hagree⟩ := hreg.exists_embedding_of_evenCrossings hR hsimple
      (hV.symm ▸ referenceDrawing_vertices_injective hI) (subdivisionGraph_endpoints_declared hI)
      (fun _ d f he => Dart.edge_injective_on_vertex (fun d _ => hreg.reverse_vertex_ne d) <|
        subdivisionGraph_edge_injective hI <| (Dart.sym2_vertex_reverse d.val).symm.trans <| by
          rw [d.property.trans f.property.symm,
            show d.val.reverse.vertex = f.val.reverse.vertex from he, Dart.sym2_vertex_reverse])
      heven
    obtain ⟨F, hF, _, _, hgerm⟩ := exists_contracted_subdivision_embedding hI hE
    have hdecl := declared hI
    let J : Dart I.graph ↪ Dart (subdivisionGraph I) :=
      ⟨subdivisionDart I, subdivisionDart_injective I⟩
    have center (d : Dart I.graph) : (J d).vertex = d.vertex := (subdivisionDart_endpoints I d).1
    refine ⟨hI, hF.rotation, hF.numericalGenusZero hdecl hF.realizes_rotation,
      fun v word hw i hi a ha => ?_⟩
    obtain ⟨b, hb, hnext⟩ := reference_next hI hdecl hR hdir hw i hi a ha
    have hrot := hF.realizes_rotation.rotate_eq_of_embedding hS J a
      (fun _ => by rw [center, center])
      (fun d hd =>
        let ha := List.mem_range.mp (hI.1 ▸ RotationSystem.vertex_mem hdecl a)
        ⟨((subdivisionDartEquiv I a.vertex ha).symm ⟨d, hd.trans (center a)⟩).val,
          subdivisionDart_subdivisionDartEquiv_symm I _ ha _⟩)
      (fun d _ => congrArg (fun z : ℂ => (z.arg : Real.Angle)) (hgerm d).symm)
    exact (congrArg Dart.index (J.injective (hrot.trans ((hagree _ (by
      simp only [center, fixedWord_dart_vertex hI hw
        (ha ▸ List.getD_eq_getElem _ 0 hi ▸ List.getElem_mem hi),
        hw, Option.isSome_some])).trans hnext)))).trans hb,
  fun ⟨hI, r, hr, hfixed⟩ =>
    let ⟨_, hD, hR⟩ := r.exists_polygonalDrawing (declared hI) hr
    query_eq_true_of_rotation_embedding hI hD hR hfixed⟩

/-- At a free vertex, a nonempty extendible prefix with darts still available admits a
successful native append query. The candidate selected by the scan again extends to a
genus-zero rotation satisfying all previously prescribed vertex orders. -/
private theorem nextCandidate_exists_of_consecutive {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} (hv : v < I.graph.vertices.length) (hfree : I.orders.getD v none = none)
    {block : List ℕ} (hne : block ≠ []) (hnd : block.Nodup)
    (hb : ∀ d ∈ block, d ∈ fiber I.graph v) (hremaining : ∃ d, d ∈ remaining I v block)
    (h : ∃ r : RotationSystem I.graph, r.NumericalGenusZero ∧ Realizes I r ∧ Consecutive r block) :
    ∃ d, nextCandidate I v block = some d ∧ d ∈ remaining I v block ∧
      ∃ r : RotationSystem I.graph, r.NumericalGenusZero ∧
        Realizes I r ∧ Consecutive r (block ++ [d]) := by
  have hsplit {a : ℕ} (ha : a ∈ remaining I v block) :
      query (split I v (block ++ [a])) = true ↔
        ∃ r : RotationSystem I.graph,
          r.NumericalGenusZero ∧ Realizes I r ∧ Consecutive r (block ++ [a]) := by
    have hmem' : ∀ q ∈ block ++ [a], q ∈ fiber I.graph v := by grind [mem_remaining]
    have hnd' : (block ++ [a]).Nodup := by simpa using hnd.concat (mem_remaining.mp ha).2
    rw [query_eq_true_iff_feasible, and_iff_right (valid_split hI hv hfree hnd' hmem'),
      feasible_split_iff hI hv hfree (by simp) hnd' hmem']
  obtain ⟨⟨r, hr, hR, hcon⟩, ⟨e, he⟩⟩ := And.intro h hremaining
  obtain ⟨d, hd, hnew, hc⟩ := hcon.exists_append hne hb ⟨e, mem_remaining.mp he⟩
  have hmem := mem_remaining.mpr ⟨hd, hnew⟩
  rcases ha : nextCandidate I v block with _ | a
  · exact (List.find?_eq_none.mp ha d hmem ((hsplit hmem).mpr ⟨r, hr, hR, hc⟩)).elim
  · obtain ⟨haMem, haQuery⟩ := nextCandidate_some ha
    exact ⟨a, rfl, haMem, (hsplit haMem).mp haQuery⟩

/-- Recovery at a free vertex of a valid feasible input completes a consecutive word
in a genus-zero rotation satisfying the old prescribed orders. -/
private theorem recoverWord_exists_of_feasible {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} (hv : v < I.graph.vertices.length) (hfree : I.orders.getD v none = none)
    (hf : Feasible I) :
    ∃ word, recoverWord I v = some word ∧
      ∃ r : RotationSystem I.graph, r.NumericalGenusZero ∧ Realizes I r ∧ Consecutive r word := by
  obtain ⟨r, hr, hreal⟩ := hf
  rcases hd : fiber I.graph v with _ | ⟨a, as⟩
  · exact ⟨[], by simp [recoverWord, hd], r, hr, hreal, fun _ hi => by simp at hi⟩
  · have hiter (k : ℕ) (hk : k ≤ as.length) :
        ∃ word, (advance I v)^[k] (some [a]) = some word ∧
          word.Nodup ∧ word.length = k + 1 ∧ (∀ d ∈ word, d ∈ fiber I.graph v) ∧
          ∃ t : RotationSystem I.graph,
            t.NumericalGenusZero ∧ Realizes I t ∧ Consecutive t word := by
      induction k with
      | zero =>
        exact ⟨[a], rfl, by simp, rfl, by simp [hd], r, hr, hreal, consecutive_singleton r _⟩
      | succ k ih =>
        obtain ⟨word, hw, hn, hl, hm, ht⟩ := ih (by omega)
        have hremain : ∃ d, d ∈ remaining I v word := by_contra fun h => absurd
          ((nodup_fiber I.graph v).length_le_of_subset fun d hd' =>
            by_contra fun hnmem => h ⟨d, mem_remaining.mpr ⟨hd', hnmem⟩⟩) (by simp [hd]; omega)
        obtain ⟨d, hd', hdmem, hs⟩ := nextCandidate_exists_of_consecutive hI hv hfree
          (List.ne_nil_of_length_pos (by omega)) hn hm hremain ht
        exact ⟨word ++ [d],
          by simp [Function.iterate_succ_apply', hw, advance, List.ne_nil_of_mem hdmem, hd'],
          by simpa using hn.concat (mem_remaining.mp hdmem).2, by simp [hl],
          by grind [mem_remaining], hs⟩
    obtain ⟨word, hw, _, _, _, hs⟩ := hiter as.length le_rfl
    exact ⟨word, by simpa [recoverWord, hd] using hw, hs⟩

private theorem completeVertex_exists {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} (hv : v < I.graph.vertices.length) (hf : Feasible I) :
    ∃ J, completeVertex (some I) v = some J ∧ Valid J ∧ Feasible J ∧
      (J.orders.getD v none).isSome = true := by
  rcases horder : I.orders.getD v none with _ | word
  · obtain ⟨word, hw, r, hg, hr, hc⟩ := recoverWord_exists_of_feasible hI hv horder hf
    obtain ⟨hnd, hword⟩ := recoverWord_enumerates hw
    have hself : (prescribe I v word).orders.getD v none = some word :=
      (List.getD_eq_getElem _ _ (by simp [prescribe, hI.2.2.1, hv])).trans (by simp [prescribe])
    have hord {u w} (hu : (prescribe I v word).orders.getD u none = some w) :
        (u = v ∧ w = word) ∨ I.orders.getD u none = some w :=
      (eq_or_ne u v).imp (fun huv => ⟨huv, Option.some.inj ((huv ▸ hu).symm.trans hself)⟩)
        (fun huv => (getD_prescribe_other _ _ _ _ huv).symm.trans hu)
    exact ⟨prescribe I v word,
      by simp only [completeVertex, Option.elim_some, horder, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, hw],
      ⟨hI.1, hI.2.1, (length_prescribe_orders ..).trans hI.2.2.1, fun u w hu =>
        match hord hu with | .inl ⟨rfl, rfl⟩ => ⟨hnd, hword⟩ | .inr h => hI.2.2.2 u w h⟩,
      ⟨r, hg, fun u w hu i hi d hd => match hord hu with
        | .inl ⟨rfl, rfl⟩ => hc.index_rotate_eq_nextInWord hnd hword i hi d hd
        | .inr h => hr u w h i hi d hd⟩,
      by simp only [hself, Option.isSome_some]⟩
  · exact ⟨I,
      by simp only [completeVertex, Option.elim_some, horder, Option.isSome_some, ↓reduceIte],
      hI, hf, by simp only [horder, Option.isSome_some]⟩

/-- Recovery on a valid feasible graph fills every order without losing validity, feasibility
or any previously prescribed word. -/
private theorem recoverOrders_exists_of_feasible {I : FixedRotationInput} (hI : Valid I)
    (hf : Feasible I) :
    ∃ J, recoverOrders I = some J ∧ J.graph = I.graph ∧ Valid J ∧ Feasible J ∧
      PreservesOrders I J ∧
      ∀ v < J.graph.vertices.length, (J.orders.getD v none).isSome = true := by
  have loop (n : ℕ) (hn : n ≤ I.graph.vertices.length) :
      ∃ J, (List.range n).foldl completeVertex (some I) = some J ∧ J.graph = I.graph ∧
        Valid J ∧ Feasible J ∧ PreservesOrders I J ∧
        ∀ v < n, (J.orders.getD v none).isSome = true := by
    induction n with
    | zero => exact ⟨I, rfl, rfl, hI, hf, fun _ _ h => h, by omega⟩
    | succ n ih =>
      obtain ⟨J, hj, hg, hjv, hjf, hp, hfilled⟩ := ih (by omega)
      obtain ⟨K, hk, hkv, hkf, hvfilled⟩ := completeVertex_exists hjv (hg ▸ hn) hjf
      exact ⟨K, by simp [List.range_succ, hj, hk], (completeVertex_some hk).1.trans hg, hkv, hkf,
        fun u w hu => completeVertex_preserves hk u w (hp u w hu), fun u hu =>
          (Nat.lt_succ_iff_lt_or_eq.mp hu).elim (fun hu =>
            Option.isSome_iff_exists.mpr ((Option.isSome_iff_exists.mp (hfilled u hu)).imp
              (completeVertex_preserves hk u))) (· ▸ hvfilled)⟩
  obtain ⟨J, hj, hg, hjv, hjf, hp, hfilled⟩ := loop I.graph.vertices.length le_rfl
  exact ⟨J, hj, hg, hjv, hjf, hp, hg ▸ hfilled⟩

private theorem certificate_eq_ofRotation {I : FixedRotationInput} (hI : Valid I)
    {r : RotationSystem I.graph} (hr : Realizes I r)
    (hfilled : ∀ v < I.graph.vertices.length, (I.orders.getD v none).isSome = true) :
    certificate I = RotationCertificate.ofRotation r :=
  ((RotationCertificate.ofRotation_eq_iff r _).mpr ⟨length_certificate I, fun d => by
    obtain ⟨word, hw⟩ := Option.isSome_iff_exists.mp <| hfilled d.vertex <|
      List.mem_range.mp (hI.1 ▸ RotationSystem.vertex_mem
        (fun v hv => hI.1 ▸ List.mem_range.mpr (hI.2.1 v hv)) d)
    have hi := List.idxOf_lt_length_of_mem ((hI.2.2.2 _ _ hw).2 d.index |>.mpr (index_mem_fiber d))
    rw [List.getD_eq_getElem _ _ (length_certificate I ▸ (Dart.indexEquiv I.graph d).isLt)]
    simpa only [certificate, List.getElem_map, List.getElem_range, Dart.vertex_index d, hw,
      Option.getD_some] using
      (hr _ _ hw _ hi d (by rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi])).symm⟩).symm

private theorem verifyFixed_ofRotation {I J : FixedRotationInput} (hJ : Valid J)
    {r : RotationSystem J.graph} (hr : Realizes J r) (hpres : PreservesOrders I J) :
    verifyFixed I (RotationCertificate.ofRotation r) = true :=
  List.all_eq_true.mpr fun order ho => match order with
    | none => rfl
    | some word => List.all_eq_true.mpr fun entry he => decide_eq_true <| by
      obtain ⟨v, hv, hget⟩ := List.mem_iff_getElem.mp ho
      have hJword := hpres _ _ ((List.getD_eq_getElem _ _ hv).trans hget)
      obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
      obtain ⟨d, hdi, _⟩ := exists_dart_of_mem_fiber
        ((hJ.2.2.2 _ _ hJword).2 _ |>.mp (heq ▸ List.getElem_mem hi))
      simpa only [← hdi, RotationCertificate.getD_ofRotation] using
        hr _ _ hJword _ hi d (hdi.trans (heq.symm.trans (List.getD_eq_getElem _ _ hi).symm))

/-- The existing recovery program returns a certificate exactly on valid feasible inputs.
The numerical genus and original cyclic-order guards both pass on the recovered table. -/
theorem recover_exists_iff (I : FixedRotationInput) :
    (∃ c, recover I = some c) ↔ Valid I ∧ Feasible I :=
  ⟨fun ⟨_, hc⟩ =>
    ⟨((query_eq_true_iff_feasible _).mp (by_contra fun hq => by simp [recover, hq] at hc)).1,
      recover_feasible hc⟩,
  fun ⟨hI, hf⟩ => by
    obtain ⟨J, hj, hg, hJ, ⟨r, hz, hr⟩, hp, hfilled⟩ := recoverOrders_exists_of_feasible hI hf
    have hcert := certificate_eq_ofRotation hJ hr hfilled
    have hdecl : ∀ v ∈ J.graph.incidenceVertices, v ∈ J.graph.vertices :=
      fun v hv => hJ.1 ▸ List.mem_range.mpr (hJ.2.1 v hv)
    exact ⟨certificate J, by
      simp [recover, (query_eq_true_iff_feasible _).mpr ⟨hI, hf⟩, hj,
        hg ▸ hcert ▸ (RotationCertificate.verifyGenusZero_eq_true_iff J.graph _).mpr
          ⟨RotationCertificate.verifyRotation_ofRotation r hdecl,
            (RotationCertificate.decode_ofRotation r hdecl).symm ▸ hz⟩,
        hcert.symm ▸ verifyFixed_ofRotation hJ hr hp]⟩⟩

end Cslib.Complexity.Graph.RotationRecognition
