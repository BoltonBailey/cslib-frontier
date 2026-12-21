/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Edge.DAGPaths.Blossom
public import CslibFrontier.Logics.Propositional.CSP.Edge.Walk.Subpath

/-!
# Actual ports and timestamps of blossom arms

The displayed arms of Definition 39 of [KazdaKolmogorovRolinek2018], arXiv:1602.03124v6,
printed p. 19, retain their actual original incidences and copied-step timestamps. The finite
clock lookup below reads the supplied arc list; no graph or labeling oracle is introduced.
-/

public section

namespace Cslib.Logic.PL.CSP

variable {Rel V : Type*} {F : CSP Rel V}

namespace Walk

/-- A source-strength blossom has an actual nonempty cycle. -/
theorem IsBlossom.steps_ne_nil {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {w : Walk F} (h : w.IsBlossom sem f) : w.steps ≠ [] :=
  h.2.2.1

/-- A nonempty linked trail uses an actual occurrence of its starting variable. -/
theorem IsWalk.start_mem_vars {w : Walk F} (hw : w.IsWalk) (hn : w.steps ≠ []) :
    w.start ∈ w.edges.map Occurrence.var := by
  rcases w with ⟨v, _ | ⟨s, ss⟩⟩
  exacts [(hn rfl).elim, List.mem_map.mpr ⟨s.1, by simp [edges, edgesOf], hw.1.1⟩]

end Walk

namespace DAG

/-- Forgetting orientations and timestamps gives exactly the original incidence list. -/
theorem blossomArcs_map_occurrence (ss : List (Occurrence F × Occurrence F))
    (ts : List ℕ) (pivot : ℕ) (hl : ts.length = ss.length) :
    (blossomArcs ss ts pivot).map Arc.occurrence = Walk.edgesOf ss := by
  fun_induction blossomArcs ss ts pivot with
  | case1 => simp [Walk.edgesOf]
  | case2 => grind
  | case3 _ _ _ _ _ _ ih => simp [ih (by simpa using hl)]

/-- Both actual ports of a cycle step appear at its supplied timestamp and orientation. -/
theorem blossomArcs_get_mem {ss : List (Occurrence F × Occurrence F)} {ts : List ℕ}
    (hl : ts.length = ss.length) (pivot j : ℕ) (hj : j < ss.length) :
    let (input, output) := ss[j]
    let stamp := ts[j]'(by omega)
    (⟨input, stamp, decide (j < pivot)⟩ : Arc F) ∈ blossomArcs ss ts pivot ∧
      (⟨output, stamp, decide (pivot ≤ j + 1)⟩ : Arc F) ∈ blossomArcs ss ts pivot := by
  fun_induction blossomArcs ss ts pivot generalizing j with
  | case1 => simp at hj
  | case2 => grind
  | case3 _ _ _ _ _ _ ih =>
    rcases j with _ | j
    · simp
    · have := ih (by simpa using hl) j (by simpa using hj)
      simp only [Nat.lt_sub_iff_add_lt, Nat.sub_le_iff_le_add] at this
      grind

/-- Every actual blossom arc is one of the two supplied ports of a particular cycle step. -/
theorem blossomArcs_mem {ss : List (Occurrence F × Occurrence F)} {ts : List ℕ}
    (hl : ts.length = ss.length) {pivot : ℕ} {a : Arc F} (ha : a ∈ blossomArcs ss ts pivot) :
    ∃ j, ∃ hj : j < ss.length,
      let (input, output) := ss[j]
      let stamp := ts[j]'(by omega)
      a = ⟨input, stamp, decide (j < pivot)⟩ ∨
        a = ⟨output, stamp, decide (pivot ≤ j + 1)⟩ := by
  fun_induction blossomArcs ss ts pivot with
  | case3 _ _ _ _ _ _ ih =>
    rcases by simpa only [List.mem_cons] using ha with rfl | rfl | ha
    · exact ⟨0, by simp, .inl rfl⟩
    · exact ⟨0, by simp, .inr rfl⟩
    · obtain ⟨j, hj, he⟩ := ih (by simpa using hl) ha
      exact ⟨j + 1, by grind, by simpa [Nat.lt_sub_iff_add_lt, Nat.sub_le_iff_le_add] using he⟩
  | _ => simp at ha

/-- A finite lookup of the timestamp at an actual blossom incidence. -/
@[expose] def blossomTime (w : Walk F) (times : List ℕ) (pivot : ℕ)
    (o : Occurrence F) : ℕ :=
  (((blossomArcs w.steps times pivot).find? fun a => a.occurrence == o).map Arc.time).getD 0

/-- Incidence uniqueness makes the finite lookup agree with every actual certified arc. -/
theorem blossomTime_eq [DecidableEq V] {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {w : Walk F} {times : List ℕ} {pivot : ℕ}
    (h : (blossomDAG w times pivot).IsFDAG sem f) {a : Arc F}
    (ha : a ∈ blossomArcs w.steps times pivot) :
    blossomTime w times pivot a.occurrence = a.time := by
  cases he : (blossomArcs w.steps times pivot).find? (·.occurrence == a.occurrence) with
  | none => exact absurd (List.find?_eq_none.mp he a ha) (by simp)
  | some b =>
    obtain rfl := h.unique b (List.mem_toFinset.mpr (List.mem_of_find?_eq_some he)) a
      (List.mem_toFinset.mpr ha) (by simpa using List.find?_some he)
    simp [blossomTime, he]

end DAG

namespace Walk

/-- The copied-step list retains the exact original constraint and supplied timestamp. -/
theorem getElem_copies (w : Walk F) {ts : List ℕ} (hl : ts.length = w.steps.length)
    (j : ℕ) (hj : j < w.steps.length) :
    let (input, _) := w.steps[j]
    (w.copies ts)[j]'(by simp [copies, hl, hj]) =
      ⟨input.constraint, ts[j]'(by omega)⟩ := by
  simp [copies, List.getElem_zip]

/-- Equal copied nodes identify the actual cycle step, including repeated original constraints. -/
theorem DistinctCopies.index_eq {w : Walk F} {ts : List ℕ} (h : w.DistinctCopies ts)
    {i j : ℕ} (hi : i < w.steps.length) (hj : j < w.steps.length)
    (he : let (firstInput, _) := w.steps[i]
      let (secondInput, _) := w.steps[j]
      (⟨firstInput.constraint, ts[i]'(by have := h.1; omega)⟩ : DAG.Copy F) =
        ⟨secondInput.constraint, ts[j]'(by have := h.1; omega)⟩) : i = j :=
  (h.2.getElem_inj_iff (hi := by simp [copies, h.1, hi]) (hj := by simp [copies, h.1, hj])).mp
    (by simpa only [getElem_copies w h.1 i hi, getElem_copies w h.1 j hj] using he)

end Walk

namespace DAG

open Finset

/-- At a specified copied cycle step there are exactly its two original incidences. -/
theorem blossomArcs_copy {w : Walk F} {ts : List ℕ} {pivot : ℕ}
    (hw : w.IsWalk) (hd : w.DistinctCopies ts) {j : ℕ} (hj : j < w.steps.length)
    {e : Arc F} (he : e ∈ blossomArcs w.steps ts pivot)
    (hc : let (input, _) := w.steps[j]
      e.copy = ⟨input.constraint, ts[j]'(by have := hd.1; omega)⟩) :
    e = ⟨w.steps[j].1, ts[j]'(by have := hd.1; omega), decide (j < pivot)⟩ ∨
      e = ⟨w.steps[j].2, ts[j]'(by have := hd.1; omega), decide (pivot ≤ j + 1)⟩ := by
  obtain ⟨k, hk, he⟩ := blossomArcs_mem hd.1 he
  have := linked_constraint hw.1 (List.getElem_mem hk)
  obtain rfl : k = j := hd.index_eq hk hj (by rcases he with rfl | rfl <;> grind [Arc.copy])
  exact he

/-- Distinct copied steps give the two-arc hypothesis needed by Corollary 36 and Lemma 40.
The terminal meeting contributes two incoming arcs at its own single copy. -/
theorem blossomDAG_pairedCopies [DecidableEq V] {w : Walk F} {ts : List ℕ} {pivot : ℕ}
    (hw : w.IsWalk) (hd : w.DistinctCopies ts) :
    (blossomDAG w ts pivot).PairedCopies := fun c hc => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  obtain ⟨j, hj, heq⟩ := blossomArcs_mem hd.1 he
  let a : Arc F := ⟨w.steps[j].1, ts[j]'(by have := hd.1; omega), decide (j < pivot)⟩
  let b : Arc F := ⟨w.steps[j].2, ts[j]'(by have := hd.1; omega), decide (pivot ≤ j + 1)⟩
  have hm := blossomArcs_get_mem hd.1 pivot j hj
  have habc : a.copy = b.copy := Copy.ext (linked_constraint hw.1 (List.getElem_mem hj)) rfl
  have hec : e.copy = a.copy := by rcases heq with rfl | rfl <;> grind
  have hab : a ≠ b := by
    have hnd : (Walk.edgesOf (w.steps.take (j + 1))).Nodup := (hw.take (j + 1)).2
    rw [List.take_succ_eq_append_getElem hj, Walk.edgesOf_append] at hnd
    have : w.steps[j].1 ≠ w.steps[j].2 := by
      simpa [Walk.edgesOf] using (List.nodup_append.mp hnd).2.1
    grind
  have hp d (hd0 : d ∈ (blossomDAG w ts pivot).arcs) (hdc : d.copy = e.copy) : d = a ∨ d = b :=
    blossomArcs_copy hw hd hj (List.mem_toFinset.mp hd0) (hdc.trans hec)
  by_cases hjp : j < pivot
  · exact ⟨a, List.mem_toFinset.mpr hm.1, b, List.mem_toFinset.mpr hm.2, by simp [a, hjp],
      hec.symm, habc.symm.trans hec.symm, hab, hp⟩
  · exact ⟨b, List.mem_toFinset.mpr hm.2, a, List.mem_toFinset.mpr hm.1, by grind,
      habc.symm.trans hec.symm, hec.symm, hab.symm, fun d hd0 hdc => (hp d hd0 hdc).symm⟩

end DAG

namespace Walk

/-- Taking whole steps takes exactly the corresponding prefix of copied nodes. -/
theorem copies_take (w : Walk F) (ts : List ℕ) (n : ℕ) :
    (w.take n).copies (ts.take n) = (w.copies ts).take n := by
  simp only [copies, take, List.map_zip_eq_zipWith, List.take_zipWith]

/-- Suffixes retain exactly the supplied suffix of copied nodes. -/
theorem copies_drop (w : Walk F) (ts : List ℕ) (n : ℕ) :
    (w.drop n).copies (ts.drop n) = (w.copies ts).drop n := by
  simp only [copies, drop, List.map_zip_eq_zipWith, List.drop_zipWith]

/-- Copied-node distinctness is inherited by every variable-ended prefix. -/
theorem DistinctCopies.take {w : Walk F} {ts : List ℕ} (h : w.DistinctCopies ts) (n : ℕ) :
    (w.take n).DistinctCopies (ts.take n) :=
  ⟨by simp [Walk.take, h.1], copies_take w ts n ▸ (List.take_sublist n _).nodup h.2⟩

/-- Copied-node distinctness is inherited by every variable-ended suffix. -/
theorem DistinctCopies.drop {w : Walk F} {ts : List ℕ} (h : w.DistinctCopies ts) (n : ℕ) :
    (w.drop n).DistinctCopies (ts.drop n) :=
  ⟨by simp [Walk.drop, h.1], copies_drop w ts n ▸ (List.drop_sublist n _).nodup h.2⟩

end Walk

namespace DAG

/-- Prefixes retain their actual arc orientations, including a terminal two-input meeting. -/
theorem blossomArcs_take_subset (ss : List (Occurrence F × Occurrence F))
    (ts : List ℕ) (pivot n : ℕ) :
    ∀ a ∈ blossomArcs (ss.take n) (ts.take n) pivot, a ∈ blossomArcs ss ts pivot := by
  fun_induction blossomArcs ss ts pivot generalizing n with
  | case1 => simp [blossomArcs]
  | case2 ss _ _ => cases ss.take n <;> simp [blossomArcs]
  | case3 _ _ _ _ _ _ ih => cases n <;> intro a ha <;> grind [blossomArcs]

/-- Dropping whole steps retains actual arcs, with the meeting index shifted by their count. -/
theorem blossomArcs_drop_subset (ss : List (Occurrence F × Occurrence F))
    (ts : List ℕ) (pivot n : ℕ) :
    ∀ a ∈ blossomArcs (ss.drop n) (ts.drop n) (pivot - n),
      a ∈ blossomArcs ss ts pivot := by
  fun_induction blossomArcs ss ts pivot generalizing n with
  | case1 => simp [blossomArcs]
  | case2 ss _ _ => cases ss.drop n <;> simp [blossomArcs]
  | case3 _ _ _ _ _ _ ih => cases n <;> intro a ha <;> grind [blossomArcs]

/-- A blossom graph's copied nodes are exactly the supplied copied steps. -/
theorem blossomDAG_copies [DecidableEq V] {w : Walk F} {ts : List ℕ} (hw : w.IsWalk)
    (hl : ts.length = w.steps.length) (pivot : ℕ) :
    (blossomDAG w ts pivot).copies = (w.copies ts).toFinset := by
  ext c
  simp only [blossomDAG, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨j, hj, he⟩ := blossomArcs_mem hl ha
    have := linked_constraint hw.1 (List.getElem_mem hj)
    exact List.mem_iff_getElem.mpr ⟨j, by simp [Walk.copies, hl, hj],
      by rcases he with rfl | rfl <;> grind [Walk.getElem_copies w hl j hj, Arc.copy]⟩
  · intro hc
    obtain ⟨j, hjc, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨_, (blossomArcs_get_mem hl pivot j (by simpa [Walk.copies, hl] using hjc)).1,
      (Walk.getElem_copies w hl j (by simpa [Walk.copies, hl] using hjc)).symm⟩

/-- The boundary step's copy is absent from every preceding whole step. -/
theorem blossomDAG_copy_not_take [DecidableEq V] {w : Walk F} {ts : List ℕ}
    (hw : w.IsWalk) (hd : w.DistinctCopies ts) (pivot j : ℕ) (hj : j < w.steps.length) :
    let (input, _) := w.steps[j]
    ⟨input.constraint, ts[j]'(by have := hd.1; omega)⟩ ∉
      (blossomDAG (w.take j) (ts.take j) pivot).copies := by
  dsimp only
  have hjl : j < (w.copies ts).length := by simp [Walk.copies, hd.1, hj]
  rw [blossomDAG_copies (hw.take j) (hd.take j).1, Walk.copies_take, List.mem_toFinset,
    ← show (w.copies ts)[j]'hjl = ⟨w.steps[j].1.constraint, _⟩ from Walk.getElem_copies w hd.1 j hj]
  exact fun hm => (List.nodup_append.mp (List.take_append_drop j (w.copies ts) ▸ hd.2)).2.2 _ hm _
    (List.drop_eq_getElem_cons hjl ▸ List.mem_cons_self) rfl

/-- The boundary step's copy is absent from every following whole step. -/
theorem blossomDAG_copy_not_drop [DecidableEq V] {w : Walk F} {ts : List ℕ}
    (hw : w.IsWalk) (hd : w.DistinctCopies ts) (pivot j : ℕ) (hj : j < w.steps.length) :
    let (input, _) := w.steps[j]
    ⟨input.constraint, ts[j]'(by have := hd.1; omega)⟩ ∉
      (blossomDAG (w.drop (j + 1)) (ts.drop (j + 1)) pivot).copies := by
  dsimp only
  have hjl : j < (w.copies ts).length := by simp [Walk.copies, hd.1, hj]
  rw [blossomDAG_copies (hw.drop (j + 1)) (hd.drop (j + 1)).1, Walk.copies_drop, List.mem_toFinset,
    ← show (w.copies ts)[j]'hjl = ⟨w.steps[j].1.constraint, _⟩ from Walk.getElem_copies w hd.1 j hj]
  exact (List.nodup_cons.mp (List.drop_eq_getElem_cons hjl ▸ (List.drop_sublist j _).nodup hd.2)).1

/-- The support of the displayed blossom is exactly its base and actual used variables. -/
theorem blossomDAG_vars [DecidableEq V] (w : Walk F) (ts : List ℕ) (pivot : ℕ)
    (hl : ts.length = w.steps.length) :
    (blossomDAG w ts pivot).vars = insert w.start (w.edges.map Occurrence.var).toFinset := by
  simp [blossomDAG, Walk.edges, ← blossomArcs_map_occurrence w.steps ts pivot hl,
    Function.comp_def]

/-- Each variable-ended prefix is a supported subgraph with its actual copied steps. -/
theorem blossomDAG_take_subgraph [DecidableEq V] {w : Walk F} {ts : List ℕ} {pivot : ℕ}
    (hs : (blossomDAG w ts pivot).Supported) (n : ℕ) :
    (blossomDAG (w.take n) (ts.take n) pivot).Subgraph (blossomDAG w ts pivot) :=
  blossomDAG_subgraph_of_arcs _ _ _ (by simp [blossomDAG, Walk.take]) hs fun a ha =>
    List.mem_toFinset.mpr (blossomArcs_take_subset w.steps ts pivot n a ha)

/-- Each variable-ended suffix is a supported subgraph, with its meeting index shifted. -/
theorem blossomDAG_drop_subgraph [DecidableEq V] {w : Walk F} {ts : List ℕ} {pivot : ℕ}
    (hl : ts.length = w.steps.length) (hs : (blossomDAG w ts pivot).Supported) (n : ℕ) :
    (blossomDAG (w.drop n) (ts.drop n) (pivot - n)).Subgraph (blossomDAG w ts pivot) := by
  refine blossomDAG_subgraph_of_arcs _ _ _ ?_ hs fun a ha =>
    List.mem_toFinset.mpr (blossomArcs_drop_subset w.steps ts pivot n a ha)
  rw [blossomDAG_vars w ts pivot hl]
  by_cases he : w.steps.take n = []
  · simp [Walk.drop, Walk.take, Walk.finish, Walk.finishFrom, he]
  · obtain ⟨s, hsm, heq⟩ := Walk.finish_step (w.take n) he
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨s.2, List.mem_flatMap.mpr ⟨s, List.mem_of_mem_take hsm, by simp⟩, heq⟩))

/-- Forgetting timestamps in a blossom graph gives exactly the original used incidences. -/
theorem blossomDAG_occurrences [DecidableEq V] (w : Walk F) (ts : List ℕ) (pivot : ℕ)
    (hl : ts.length = w.steps.length) :
    (blossomDAG w ts pivot).arcs.image Arc.occurrence = w.edges.toFinset := by
  ext o
  simp [blossomDAG, Walk.edges, ← blossomArcs_map_occurrence w.steps ts pivot hl]

/-- Forgetting timestamps in a blossom graph gives the actual incidence flip. -/
theorem blossomDAG_flip [DecidableEq V] (w : Walk F) (ts : List ℕ) (pivot : ℕ)
    (hl : ts.length = w.steps.length) (f : OccurrenceLabeling F Bool) :
    (blossomDAG w ts pivot).flip f = w.flip f :=
  congrArg (fun es => BitString.flipOn es f) (blossomDAG_occurrences w ts pivot hl)

/-- Lemma 40 for all variable-ended prefixes, derived from the full six-invariant DAG and
distinct actual copied steps. Repeated original constraints and odd local parity are allowed. -/
theorem blossomDAG_valid_take [DecidableEq V] {sem : Rel → List Bool → Bool}
    {f : OccurrenceLabeling F Bool} {w : Walk F} {ts : List ℕ} {pivot : ℕ}
    (h : (blossomDAG w ts pivot).IsFDAG sem f) (hw : w.IsWalk)
    (hd : w.DistinctCopies ts) (hM : EdgeInstance.EvenConstraints sem F) (n : ℕ) :
    ValidLabeling sem ((w.take n).flip f) :=
  blossomDAG_flip _ _ pivot (hd.take n).1 f ▸
    (h.subgraph (blossomDAG_take_subgraph h.supported n)
      (blossomDAG_supported _ _ _)).valid_flip_of_pairedCopies hM
      (blossomDAG_pairedCopies (hw.take n) (hd.take n))

end DAG

end Cslib.Logic.PL.CSP
