/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Matching.BlossomSim
import CslibFrontier.Foundations.Data.List.Range

/-!
# Transition Simulation for `expandStep` and `contractStep`

This module proves `RepState` preservation across blossom expansion (`repState_expandStep`) and
blossom contraction (`repState_contractStep`) between `BlossomFlat` and Edmonds' weighted blossom
algorithm.

## Main results

* `Cslib.Complexity.Matching.repState_expandStep`: `flatExpandStep` simulates
  `PhaseState.expandStep`.
* `Cslib.Complexity.Matching.repState_contractStep`: `flatContractStep` simulates
  `PhaseState.contractStep` while increasing `nodes.length` by at most `1`.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Complexity.Matching

open Cslib.Algorithms.Lean.Matching Cslib.Algorithms.Lean.VertexCover Cslib.Complexity.TSP

/-! ### Slot-level correspondence helper -/

/-- Slot-by-slot correspondence between a flat slot list and a mathematical blossom slot list. -/
@[expose] def RepSlot (nodes : List FlatNode) (n : ℕ) (bs : BlossomSlot (Blossom n) n)
    (fs : FlatSlot) : Prop :=
  fs.exitVert = bs.edge.exitVert.val ∧
  fs.nextEntry = bs.edge.nextEntry.val ∧
  TreeNode nodes n fs.child bs.sub ∧
  bs.sub.StructValid

/-! ### Blossom expansion simulation (`repState_expandStep`) -/

private theorem flatExpandWalk_cons_cons_cons (down : Bool) (nodes : List FlatNode) (n u v : ℕ)
    (s₁ s₂ s₃ : FlatSlot) (rest : List FlatSlot) (hne1 : rest.length ≠ 1) :
    flatExpandWalk down nodes n u v (s₁ :: s₂ :: s₃ :: rest) =
      ⟨s₁.child, 1, some (u, v)⟩ ::
      ⟨s₂.child, 0, some (flatBase nodes n s₁.child, flatBase nodes n s₂.child)⟩ ::
      flatExpandWalk down nodes n
        (if down then s₃.nextEntry else s₂.exitVert)
        (if down then s₃.exitVert else s₂.nextEntry) (s₃ :: rest) := by
  cases down <;>
  · simp only [flatExpandWalk, List.length_cons, ↓reduceIte, Bool.false_eq_true]
    rw [show rest.length + 1 + 1 + 1 = ((rest.length + 1) + 1) + 1 by omega,
      List.range_succ_eq_map, List.map_cons, List.map_map,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, beq_self_eq_true, ↓reduceIte,
      List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true,
      show (1 == 0) = false from rfl,
      show ((rest.length + 1 + 1 + 1) == 2) = false from beq_false_of_ne (by omega),
      Bool.and_false, Nat.sub_self]
    congr 1
    congr 1
    refine List.map_congr_left fun t ht => ?_
    rw [List.mem_range] at ht
    have hne0 : (t + 1 + 1 == 0) = false := beq_false_of_ne (by omega)
    have hmod : (t + 1 + 1) % 2 = t % 2 := by omega
    have hsub : t + 1 + 1 - 1 = t + 1 := by omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, hmod, hsub, List.getD_cons_succ]
    cases t with
    | zero => simp
    | succ t =>
      by_cases ht1 : t = 0
      · subst ht1
        have hne2 : (rest.length + 1 == 2) = false := beq_false_of_ne (by omega)
        simp [hne2]
      · have hne1' : (t + 1 == 1) = false := beq_false_of_ne (by omega)
        simp [hne1']

private theorem flatExpandWalk_rep (down : Bool) {nodes : List FlatNode} {n : ℕ} :
    ∀ (u v : Fin n) {bwalk : List (BlossomSlot (Blossom n) n)} {fwalk : List FlatSlot},
      bwalk.length % 2 = 1 →
      List.Forall₂ (RepSlot nodes n) bwalk fwalk →
      List.Forall₂ (RepEntry nodes n)
        (PhaseState.expandWalk
          (if down then fun _ s₂ => (s₂.edge.nextEntry, s₂.edge.exitVert)
           else fun s₁ _ => (s₁.edge.exitVert, s₁.edge.nextEntry)) u v bwalk)
        (flatExpandWalk down nodes n u.val v.val fwalk)
  | _, _, [], _, hodd, _ => by simp at hodd
  | u, v, [b₀], [f₀], _, h => by
    cases h with | cons hr hnil =>
    cases hnil
    cases down <;>
    · simp only [PhaseState.expandWalk, flatExpandWalk, ↓reduceIte,
        Bool.false_eq_true, List.length_singleton, List.range_one, List.map_singleton,
        beq_self_eq_true, List.getD_cons_zero]
      exact .cons ⟨hr.2.2.1, rfl, rfl⟩ .nil
  | _, _, [_, _], _, hodd, _ => by simp at hodd
  | u, v, b₁ :: b₂ :: b₃ :: brest, f₁ :: f₂ :: f₃ :: frest, hodd, h => by
    cases h with | cons h1 h =>
    cases h with | cons h2 h =>
    cases h with | cons h3 hrest =>
    have hfl_ne1 : frest.length ≠ 1 := by
      have hlen := hrest.length_eq
      simp only [List.length_cons] at hodd
      omega
    rw [PhaseState.expandWalk, flatExpandWalk_cons_cons_cons down _ _ _ _ _ _ _ _ hfl_ne1]
    refine .cons ⟨h1.2.2.1, rfl, rfl⟩ (.cons ⟨h2.2.2.1, rfl, ?_⟩ ?_)
    · simp [h1.2.2.1.flatBase_eq_base h1.2.2.2, h2.2.2.1.flatBase_eq_base h2.2.2.2]
    · have hodd' : (b₃ :: brest).length % 2 = 1 := by
        simp only [List.length_cons] at hodd ⊢
        omega
      cases down
      · simpa only [Bool.false_eq_true, ↓reduceIte, h2.1, h2.2.1] using
          flatExpandWalk_rep false b₂.edge.exitVert b₂.edge.nextEntry hodd' (.cons h3 hrest)
      · simpa only [↓reduceIte, h3.1, h3.2.1] using
          flatExpandWalk_rep true b₃.edge.nextEntry b₃.edge.exitVert hodd' (.cons h3 hrest)
  | _, _, [_], [], _, h => by cases h
  | _, _, [_], _ :: _ :: _, _, h => by cases h with | cons _ h => cases h
  | _, _, _ :: _ :: _ :: _, [], _, h => by cases h
  | _, _, _ :: _ :: _ :: _, [_], _, h => by cases h with | cons _ h => cases h
  | _, _, _ :: _ :: _ :: _, [_, _], _, h => by
      cases h with | cons _ h => cases h with | cons _ h => cases h

private theorem flatExpandWalk_map_nodeId (down : Bool) (nodes : List FlatNode) (n u v : ℕ)
    (walk : List FlatSlot) :
    (flatExpandWalk down nodes n u v walk).map FlatEntry.nodeId = walk.map FlatSlot.child := by
  cases down <;>
  · apply List.ext_getElem (by simp [flatExpandWalk])
    intro t ht _
    simp only [flatExpandWalk, List.length_map, List.length_range] at ht
    simp only [flatExpandWalk, List.getElem_map, List.getElem_range]
    split_ifs <;> simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

/-- Finding the first slot containing `v` agrees between flat and inductive blossom rings. -/
theorem findIdx_flatVerts_eq {nodes : List FlatNode} {n : ℕ}
    {slots : List (BlossomSlot (Blossom n) n)} {fslots : List FlatSlot}
    (hrep : List.Forall₂ (RepSlot nodes n) slots fslots) (v : Fin n) :
    fslots.findIdx (fun s => (flatVerts nodes n s.child).contains v.val) =
      slots.findIdx fun s => decide (v ∈ s.sub.verts) := by
  induction hrep with
  | nil => rfl
  | @cons bs _ _ _ hr _ ih =>
    rw [List.findIdx_cons, List.findIdx_cons, hr.2.2.1.flatVerts_contains_fin hr.2.2.2 v, ih]

/-- Entry-level specification of `flatExpandAt` against `PhaseState.expandOnPath` and
`PhaseState.expandOffPath`: both on-path and off-path entry lists correspond slot-by-slot and
together permute the expanded blossom's child node IDs. -/
theorem flatExpandAt_entries_spec {nodes : List FlatNode} {n : ℕ}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    {fhead : FlatSlot} {ftail : List FlatSlot}
    (hrep_ring : List.Forall₂ (RepSlot nodes n) (head :: tail) (fhead :: ftail))
    (htail_ev : tail.length % 2 = 0) (u v : Fin n) {j : ℕ} (hj_lt : j < (head :: tail).length) :
    let fonPath := if j % 2 == 0 then
      flatExpandWalk true nodes n u.val v.val ((fhead :: ftail).take (j + 1)).reverse
    else
      flatExpandWalk false nodes n u.val v.val ((fhead :: ftail).drop j ++ [fhead])
    let foffPath := if j % 2 == 0 then
      (ftail.drop j).map fun s => ⟨s.child, 2, none⟩
    else
      (ftail.take (j - 1)).map fun s => ⟨s.child, 2, none⟩
    List.Forall₂ (RepEntry nodes n) (PhaseState.expandOnPath head tail u v j) fonPath ∧
    List.Forall₂ (RepEntry nodes n) (PhaseState.expandOffPath tail j) foffPath ∧
    ((fonPath ++ foffPath).map FlatEntry.nodeId).Perm ((fhead :: ftail).map FlatSlot.child) := by
  have hrep_tail : List.Forall₂ (RepSlot nodes n) tail ftail := by
    cases hrep_ring with | cons _ h => exact h
  have hmap_free : ∀ {bs : List (BlossomSlot (Blossom n) n)} {fs : List FlatSlot},
      List.Forall₂ (RepSlot nodes n) bs fs →
      List.Forall₂ (RepEntry nodes n)
        (bs.map fun s => ⟨s.sub, .free, none⟩) (fs.map fun s => ⟨s.child, 2, none⟩) := by
    intro bs fs h
    induction h with
    | nil => exact .nil
    | cons hr _ ih => exact .cons ⟨hr.2.2.1, rfl, rfl⟩ ih
  refine ⟨?_, ?_, ?_⟩
  · by_cases hev : j % 2 = 0
    · simp only [PhaseState.expandOnPath, hev, ↓reduceIte, beq_self_eq_true]
      refine flatExpandWalk_rep true u v ?_
        (List.forall₂_reverse_iff.mpr (List.forall₂_take (j + 1) hrep_ring))
      rw [List.length_reverse, List.length_take, Nat.min_eq_left (by omega)]
      omega
    · have hbe : (j % 2 == 0) = false := beq_false_of_ne hev
      simp only [PhaseState.expandOnPath, hev, hbe, Bool.false_eq_true, ↓reduceIte]
      have hhead_rep : RepSlot nodes n head fhead := by
        cases hrep_ring with | cons hr _ => exact hr
      refine flatExpandWalk_rep false u v ?_
        (List.rel_append (List.forall₂_drop j hrep_ring) (.cons hhead_rep .nil))
      simp only [List.length_append, List.length_drop, List.length_cons,
        List.length_nil] at hj_lt ⊢
      omega
  · by_cases hev : j % 2 = 0
    · simp only [PhaseState.expandOffPath, hev, ↓reduceIte, beq_self_eq_true]
      exact hmap_free (List.forall₂_drop j hrep_tail)
    · have hbe : (j % 2 == 0) = false := beq_false_of_ne hev
      simp only [PhaseState.expandOffPath, hev, hbe, Bool.false_eq_true, ↓reduceIte]
      exact hmap_free (List.forall₂_take (j - 1) hrep_tail)
  · rw [List.map_append]
    by_cases hev : j % 2 = 0
    · simp only [hev, beq_self_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
      rw [flatExpandWalk_map_nodeId]
      have h1 : (((fhead :: ftail).take (j + 1)).reverse ++ ftail.drop j).Perm
          (fhead :: ftail) := by
        have hdrop : ftail.drop j = (fhead :: ftail).drop (j + 1) := by simp [List.drop_succ_cons]
        rw [hdrop]
        exact ((List.reverse_perm _).append_right _).trans
          (List.Perm.of_eq (List.take_append_drop (j + 1) (fhead :: ftail)))
      simpa only [List.map_append] using h1.map FlatSlot.child
    · have hbe : (j % 2 == 0) = false := beq_false_of_ne hev
      simp only [hbe, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
      rw [flatExpandWalk_map_nodeId]
      have h1 : (((fhead :: ftail).drop j ++ [fhead]) ++ ftail.take (j - 1)).Perm
          (fhead :: ftail) := by
        have htake : fhead :: ftail.take (j - 1) = (fhead :: ftail).take j := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (fun h0 => hev (by rw [h0]))
          simp [List.take_succ_cons]
        rw [List.append_assoc, List.singleton_append, htake]
        exact List.perm_append_comm.trans
          (List.Perm.of_eq (List.take_append_drop j (fhead :: ftail)))
      simpa only [List.map_append] using h1.map FlatSlot.child

/-- Pairwise `subIds` disjointness after replacing entry `idx` by its expanded child entries
`fonPath` and `foffPath`. -/
theorem RepState.expand_entries_disj {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst)
    {idx : ℕ} (hidx_f : idx < fst.entries.length)
    {fslots : List FlatSlot} {fonPath foffPath : List FlatEntry}
    (hsub_idx : subIds fst.nodes (fst.entries[idx]'hidx_f).nodeId =
      (fst.entries[idx]'hidx_f).nodeId :: fslots.reverse.flatMap fun s => subIds fst.nodes s.child)
    (hdisj_ch : (fslots.map fun s => subIds fst.nodes s.child).Pairwise List.Disjoint)
    (hslots_perm : ((fonPath ++ foffPath).map FlatEntry.nodeId).Perm
      (fslots.map FlatSlot.child)) :
    ((fst.entries.take idx ++ fonPath ++ fst.entries.drop (idx + 1) ++ foffPath).map
      fun fe => subIds fst.nodes fe.nodeId).Pairwise List.Disjoint := by
  have hperm_e :
      (fst.entries.take idx ++ fonPath ++ fst.entries.drop (idx + 1) ++ foffPath).Perm
        ((fst.entries.take idx ++ fst.entries.drop (idx + 1)) ++ (fonPath ++ foffPath)) := by
    have h2 := (List.perm_append_comm (l₁ := fonPath)
      (l₂ := fst.entries.drop (idx + 1))).append_left (fst.entries.take idx)
    simpa only [List.append_assoc] using h2.append_right foffPath
  refine ((hperm_e.map _).symm.pairwise_iff fun {_ _} h => h.symm).mp ?_
  rw [List.map_append, List.pairwise_append]
  have hsplit : fst.entries =
      fst.entries.take idx ++ (fst.entries[idx]'hidx_f :: fst.entries.drop (idx + 1)) := by
    rw [← List.drop_eq_getElem_cons hidx_f, List.take_append_drop]
  have hpw_orig := hrep.entries_disj
  rw [hsplit, List.map_append, List.map_cons,
    List.pairwise_append, List.pairwise_cons] at hpw_orig
  refine ⟨by rw [List.map_append, List.pairwise_append]; exact ⟨hpw_orig.1, hpw_orig.2.1.2,
      fun a ha b hb => hpw_orig.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩,
    ?_, fun a ha b hb => ?_⟩
  · have hmap_eq : ((fonPath ++ foffPath).map fun fe => subIds fst.nodes fe.nodeId) =
        ((fonPath ++ foffPath).map FlatEntry.nodeId).map (subIds fst.nodes) := by
      rw [List.map_map]; rfl
    rw [hmap_eq]
    refine ((hslots_perm.map (subIds fst.nodes)).symm.pairwise_iff fun {_ _} h => h.symm).mp ?_
    simpa only [List.map_map, Function.comp_def] using hdisj_ch
  · obtain ⟨fe_b, hfe_b, rfl⟩ := List.mem_map.mp hb
    obtain ⟨s, hs, hseq⟩ := List.mem_map.mp (hslots_perm.subset (List.mem_map_of_mem hfe_b))
    have hsub_sub : subIds fst.nodes fe_b.nodeId ⊆
        subIds fst.nodes (fst.entries[idx]'hidx_f).nodeId := fun x hx => by
      rw [hsub_idx]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s, List.mem_reverse.mpr hs, hseq ▸ hx⟩)
    have hdisj_a : List.Disjoint a (subIds fst.nodes (fst.entries[idx]'hidx_f).nodeId) :=
      (List.mem_append.mp (List.map_append ▸ ha)).elim
        (fun h => hpw_orig.2.2 a h _ List.mem_cons_self)
        (fun h => (hpw_orig.2.1.1 a h).symm)
    exact fun x hxa hxb => hdisj_a hxa (hsub_sub hxb)

theorem repState_expandStep {D : List (List ℕ)} {st : PhaseState D.length} {fst : FlatPhaseState}
    (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D)))
    {idx : ℕ} (hidx : idx < st.entries.length)
    {head : BlossomSlot (Blossom D.length) D.length}
    {tail : List (BlossomSlot (Blossom D.length) D.length)}
    (hlbl : st.entries[idx].label = .inner)
    (hb_eq : st.entries[idx].blossom = .node 0 head tail) :
    RepState D (st.expandStep idx) (flatExpandStep D.length fst idx) := by
  have hidx_f : idx < fst.entries.length := hrep.entries_len.symm ▸ hidx
  obtain ⟨⟨p, hpar_eq, _, _, _, _, hv_in, _⟩, _⟩ := hv.innerSpec idx hidx hlbl
  rcases p with ⟨u, v⟩
  obtain ⟨ht_idx, hlbl_f, hpar_f⟩ := hrep.entries_rep idx hidx hidx_f
  have hb_val : (Blossom.node 0 head tail).StructValid :=
    hb_eq ▸ hv.entry_structValid (List.getElem_mem hidx)
  obtain ⟨_, hsub_val, _, _, hodd_m⟩ := (Blossom.structValid_node_iff 0 head tail).mp hb_val
  have htail_ev : tail.length % 2 = 0 :=
    Nat.even_iff.mp (Blossom.oddSlotsMatched_iff_getElem.mp hodd_m).1
  rw [hb_eq] at ht_idx hv_in
  cases ht_idx with
  | @node _ _ _ _ fslots hid hnd hlen hfields hchild hdisj_ch =>
    cases hf : fslots with
    | nil => simp [hf] at hlen
    | cons fhead ftail =>
      have hrep_ring : List.Forall₂ (RepSlot fst.nodes D.length) (head :: tail) (fhead :: ftail) :=
        List.forall₂_of_length_eq_of_get (by simpa [hf] using hlen.symm) fun i h₁ h₂ => by
          have h1 := hfields i (by simpa [hf] using h₂) h₁
          have h2 := hchild i (by simpa [hf] using h₂) h₁
          simp only [hf] at h1 h2
          exact ⟨h1.2.1, h1.2.2, h2, hsub_val _ (List.getElem_mem h₁)⟩
      have hrep_tail : List.Forall₂ (RepSlot fst.nodes D.length) tail ftail := by
        cases hrep_ring with | cons _ h => exact h
      have hj_eq : (fhead :: ftail).findIdx
          (fun s => (flatVerts fst.nodes D.length s.child).contains v.val) =
          (head :: tail).findIdx fun s => decide (v ∈ s.sub.verts) :=
        findIdx_flatVerts_eq hrep_ring v
      set j := (head :: tail).findIdx fun s => decide (v ∈ s.sub.verts)
      have hj_lt : j < (head :: tail).length := by
        obtain ⟨bs, hbs, hvb⟩ := Blossom.mem_verts_node_iff.mp hv_in
        exact List.findIdx_lt_length_of_exists ⟨bs, hbs, decide_eq_true hvb⟩
      have hnd_get : fst.nodes.getD (fst.entries[idx]'hidx_f).nodeId defaultFlatNode =
          ⟨false, 0, 0, fhead :: ftail⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid, hnd, hf]; rfl
      set fonPath : List FlatEntry :=
        if j % 2 == 0 then flatExpandWalk true fst.nodes D.length u.val v.val
          ((fhead :: ftail).take (j + 1)).reverse
        else flatExpandWalk false fst.nodes D.length u.val v.val
          ((fhead :: ftail).drop j ++ [fhead])
      set foffPath : List FlatEntry :=
        if j % 2 == 0 then (ftail.drop j).map fun s => ⟨s.child, 2, none⟩
        else (ftail.take (j - 1)).map fun s => ⟨s.child, 2, none⟩
      obtain ⟨hon_rep, hoff_rep, hslots_perm⟩ :=
        flatExpandAt_entries_spec hrep_ring htail_ev u v hj_lt
      have hst_eq : st.expandStep idx =
          { vertexPot := st.vertexPot
            entries := st.entries.take idx ++ PhaseState.expandOnPath head tail u v j ++
              st.entries.drop (idx + 1) ++ PhaseState.expandOffPath tail j
            extMatch := Blossom.oddSlotEdges tail ++ st.extMatch } := by
        simp only [PhaseState.expandStep, List.getElem?_eq_getElem hidx]
        have hfe : st.entries[idx]'hidx = ⟨.node 0 head tail, .inner, some (u, v)⟩ := by
          cases h : st.entries[idx]'hidx with
          | mk b l pe => rw [h] at hb_eq hlbl hpar_eq; simp_all
        rw [hfe]
        rfl
      have hfst_eq : flatExpandStep D.length fst idx =
          { nodes := fst.nodes
            vertexPot := fst.vertexPot
            entries := fst.entries.take idx ++ fonPath ++ fst.entries.drop (idx + 1) ++ foffPath
            extMatch := flatOddSlotEdges ftail ++ fst.extMatch } := by
        simp only [flatExpandStep, List.getElem?_eq_getElem hidx_f, Option.elim_some, hnd_get,
          hlbl_f, hlbl, encodeLabel, beq_self_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte,
          hpar_f, hpar_eq, Option.map_some, List.isEmpty_cons, Bool.false_eq_true,
          List.headD_cons, List.tail_cons, hj_eq, flatExpandAt, fonPath, foffPath]
      rw [hst_eq, hfst_eq]
      have hall_rep : List.Forall₂ (RepEntry fst.nodes D.length)
          (st.entries.take idx ++ PhaseState.expandOnPath head tail u v j ++
            st.entries.drop (idx + 1) ++ PhaseState.expandOffPath tail j)
          (fst.entries.take idx ++ fonPath ++ fst.entries.drop (idx + 1) ++ foffPath) := by
        have hbase_f2 : List.Forall₂ (RepEntry fst.nodes D.length) st.entries fst.entries :=
          List.forall₂_of_length_eq_of_get hrep.entries_len.symm hrep.entries_rep
        exact List.rel_append (List.rel_append
          (List.rel_append (List.forall₂_take idx hbase_f2) hon_rep)
          (List.forall₂_drop (idx + 1) hbase_f2)) hoff_rep
      have hext_eq : flatOddSlotEdges ftail ++ fst.extMatch =
          (Blossom.oddSlotEdges tail ++ st.extMatch).map fun e => (e.1.val, e.2.val) := by
        rw [List.map_append, ← hrep.extMatch_eq]
        congr 1
        refine TreeNode.flatOddSlotEdges_eq hrep_tail.length_eq.symm fun _ h₁ h₂ =>
          let hr := hrep_tail.get h₂ h₁; ⟨hr.1, hr.2.1⟩
      have hdisj_new := hrep.expand_entries_disj hidx_f
        (hf ▸ TreeNode.subIds_eq_of_node hid hnd hlen hfields) (hf ▸ hdisj_ch) hslots_perm
      exact ⟨hrep.vertexPot_len, hrep.vertexPot_eq, hall_rep.length_eq.symm,
        fun _ h₁ h₂ => hall_rep.get h₁ h₂, hdisj_new, hext_eq, hrep.nodes_bounds⟩

/-! ### Blossom contraction simulation (`repState_contractStep`) -/

private theorem flatBuildForwardSlots_cons_cons (entries : List FlatEntry) (u v curr next : ℕ)
    (rest : List ℕ) :
    flatBuildForwardSlots entries u v (curr :: next :: rest) =
      let fe := entries.getD curr defaultFlatEntry
      let edge := flatEntryParentEdge entries next u v
      ⟨fe.nodeId, edge.1, edge.2⟩ :: flatBuildForwardSlots entries u v (next :: rest) := by
  simp only [flatBuildForwardSlots, List.length_cons, List.range_succ_eq_map, List.map_cons,
    List.map_map, Function.comp_def, Nat.zero_lt_succ, ↓reduceIte, List.getD_cons_zero,
    List.getD_cons_succ, Nat.add_lt_add_iff_right]
  congr 1
  congr 1
  · simp
  · refine List.map_congr_left fun t _ => by simp

private theorem flatBuildForwardSlots_rep {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D)))
    (u v : Fin D.length) :
    ∀ (curr : ℕ) (rem : List ℕ), (∀ k ∈ curr :: rem, k < st.entries.length) →
      List.Forall₂ (RepSlot fst.nodes D.length)
        (PhaseState.buildForwardSlots st.entries ⟨u, v⟩ curr rem)
        (flatBuildForwardSlots fst.entries u.val v.val (curr :: rem))
  | curr, [], hlt => by
    have hc₁ : curr < st.entries.length := hlt curr List.mem_cons_self
    have hc₂ : curr < fst.entries.length := hrep.entries_len.symm ▸ hc₁
    have hre := hrep.entries_rep curr hc₁ hc₂
    simp only [PhaseState.buildForwardSlots, List.getElem?_eq_getElem hc₁, flatBuildForwardSlots,
      List.length_singleton, List.range_one, List.map_singleton, Nat.lt_irrefl, ↓reduceIte,
      List.getD_cons_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₂, Option.getD_some]
    exact .cons ⟨rfl, rfl, hre.1, hv.entry_structValid (List.getElem_mem hc₁)⟩ .nil
  | curr, next :: rest, hlt => by
    have hc₁ : curr < st.entries.length := hlt curr List.mem_cons_self
    have hc₂ : curr < fst.entries.length := hrep.entries_len.symm ▸ hc₁
    have hn₁ : next < st.entries.length := hlt next (List.mem_cons_of_mem _ List.mem_cons_self)
    have hn₂ : next < fst.entries.length := hrep.entries_len.symm ▸ hn₁
    have hre_c := hrep.entries_rep curr hc₁ hc₂
    have hre_n := hrep.entries_rep next hn₁ hn₂
    rw [PhaseState.buildForwardSlots, flatBuildForwardSlots_cons_cons]
    simp only [List.getElem?_eq_getElem hc₁, List.getElem?_eq_getElem hn₁,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₂, Option.getD_some,
      flatEntryParentEdge, List.getElem?_eq_getElem hn₂]
    refine .cons ?_ (flatBuildForwardSlots_rep hrep hv u v next rest
      fun k hk => hlt k (List.mem_cons_of_mem _ hk))
    have hpar := hre_n.2.2
    cases hp : (st.entries[next]'hn₁).parentEdge with
    | none =>
      rw [hp] at hpar
      simp only [hpar, Option.map_none, Option.getD_none]
      exact ⟨rfl, rfl, hre_c.1, hv.entry_structValid (List.getElem_mem hc₁)⟩
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hp] at hpar
      simp only [hpar, Option.map_some, Option.getD_some]
      exact ⟨rfl, rfl, hre_c.1, hv.entry_structValid (List.getElem_mem hc₁)⟩

private theorem flatBuildBackwardSlots_rep {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D)))
    (u v : Fin D.length) :
    ∀ (l : List ℕ), (∀ k ∈ l, k < st.entries.length) →
      List.Forall₂ (RepSlot fst.nodes D.length)
        (PhaseState.buildBackwardSlots st.entries ⟨u, v⟩ l)
        (flatBuildBackwardSlots fst.entries u.val v.val l)
  | [], _ => .nil
  | curr :: rest, hlt => by
    have hc₁ : curr < st.entries.length := hlt curr List.mem_cons_self
    have hc₂ : curr < fst.entries.length := hrep.entries_len.symm ▸ hc₁
    have hre_c := hrep.entries_rep curr hc₁ hc₂
    simp only [PhaseState.buildBackwardSlots, List.getElem?_eq_getElem hc₁,
      flatBuildBackwardSlots, List.map_cons, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hc₂, Option.getD_some]
    refine .cons ?_ (flatBuildBackwardSlots_rep hrep hv u v rest
      fun k hk => hlt k (List.mem_cons_of_mem _ hk))
    have hpar := hre_c.2.2
    cases hp : (st.entries[curr]'hc₁).parentEdge with
    | none =>
      rw [hp] at hpar
      simp only [hpar, Option.map_none, Option.elim_none]
      exact ⟨rfl, rfl, hre_c.1, hv.entry_structValid (List.getElem_mem hc₁)⟩
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hp] at hpar
      simp only [hpar, Option.map_some, Option.elim_some]
      exact ⟨rfl, rfl, hre_c.1, hv.entry_structValid (List.getElem_mem hc₁)⟩

private theorem flatBuildForwardSlots_map_child (entries : List FlatEntry) (u v : ℕ) (l : List ℕ) :
    (flatBuildForwardSlots entries u v l).map FlatSlot.child =
      l.map fun k => (entries.getD k defaultFlatEntry).nodeId := by
  apply List.ext_getElem (by simp [flatBuildForwardSlots])
  intro t ht _
  simp only [flatBuildForwardSlots, List.length_map, List.length_range] at ht
  simp only [flatBuildForwardSlots, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]

private theorem flatBuildBackwardSlots_map_child (entries : List FlatEntry) (u v : ℕ)
    (l : List ℕ) :
    (flatBuildBackwardSlots entries u v l).map FlatSlot.child =
      l.map fun k => (entries.getD k defaultFlatEntry).nodeId := by
  simp [flatBuildBackwardSlots, List.map_map, Function.comp_def]

private theorem length_entries_le_n {n : ℕ} {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) : st.entries.length ≤ n := by
  have hsum := hv.sum_verts_card_eq
  have h1 : st.entries.length ≤ (st.entries.map fun fe => fe.blossom.verts.card).sum := by
    have : ∀ l : List (ForestEntry n), l.length ≤ (l.map fun fe => fe.blossom.verts.card).sum := by
      intro l
      induction l with
      | nil => simp
      | cons fe l ih =>
        have hpos : 0 < fe.blossom.verts.card :=
          Finset.card_pos.mpr ⟨fe.blossom.base, Blossom.base_mem_verts _⟩
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    exact this st.entries
  omega

/-- Entry-level correspondence for contracting index `lca` and dropping `dropSet` in `entries`. -/
theorem contract_entries_forall₂ {nodes : List FlatNode} {n newId lca : ℕ}
    {dropSet : List ℕ} {bNew : Blossom n}
    (ht_new : TreeNode nodes n newId bNew)
    (l₁ : List (ForestEntry n)) (l₂ : List FlatEntry) (k : ℕ)
    (hrep_l : List.Forall₂ (RepEntry nodes n) l₁ l₂) :
    List.Forall₂ (RepEntry nodes n)
      ((l₁.zipIdx k).filterMap fun p =>
        if p.2 = lca then some ⟨bNew, .outer, p.1.parentEdge⟩
        else if p.2 ∈ dropSet then none
        else some p.1)
      ((l₂.zipIdx k).flatMap fun p =>
        if p.2 == lca then [⟨newId, 0, p.1.parentEdge⟩]
        else if dropSet.contains p.2 then []
        else [p.1]) := by
  induction hrep_l generalizing k with
  | nil => exact .nil
  | cons hr _ ih =>
    simp only [List.zipIdx_cons, List.filterMap_cons, List.flatMap_cons]
    by_cases hl : k = lca
    · subst hl
      simp only [↓reduceIte, beq_self_eq_true, List.singleton_append]
      exact .cons ⟨ht_new, rfl, hr.2.2⟩ (ih (k + 1))
    · have hbl : (k == lca) = false := beq_false_of_ne hl
      simp only [hl, hbl, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : k ∈ dropSet
      · have hcd : dropSet.contains k = true := List.contains_iff_mem.mpr hd
        simp only [hd, hcd, ↓reduceIte, List.nil_append]
        exact ih (k + 1)
      · have hcd : dropSet.contains k = false := by
          cases h : dropSet.contains k
          · rfl
          · exact absurd (List.contains_iff_mem.mp h) hd
        simp only [hd, hcd, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
        exact .cons hr (ih (k + 1))

/-- Pairwise `subIds` disjointness of the contracted flat entries list after appending a new
blossom node at `fst.nodes.length` wrapping `fslots`. -/
theorem RepState.contract_entries_disj {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst)
    {lca : ℕ} {rem₁ rem₂ : List ℕ} {fslots : List FlatSlot}
    (hcycle_lt : ∀ k ∈ lca :: rem₁ ++ rem₂.reverse, k < fst.entries.length)
    (hfslots_child : fslots.map FlatSlot.child =
      (lca :: rem₁ ++ rem₂.reverse).map fun k => (fst.entries.getD k defaultFlatEntry).nodeId)
    {head : BlossomSlot (Blossom D.length) D.length}
    {tail : List (BlossomSlot (Blossom D.length) D.length)}
    (hlen : fslots.length = (head :: tail).length)
    (hslot_fld : ∀ (i : ℕ) (h₁ : i < fslots.length) (h₂ : i < (head :: tail).length),
      (fslots[i]'h₁).child < fst.nodes.length ∧
      (fslots[i]'h₁).exitVert = ((head :: tail)[i]'h₂).edge.exitVert.val ∧
      (fslots[i]'h₁).nextEntry = ((head :: tail)[i]'h₂).edge.nextEntry.val) :
    let newId := fst.nodes.length
    let nodes' := fst.nodes ++ [⟨false, 0, 0, fslots⟩]
    let dropSet := rem₁ ++ rem₂
    let f : FlatEntry × ℕ → List FlatEntry := fun p =>
      if p.2 == lca then [⟨newId, 0, p.1.parentEdge⟩]
      else if dropSet.contains p.2 then []
      else [p.1]
    ((fst.entries.zipIdx.flatMap f).map fun fe => subIds nodes' fe.nodeId).Pairwise
      List.Disjoint := by
  intro newId nodes' dropSet f
  have hsub_new := TreeNode.subIds_eq_of_node (nodes := nodes') (id := newId) (w := 0)
    (head := head) (tail := tail) (by simp [nodes', newId]) (by simp [nodes', newId]) hlen hslot_fld
  have hnew_vs_kept : ∀ (k : ℕ) (hk : k < fst.entries.length), k ≠ lca → k ∉ dropSet →
      List.Disjoint (subIds nodes' newId) (subIds nodes' (fst.entries[k]'hk).nodeId) := by
    intro k hk hne_l hk_nd x hx1 hx2
    have htk := (hrep.entries_rep k (hrep.entries_len ▸ hk) hk).1
    rw [htk.append.2] at hx2
    rcases List.mem_cons.mp (hsub_new ▸ hx1) with rfl | hx1
    · have := htk.mem_subIds_le newId hx2
      omega
    · obtain ⟨s, hs, hxs⟩ := List.mem_flatMap.mp hx1
      obtain ⟨m, hm, hmeq⟩ := List.mem_map.mp
        (hfslots_child ▸ List.mem_map_of_mem (List.mem_reverse.mp hs))
      have hm_lt := hcycle_lt m hm
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt,
        Option.getD_some] at hmeq
      rw [← hmeq, (hrep.entries_rep m (hrep.entries_len ▸ hm_lt) hm_lt).1.append.2] at hxs
      have hmk : m ≠ k := fun h => (List.mem_append.mp (h ▸ hm)).elim
        (fun h1 => (List.mem_cons.mp h1).elim hne_l (fun h => hk_nd (List.mem_append_left _ h)))
        (fun h2 => hk_nd (List.mem_append_right _ (List.mem_reverse.mp h2)))
      exact hrep.entries_disj_of_ne hm_lt hk hmk hxs hx2
  have hf_cases : ∀ p fe, fe ∈ f p →
      (p.2 = lca ∧ fe.nodeId = newId) ∨ (p.2 ≠ lca ∧ p.2 ∉ dropSet ∧ fe = p.1) := by
    intro p fe hfe
    dsimp only [f] at hfe
    split_ifs at hfe with hl hc
    · exact Or.inl ⟨beq_iff_eq.mp hl, by simp [List.mem_singleton.mp hfe]⟩
    · cases hfe
    · exact Or.inr ⟨fun h => hl (beq_iff_eq.mpr h), fun h => hc (List.contains_iff_mem.mpr h),
        List.mem_singleton.mp hfe⟩
  rw [List.pairwise_map, List.pairwise_flatMap]
  refine ⟨fun p _ => by dsimp only [f]; split_ifs <;> simp, ?_⟩
  refine (List.pairwise_map.mp
    (List.zipIdx_map_snd (l := fst.entries) 0 ▸ List.pairwise_lt_range')).imp_of_mem
      fun {p₁ p₂} hp₁ hp₂ hlt fe₁ hfe₁ fe₂ hfe₂ => ?_
  obtain ⟨h1_lt, hp1_eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp₁)
  obtain ⟨h2_lt, hp2_eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp₂)
  rcases hf_cases p₁ fe₁ hfe₁ with ⟨hl1, hid1⟩ | ⟨hne1, hnd1, rfl⟩
  · rcases hf_cases p₂ fe₂ hfe₂ with ⟨hl2, _⟩ | ⟨hne2, hnd2, rfl⟩
    · omega
    · exact hid1 ▸ hp2_eq ▸ hnew_vs_kept p₂.2 h2_lt hne2 hnd2
  · rcases hf_cases p₂ fe₂ hfe₂ with ⟨_, hid2⟩ | ⟨_, _, rfl⟩
    · exact hid2 ▸ hp1_eq ▸ (hnew_vs_kept p₁.2 h1_lt hne1 hnd1).symm
    · rw [← hp1_eq, ← hp2_eq,
        (hrep.entries_rep p₁.2 (hrep.entries_len ▸ h1_lt) h1_lt).1.append.2,
        (hrep.entries_rep p₂.2 (hrep.entries_len ▸ h2_lt) h2_lt).1.append.2]
      exact hrep.entries_disj_of_ne h1_lt h2_lt (Nat.ne_of_lt hlt)

/-- Appending a contracted zero-weight blossom node wrapping `fslots` to `fst.nodes` yields a valid
`TreeNode` at `fst.nodes.length` and preserves all flat arena bounds. -/
theorem RepState.contract_node_spec {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D)))
    {cycle : List ℕ} (hcycle_lt : ∀ k ∈ cycle, k < fst.entries.length) (hcycle_nd : cycle.Nodup)
    {head : BlossomSlot (Blossom D.length) D.length}
    {tail : List (BlossomSlot (Blossom D.length) D.length)} {fslots : List FlatSlot}
    (hrep_slots : List.Forall₂ (RepSlot fst.nodes D.length) (head :: tail) fslots)
    (hfslots_child : fslots.map FlatSlot.child =
      cycle.map fun k => (fst.entries.getD k defaultFlatEntry).nodeId) :
    let newId := fst.nodes.length
    let nodes' := fst.nodes ++ [⟨false, 0, 0, fslots⟩]
    TreeNode nodes' D.length newId (.node 0 head tail) ∧
    (∀ (i : ℕ) (h₁ : i < fslots.length) (h₂ : i < (head :: tail).length),
      (fslots[i]'h₁).child < newId ∧
      (fslots[i]'h₁).exitVert = ((head :: tail)[i]'h₂).edge.exitVert.val ∧
      (fslots[i]'h₁).nextEntry = ((head :: tail)[i]'h₂).edge.nextEntry.val) ∧
    (∀ nd ∈ nodes', nd.vert ≤ D.length ∧
      nd.weight ≤ 2 * Turing.MultiTapeTM.listMax (Turing.MultiTapeTM.listMax id) D ∧
      nd.slots.length ≤ D.length ∧
      ∀ s ∈ nd.slots,
        s.child < nodes'.length ∧ s.exitVert < D.length ∧ s.nextEntry < D.length) := by
  intro newId nodes'
  have hdisj_ch : (fslots.map fun s => subIds nodes' s.child).Pairwise List.Disjoint := by
    have hmap_eq : (fslots.map fun s => subIds nodes' s.child) =
        cycle.map fun k => subIds fst.nodes (fst.entries.getD k defaultFlatEntry).nodeId := by
      rw [show (fslots.map fun s => subIds nodes' s.child) =
          (fslots.map FlatSlot.child).map (subIds nodes') by simp [List.map_map, Function.comp_def],
        hfslots_child, List.map_map]
      refine List.map_congr_left fun k hk => ?_
      have hk₂ := hcycle_lt k hk
      simpa only [Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂,
        Option.getD_some] using (hrep.entries_rep k (hrep.entries_len ▸ hk₂) hk₂).1.append.2
    rw [hmap_eq, List.pairwise_map]
    refine hcycle_nd.imp_of_mem fun {a b} ha hb hne_ab => by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hcycle_lt a ha),
        List.getElem?_eq_getElem (hcycle_lt b hb), Option.getD_some] using
        hrep.entries_disj_of_ne (hcycle_lt a ha) (hcycle_lt b hb) hne_ab
  have hslot_fld : ∀ (i : ℕ) (h₁ : i < fslots.length) (h₂ : i < (head :: tail).length),
      (fslots[i]'h₁).child < newId ∧
      (fslots[i]'h₁).exitVert = ((head :: tail)[i]'h₂).edge.exitVert.val ∧
      (fslots[i]'h₁).nextEntry = ((head :: tail)[i]'h₂).edge.nextEntry.val := fun i h₁ h₂ =>
    let hr := hrep_slots.get h₂ h₁
    ⟨hr.2.2.1.id_lt, hr.1, hr.2.1⟩
  refine ⟨TreeNode.node (by simp [nodes', newId]) (by simp [nodes', newId])
      hrep_slots.length_eq.symm hslot_fld
      (fun _ h₁ h₂ => (hrep_slots.get h₂ h₁).2.2.1.append.1) hdisj_ch, hslot_fld, ?_⟩
  intro nd hnd
  rcases List.mem_append.mp hnd with hnd | hnd
  · obtain ⟨hv1, hv2, hv3, hv4⟩ := hrep.nodes_bounds nd hnd
    exact ⟨hv1, hv2, hv3, fun s hs =>
      let ⟨hc, he, hn⟩ := hv4 s hs
      ⟨List.length_append ▸ Nat.lt_succ_of_lt hc, he, hn⟩⟩
  · rw [List.mem_singleton.mp hnd]
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_, fun s hs => ?_⟩
    · have hlen_f : fslots.length = cycle.length := by
        simpa only [List.length_map] using congrArg List.length hfslots_child
      exact hlen_f.le.trans ((List.length_le_of_nodup_lt hcycle_nd
        (fun k hk => hrep.entries_len ▸ hcycle_lt k hk)).trans (length_entries_le_n hv))
    · change s ∈ fslots at hs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      have hr := hrep_slots.get (hrep_slots.length_eq ▸ hk) hk
      exact ⟨List.length_append ▸ Nat.lt_succ_of_lt hr.2.2.1.id_lt,
        hr.1 ▸ ((head :: tail)[k]'(hrep_slots.length_eq ▸ hk)).edge.exitVert.isLt,
        hr.2.1 ▸ ((head :: tail)[k]'(hrep_slots.length_eq ▸ hk)).edge.nextEntry.isLt⟩

theorem repState_contractStep {D : List (List ℕ)} {st : PhaseState D.length} {fst : FlatPhaseState}
    (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D)))
    {i₁ i₂ : ℕ} (h₁ : i₁ < st.entries.length) (h₂ : i₂ < st.entries.length)
    (ho₁ : st.entries[i₁].label = .outer) (ho₂ : st.entries[i₂].label = .outer) (hne : i₁ ≠ i₂)
    (hsame : (PhaseState.rootPath st.entries i₁).head? =
      (PhaseState.rootPath st.entries i₂).head?)
    (u v : Fin D.length) :
    RepState D (st.contractStep i₁ i₂ u v) (flatContractStep D.length fst i₁ i₂ u.val v.val) ∧
    (flatContractStep D.length fst i₁ i₂ u.val v.val).nodes.length ≤ fst.nodes.length + 1 := by
  obtain ⟨hs₁, _, _⟩ := PhaseState.rootPath_outer_spec hv h₁ ho₁
  obtain ⟨hs₂, _, _⟩ := PhaseState.rootPath_outer_spec hv h₂ ho₂
  rcases hsp : Cslib.ForMathlib.List.splitCommonPrefix (PhaseState.rootPath st.entries i₁)
      (PhaseState.rootPath st.entries i₂) with ⟨common, rem₁, rem₂⟩
  obtain ⟨heq₁, heq₂, _⟩ := by
    simpa only [hsp] using Cslib.ForMathlib.List.splitCommonPrefix_spec
      (PhaseState.rootPath st.entries i₁) (PhaseState.rootPath st.entries i₂)
  obtain ⟨hne_c, _, _, _, _, hdisj_r, hgt1, hgt2⟩ := by
    simpa only [hsp] using PhaseState.lca_spec hv h₁ h₂ ho₁ ho₂ hne hsame
  set lca := common[common.length - 1]'(by have := List.length_pos_of_ne_nil hne_c; omega)
  have hlca_last : common.getLast? = some lca :=
    (List.getLast?_eq_some_getLast hne_c).trans (congrArg some (List.getLast_eq_getElem hne_c))
  have hlca_mem_c : lca ∈ common := List.getElem_mem _
  have hlt_c1 : ∀ k ∈ lca :: rem₁, k < st.entries.length := fun k hk =>
    (List.mem_cons.mp hk).elim (· ▸ hs₁.lt_len lca (heq₁ ▸ List.mem_append_left _ hlca_mem_c))
      (fun h => hs₁.lt_len k (heq₁ ▸ List.mem_append_right _ h))
  have hlt_r2 : ∀ k ∈ rem₂.reverse, k < st.entries.length := fun k hk =>
    hs₂.lt_len k (heq₂ ▸ List.mem_append_right _ (List.mem_reverse.mp hk))
  have hcycle_lt : ∀ k ∈ lca :: rem₁ ++ rem₂.reverse, k < fst.entries.length := fun k hk =>
    hrep.entries_len.symm ▸ (List.mem_append.mp hk).elim (hlt_c1 k) (hlt_r2 k)
  have hcycle_nd : (lca :: rem₁ ++ rem₂.reverse).Nodup := by
    rw [List.cons_append, List.nodup_cons, List.mem_append, List.nodup_append]
    exact ⟨fun h => h.elim (fun h => Nat.lt_irrefl lca (hgt1 lca h lca hlca_mem_c))
        (fun h => Nat.lt_irrefl lca (hgt2 lca (List.mem_reverse.mp h) lca hlca_mem_c)),
      (List.pairwise_append.mp (heq₁.symm ▸ hs₁.increasing)).2.1.imp Nat.ne_of_lt,
      List.nodup_reverse.mpr
        ((List.pairwise_append.mp (heq₂.symm ▸ hs₂.increasing)).2.1.imp Nat.ne_of_lt),
      fun a ha b hb hab => hdisj_r ha (hab ▸ List.mem_reverse.mp hb)⟩
  set slots := PhaseState.buildForwardSlots st.entries ⟨u, v⟩ lca rem₁ ++
    PhaseState.buildBackwardSlots st.entries ⟨u, v⟩ rem₂.reverse
  set fslots := flatBuildForwardSlots fst.entries u.val v.val (lca :: rem₁) ++
    flatBuildBackwardSlots fst.entries u.val v.val rem₂.reverse
  have hrep_slots : List.Forall₂ (RepSlot fst.nodes D.length) slots fslots :=
    List.rel_append (flatBuildForwardSlots_rep hrep hv u v lca rem₁ hlt_c1)
      (flatBuildBackwardSlots_rep hrep hv u v rem₂.reverse hlt_r2)
  have hfslots_child : fslots.map FlatSlot.child =
      (lca :: rem₁ ++ rem₂.reverse).map fun k => (fst.entries.getD k defaultFlatEntry).nodeId := by
    rw [List.map_append, flatBuildForwardSlots_map_child, flatBuildBackwardSlots_map_child,
      ← List.map_append, List.cons_append]
  obtain ⟨head, tail, hslots_eq⟩ := List.exists_cons_of_ne_nil (l := slots) fun h => by
    have := hrep_slots.length_eq
    simp [h, fslots, flatBuildForwardSlots] at this
    omega
  obtain ⟨fhead, ftail, _, hrep_tail, hfslots_eq⟩ :=
    List.forall₂_cons_left_iff.mp (hslots_eq ▸ hrep_slots)
  set newId := fst.nodes.length
  set nodes' := fst.nodes ++ [⟨false, 0, 0, fslots⟩]
  set dropSet := rem₁ ++ rem₂
  set f : FlatEntry × ℕ → List FlatEntry := fun p =>
    if p.2 == lca then [⟨newId, 0, p.1.parentEdge⟩]
    else if dropSet.contains p.2 then []
    else [p.1]
  have hst_eq : st.contractStep i₁ i₂ u v =
      { vertexPot := st.vertexPot
        entries := st.entries.zipIdx.filterMap fun p =>
          if p.2 = lca then some ⟨.node 0 head tail, .outer, p.1.parentEdge⟩
          else if p.2 ∈ dropSet then none
          else some p.1
        extMatch := removeMatchingEdges st.extMatch (Blossom.oddSlotEdges tail) } := by
    unfold PhaseState.contractStep
    simp only [hsp, hlca_last]
    rw [show PhaseState.buildForwardSlots st.entries { exitVert := u, nextEntry := v } lca rem₁ ++
        PhaseState.buildBackwardSlots st.entries { exitVert := u, nextEntry := v } rem₂.reverse =
        slots from rfl, hslots_eq]
  have hfst_eq : flatContractStep D.length fst i₁ i₂ u.val v.val =
      { nodes := nodes'
        vertexPot := fst.vertexPot
        entries := fst.entries.zipIdx.flatMap f
        extMatch := removeMatchingEdges fst.extMatch (flatOddSlotEdges ftail) } := by
    simp only [flatContractStep, flatRootPath_eq hrep hv h₁ (by simp [ho₁]),
      flatRootPath_eq hrep hv h₂ (by simp [ho₂]), hsp,
      List.isEmpty_iff.not.mpr hne_c, Bool.false_eq_true, ↓reduceIte,
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show common.length - 1 < common.length by omega),
      Option.getD_some, flatContractAt]
    rw [show flatBuildForwardSlots fst.entries u.val v.val (lca :: rem₁) ++
        flatBuildBackwardSlots fst.entries u.val v.val rem₂.reverse = fslots from rfl]
    simp only [hfslots_eq, List.tail_cons, nodes', newId, dropSet, f, lca]
  rw [hst_eq, hfst_eq]
  refine ⟨?_, by simp [nodes', newId]⟩
  obtain ⟨ht_new, hslot_fld, hnodes_bounds'⟩ := hrep.contract_node_spec hv hcycle_lt hcycle_nd
    (hslots_eq ▸ hrep_slots) hfslots_child
  have hall_rep := contract_entries_forall₂ (lca := lca) (dropSet := dropSet) ht_new
    st.entries fst.entries 0
    (List.forall₂_of_length_eq_of_get hrep.entries_len.symm fun i h₁ h₂ =>
      let ⟨ht, hl, hp⟩ := hrep.entries_rep i h₁ h₂
      ⟨ht.append.1, hl, hp⟩)
  refine ⟨hrep.vertexPot_len, hrep.vertexPot_eq, hall_rep.length_eq.symm,
    fun _ h₁ h₂ => hall_rep.get h₁ h₂,
    hrep.contract_entries_disj hcycle_lt hfslots_child (hslots_eq ▸ hrep_slots).length_eq.symm
      hslot_fld, ?_, hnodes_bounds'⟩
  rw [hrep.extMatch_eq, TreeNode.flatOddSlotEdges_eq hrep_tail.length_eq.symm fun _ h₁ h₂ =>
    let hr := hrep_tail.get h₂ h₁; ⟨hr.1, hr.2.1⟩]
  exact removeMatchingEdges_map_val st.extMatch (Blossom.oddSlotEdges tail)

end Cslib.Complexity.Matching
