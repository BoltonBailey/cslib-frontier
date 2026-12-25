/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Matching.BlossomSim
import CslibFrontier.Computability.Complexity.Problems.Matching.BlossomSimSteps
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.Range

/-!
# In-Place Rerooting, Path Augmentation, and Full Phase-Step Simulation

This module proves `flatReroot_spec` (in-place flat blossom rerooting simulates `Blossom.reroot`
while preserving `nodes.length`, `nodes_bounds`, and all nodes outside `subIds`),
`repState_augmentStep` (`flatAugmentStep` simulates `PhaseState.augmentStep`), and
`repState_phaseStep` (`flatPhaseStep` simulates `PhaseState.phaseStep` with at most one new arena
node per step).

## Main results

* `Cslib.Complexity.Matching.flatReroot_spec`: in-place `flatReroot` simulates `Blossom.reroot`.
* `Cslib.Complexity.Matching.repState_augmentStep`: `flatAugmentStep` simulates
  `PhaseState.augmentStep`.
* `Cslib.Complexity.Matching.repState_phaseStep`: `flatPhaseStep` simulates
  `PhaseState.phaseStep` with `fres.1.nodes.length ≤ fst.nodes.length + 1`.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Complexity.Matching

open Cslib.Algorithms.Lean.Matching Cslib.Algorithms.Lean.VertexCover Cslib.Complexity.TSP

/-! ### In-place blossom rerooting simulation (`flatReroot_spec`) -/

/-- `flatReverseRing` preserves slot-wise representation `RepSlot`. -/
private theorem flatReverseRing_rep {nodes : List FlatNode} {n : ℕ}
    {ring : List (BlossomSlot (Blossom n) n)} {fring : List FlatSlot}
    (hrep : List.Forall₂ (RepSlot nodes n) ring fring) :
    List.Forall₂ (RepSlot nodes n) (Blossom.reverseRing ring) (flatReverseRing fring) := by
  have hlen : ring.length = fring.length := hrep.length_eq
  by_cases h0 : ring.length = 0
  · obtain rfl : ring = [] := List.eq_nil_of_length_eq_zero h0
    obtain rfl : fring = [] := List.eq_nil_of_length_eq_zero (hlen ▸ h0)
    simp [Blossom.reverseRing, flatReverseRing]
  · have hpos : 0 < ring.length := Nat.pos_of_ne_zero h0
    have hbe : (fring.length == 0) = false := beq_false_of_ne (hlen ▸ h0)
    have hlen_rev : (Blossom.reverseRing ring).length = (flatReverseRing fring).length := by
      rw [Blossom.length_reverseRing, flatReverseRing, ite_eq_right (fun h => by simp [hbe] at h),
        List.length_map, List.length_range, hlen]
    refine List.forall₂_of_length_eq_of_get hlen_rev fun i h₁ h₂ => ?_
    have hi : i < ring.length := Blossom.length_reverseRing ring ▸ h₁
    have h1 : (ring.length - i) % ring.length < ring.length := Nat.mod_lt _ hpos
    have h2 : (ring.length - i - 1) % ring.length < ring.length := Nat.mod_lt _ hpos
    have hro := hrep.get h1 (hlen ▸ h1)
    have hrp := hrep.get h2 (hlen ▸ h2)
    have hf_eq : flatReverseRing fring = (List.range fring.length).map fun idx =>
        let orig := fring.getD ((fring.length - idx) % fring.length) defaultFlatSlot
        let prev := fring.getD ((fring.length - idx - 1) % fring.length) defaultFlatSlot
        ⟨orig.child, prev.nextEntry, prev.exitVert⟩ := by
      rw [flatReverseRing, ite_eq_right (fun h => by simp [hbe] at h)]
    simp only [List.get_eq_getElem]
    rw [Blossom.getElem_reverseRing i h₁]
    simp only [hf_eq, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, hlen.symm]
    rw [List.getElem?_eq_getElem (hlen ▸ h1), List.getElem?_eq_getElem (hlen ▸ h2),
      Option.getD_some, Option.getD_some]
    exact ⟨hrp.nextEntry_eq, hrp.exitVert_eq, hro.treeNode, hro.structValid⟩

/-- `flatReverseRing` permutes the child node IDs of a flat slot ring. -/
private theorem flatReverseRing_map_child_perm (fring : List FlatSlot) :
    ((flatReverseRing fring).map FlatSlot.child).Perm (fring.map FlatSlot.child) := by
  cases fring with
  | nil => simp [flatReverseRing]
  | cons hd tl =>
    set L := tl.length + 1
    have h1 : (flatReverseRing (hd :: tl)).map FlatSlot.child =
        ((List.range L).map fun i => (L - i) % L).map
          fun j => ((hd :: tl).getD j defaultFlatSlot).child := by
      simp [flatReverseRing, L, List.map_map, Function.comp_def]
    have h2 : ((List.range L).map fun j => ((hd :: tl).getD j defaultFlatSlot).child) =
        (hd :: tl).map FlatSlot.child := by
      apply List.ext_getElem (by simp [L])
      intro i hi _
      have hiL : i < (hd :: tl).length := by simpa [L] using hi
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hiL, Option.getD_some]
    rw [h1, ← h2]
    exact (Cslib.ForMathlib.List.perm_map_sub_mod_range L).map _

/-- Worklist item for simulating `flatRerootStep`: arena node ID, target vertex, and inductive
blossom tree at that node. -/
private structure RerootTask (n : ℕ) where
  /-- Flat arena node index to reroot. -/
  nodeId : ℕ
  /-- Target vertex within `blossom`. -/
  target : Fin n
  /-- Inductive blossom represented at `nodeId`. -/
  blossom : Blossom n

private def rerootPairTasks {n : ℕ} :
    List (BlossomSlot (Blossom n) n) → List FlatSlot → List (RerootTask n)
  | b₁ :: b₂ :: brest, f₁ :: f₂ :: frest =>
      ⟨f₁.child, b₁.edge.exitVert, b₁.sub⟩ ::
      ⟨f₂.child, b₁.edge.nextEntry, b₂.sub⟩ ::
      rerootPairTasks brest frest
  | _, _ => []

private theorem rerootPairTasks_map_pair {nodes : List FlatNode} {n : ℕ} :
    ∀ (bp : List (BlossomSlot (Blossom n) n)) (fp : List FlatSlot),
      bp.length % 2 = 0 → List.Forall₂ (RepSlot nodes n) bp fp →
      (rerootPairTasks bp fp).map (fun t => (t.nodeId, t.target.val)) = flatRerootEvenTasks fp
  | [], [], _, _ => rfl
  | [_], _, hev, _ => by simp at hev
  | _, [_], hev, h => by have := h.length_eq; simp at this; omega
  | b₁ :: b₂ :: brest, f₁ :: f₂ :: frest, hev, h => by
    cases h with | cons hr1 h =>
    cases h with | cons _ hrest =>
    have ih := rerootPairTasks_map_pair brest frest (by simp at hev; omega) hrest
    have hflat_step : flatRerootEvenTasks (f₁ :: f₂ :: frest) =
        (f₁.child, f₁.exitVert) :: (f₂.child, f₁.nextEntry) :: flatRerootEvenTasks frest := by
      simp only [flatRerootEvenTasks, List.length_cons]
      rw [show (frest.length + 1 + 1) / 2 = frest.length / 2 + 1 by omega,
        List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [Nat.mul_zero, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,
        List.nil_append, List.cons.injEq, true_and]
      refine List.flatMap_congr fun k _ => ?_
      simp [show 2 * (k + 1) = 2 * k + 2 by omega]
    rw [rerootPairTasks, List.map_cons, List.map_cons, hflat_step, hr1.exitVert_eq,
      hr1.nextEntry_eq, ih]
  | [], _ :: _, _, h => by cases h
  | _ :: _ :: _, [], _, h => by cases h

private theorem rerootPairTasks_map_nodeId {n : ℕ} :
    ∀ (bp : List (BlossomSlot (Blossom n) n)) (fp : List FlatSlot),
      bp.length % 2 = 0 → bp.length = fp.length →
      (rerootPairTasks bp fp).map RerootTask.nodeId = fp.map FlatSlot.child
  | [], [], _, _ => rfl
  | [_], _, hev, _ => by simp at hev
  | _, [_], hev, hlen => by simp at hlen; omega
  | b₁ :: b₂ :: brest, f₁ :: f₂ :: frest, hev, hlen => by
    simp [rerootPairTasks, rerootPairTasks_map_nodeId brest frest (by simp at hev; omega)
      (by simp at hlen; omega)]
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _ :: _, [], _, hlen => by simp at hlen

private theorem rerootPairTasks_mem_spec {nodes : List FlatNode} {n : ℕ} :
    ∀ (bp : List (BlossomSlot (Blossom n) n)) (fp : List FlatSlot),
      bp.length % 2 = 0 → List.Forall₂ (RepSlot nodes n) bp fp →
      (∀ (k : ℕ) (hk : 2 * k + 1 < bp.length),
        (bp[2 * k]'(by omega)).edge.exitVert ∈ (bp[2 * k]'(by omega)).sub.verts ∧
        (bp[2 * k]'(by omega)).edge.nextEntry ∈ (bp[2 * k + 1]'hk).sub.verts) →
      (∀ t ∈ rerootPairTasks bp fp,
        TreeNode nodes n t.nodeId t.blossom ∧ t.blossom.StructValid ∧ t.target ∈ t.blossom.verts ∧
        ∃ bs ∈ bp, bs.sub = t.blossom) ∧
      ((rerootPairTasks bp fp).map fun t => t.blossom.treeSize).sum =
        (bp.map fun s => s.sub.treeSize).sum
  | [], [], _, _, _ => ⟨(fun _ h => by cases h), rfl⟩
  | [_], _, hev, _, _ => by simp at hev
  | _, [_], hev, h, _ => by have := h.length_eq; simp at this; omega
  | b₁ :: b₂ :: brest, f₁ :: f₂ :: frest, hev, h, halign => by
    cases h with | cons hr1 h =>
    cases h with | cons hr2 hrest =>
    have h0 := halign 0 (by simp)
    simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ] at h0
    obtain ⟨ih_mem, ih_sum⟩ := rerootPairTasks_mem_spec brest frest (by simp at hev; omega) hrest
      fun k hk => by
        simpa [show 2 * (k + 1) = 2 * k + 2 by omega,
          show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
          List.getElem_cons_succ] using halign (k + 1) (by simp; omega)
    refine ⟨fun t ht => ?_, ?_⟩
    · simp only [rerootPairTasks, List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · exact ⟨hr1.treeNode, hr1.structValid, h0.1, b₁, List.mem_cons_self, rfl⟩
      · exact ⟨hr2.treeNode, hr2.structValid, h0.2, b₂,
          List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      · obtain ⟨a, b, c, bs, hbs, hsub⟩ := ih_mem t ht
        exact ⟨a, b, c, bs, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbs), hsub⟩
    · simp only [rerootPairTasks, List.map_cons, List.sum_cons, ih_sum]
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _ :: _, [], _, h, _ => by cases h

private theorem rerootEvenPrefix_rep {nodes₀ nodes : List FlatNode} {n : ℕ}
    {rf : Blossom n → Fin n → Blossom n} :
    ∀ (bp : List (BlossomSlot (Blossom n) n)) (fp : List FlatSlot),
      bp.length % 2 = 0 → List.Forall₂ (RepSlot nodes₀ n) bp fp →
      (∀ s ∈ bp, ∀ w ∈ s.sub.verts, rf s.sub w = s.sub.reroot w) →
      (∀ t ∈ rerootPairTasks bp fp,
        TreeNode nodes n t.nodeId (t.blossom.reroot t.target) ∧
        t.blossom.StructValid ∧ t.target ∈ t.blossom.verts) →
      List.Forall₂ (RepSlot nodes n) (Blossom.rerootEvenPrefix rf bp) fp
  | [], [], _, _, _, _ => .nil
  | [_], _, hev, _, _, _ => by simp at hev
  | _, [_], hev, h, _, _ => by have := h.length_eq; simp at this; omega
  | b₁ :: b₂ :: brest, f₁ :: f₂ :: frest, hev, h, hrf, htasks => by
    cases h with | cons hr1 h =>
    cases h with | cons hr2 hrest =>
    have ht1 := htasks ⟨f₁.child, b₁.edge.exitVert, b₁.sub⟩ (by simp [rerootPairTasks])
    have ht2 := htasks ⟨f₂.child, b₁.edge.nextEntry, b₂.sub⟩ (by simp [rerootPairTasks])
    simp only [Blossom.rerootEvenPrefix]
    refine .cons ⟨hr1.exitVert_eq, hr1.nextEntry_eq, ?_, ?_⟩
      (.cons ⟨hr2.exitVert_eq, hr2.nextEntry_eq, ?_, ?_⟩ ?_)
    · rw [hrf b₁ List.mem_cons_self _ ht1.2.2]; exact ht1.1
    · rw [hrf b₁ List.mem_cons_self _ ht1.2.2]; exact Blossom.structValid_reroot ht1.2.1 _
    · rw [hrf b₂ (List.mem_cons_of_mem _ List.mem_cons_self) _ ht2.2.2]; exact ht2.1
    · rw [hrf b₂ (List.mem_cons_of_mem _ List.mem_cons_self) _ ht2.2.2]
      exact Blossom.structValid_reroot ht2.2.1 _
    · exact rerootEvenPrefix_rep brest frest (by simp at hev; omega) hrest
        (fun s hs => hrf s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
        (fun t ht => htasks t (by simp [rerootPairTasks, ht]))
  | [], _ :: _, _, h, _, _ => by cases h
  | _ :: _ :: _, [], _, h, _, _ => by cases h

/-- Bundled alignment and rotation-split data for rerooting a flat blossom node to `w`. -/
private structure RerootAlign (nodes : List FlatNode) {n : ℕ} (weight : ℕ)
    (head : BlossomSlot (Blossom n) n) (tail : List (BlossomSlot (Blossom n) n))
    (fslots : List FlatSlot) (w : Fin n) where
  idx : ℕ
  aligned : List (BlossomSlot (Blossom n) n)
  faligned : List FlatSlot
  j : ℕ
  bpivot : BlossomSlot (Blossom n) n
  bsuff : List (BlossomSlot (Blossom n) n)
  fpivot : FlatSlot
  fsuff : List FlatSlot
  hidx_eq : fslots.findIdx (fun s => (flatVerts nodes n s.child).contains w.val) = idx
  hfaligned_def : (if idx % 2 == 0 then fslots else flatReverseRing fslots) = faligned
  hj_f : (if idx % 2 == 0 then idx
    else if idx < fslots.length then fslots.length - idx else fslots.length) = j
  hrep_al : List.Forall₂ (RepSlot nodes n) aligned faligned
  hfaligned_perm : (faligned.map FlatSlot.child).Perm (fslots.map FlatSlot.child)
  haligned_align : Blossom.RingAligned aligned
  hsub_size_lt : ∀ bs ∈ aligned, bs.sub.treeSize < (Blossom.node weight head tail).treeSize
  hafter_eq : aligned.drop j = bpivot :: bsuff
  hfafter_eq : faligned.drop j = fpivot :: fsuff
  hrep_piv : RepSlot nodes n bpivot fpivot
  hrep_suff : List.Forall₂ (RepSlot nodes n) bsuff fsuff
  hw_piv : w ∈ bpivot.sub.verts
  hpref_ev : (aligned.take j).length % 2 = 0
  hsub_sum_le : bpivot.sub.treeSize + ((aligned.take j).map fun s => s.sub.treeSize).sum + 1 ≤
    (Blossom.node weight head tail).treeSize
  hreroot_eq : (Blossom.node weight head tail).reroot w =
    let rf : Blossom n → Fin n → Blossom n := fun sub target =>
      if _h : sub.treeSize < (Blossom.node weight head tail).treeSize then
        Blossom.reroot sub target
      else sub
    Blossom.node weight ⟨rf bpivot.sub w, bpivot.edge⟩
      (bsuff ++ Blossom.rerootEvenPrefix rf (aligned.take j))

private def RerootAlign.rotSlots {nodes : List FlatNode} {n weight : ℕ}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    {fslots : List FlatSlot} {w : Fin n} (al : RerootAlign nodes weight head tail fslots w) :
    List FlatSlot :=
  al.fpivot :: (al.fsuff ++ al.faligned.take al.j)

private theorem RerootAlign.rotSlots_eq_append {nodes : List FlatNode} {n weight : ℕ}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    {fslots : List FlatSlot} {w : Fin n} (al : RerootAlign nodes weight head tail fslots w) :
    al.rotSlots = al.faligned.drop al.j ++ al.faligned.take al.j := by
  simp [RerootAlign.rotSlots, al.hfafter_eq]

private theorem RerootAlign.rot_perm {nodes : List FlatNode} {n weight : ℕ}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    {fslots : List FlatSlot} {w : Fin n} (al : RerootAlign nodes weight head tail fslots w) :
    (al.rotSlots.map FlatSlot.child).Perm (fslots.map FlatSlot.child) :=
  al.rotSlots_eq_append.symm ▸ ((List.perm_append_comm.trans
    (List.Perm.of_eq (List.take_append_drop al.j al.faligned))).map FlatSlot.child).trans
    al.hfaligned_perm

private theorem RerootAlign.mem_faligned_of_childT {nodes : List FlatNode} {n weight : ℕ}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    {fslots : List FlatSlot} {w : Fin n} (al : RerootAlign nodes weight head tail fslots w)
    {childT : List (RerootTask n)}
    (hfst : childT.map RerootTask.nodeId = (al.fpivot :: al.faligned.take al.j).map FlatSlot.child)
    {t : RerootTask n} (ht : t ∈ childT) :
    ∃ fs ∈ al.faligned, fs.child = t.nodeId := by
  obtain ⟨fs, hfs, hfeq⟩ := List.mem_map.mp (hfst ▸ List.mem_map_of_mem ht)
  exact ⟨fs, (List.mem_cons.mp hfs).elim
    (fun h => h ▸ List.mem_of_mem_drop (al.hfafter_eq ▸ List.mem_cons_self))
    List.mem_of_mem_take, hfeq⟩

private theorem TreeNode.set_of_lt {nodes : List FlatNode} {n id nid : ℕ} {b : Blossom n}
    {nd : FlatNode} (ht : TreeNode nodes n id b) (hlt : id < nid) :
    TreeNode (nodes.set nid nd) n id b ∧ subIds (nodes.set nid nd) id = subIds nodes id :=
  ht.congr fun k hk =>
    (List.getElem?_set_ne (Nat.ne_of_gt (lt_of_le_of_lt (ht.mem_subIds_le k hk).1 hlt))).symm

/-- Ring alignment and rotation split for rerooting a flat blossom node to target vertex `w`. -/
private theorem flatReroot_align_spec {nodes : List FlatNode} {n weight : ℕ}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    {fslots : List FlatSlot} {w : Fin n}
    (hrep_ring : List.Forall₂ (RepSlot nodes n) (head :: tail) fslots)
    (hb_val : (Blossom.node weight head tail).StructValid)
    (hw_b : w ∈ (Blossom.node weight head tail).verts) :
    Nonempty (RerootAlign nodes weight head tail fslots w) := by
  set ring := head :: tail
  obtain ⟨_, _, hring_disj, hring_align, hodd_m⟩ :=
    (Blossom.structValid_node_iff weight head tail).mp hb_val
  have hlen_f : fslots.length = ring.length := hrep_ring.length_eq.symm
  have hidx_eq : fslots.findIdx (fun s => (flatVerts nodes n s.child).contains w.val) =
      ring.findIdx fun s => decide (w ∈ s.sub.verts) :=
    findIdx_flatVerts_eq hrep_ring w
  set idx := ring.findIdx fun s => decide (w ∈ s.sub.verts)
  set aligned := if idx % 2 = 0 then ring else Blossom.reverseRing ring
  set faligned := if idx % 2 == 0 then fslots else flatReverseRing fslots
  have ⟨hrep_al, hfaligned_perm, hsub_perm, haligned_align⟩ :
      List.Forall₂ (RepSlot nodes n) aligned faligned ∧
      (faligned.map FlatSlot.child).Perm (fslots.map FlatSlot.child) ∧
      (aligned.map BlossomSlot.sub).Perm (ring.map BlossomSlot.sub) ∧
      Blossom.RingAligned aligned := by
    by_cases hev : idx % 2 = 0
    · simp only [aligned, faligned, hev, beq_self_eq_true, ↓reduceIte]
      exact ⟨hrep_ring, .refl _, .refl _, hring_align⟩
    · simp only [aligned, faligned, hev, beq_false_of_ne hev, Bool.false_eq_true, ↓reduceIte]
      exact ⟨flatReverseRing_rep hrep_ring, flatReverseRing_map_child_perm fslots,
        Blossom.map_sub_reverseRing_perm ring, Blossom.reverseRing_ringAligned hring_align⟩
  set j := aligned.findIdx fun s => decide (w ∈ s.sub.verts)
  have hw_ex : ∃ s ∈ ring, w ∈ s.sub.verts := Blossom.mem_verts_node_iff.mp hw_b
  have hidx_lt : idx < ring.length := List.findIdx_lt_length_of_exists
    (hw_ex.imp fun _ ⟨hs, hws⟩ => ⟨hs, decide_eq_true hws⟩)
  have hj_def : j = if idx % 2 = 0 then idx
      else if idx < ring.length then ring.length - idx else ring.length := by
    by_cases hev : idx % 2 = 0
    · simp only [j, aligned, hev, ↓reduceIte, idx]
    · simp only [j, aligned, hev, hidx_lt, ↓reduceIte]
      exact Blossom.findIdx_reverseRing_eq hring_disj hw_ex fun h =>
        hev (by change idx = 0 at h; simp [h])
  have hj_f : (if idx % 2 == 0 then idx
      else if idx < fslots.length then fslots.length - idx else fslots.length) = j := by
    rw [hj_def, hlen_f]
    by_cases hev : idx % 2 = 0 <;> simp [hev, beq_false_of_ne]
  have hw_al : ∃ s ∈ aligned, w ∈ s.sub.verts := by
    obtain ⟨s, hs, hws⟩ := hw_ex
    obtain ⟨s', hs', heq⟩ :=
      List.mem_map.mp (hsub_perm.symm.subset (List.mem_map_of_mem hs))
    exact ⟨s', hs', heq.symm ▸ hws⟩
  have hj_lt : j < aligned.length := List.findIdx_lt_length_of_exists
    (hw_al.imp fun _ ⟨hs, hws⟩ => ⟨hs, decide_eq_true hws⟩)
  have hal_sum : (aligned.map fun s => s.sub.treeSize).sum =
      (ring.map fun s => s.sub.treeSize).sum := by
    simpa only [List.map_map, Function.comp_def] using (hsub_perm.map Blossom.treeSize).sum_eq
  have hsub_size_lt :
      ∀ bs ∈ aligned, bs.sub.treeSize < (Blossom.node weight head tail).treeSize := fun bs hbs => by
    rw [Blossom.treeSize_node]
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := fun s => s.sub.treeSize) hbs)
    simp only [ring, List.map_cons, List.sum_cons] at hal_sum ⊢
    omega
  obtain ⟨bpivot, bsuff, hafter_eq⟩ := List.exists_cons_of_ne_nil (l := aligned.drop j) fun h => by
    have := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at this
    omega
  obtain ⟨fpivot, fsuff, hrep_piv, hrep_suff, hfafter_eq⟩ :=
    List.forall₂_cons_left_iff.mp (hafter_eq ▸ List.forall₂_drop j hrep_al)
  have hw_piv : w ∈ bpivot.sub.verts := by
    have hget : aligned[j]'hj_lt = bpivot := by
      have h1 : (aligned.drop j)[0]'(List.length_drop ▸ Nat.sub_pos_of_lt hj_lt) =
          aligned[j]'hj_lt := by simp
      simpa [hafter_eq] using h1.symm
    exact hget ▸ of_decide_eq_true (List.findIdx_getElem (w := hj_lt))
  have hpref_ev : (aligned.take j).length % 2 = 0 := by
    have hring_odd : ring.length % 2 = 1 := by
      obtain ⟨⟨q, hq⟩, _⟩ := Blossom.oddSlotsMatched_iff_getElem.mp hodd_m
      simp only [ring, List.length_cons]
      omega
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj_lt), hj_def]
    split_ifs with hev <;> omega
  have hsub_sum_le : bpivot.sub.treeSize + ((aligned.take j).map fun s => s.sub.treeSize).sum + 1 ≤
      (Blossom.node weight head tail).treeSize := by
    rw [Blossom.treeSize_node]
    have hsub_al : (aligned.take j ++ [bpivot]).Sublist aligned := by
      conv_rhs => rw [← List.take_append_drop j aligned]
      exact (List.Sublist.refl _).append
        (hafter_eq.symm ▸ (List.nil_sublist bsuff).cons_cons bpivot)
    have hle := (hsub_al.map fun s => s.sub.treeSize).sum_le_sum fun _ _ => Nat.zero_le _
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hle
    simp only [ring, List.map_cons, List.sum_cons] at hal_sum ⊢
    omega
  have hreroot_eq : (Blossom.node weight head tail).reroot w =
      let rf : Blossom n → Fin n → Blossom n := fun sub target =>
        if _h : sub.treeSize < (Blossom.node weight head tail).treeSize then
          Blossom.reroot sub target
        else sub
      Blossom.node weight ⟨rf bpivot.sub w, bpivot.edge⟩
        (bsuff ++ Blossom.rerootEvenPrefix rf (aligned.take j)) := by
    rw [Blossom.reroot]
    dsimp only
    change (match aligned.drop (if idx % 2 = 0 then idx
      else if idx < ring.length then ring.length - idx else ring.length) with
      | [] => _ | p :: s => _) = _
    rw [← hj_def, hafter_eq]
  exact ⟨⟨idx, aligned, faligned, j, bpivot, bsuff, fpivot, fsuff, hidx_eq, rfl, hj_f,
    hrep_al, hfaligned_perm, haligned_align, hsub_size_lt, hafter_eq, hfafter_eq, hrep_piv,
    hrep_suff, hw_piv, hpref_ev, hsub_sum_le, hreroot_eq⟩⟩

private theorem pairwise_disjoint_subIds_of_perm {nodes : List FlatNode}
    {s₁ s₂ : List FlatSlot} (hp : (s₁.map FlatSlot.child).Perm (s₂.map FlatSlot.child))
    (hd : (s₂.map fun s => subIds nodes s.child).Pairwise List.Disjoint) :
    (s₁.map fun s => subIds nodes s.child).Pairwise List.Disjoint := by
  have h : ∀ l : List FlatSlot, (l.map fun s => subIds nodes s.child) =
      (l.map FlatSlot.child).map (subIds nodes) :=
    fun l => by simp [List.map_map, Function.comp_def]
  rw [h s₁]
  exact ((hp.map (subIds nodes)).symm.pairwise_iff fun {_ _} h => h.symm).mp (h s₂ ▸ hd)

/-- Reassemble a `TreeNode` at `nid` and its `subIds` permutation from slot-level representations
and child `subIds` permutations in a new arena `nodesF`. -/
private theorem treeNode_of_perm_children {nodes nodesF : List FlatNode} {n nid weight : ℕ}
    {fslots fslots' : List FlatSlot}
    {head' : BlossomSlot (Blossom n) n} {tail' : List (BlossomSlot (Blossom n) n)}
    (hnid_lt_F : nid < nodesF.length)
    (hnid_get_F : nodesF[nid]'hnid_lt_F = ⟨false, 0, weight, fslots'⟩)
    (hsub_nid : subIds nodes nid = nid :: fslots.reverse.flatMap fun s => subIds nodes s.child)
    (hdisj_ch : (fslots.map fun s => subIds nodes s.child).Pairwise List.Disjoint)
    (hchild_lt : ∀ fs ∈ fslots', fs.child < nid)
    (hrot_perm : (fslots'.map FlatSlot.child).Perm (fslots.map FlatSlot.child))
    (hnew_rep : List.Forall₂ (RepSlot nodesF n) (head' :: tail') fslots')
    (hch_sub_perm : ∀ fs ∈ fslots', (subIds nodesF fs.child).Perm (subIds nodes fs.child)) :
    TreeNode nodesF n nid (.node weight head' tail') ∧
    (subIds nodesF nid).Perm (subIds nodes nid) := by
  have hslot_fld : ∀ (i : ℕ) (h₁ : i < fslots'.length) (h₂ : i < (head' :: tail').length),
      (fslots'[i]'h₁).child < nid ∧
      (fslots'[i]'h₁).exitVert = ((head' :: tail')[i]'h₂).edge.exitVert.val ∧
      (fslots'[i]'h₁).nextEntry = ((head' :: tail')[i]'h₂).edge.nextEntry.val := fun i h₁ h₂ =>
    let hr := hnew_rep.get h₂ h₁
    ⟨hchild_lt _ (List.getElem_mem h₁), hr.exitVert_eq, hr.nextEntry_eq⟩
  have hdisj_ch_F :
      (fslots'.map fun s => subIds nodesF s.child).Pairwise List.Disjoint :=
    List.pairwise_map.mpr <| List.Pairwise.imp_of_mem
      (fun {s₁ s₂} hs₁ hs₂ hd x hx1 hx2 =>
        hd ((hch_sub_perm s₁ hs₁).subset hx1) ((hch_sub_perm s₂ hs₂).subset hx2))
      (List.pairwise_map.mp (pairwise_disjoint_subIds_of_perm hrot_perm hdisj_ch))
  refine ⟨TreeNode.node hnid_lt_F hnid_get_F hnew_rep.length_eq.symm hslot_fld
      (fun _ h₁ h₂ => (hnew_rep.get h₂ h₁).treeNode) hdisj_ch_F, ?_⟩
  rw [TreeNode.subIds_eq_of_node hnid_lt_F hnid_get_F hnew_rep.length_eq.symm hslot_fld, hsub_nid]
  refine List.Perm.cons nid <| (List.Perm.flatMap_left _ fun s hs =>
      hch_sub_perm s (List.mem_reverse.mp hs)).trans ?_
  have hperm_rev :
      (fslots'.reverse.map FlatSlot.child).Perm (fslots.reverse.map FlatSlot.child) := by
    rw [List.map_reverse, List.map_reverse]
    exact (List.reverse_perm _).trans (hrot_perm.trans (List.reverse_perm _).symm)
  simpa only [List.flatMap_map] using hperm_rev.flatMap (fun _ _ => .refl _)

/-- Bounds on all flat-arena nodes preserved across in-place rerooting. -/
private def FlatNodesBounded (nodes : List FlatNode) (n W : ℕ) : Prop :=
  ∀ nd ∈ nodes, nd.vert ≤ n ∧ nd.weight ≤ W ∧ nd.slots.length ≤ n ∧
    ∀ s ∈ nd.slots, s.child < nodes.length ∧ s.exitVert < n ∧ s.nextEntry < n

/-- Updating node `nid` in place with a rotated/reversed slot ring preserves `FlatNodesBounded`. -/
private theorem flatNodesBounded_set_rot {nodes : List FlatNode} {n W nid weight : ℕ}
    {aligned : List (BlossomSlot (Blossom n) n)} {fslots faligned fslots' : List FlatSlot}
    (hbounds : FlatNodesBounded nodes n W) (hid : nid < nodes.length)
    (hnd : nodes[nid]'hid = ⟨false, 0, weight, fslots⟩)
    (hrep_al : List.Forall₂ (RepSlot nodes n) aligned faligned)
    (hlen_eq : fslots'.length = fslots.length) (hmem_al : ∀ s ∈ fslots', s ∈ faligned) :
    FlatNodesBounded (nodes.set nid ⟨false, 0, weight, fslots'⟩) n W := by
  intro nd hnd_m
  have hnd_orig := hnd ▸ hbounds (nodes[nid]'hid) (List.getElem_mem hid)
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hnd_m
  simp only [List.length_set] at hk ⊢
  by_cases hkn : k = nid
  · subst hkn
    simp only [List.getElem_set_self]
    refine ⟨Nat.zero_le _, hnd_orig.2.1, hlen_eq ▸ hnd_orig.2.2.1, fun s hs => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp (hmem_al s hs)
    have hr := hrep_al.get (hrep_al.length_eq ▸ hm) hm
    exact ⟨hr.treeNode.id_lt,
      hr.exitVert_eq ▸ (aligned[m]'(hrep_al.length_eq ▸ hm)).edge.exitVert.isLt,
      hr.nextEntry_eq ▸ (aligned[m]'(hrep_al.length_eq ▸ hm)).edge.nextEntry.isLt⟩
  · rw [List.getElem_set_ne (Ne.symm hkn)]
    exact hbounds _ (List.getElem_mem hk)

/-- Single-step worklist transition for `flatRerootStep` on a non-leaf node `nid` given its
aligned/split slot list `al` and valid child reroot tasks `childT`. -/
private theorem flatRerootStep_eq_of_tasks {nodes : List FlatNode}
    {n nid weight : ℕ} {w : Fin n}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    {fslots : List FlatSlot} (al : RerootAlign nodes weight head tail fslots w)
    {rest childT : List (RerootTask n)}
    (hid : nid < nodes.length) (hnd : nodes[nid]'hid = ⟨false, 0, weight, fslots⟩)
    (hfaligned_disj : (al.faligned.map fun s => subIds nodes s.child).Pairwise List.Disjoint)
    (hchild_lt_nid : ∀ fs ∈ al.faligned, fs.child < nid)
    (hchild_sub_nid : ∀ fs ∈ al.faligned, subIds nodes fs.child ⊆ subIds nodes nid)
    (hsub_nid_self : nid ∈ subIds nodes nid)
    (hrest_t : ∀ t ∈ rest,
      TreeNode nodes n t.nodeId t.blossom ∧ t.blossom.StructValid ∧ t.target ∈ t.blossom.verts)
    (hdisj_hd : ∀ l ∈ rest.map (fun t => subIds nodes t.nodeId), List.Disjoint (subIds nodes nid) l)
    (hdisj_tl : (rest.map fun t => subIds nodes t.nodeId).Pairwise List.Disjoint)
    (hchildT_t : ∀ t ∈ childT,
      TreeNode nodes n t.nodeId t.blossom ∧ t.blossom.StructValid ∧ t.target ∈ t.blossom.verts)
    (hchildT_fst : childT.map RerootTask.nodeId =
      (al.fpivot :: al.faligned.take al.j).map FlatSlot.child)
    (hchildT_map_pair : childT.map (fun t => (t.nodeId, t.target.val)) =
      (al.fpivot.child, w.val) :: flatRerootEvenTasks (al.faligned.take al.j)) :
    let nodes' := nodes.set nid ⟨false, 0, weight, al.rotSlots⟩
    flatRerootStep n (nodes, (nid, w.val) :: rest.map fun t => (t.nodeId, t.target.val)) =
      (nodes', (rest ++ childT).map fun t => (t.nodeId, t.target.val)) ∧
    (∀ t ∈ rest ++ childT,
      TreeNode nodes' n t.nodeId t.blossom ∧ t.blossom.StructValid ∧ t.target ∈ t.blossom.verts ∧
      subIds nodes' t.nodeId = subIds nodes t.nodeId) ∧
    ((rest ++ childT).map fun t => subIds nodes' t.nodeId).Pairwise List.Disjoint ∧
    (∀ fs ∈ al.fsuff, ∀ t ∈ rest ++ childT,
      List.Disjoint (subIds nodes' fs.child) (subIds nodes' t.nodeId)) := by
  set fpref := al.faligned.take al.j
  set nodes' := nodes.set nid ⟨false, 0, weight, al.rotSlots⟩
  have hchildT_filt : (childT.map fun t => (t.nodeId, t.target.val)).filter
      (fun q => decide (q.1 < nid) && decide (q.1 < nodes'.length)) =
      childT.map fun t => (t.nodeId, t.target.val) :=
    List.filter_eq_self.mpr fun q hq => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
      obtain ⟨fs, hfs, hfeq⟩ := al.mem_faligned_of_childT hchildT_fst ht
      have hlt1 : t.nodeId < nid := hfeq ▸ hchild_lt_nid fs hfs
      simp [hlt1, nodes', Nat.lt_trans hlt1 hid]
  have hnew_t : ∀ t ∈ rest ++ childT,
      TreeNode nodes' n t.nodeId t.blossom ∧ t.blossom.StructValid ∧ t.target ∈ t.blossom.verts ∧
      subIds nodes' t.nodeId = subIds nodes t.nodeId := fun t ht => by
    rcases List.mem_append.mp ht with hr | hc
    · obtain ⟨ht_r, hv_r, hw_r⟩ := hrest_t t hr
      have hc_r := ht_r.congr (nodes₂ := nodes') fun k hk =>
        (List.getElem?_set_ne fun (heq : nid = k) =>
          hdisj_hd _ (List.mem_map_of_mem hr) hsub_nid_self (heq ▸ hk)).symm
      exact ⟨hc_r.1, hv_r, hw_r, hc_r.2⟩
    · obtain ⟨ht_c, hv_c, hw_c⟩ := hchildT_t t hc
      obtain ⟨fs, hfs, hfeq⟩ := al.mem_faligned_of_childT hchildT_fst hc
      have hc_c := ht_c.set_of_lt (nd := ⟨false, 0, weight, al.rotSlots⟩)
        (hfeq ▸ hchild_lt_nid fs hfs)
      exact ⟨hc_c.1, hv_c, hw_c, hc_c.2⟩
  have hnew_disj :
      ((rest ++ childT).map fun t => subIds nodes' t.nodeId).Pairwise List.Disjoint := by
    rw [List.map_congr_left fun t ht => (hnew_t t ht).2.2.2, List.map_append, List.pairwise_append]
    refine ⟨hdisj_tl, ?_, fun a ha b hb => ?_⟩
    · have hsub_pf : (fpref ++ [al.fpivot]).Sublist al.faligned :=
        List.take_append_drop al.j al.faligned ▸ (List.Sublist.refl fpref).append
          (al.hfafter_eq.symm ▸ (List.nil_sublist al.fsuff).cons_cons al.fpivot)
      have hmap_eq : (childT.map fun t => subIds nodes t.nodeId) =
          ((al.fpivot :: fpref).map fun s => subIds nodes s.child) := by
        simpa only [List.map_map, Function.comp_def] using
          congrArg (List.map (subIds nodes)) hchildT_fst
      exact hmap_eq ▸ pairwise_disjoint_subIds_of_perm
        ((List.perm_append_comm (l₁ := [al.fpivot]) (l₂ := fpref)).map FlatSlot.child)
        (hfaligned_disj.sublist (hsub_pf.map _))
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      obtain ⟨fs, hfs, hfeq⟩ := al.mem_faligned_of_childT hchildT_fst ht
      exact fun x hxa hxb => (hdisj_hd _ (List.mem_map_of_mem hr)).symm hxa
        (hchild_sub_nid fs hfs (hfeq ▸ hxb))
  have hq_nd : (((rest ++ childT).map fun t => (t.nodeId, t.target.val)).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact List.pairwise_map.mpr
      (List.Pairwise.imp_of_mem (fun {t₁ t₂} ht₁ ht₂ hd heq =>
        hd (hnew_t t₁ ht₁).1.self_mem_subIds
          ((show t₁.nodeId = t₂.nodeId from heq) ▸ (hnew_t t₂ ht₂).1.self_mem_subIds))
        (List.pairwise_map.mp hnew_disj))
  have hstep :
      flatRerootStep n (nodes, (nid, w.val) :: rest.map fun t => (t.nodeId, t.target.val)) =
      (nodes', (rest ++ childT).map fun t => (t.nodeId, t.target.val)) := by
    simp only [flatRerootStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons, hid, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hid, Option.getD_some, hnd, al.hidx_eq, flatRerootAt]
    rw [al.hfaligned_def, al.hj_f]
    simp only [al.hfafter_eq, show al.faligned.take al.j = fpref from rfl, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
      show nodes.set nid ⟨false, 0, weight, al.fpivot :: (al.fsuff ++ fpref)⟩ = nodes' from rfl,
      ← hchildT_map_pair]
    change (nodes', ((rest.map fun t => (t.nodeId, t.target.val)) ++
      (childT.map fun t => (t.nodeId, t.target.val)).filter fun q =>
        decide (q.1 < nid) && decide (q.1 < nodes'.length)).eraseDupsBy
      fun a b => decide (a.1 = b.1)) = _
    rw [hchildT_filt, ← List.map_append,
      Cslib.ForMathlib.List.eraseDupsBy_eq_self_of_nodup_map hq_nd]
  refine ⟨hstep, hnew_t, hnew_disj, fun fs hfs t ht => ?_⟩
  have hfs_al : fs ∈ al.faligned :=
    List.mem_of_mem_drop (al.hfafter_eq ▸ List.mem_cons_of_mem _ hfs)
  obtain ⟨k, hk, hfeq_k⟩ := List.mem_iff_getElem.mp hfs_al
  have hsub_fs : subIds nodes' fs.child = subIds nodes fs.child :=
    hfeq_k ▸ ((al.hrep_al.get (al.hrep_al.length_eq ▸ hk) hk).treeNode.set_of_lt
      (hchild_lt_nid _ (List.getElem_mem hk))).2
  rw [hsub_fs, (hnew_t t ht).2.2.2]
  rcases List.mem_append.mp ht with hr | hc
  · exact fun x h1 h2 => hdisj_hd _ (List.mem_map_of_mem hr) (hchild_sub_nid fs hfs_al h1) h2
  · have hrot_pw : ((fpref ++ (al.fpivot :: al.fsuff)).map fun s => subIds nodes s.child).Pairwise
        List.Disjoint :=
      (al.hfafter_eq ▸ List.take_append_drop al.j al.faligned :
        fpref ++ al.fpivot :: al.fsuff = al.faligned) ▸ hfaligned_disj
    rw [List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons] at hrot_pw
    obtain ⟨fs_t, hfs_t, hfeq⟩ := List.mem_map.mp (hchildT_fst ▸ List.mem_map_of_mem hc)
    rw [← hfeq]
    exact (List.mem_cons.mp hfs_t).elim
      (fun h => h ▸ (hrot_pw.2.1.1 _ (List.mem_map_of_mem hfs)).symm)
      (fun h => (hrot_pw.2.2 _ (List.mem_map_of_mem h) _
        (List.mem_cons_of_mem _ (List.mem_map_of_mem hfs))).symm)

/-- Reassemble a rerooted non-leaf blossom node and frame congruence after recursively processing
the child tasks `childT = ⟨al.fpivot.child, w, al.bpivot.sub⟩ :: pairT` and remaining tasks
`rest`. -/
private theorem flatReroot_reassemble_node {nodes nodesF : List FlatNode}
    {n nid weight : ℕ} {w : Fin n}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    {fslots : List FlatSlot} (al : RerootAlign nodes weight head tail fslots w)
    {rest pairT : List (RerootTask n)}
    (hid : nid < nodes.length)
    (hsub_nid : subIds nodes nid = nid :: fslots.reverse.flatMap fun s => subIds nodes s.child)
    (hdisj_ch : (fslots.map fun s => subIds nodes s.child).Pairwise List.Disjoint)
    (hchild_lt_nid : ∀ fs ∈ al.faligned, fs.child < nid)
    (hchild_sub_nid : ∀ fs ∈ al.faligned, subIds nodes fs.child ⊆ subIds nodes nid)
    (hdisj_hd : ∀ l ∈ rest.map (fun t => subIds nodes t.nodeId), List.Disjoint (subIds nodes nid) l)
    (hpair_fst : pairT.map RerootTask.nodeId = (al.faligned.take al.j).map FlatSlot.child)
    (hnew_t : ∀ t ∈ rest ++ (⟨al.fpivot.child, w, al.bpivot.sub⟩ :: pairT),
      TreeNode (nodes.set nid ⟨false, 0, weight, al.rotSlots⟩) n t.nodeId t.blossom ∧
      t.blossom.StructValid ∧ t.target ∈ t.blossom.verts ∧
      subIds (nodes.set nid ⟨false, 0, weight, al.rotSlots⟩) t.nodeId = subIds nodes t.nodeId)
    (hsuff_disj_new : ∀ fs ∈ al.fsuff,
      ∀ t ∈ rest ++ (⟨al.fpivot.child, w, al.bpivot.sub⟩ :: pairT),
        List.Disjoint (subIds (nodes.set nid ⟨false, 0, weight, al.rotSlots⟩) fs.child)
          (subIds (nodes.set nid ⟨false, 0, weight, al.rotSlots⟩) t.nodeId))
    (hlen : nodesF.length = (nodes.set nid ⟨false, 0, weight, al.rotSlots⟩).length)
    (hcongr : ∀ k, (∀ t ∈ rest ++ (⟨al.fpivot.child, w, al.bpivot.sub⟩ :: pairT),
        k ∉ subIds (nodes.set nid ⟨false, 0, weight, al.rotSlots⟩) t.nodeId) →
      nodesF[k]? = (nodes.set nid ⟨false, 0, weight, al.rotSlots⟩)[k]?)
    (hres_t : ∀ t ∈ rest ++ (⟨al.fpivot.child, w, al.bpivot.sub⟩ :: pairT),
      TreeNode nodesF n t.nodeId (t.blossom.reroot t.target) ∧
      (subIds nodesF t.nodeId).Perm
        (subIds (nodes.set nid ⟨false, 0, weight, al.rotSlots⟩) t.nodeId))
    (hpref_rep : List.Forall₂ (RepSlot nodesF n)
      (Blossom.rerootEvenPrefix (fun sub target =>
        if _h : sub.treeSize < (Blossom.node weight head tail).treeSize then
          sub.reroot target else sub) (al.aligned.take al.j)) (al.faligned.take al.j)) :
    (∀ k, (∀ t ∈ (⟨nid, w, Blossom.node weight head tail⟩ : RerootTask n) :: rest,
        k ∉ subIds nodes t.nodeId) →
      nodesF[k]? = nodes[k]?) ∧
    TreeNode nodesF n nid ((Blossom.node weight head tail).reroot w) ∧
    (subIds nodesF nid).Perm (subIds nodes nid) := by
  set fpref := al.faligned.take al.j
  set nd' : FlatNode := ⟨false, 0, weight, al.rotSlots⟩
  set nodes' := nodes.set nid nd'
  set childT : List (RerootTask n) := ⟨al.fpivot.child, w, al.bpivot.sub⟩ :: pairT
  have hchildT_fst : childT.map RerootTask.nodeId = (al.fpivot :: fpref).map FlatSlot.child := by
    simp [childT, hpair_fst]
  have hnodes'_len : nodes'.length = nodes.length := List.length_set
  have hrot_mem_al : ∀ s ∈ al.rotSlots, s ∈ al.faligned := fun s hs =>
    (List.mem_append.mp (al.rotSlots_eq_append ▸ hs)).elim
      List.mem_of_mem_drop List.mem_of_mem_take
  have hnid_lt_F : nid < nodesF.length := hlen.symm ▸ hnodes'_len.symm ▸ hid
  have hnid_get_F : nodesF[nid]'hnid_lt_F = nd' := by
    have h1 := hcongr nid fun t ht hmem => by
      rcases List.mem_append.mp ht with hr | hc
      · exact hdisj_hd _ (List.mem_map_of_mem hr) (hsub_nid.symm ▸ List.mem_cons_self)
          ((hnew_t t ht).2.2.2 ▸ hmem)
      · obtain ⟨fs, hfs, hfeq⟩ := al.mem_faligned_of_childT hchildT_fst hc
        have := ((hnew_t t ht).1.mem_subIds_le nid hmem).1
        have := hfeq ▸ hchild_lt_nid fs hfs
        omega
    rw [List.getElem?_eq_getElem hnid_lt_F, List.getElem?_eq_getElem (hnodes'_len.symm ▸ hid),
      show nodes'[nid]'(hnodes'_len.symm ▸ hid) = nd' by simp [nodes'], Option.some.injEq] at h1
    exact h1
  set newBHead : BlossomSlot (Blossom n) n :=
    ⟨if _h : al.bpivot.sub.treeSize < (Blossom.node weight head tail).treeSize then
        al.bpivot.sub.reroot w else al.bpivot.sub, al.bpivot.edge⟩
  set newBTail := al.bsuff ++ Blossom.rerootEvenPrefix
    (fun sub target => if _h : sub.treeSize < (Blossom.node weight head tail).treeSize
      then sub.reroot target else sub) (al.aligned.take al.j)
  have hnew_slots_rep : List.Forall₂ (RepSlot nodesF n) (newBHead :: newBTail) al.rotSlots := by
    have hpiv_lt := al.hsub_size_lt al.bpivot
      (List.mem_of_mem_drop (al.hafter_eq ▸ List.mem_cons_self))
    have hpiv_res :=
      hres_t ⟨al.fpivot.child, w, al.bpivot.sub⟩ (List.mem_append_right _ List.mem_cons_self)
    refine .cons ⟨al.hrep_piv.exitVert_eq, al.hrep_piv.nextEntry_eq,
        by simp [newBHead, hpiv_lt, hpiv_res.1], by
          simp only [newBHead, hpiv_lt, ↓reduceDIte]
          exact Blossom.structValid_reroot al.hrep_piv.structValid w⟩ (List.rel_append ?_ hpref_rep)
    exact List.forall₂_of_length_eq_of_get al.hrep_suff.length_eq fun i h₁ h₂ =>
      let hr := al.hrep_suff.get h₁ h₂
      let hfs_m : al.fsuff[i]'h₂ ∈ al.fsuff := List.getElem_mem h₂
      let hc1 := hr.treeNode.set_of_lt (nd := nd') (hchild_lt_nid _
        (List.mem_of_mem_drop (al.hfafter_eq ▸ List.mem_cons_of_mem _ hfs_m)))
      ⟨hr.exitVert_eq, hr.nextEntry_eq, (hc1.1.congr fun k hk =>
        (hcongr k fun t ht hkt => hsuff_disj_new _ hfs_m t ht hk hkt).symm).1, hr.structValid⟩
  have hch_sub_perm : ∀ fs ∈ al.rotSlots,
      (subIds nodesF fs.child).Perm (subIds nodes fs.child) := by
    intro fs hfs
    rcases List.mem_cons.mp hfs with rfl | hfs
    · exact (hres_t ⟨al.fpivot.child, w, al.bpivot.sub⟩
        (List.mem_append_right _ List.mem_cons_self)).2.trans
        (List.Perm.of_eq (al.hrep_piv.treeNode.set_of_lt (nd := nd') (hchild_lt_nid _
          (List.mem_of_mem_drop (al.hfafter_eq ▸ List.mem_cons_self)))).2)
    · rcases List.mem_append.mp hfs with hs | hp
      · have hfs_al : fs ∈ al.faligned :=
          List.mem_of_mem_drop (al.hfafter_eq ▸ List.mem_cons_of_mem _ hs)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hfs_al
        have hc1 := (al.hrep_al.get (al.hrep_al.length_eq ▸ hk) hk).treeNode.set_of_lt (nd := nd')
          (hchild_lt_nid _ hfs_al)
        exact List.Perm.of_eq ((hc1.1.congr fun x hx =>
          (hcongr x fun t ht hxt => hsuff_disj_new _ hs t ht hx hxt).symm).2.trans hc1.2)
      · obtain ⟨t, ht, hteq⟩ := List.mem_map.mp (hpair_fst.symm ▸ List.mem_map_of_mem hp)
        rw [← hteq]
        exact (hres_t t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))).2.trans
          (List.Perm.of_eq (hnew_t t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))).2.2.2)
  obtain ⟨ht_nid_F, hsub_nid_perm⟩ := treeNode_of_perm_children hnid_lt_F hnid_get_F hsub_nid
    hdisj_ch (fun fs hfs => hchild_lt_nid fs (hrot_mem_al fs hfs)) al.rot_perm
    hnew_slots_rep hch_sub_perm
  refine ⟨fun k hk => ?_, al.hreroot_eq.symm ▸ ht_nid_F, hsub_nid_perm⟩
  have hne_nid : k ≠ nid := fun h =>
    hk ⟨nid, w, Blossom.node weight head tail⟩ List.mem_cons_self
      (h.symm ▸ hsub_nid.symm ▸ List.mem_cons_self)
  refine (hcongr k fun t ht hmem => ?_).trans (List.getElem?_set_ne hne_nid.symm)
  rcases List.mem_append.mp ht with hr | hc
  · exact hk t (List.mem_cons_of_mem _ hr) ((hnew_t t ht).2.2.2 ▸ hmem)
  · obtain ⟨fs, hfs, hfeq⟩ := al.mem_faligned_of_childT hchildT_fst hc
    exact hk ⟨nid, w, Blossom.node weight head tail⟩ List.mem_cons_self
      (hchild_sub_nid fs hfs (hfeq ▸ (hnew_t t ht).2.2.2 ▸ hmem))

private theorem repSlot_of_node {nodes : List FlatNode} {n weight : ℕ}
    {head : BlossomSlot (Blossom n) n} {tail : List (BlossomSlot (Blossom n) n)}
    {fslots : List FlatSlot} {nid : ℕ}
    (hb : (Blossom.node weight head tail).StructValid)
    (hlen_f : fslots.length = (head :: tail).length)
    (hfields : ∀ (i : ℕ) (h₁ : i < fslots.length) (h₂ : i < (head :: tail).length),
      (fslots[i]'h₁).child < nid ∧
      (fslots[i]'h₁).exitVert = ((head :: tail)[i]'h₂).edge.exitVert.val ∧
      (fslots[i]'h₁).nextEntry = ((head :: tail)[i]'h₂).edge.nextEntry.val)
    (hchild : ∀ (i : ℕ) (h₁ : i < fslots.length) (h₂ : i < (head :: tail).length),
      TreeNode nodes n (fslots[i]'h₁).child ((head :: tail)[i]'h₂).sub) :
    List.Forall₂ (RepSlot nodes n) (head :: tail) fslots :=
  List.forall₂_of_length_eq_of_get hlen_f.symm fun i h₁ h₂ =>
    ⟨(hfields i h₂ h₁).2.1, (hfields i h₂ h₁).2.2, hchild i h₂ h₁,
      ((Blossom.structValid_node_iff weight head tail).mp hb).2.1 _ (List.getElem_mem h₁)⟩

/-- Worklist-level simulation invariant for iterating `flatRerootStep` over pairwise-disjoint
subtrees. -/
private theorem flatRerootStep_iter_spec {n W : ℕ} (fuel : ℕ) :
    ∀ (nodes : List FlatNode) (tasks : List (RerootTask n)),
      (tasks.map fun t => t.blossom.treeSize).sum ≤ fuel →
      (∀ t ∈ tasks,
        TreeNode nodes n t.nodeId t.blossom ∧ t.blossom.StructValid ∧ t.target ∈ t.blossom.verts) →
      (tasks.map fun t => subIds nodes t.nodeId).Pairwise List.Disjoint →
      FlatNodesBounded nodes n W →
      let res := (flatRerootStep n)^[fuel] (nodes, tasks.map fun t => (t.nodeId, t.target.val))
      res.2 = [] ∧
      res.1.length = nodes.length ∧
      (∀ k, (∀ t ∈ tasks, k ∉ subIds nodes t.nodeId) → res.1[k]? = nodes[k]?) ∧
      (∀ t ∈ tasks,
        TreeNode res.1 n t.nodeId (t.blossom.reroot t.target) ∧
        (subIds res.1 t.nodeId).Perm (subIds nodes t.nodeId)) ∧
      FlatNodesBounded res.1 n W := by
  induction fuel with
  | zero =>
    intro nodes tasks hfuel _ _ hbounds
    rcases tasks with _ | ⟨⟨_, _, b⟩, rest⟩
    · exact ⟨rfl, rfl, fun _ _ => rfl, (fun _ h => by cases h), hbounds⟩
    · cases b <;> simp [Blossom.treeSize] at hfuel
  | succ fuel ih =>
    intro nodes tasks hfuel htasks hdisj hbounds
    cases tasks with
    | nil =>
      rw [List.map_nil,
        Function.iterate_fixed (show flatRerootStep n (nodes, []) = (nodes, []) from rfl)]
      exact ⟨rfl, rfl, fun _ _ => rfl, (fun _ h => by cases h), hbounds⟩
    | cons headTask rest =>
      rcases headTask with ⟨nid, w, b⟩
      obtain ⟨ht_b, hb_val, hw_b⟩ := htasks ⟨nid, w, b⟩ List.mem_cons_self
      have hrest_t := fun t ht => htasks t (List.mem_cons_of_mem _ ht)
      rw [List.map_cons, List.pairwise_cons] at hdisj
      rw [Function.iterate_succ_apply]
      cases ht_b with
      | @leaf _ v hid hnd =>
        rw [show flatRerootStep n (nodes, (⟨nid, w, Blossom.leaf v⟩ :: rest).map
            fun t => (t.nodeId, t.target.val)) = (nodes, rest.map fun t => (t.nodeId, t.target.val))
          by simp only [List.map_cons, flatRerootStep, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.headD_cons, List.tail_cons, hid, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hid, Option.getD_some, hnd]]
        obtain ⟨h2, hlen, hcongr, hres_t, hbd'⟩ := ih nodes rest
          (by simp only [List.map_cons, List.sum_cons, Blossom.treeSize] at hfuel; omega)
          hrest_t hdisj.2 hbounds
        refine ⟨h2, hlen, fun k hk => hcongr k fun t ht => hk t (List.mem_cons_of_mem _ ht),
          fun t ht => (List.mem_cons.mp ht).elim (by
            rintro rfl
            have hleaf := (TreeNode.leaf hid hnd).congr (nodes₂ := ((flatRerootStep n)^[fuel]
                (nodes, rest.map fun t => (t.nodeId, t.target.val))).1) fun k hk => by
              have hk' : k = nid := List.mem_singleton.mp (TreeNode.subIds_leaf hid hnd ▸ hk)
              subst hk'
              exact (hcongr k fun r hr hm => hdisj.1 _ (List.mem_map_of_mem hr)
                (TreeNode.leaf hid hnd).self_mem_subIds hm).symm
            exact ⟨Blossom.reroot.eq_def _ _ ▸ hleaf.1, List.Perm.of_eq hleaf.2⟩) (hres_t t), hbd'⟩
      | @node _ weight head tail fslots hid hnd hlen_f hfields hchild hdisj_ch =>
        obtain ⟨al⟩ :=
          flatReroot_align_spec (repSlot_of_node hb_val hlen_f hfields hchild) hb_val hw_b
        have hrep_pref := List.forall₂_take al.j al.hrep_al
        set nodes' := nodes.set nid ⟨false, 0, weight, al.rotSlots⟩
        have hsub_nid := TreeNode.subIds_eq_of_node hid hnd hlen_f hfields
        have hchild_mem : ∀ fs ∈ al.faligned, ∃ s ∈ fslots, s.child = fs.child := fun fs hfs =>
          List.mem_map.mp (al.hfaligned_perm.subset (List.mem_map_of_mem hfs))
        have hchild_lt_nid : ∀ fs ∈ al.faligned, fs.child < nid := fun fs hfs => by
          obtain ⟨s, hs, hsc⟩ := hchild_mem fs hfs
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
          exact hsc ▸ (hfields k hk (hlen_f ▸ hk)).1
        have hchild_sub_nid : ∀ fs ∈ al.faligned, subIds nodes fs.child ⊆ subIds nodes nid :=
          fun fs hfs x hx => by
            obtain ⟨s, hs, hsc⟩ := hchild_mem fs hfs
            exact hsub_nid ▸ List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨s, List.mem_reverse.mpr hs, hsc ▸ hx⟩)
        set childT : List (RerootTask n) :=
          ⟨al.fpivot.child, w, al.bpivot.sub⟩ ::
            rerootPairTasks (al.aligned.take al.j) (al.faligned.take al.j)
        obtain ⟨hpair_mem, hpair_sum⟩ :=
          rerootPairTasks_mem_spec _ _ al.hpref_ev hrep_pref fun k hk => by
            have hlt_al : 2 * k + 1 < al.aligned.length := lt_of_lt_of_le hk (by simp)
            simpa only [List.getElem_take, Nat.mod_eq_of_lt hlt_al] using
              al.haligned_align (2 * k) (by omega)
        have hpair_fst := rerootPairTasks_map_nodeId _ _ al.hpref_ev hrep_pref.length_eq
        obtain ⟨hstep, hnew_t, hnew_disj, hsuff_disj_new⟩ :=
          flatRerootStep_eq_of_tasks (childT := childT) al hid hnd
            (pairwise_disjoint_subIds_of_perm al.hfaligned_perm hdisj_ch) hchild_lt_nid
            hchild_sub_nid (hsub_nid.symm ▸ List.mem_cons_self) hrest_t hdisj.1 hdisj.2
            (fun t ht => (List.mem_cons.mp ht).elim
              (fun h => h ▸ ⟨al.hrep_piv.treeNode, al.hrep_piv.structValid, al.hw_piv⟩)
              (fun hp => ⟨(hpair_mem t hp).1, (hpair_mem t hp).2.1, (hpair_mem t hp).2.2.1⟩))
            (by simp only [childT, List.map_cons, hpair_fst])
            (congrArg _ (rerootPairTasks_map_pair _ _ al.hpref_ev hrep_pref))
        rw [List.map_cons, hstep]
        have hfuel' : ((rest ++ childT).map fun t => t.blossom.treeSize).sum ≤ fuel := by
          simp only [List.map_append, List.sum_append, childT, List.map_cons, List.sum_cons,
            hpair_sum] at hfuel ⊢
          linarith [al.hsub_sum_le]
        obtain ⟨h2, hlen, hcongr, hres_t, hbd'⟩ := ih nodes' (rest ++ childT) hfuel'
          (fun t ht => ⟨(hnew_t t ht).1, (hnew_t t ht).2.1, (hnew_t t ht).2.2.1⟩) hnew_disj
          (flatNodesBounded_set_rot hbounds hid hnd al.hrep_al
            (by simpa [List.length_map] using al.rot_perm.length_eq) fun s hs =>
              (List.mem_append.mp (al.rotSlots_eq_append ▸ hs)).elim
                List.mem_of_mem_drop List.mem_of_mem_take)
        obtain ⟨hcongr', ht_nid_F, hsub_nid_perm⟩ := flatReroot_reassemble_node al hid hsub_nid
          hdisj_ch hchild_lt_nid hchild_sub_nid hdisj.1 hpair_fst hnew_t hsuff_disj_new hlen
          hcongr hres_t
          (rerootEvenPrefix_rep _ _ al.hpref_ev hrep_pref
            (fun s hs _ _ => by simp [al.hsub_size_lt s (List.mem_of_mem_take hs)])
            (fun t ht => ⟨(hres_t t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))).1,
              (hpair_mem t ht).2.1, (hpair_mem t ht).2.2.1⟩))
        exact ⟨h2, hlen.trans List.length_set, hcongr', fun t ht => (List.mem_cons.mp ht).elim
          (by rintro rfl; exact ⟨ht_nid_F, hsub_nid_perm⟩) fun hr =>
          ⟨(hres_t t (List.mem_append_left _ hr)).1,
            (hres_t t (List.mem_append_left _ hr)).2.trans
              (List.Perm.of_eq (hnew_t t (List.mem_append_left _ hr)).2.2.2)⟩, hbd'⟩

private theorem flatReroot_of_not_mem {nodes : List FlatNode} {n rootId : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n rootId b) (hb : b.StructValid)
    {target : Fin n} (hnot : target ∉ b.verts) :
    flatReroot nodes n rootId target.val = nodes ∧ b.reroot target = b := by
  have hlt : rootId < nodes.length := ht.id_lt
  have hstep0 : flatRerootStep n (nodes, [(rootId, target.val)]) = (nodes, []) ∧
      b.reroot target = b := by
    cases ht with
    | @leaf _ v hid hnd =>
      refine ⟨?_, by rw [Blossom.reroot]⟩
      simp only [flatRerootStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, hid, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hid, Option.getD_some, hnd]
    | @node _ weight head tail fslots hid hnd hlen_f hfields hchild _ =>
      have hidx_len : (head :: tail).findIdx (fun s => decide (target ∈ s.sub.verts)) =
          (head :: tail).length :=
        List.findIdx_eq_length.mpr fun s hs =>
          decide_eq_false fun hw => hnot (Blossom.mem_verts_node_iff.mpr ⟨s, hs, hw⟩)
      have hfidx : fslots.findIdx (fun s => (flatVerts nodes n s.child).contains target.val) =
          fslots.length := by
        rw [findIdx_flatVerts_eq (repSlot_of_node hb hlen_f hfields hchild) target, hidx_len,
          hlen_f]
      have hdrop_f : (if fslots.length % 2 == 0 then fslots else flatReverseRing fslots).drop
          (if fslots.length % 2 == 0 then fslots.length
            else if fslots.length < fslots.length then fslots.length - fslots.length
            else fslots.length) = [] := by
        split_ifs with hev hlt
        · simp
        · omega
        · simp only [List.drop_eq_nil_iff, flatReverseRing]
          split_ifs <;> simp
      have hdrop_b : (if (head :: tail).length % 2 = 0 then head :: tail
            else Blossom.reverseRing (head :: tail)).drop
          (if (head :: tail).length % 2 = 0 then (head :: tail).length
            else if (head :: tail).length < (head :: tail).length then
              (head :: tail).length - (head :: tail).length
            else (head :: tail).length) = [] := by
        split_ifs with hev hlt
        · simp
        · omega
        · simp [Blossom.length_reverseRing]
      refine ⟨?_, ?_⟩
      · simp only [flatRerootStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons, hid, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hid, Option.getD_some, hnd, flatRerootAt, hfidx, hdrop_f,
          List.isEmpty_nil]
      · rw [Blossom.reroot]
        dsimp only
        rw [hidx_len, hdrop_b]
  have h2n : 2 * n = (2 * n - 1) + 1 := by have := target.isLt; omega
  refine ⟨?_, hstep0.2⟩
  simp only [flatReroot, hlt, ↓reduceIte]
  rw [h2n, Function.iterate_succ_apply, hstep0.1,
    Function.iterate_fixed (show flatRerootStep n (nodes, []) = (nodes, []) from rfl)]

theorem flatReroot_spec {nodes : List FlatNode} {n W rootId : ℕ} {b : Blossom n}
    (ht : TreeNode nodes n rootId b) (hb : b.StructValid) (target : Fin n)
    (hbounds : ∀ nd ∈ nodes, nd.vert ≤ n ∧ nd.weight ≤ W ∧ nd.slots.length ≤ n ∧
      ∀ s ∈ nd.slots, s.child < nodes.length ∧ s.exitVert < n ∧ s.nextEntry < n) :
    let nodes' := flatReroot nodes n rootId target.val
    nodes'.length = nodes.length ∧
    (∀ k, k ∉ subIds nodes rootId → nodes'[k]? = nodes[k]?) ∧
    TreeNode nodes' n rootId (b.reroot target) ∧
    (subIds nodes' rootId).Perm (subIds nodes rootId) ∧
    (∀ nd ∈ nodes', nd.vert ≤ n ∧ nd.weight ≤ W ∧ nd.slots.length ≤ n ∧
      ∀ s ∈ nd.slots, s.child < nodes'.length ∧ s.exitVert < n ∧ s.nextEntry < n) := by
  by_cases htarg : target ∈ b.verts
  · have hfuel : (([⟨rootId, target, b⟩] : List (RerootTask n)).map
        fun t => t.blossom.treeSize).sum ≤ 2 * n := by
      simp only [List.map_singleton, List.sum_singleton]
      have h1 := Blossom.treeSize_le_two_mul_card hb
      have h2 : b.verts.card ≤ n := by simpa using Finset.card_le_univ b.verts
      omega
    have hspec := flatRerootStep_iter_spec (W := W) (2 * n) nodes [⟨rootId, target, b⟩] hfuel
      (fun t ht_m => by simp only [List.mem_singleton] at ht_m; subst ht_m; exact ⟨ht, hb, htarg⟩)
      (by simp) hbounds
    have hlt : rootId < nodes.length := ht.id_lt
    simp only [flatReroot, hlt, ↓reduceIte]
    exact ⟨hspec.2.1, fun k hk => hspec.2.2.1 k fun t ht_m => by
        simp only [List.mem_singleton] at ht_m; subst ht_m; exact hk,
      (hspec.2.2.2.1 _ List.mem_cons_self).1,
      (hspec.2.2.2.1 _ List.mem_cons_self).2,
      hspec.2.2.2.2⟩
  · obtain ⟨hflat, hrr⟩ := flatReroot_of_not_mem ht hb htarg
    exact ⟨by rw [hflat], fun _ _ => by rw [hflat], hflat.symm ▸ hrr.symm ▸ ht,
      hflat.symm ▸ .refl _, hflat.symm ▸ hbounds⟩

/-! ### Path augmentation simulation (`repState_augmentStep`) -/

private theorem flatEntryParentEdge_eq {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (k : ℕ) (t : Fin D.length) :
    flatEntryParentEdge fst.entries k t.val t.val =
      let p := (st.entries[k]?.bind ForestEntry.parentEdge).getD (t, t)
      (p.1.val, p.2.val) := by
  unfold flatEntryParentEdge
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : k < st.entries.length
  · have hkf : k < fst.entries.length := hrep.entries_len.symm ▸ hk
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkf, Option.getD_some,
      Option.bind_some]
    have hpar := (hrep.entries_rep k hk hkf).2.2
    rw [hpar]
    cases st.entries[k].parentEdge with
    | none => rfl
    | some e => rfl
  · have hkf : ¬ k < fst.entries.length := hrep.entries_len ▸ hk
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hk), List.getElem?_eq_none (Nat.le_of_not_lt hkf),
      Option.getD_none, Option.bind_none]
    rfl

/-- `flatAugmentPathData` simulates `PhaseState.augmentPathData` on any entry-index path `p`. -/
private theorem flatAugmentPathData_eq {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (t : Fin D.length) :
    ∀ p : List ℕ,
      let d := PhaseState.augmentPathData st.entries t p
      let fd := flatAugmentPathData fst.entries t.val p
      fd.reroots = d.reroots.map (fun q => (q.1, q.2.val)) ∧
      fd.oldMs = d.oldMs.map (fun e => (e.1.val, e.2.val)) ∧
      fd.newMs = d.newMs.map (fun e => (e.1.val, e.2.val))
  | [] => by simp [PhaseState.augmentPathData, flatAugmentPathData, flatAugmentPathDataAt]
  | [r] => by simp [PhaseState.augmentPathData, flatAugmentPathData, flatAugmentPathDataAt]
  | [r₀, r₁] => by simp [PhaseState.augmentPathData, flatAugmentPathData, flatAugmentPathDataAt]
  | r₀ :: r₁ :: r₂ :: rest => by
    have ih := flatAugmentPathData_eq hrep t (r₂ :: rest)
    set p := r₀ :: r₁ :: r₂ :: rest
    set p' := r₂ :: rest
    have hk_eq : (p.length - 1) / 2 = (p'.length - 1) / 2 + 1 := by
      simp only [p, p', List.length_cons]; omega
    have hpar1 := flatEntryParentEdge_eq hrep r₁ t
    have hpar2 := flatEntryParentEdge_eq hrep r₂ t
    have hr_shift : ∀ (f : ℕ → List (ℕ × ℕ)),
        ((List.range ((p'.length - 1) / 2 + 1)).flatMap f) =
        f 0 ++ (List.range ((p'.length - 1) / 2)).flatMap fun j => f (j + 1) := fun f => by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have hm_shift : ∀ (f : ℕ → ℕ × ℕ),
        ((List.range ((p'.length - 1) / 2 + 1)).map f) =
        f 0 :: (List.range ((p'.length - 1) / 2)).map fun j => f (j + 1) := fun f => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    have hget_shift : ∀ m, p.getD (m + 2) 0 = p'.getD m 0 := fun m => by
      simp [p, p']
    have htail_eq :
        (if p.isEmpty then ([] : List (ℕ × ℕ))
          else if p.length % 2 == 1 then [(p.getD (2 * ((p.length - 1) / 2)) 0, t.val)]
          else [(p.getD (2 * ((p.length - 1) / 2)) 0, t.val),
                (p.getD (2 * ((p.length - 1) / 2) + 1) 0, t.val)]) =
        (if p'.isEmpty then ([] : List (ℕ × ℕ))
          else if p'.length % 2 == 1 then [(p'.getD (2 * ((p'.length - 1) / 2)) 0, t.val)]
          else [(p'.getD (2 * ((p'.length - 1) / 2)) 0, t.val),
                (p'.getD (2 * ((p'.length - 1) / 2) + 1) 0, t.val)]) := by
      have hmod : p.length % 2 = p'.length % 2 := by simp only [p, p', List.length_cons]; omega
      have hne_p : p.isEmpty = false := rfl
      have hne_p' : p'.isEmpty = false := rfl
      simp only [hne_p, hne_p', Bool.false_eq_true, ↓reduceIte, hmod, hk_eq]
      split_ifs <;>
        simp only [show 2 * ((p'.length - 1) / 2 + 1) = 2 * ((p'.length - 1) / 2) + 2 by omega,
          hget_shift]
    have hmap_shift : ∀ c,
        (List.range ((p'.length - 1) / 2)).map (fun j =>
          flatEntryParentEdge fst.entries (p.getD (2 * (j + 1) + c) 0) t.val t.val) =
        (List.range ((p'.length - 1) / 2)).map (fun j =>
          flatEntryParentEdge fst.entries (p'.getD (2 * j + c) 0) t.val t.val) := fun c =>
      List.map_congr_left fun j _ => by
        rw [show 2 * (j + 1) + c = (2 * j + c) + 2 by omega, hget_shift]
    dsimp only [flatAugmentPathData, flatAugmentPathDataAt] at ih ⊢
    rw [hk_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [hr_shift, List.append_assoc, ← hk_eq, htail_eq]
      have hcongr : (List.range ((p'.length - 1) / 2)).flatMap (fun j =>
          let r0 := p.getD (2 * (j + 1)) 0
          let r1 := p.getD (2 * (j + 1) + 1) 0
          let ab := flatEntryParentEdge fst.entries r1 t.val t.val
          [(r0, ab.1), (r1, ab.2)]) =
          (List.range ((p'.length - 1) / 2)).flatMap (fun j =>
          let r0 := p'.getD (2 * j) 0
          let r1 := p'.getD (2 * j + 1) 0
          let ab := flatEntryParentEdge fst.entries r1 t.val t.val
          [(r0, ab.1), (r1, ab.2)]) := by
        refine List.flatMap_congr fun j _ => ?_
        have h1 : p.getD (2 * (j + 1)) 0 = p'.getD (2 * j) 0 := by
          rw [show 2 * (j + 1) = 2 * j + 2 by omega]
          exact hget_shift _
        have h2 : p.getD (2 * (j + 1) + 1) 0 = p'.getD (2 * j + 1) 0 := by
          rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega]
          exact hget_shift _
        simp only [h1, h2]
      rw [hcongr]
      simp only [Nat.mul_zero, Nat.zero_add, p, List.getD_cons_zero, List.getD_cons_succ,
        List.cons_append, List.nil_append, PhaseState.augmentPathData, List.map_cons]
      rw [ih.1, hpar1]
    · rw [hm_shift, hmap_shift 2]
      simp only [Nat.mul_zero, Nat.zero_add, p, List.getD_cons_succ, List.getD_cons_zero,
        PhaseState.augmentPathData, List.map_cons]
      rw [ih.2.1, hpar2]
    · rw [hm_shift, hmap_shift 1]
      simp only [Nat.mul_zero, Nat.zero_add, p, List.getD_cons_succ, List.getD_cons_zero,
        PhaseState.augmentPathData, List.map_cons]
      rw [ih.2.2, hpar1]

/-- Sequential in-place rerooting of disjoint top-level blossoms (`flatRerootAll`) simulates
rerooting each in-range entry targeted by `reroots` (and skips out-of-range indices). -/
private theorem flatRerootAll_spec {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) :
    ∀ (reroots : List (ℕ × Fin D.length)) (nodes : List FlatNode)
      (blos : Fin st.entries.length → Blossom D.length),
      (reroots.map Prod.fst).Nodup →
      (∀ (k : Fin st.entries.length),
        TreeNode nodes D.length (fst.entries[k.val]'(hrep.entries_len.symm ▸ k.isLt)).nodeId
          (blos k) ∧
        (blos k).StructValid ∧
        (subIds nodes (fst.entries[k.val]'(hrep.entries_len.symm ▸ k.isLt)).nodeId).Perm
          (subIds fst.nodes (fst.entries[k.val]'(hrep.entries_len.symm ▸ k.isLt)).nodeId)) →
      FlatNodesBounded nodes D.length
        (2 * Turing.MultiTapeTM.listMax (Turing.MultiTapeTM.listMax id) D) →
      let nodes' := flatRerootAll D.length fst.entries nodes
        (reroots.map fun q => (q.1, q.2.val))
      nodes'.length = nodes.length ∧
      (∀ (k : Fin st.entries.length),
        let b' := match reroots.find? fun q => q.1 == k.val with
          | some (_, targ) => (blos k).reroot targ
          | none => blos k
        TreeNode nodes' D.length (fst.entries[k.val]'(hrep.entries_len.symm ▸ k.isLt)).nodeId b' ∧
        (subIds nodes' (fst.entries[k.val]'(hrep.entries_len.symm ▸ k.isLt)).nodeId).Perm
          (subIds fst.nodes (fst.entries[k.val]'(hrep.entries_len.symm ▸ k.isLt)).nodeId)) ∧
      FlatNodesBounded nodes' D.length
        (2 * Turing.MultiTapeTM.listMax (Turing.MultiTapeTM.listMax id) D)
  | [], nodes, blos, _, htree, hbd => by
    simp only [List.map_nil, flatRerootAll, List.foldl_nil, List.find?_nil]
    exact ⟨trivial, fun k => ⟨(htree k).1, (htree k).2.2⟩, hbd⟩
  | (idx, targ) :: rest, nodes, blos, hnd, htree, hbd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hidx_lt : idx < st.entries.length
    · have hidx_f : idx < fst.entries.length := hrep.entries_len.symm ▸ hidx_lt
      set fe := fst.entries[idx]'hidx_f
      obtain ⟨ht_idx, hval_idx, hperm_idx⟩ := htree ⟨idx, hidx_lt⟩
      obtain ⟨hlen1, hcongr1, ht_rr, hperm_rr, hbd1⟩ :=
        flatReroot_spec ht_idx hval_idx targ hbd
      set nodes1 := flatReroot nodes D.length fe.nodeId targ.val
      let blos1 : Fin st.entries.length → Blossom D.length := fun k =>
        if k.val = idx then (blos k).reroot targ else blos k
      have htree1 : ∀ k : Fin st.entries.length,
          TreeNode nodes1 D.length (fst.entries[k.val]'(hrep.entries_len.symm ▸ k.isLt)).nodeId
            (blos1 k) ∧
          (blos1 k).StructValid ∧
          (subIds nodes1 (fst.entries[k.val]'(hrep.entries_len.symm ▸ k.isLt)).nodeId).Perm
            (subIds fst.nodes (fst.entries[k.val]'(hrep.entries_len.symm ▸ k.isLt)).nodeId) := by
        intro k
        by_cases hk : k.val = idx
        · have hkeq : k = ⟨idx, hidx_lt⟩ := Fin.ext hk
          subst hkeq
          simp only [blos1, ↓reduceIte]
          exact ⟨ht_rr, Blossom.structValid_reroot hval_idx targ, hperm_rr.trans hperm_idx⟩
        · simp only [blos1, hk, ↓reduceIte]
          obtain ⟨ht_k, hval_k, hperm_k⟩ := htree k
          have hdisj_ki : List.Disjoint
              (subIds nodes (fst.entries[k.val]'(hrep.entries_len.symm ▸ k.isLt)).nodeId)
              (subIds nodes fe.nodeId) := fun x hxk hxi =>
            hrep.entries_disj_of_ne (hrep.entries_len.symm ▸ k.isLt) hidx_f hk
              (hperm_k.subset hxk) (hperm_idx.subset hxi)
          have hc := ht_k.congr (nodes₂ := nodes1) fun x hx =>
            (hcongr1 x fun hxi => hdisj_ki hx hxi).symm
          exact ⟨hc.1, hval_k, (List.Perm.of_eq hc.2).trans hperm_k⟩
      have hstep : flatRerootAll D.length fst.entries nodes
          (((idx, targ) :: rest).map fun q => (q.1, q.2.val)) =
          flatRerootAll D.length fst.entries nodes1 (rest.map fun q => (q.1, q.2.val)) := by
        simp only [flatRerootAll, List.map_cons, List.foldl_cons, List.getElem?_eq_getElem hidx_f,
          Option.elim_some, fe, nodes1]
      obtain ⟨hlen2, htree2, hbd2⟩ :=
        flatRerootAll_spec hrep rest nodes1 blos1 hnd.2 htree1 hbd1
      rw [hstep]
      refine ⟨hlen2.trans hlen1, fun k => ?_, hbd2⟩
      have hk2 := htree2 k
      by_cases hk : k.val = idx
      · have hfind_none : rest.find? (fun q => q.1 == idx) = none :=
          List.find?_eq_none.mpr fun q hq hbeq =>
            hnd.1 (List.mem_map.mpr ⟨q, hq, beq_iff_eq.mp hbeq⟩)
        rw [List.find?_cons, beq_iff_eq.mpr hk.symm]
        simpa only [blos1, hk, ↓reduceIte, hfind_none] using hk2
      · rw [List.find?_cons, beq_false_of_ne (Ne.symm hk)]
        simpa only [blos1, hk, ↓reduceIte] using hk2
    · have hnone : fst.entries[idx]? = none :=
        List.getElem?_eq_none (Nat.le_of_not_lt (hrep.entries_len ▸ hidx_lt))
      have hstep : flatRerootAll D.length fst.entries nodes
          (((idx, targ) :: rest).map fun q => (q.1, q.2.val)) =
          flatRerootAll D.length fst.entries nodes (rest.map fun q => (q.1, q.2.val)) := by
        simp only [flatRerootAll, List.map_cons, List.foldl_cons, hnone, Option.elim_none]
      obtain ⟨hlen2, htree2, hbd2⟩ :=
        flatRerootAll_spec hrep rest nodes blos hnd.2 htree hbd
      rw [hstep]
      refine ⟨hlen2, fun k => ?_, hbd2⟩
      have hne : idx ≠ k.val := fun h => hidx_lt (h ▸ k.isLt)
      rw [List.find?_cons, beq_false_of_ne hne]
      exact htree2 k

/-- Entry-wise representation and subtree disjointness after rerooting entries along `reroots`
and resetting labels via `PhaseState.startPhase` against a new external matching `extMatch'`. -/
private theorem RepState.augment_entries_spec {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D)))
    (reroots : List (ℕ × Fin D.length)) (extMatch' : List (Fin D.length × Fin D.length))
    (nodes' : List FlatNode)
    (htree : ∀ (k : Fin st.entries.length),
      let b' := match reroots.find? fun q => q.1 == k.val with
        | some (_, targ) => st.entries[k.val].blossom.reroot targ
        | none => st.entries[k.val].blossom
      TreeNode nodes' D.length (fst.entries[k.val]'(hrep.entries_len.symm ▸ k.isLt)).nodeId b' ∧
      (subIds nodes' (fst.entries[k.val]'(hrep.entries_len.symm ▸ k.isLt)).nodeId).Perm
        (subIds fst.nodes (fst.entries[k.val]'(hrep.entries_len.symm ▸ k.isLt)).nodeId)) :
    let entries' : List (ForestEntry D.length) := st.entries.zipIdx.map fun p =>
      let b' := match reroots.find? fun q => q.1 == p.2 with
        | some (_, target) => p.1.blossom.reroot target
        | none => p.1.blossom
      ⟨b', .outer, none⟩
    let stEntries' :=
      (PhaseState.startPhase (PhaseState.mk st.vertexPot entries' extMatch')).entries
    let fext' := extMatch'.map fun e => (e.1.val, e.2.val)
    let matchedVerts := fext'.flatMap fun e => [e.1, e.2]
    let fEntries' := fst.entries.map fun fe =>
      ⟨fe.nodeId, if matchedVerts.contains (flatBase nodes' D.length fe.nodeId) then 2 else 0,
        none⟩
    fEntries'.length = stEntries'.length ∧
    (∀ (k : ℕ) (hk₁ : k < stEntries'.length) (hk₂ : k < fEntries'.length),
      RepEntry nodes' D.length (stEntries'[k]'hk₁) (fEntries'[k]'hk₂)) ∧
    (fEntries'.map fun fe => subIds nodes' fe.nodeId).Pairwise List.Disjoint := by
  intro entries' stEntries' fext' matchedVerts fEntries'
  have hlen : fEntries'.length = stEntries'.length := by
    simp [fEntries', stEntries', PhaseState.startPhase, entries', hrep.entries_len]
  refine ⟨hlen, fun k hk₁ hk₂ => ?_, ?_⟩
  · have hk_st : k < st.entries.length := by
      simpa [stEntries', PhaseState.startPhase, entries'] using hk₁
    have hk_f : k < fst.entries.length := hrep.entries_len.symm ▸ hk_st
    obtain ⟨ht_k, _⟩ := htree ⟨k, hk_st⟩
    set b' := match reroots.find? fun q => q.1 == k with
      | some (_, targ) => st.entries[k].blossom.reroot targ
      | none => st.entries[k].blossom
    have hb'_val : b'.StructValid := by
      dsimp only [b']
      cases reroots.find? fun q => q.1 == k with
      | none => exact hv.entry_structValid (List.getElem_mem hk_st)
      | some q =>
        exact Blossom.structValid_reroot (hv.entry_structValid (List.getElem_mem hk_st)) q.2
    have hmem_ep : matchedVerts.contains b'.base.val = decide (b'.base ∈ endpoints extMatch') := by
      change ((extMatch'.map fun e => (e.1.val, e.2.val)).flatMap fun e =>
        [e.1, e.2]).contains b'.base.val = _
      have hflat_ep : ∀ M : List (Fin D.length × Fin D.length),
          ((M.map fun e => (e.1.val, e.2.val)).flatMap fun e => [e.1, e.2]) =
          (endpoints M).map Fin.val := fun M => by
        induction M with
        | nil => rfl
        | cons e _ ih => simp [endpoints, ih]
      rw [hflat_ep]
      exact Bool.eq_iff_iff.mpr (by simp [Fin.val_inj])
    have hst_e : stEntries'[k]'hk₁ =
        ⟨b', if b'.base ∈ endpoints extMatch' then .free else .outer, none⟩ := by
      simp only [stEntries', PhaseState.startPhase, entries', List.getElem_map,
        List.getElem_zipIdx, Nat.zero_add, ForestEntry.mk.injEq, and_true]
      dsimp only [b']
      refine ⟨?_, ?_⟩
      · cases reroots.find? fun x => x.1 == k <;> rfl
      · apply if_congr _ rfl rfl
        cases reroots.find? fun x => x.1 == k <;> exact Iff.rfl
    have hfst_e : fEntries'[k]'hk₂ =
        ⟨(fst.entries[k]'hk_f).nodeId,
          if matchedVerts.contains (flatBase nodes' D.length (fst.entries[k]'hk_f).nodeId)
          then 2 else 0, none⟩ := by
      simp only [fEntries', List.getElem_map]
    rw [hst_e, hfst_e, ht_k.flatBase_eq_base hb'_val, hmem_ep]
    by_cases hbm : b'.base ∈ endpoints extMatch' <;>
      simp only [hbm, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true] <;>
      exact ⟨ht_k, rfl, rfl⟩
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_map, fEntries'] at ha hb
    simp only [List.getElem_map, fEntries']
    exact fun x hxa hxb =>
      hrep.entries_disj_of_ne ha hb (Nat.ne_of_lt hab)
        ((htree ⟨a, hrep.entries_len ▸ ha⟩).2.subset hxa)
        ((htree ⟨b, hrep.entries_len ▸ hb⟩).2.subset hxb)

private theorem augmentPathData_reroots_map_fst {n : ℕ} (entries : List (ForestEntry n))
    (t : Fin n) : ∀ p : List ℕ, (PhaseState.augmentPathData entries t p).reroots.map Prod.fst = p
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: _ :: r₂ :: rest => by
    simp only [PhaseState.augmentPathData, List.map_cons,
      augmentPathData_reroots_map_fst entries t (r₂ :: rest)]

private theorem flatRootPath_of_ge {nodes : List FlatNode} {entries : List FlatEntry} {n i : ℕ}
    (hge : entries.length ≤ i) : flatRootPath nodes entries n i = [i] := by
  have hfix : flatAncestorsStep nodes entries n [i] = [i] := by
    simp only [flatAncestorsStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none,
      defaultFlatEntry, Option.elim_none]
  exact Function.iterate_fixed hfix _

private theorem flatRootPath_cases {D : List (List ℕ)} {st : PhaseState D.length}
    {fst : FlatPhaseState} (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D)))
    (i : ℕ) :
    (i < st.entries.length ∧
      flatRootPath fst.nodes fst.entries D.length i = PhaseState.rootPath st.entries i) ∨
    (st.entries.length ≤ i ∧ PhaseState.rootPath st.entries i = [] ∧
      flatRootPath fst.nodes fst.entries D.length i = [i]) := by
  by_cases hi : i < st.entries.length
  · exact Or.inl ⟨hi, flatRootPath_eq hrep hv hi⟩
  · have hge : st.entries.length ≤ i := Nat.le_of_not_lt hi
    exact Or.inr ⟨hge, PhaseState.rootPath_eq_nil_of_ge hge,
      flatRootPath_of_ge (hrep.entries_len ▸ hge)⟩

theorem repState_augmentStep {D : List (List ℕ)} {st : PhaseState D.length} {fst : FlatPhaseState}
    (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D)))
    {i₁ i₂ : ℕ}
    (hne_head : (PhaseState.rootPath st.entries i₁).head? ≠
      (PhaseState.rootPath st.entries i₂).head?)
    (u v : Fin D.length) :
    RepState D (st.augmentStep i₁ i₂ u v) (flatAugmentStep D.length fst i₁ i₂ u.val v.val) ∧
    (flatAugmentStep D.length fst i₁ i₂ u.val v.val).nodes.length = fst.nodes.length := by
  set p₁ := PhaseState.rootPath st.entries i₁
  set p₂ := PhaseState.rootPath st.entries i₂
  set fp₁ := flatRootPath fst.nodes fst.entries D.length i₁
  set fp₂ := flatRootPath fst.nodes fst.entries D.length i₂
  have hfp_nd : ∀ i, (flatRootPath fst.nodes fst.entries D.length i).Nodup := fun i =>
    (flatRootPath_cases hrep hv i).elim
      (fun ⟨_, h⟩ => h.symm ▸ (PhaseState.rootPath_pairwise_lt st.entries i).imp Nat.ne_of_lt)
      (fun ⟨_, _, h⟩ => by simp [h])
  have hfp_disj : List.Disjoint fp₁ fp₂ := fun a ha hb => by
    dsimp only [fp₁, fp₂] at ha hb
    rcases flatRootPath_cases hrep hv i₁ with ⟨_, h1⟩ | ⟨hge1, hp1, h1⟩ <;>
      rcases flatRootPath_cases hrep hv i₂ with ⟨_, h2⟩ | ⟨hge2, hp2, h2⟩
    · exact PhaseState.rootPath_disjoint_of_ne_head hne_head (h1 ▸ ha) (h2 ▸ hb)
    · have hlt := PhaseState.rootPath_lt_len st.entries i₁ a (h1 ▸ ha)
      have ha2 : a = i₂ := List.mem_singleton.mp (h2 ▸ hb)
      omega
    · have hlt := PhaseState.rootPath_lt_len st.entries i₂ a (h2 ▸ hb)
      have ha1 : a = i₁ := List.mem_singleton.mp (h1 ▸ ha)
      omega
    · exact hne_head (by simp [p₁, p₂, hp1, hp2])
  have hdata_edges : ∀ i t,
      let fp := flatRootPath fst.nodes fst.entries D.length i
      let p := PhaseState.rootPath st.entries i
      (PhaseState.augmentPathData st.entries t fp).oldMs =
        (PhaseState.augmentPathData st.entries t p).oldMs ∧
      (PhaseState.augmentPathData st.entries t fp).newMs =
        (PhaseState.augmentPathData st.entries t p).newMs ∧
      ∀ k < st.entries.length,
        (PhaseState.augmentPathData st.entries t fp).reroots.find? (fun q => q.1 == k) =
        (PhaseState.augmentPathData st.entries t p).reroots.find? (fun q => q.1 == k) :=
    fun i t => (flatRootPath_cases hrep hv i).elim (fun ⟨_, h⟩ => by simp [h])
      fun ⟨hge, hp, h⟩ => by
      simp only [h, hp, PhaseState.augmentPathData, true_and]
      intro k hk
      rw [List.find?_cons, beq_false_of_ne (by omega)]
  set d₁ := PhaseState.augmentPathData st.entries u p₁
  set d₂ := PhaseState.augmentPathData st.entries v p₂
  set ed₁ := PhaseState.augmentPathData st.entries u fp₁
  set ed₂ := PhaseState.augmentPathData st.entries v fp₂
  set reroots := d₁.reroots ++ d₂.reroots
  set effReroots := ed₁.reroots ++ ed₂.reroots
  have hd1_eq := flatAugmentPathData_eq hrep u fp₁
  have hd2_eq := flatAugmentPathData_eq hrep v fp₂
  have hrr_nd : (effReroots.map Prod.fst).Nodup := by
    rw [List.map_append, augmentPathData_reroots_map_fst, augmentPathData_reroots_map_fst,
      List.nodup_append]
    exact ⟨hfp_nd i₁, hfp_nd i₂, fun a ha b hb hab => hfp_disj ha (hab ▸ hb)⟩
  have hrr_all := flatRerootAll_spec hrep effReroots fst.nodes (fun k => st.entries[k.val].blossom)
    hrr_nd (fun k => ⟨(hrep.entries_rep k.val k.isLt (hrep.entries_len.symm ▸ k.isLt)).1,
      hv.entry_structValid (List.getElem_mem k.isLt), .refl _⟩) hrep.nodes_bounds
  have hfind_eff : ∀ k : Fin st.entries.length,
      effReroots.find? (fun q => q.1 == k.val) = reroots.find? (fun q => q.1 == k.val) :=
    fun k => by
      simp only [effReroots, reroots, ed₁, ed₂, d₁, d₂, fp₁, fp₂, p₁, p₂, List.find?_append,
        (hdata_edges i₁ u).2.2 k.val k.isLt, (hdata_edges i₂ v).2.2 k.val k.isLt]
  set nodes' := flatRerootAll D.length fst.entries fst.nodes
    (effReroots.map fun q => (q.1, q.2.val))
  set extMatch' := (u, v) :: (d₁.newMs ++ d₂.newMs) ++
    removeMatchingEdges st.extMatch (d₁.oldMs ++ d₂.oldMs)
  have hnodes'_eq : (flatAugmentStep D.length fst i₁ i₂ u.val v.val).nodes = nodes' := by
    simp only [flatAugmentStep, hd1_eq.1, hd2_eq.1, ← List.map_append, nodes', effReroots,
      ed₁, ed₂, fp₁, fp₂]
  have hext'_eq : (flatAugmentStep D.length fst i₁ i₂ u.val v.val).extMatch =
      extMatch'.map fun e => (e.1.val, e.2.val) := by
    dsimp only [flatAugmentStep]
    rw [hd1_eq.2.1, hd2_eq.2.1, hd1_eq.2.2, hd2_eq.2.2, (hdata_edges i₁ u).1,
      (hdata_edges i₂ v).1, (hdata_edges i₁ u).2.1, (hdata_edges i₂ v).2.1, hrep.extMatch_eq,
      ← List.map_append, ← List.map_append, removeMatchingEdges_map_val]
    simp only [extMatch', d₁, d₂, p₁, p₂, List.map_cons, List.map_append]
  obtain ⟨hent_len, hent_rep, hdisj'⟩ := hrep.augment_entries_spec hv reroots extMatch' nodes'
    (fun k => hfind_eff k ▸ hrr_all.2.1 k)
  have hst_eq : st.augmentStep i₁ i₂ u v = PhaseState.startPhase (PhaseState.mk st.vertexPot
      (st.entries.zipIdx.map fun p =>
        let b' := match reroots.find? fun q => q.1 == p.2 with
          | some (_, target) => p.1.blossom.reroot target | none => p.1.blossom
        ⟨b', .outer, none⟩) extMatch') := by
    simp only [PhaseState.augmentStep, extMatch']
    congr 2
    exact List.map_congr_left fun p _ => by cases reroots.find? fun q => q.1 == p.2 <;> rfl
  have hfe_eq : (flatAugmentStep D.length fst i₁ i₂ u.val v.val).entries =
      fst.entries.map fun fe =>
        ⟨fe.nodeId,
          if ((extMatch'.map fun e => (e.1.val, e.2.val)).flatMap fun e => [e.1, e.2]).contains
            (flatBase nodes' D.length fe.nodeId) then 2 else 0, none⟩ := by
    rw [← hnodes'_eq, ← hext'_eq]
    rfl
  exact ⟨⟨hrep.vertexPot_len, hrep.vertexPot_eq, hst_eq ▸ hfe_eq ▸ hent_len,
      fun k hk₁ hk₂ => by
        rw [hnodes'_eq]
        simpa only [hst_eq, hfe_eq] using hent_rep k (hst_eq ▸ hk₁) (hfe_eq ▸ hk₂),
      by rw [hnodes'_eq, hfe_eq]; exact hdisj', hext'_eq, hnodes'_eq.symm ▸ hrr_all.2.2⟩,
    hnodes'_eq.symm ▸ hrr_all.1⟩

/-! ### Full phase step simulation (`repState_phaseStep`) -/

private theorem flatExpandStep_nodes (n : ℕ) (fst : FlatPhaseState) (idx : ℕ) :
    (flatExpandStep n fst idx).nodes = fst.nodes := by
  unfold flatExpandStep
  cases fst.entries[idx]? with
  | none => rfl
  | some fe =>
    dsimp only [Option.elim_some]
    split_ifs
    · cases fe.parentEdge <;> rfl
    · cases fe.parentEdge <;> rfl
    · rfl

theorem repState_phaseStep {D : List (List ℕ)} {st : PhaseState D.length} {fst : FlatPhaseState}
    (hrep : RepState D st fst) (hv : st.Valid (symmCost (finDist D))) :
    let res := st.phaseStep (symmCost (finDist D))
    let fres := flatPhaseStep D fst
    fres.2 = res.2 ∧ RepState D res.1 fres.1 ∧ fres.1.nodes.length ≤ fst.nodes.length + 1 := by
  have hsym : ∀ a b : Fin D.length, symmCost (finDist D) a b = symmCost (finDist D) b a :=
    fun a b => symmCost_symm (finDist D) a b
  dsimp only [PhaseState.phaseStep, flatPhaseStep]
  rw [flatFindExpandIdx_eq hrep]
  cases hexp_idx : st.findExpandIdx with
  | some idx =>
    simp only [Option.elim_some]
    exact ⟨trivial, repState_expandStep hrep (fun _ h => hv.entry_structValid h) idx,
      by rw [flatExpandStep_nodes]; omega⟩
  | none =>
    simp only [Option.elim_none]
    have hval : ∀ fe ∈ st.entries, fe.blossom.StructValid := fun _ h => hv.entry_structValid h
    rw [flatFindTightOuterOuter_eq hrep hval]
    cases hoo : st.findTightOuterOuter (symmCost (finDist D)) with
    | some q =>
      rcases q with ⟨i₁, i₂, u, v⟩
      simp only [Option.map_some, Option.elim_some]
      have hmem := List.mem_of_find?_eq_some hoo
      obtain ⟨hi₁, hi₂, ho₁, ho₂, hne, hu, hv_m⟩ :=
        (PhaseState.mem_outerOuterCandidates_iff st _).mp hmem
      dsimp only at hi₁ hi₂ ho₁ ho₂ hne hu hv_m ⊢
      have hp1 := flatRootPath_eq hrep hv hi₁
      have hp2 := flatRootPath_eq hrep hv hi₂
      obtain ⟨hs₁, _, _⟩ := PhaseState.rootPath_outer_spec hv hi₁ ho₁
      obtain ⟨hs₂, _, _⟩ := PhaseState.rootPath_outer_spec hv hi₂ ho₂
      obtain ⟨a₁, t₁, ha₁⟩ := List.exists_cons_of_ne_nil hs₁.nonempty
      obtain ⟨a₂, t₂, ha₂⟩ := List.exists_cons_of_ne_nil hs₂.nonempty
      rw [hp1, hp2]
      by_cases hsame : (PhaseState.rootPath st.entries i₁).head? =
          (PhaseState.rootPath st.entries i₂).head?
      · have ha_eq : a₁ = a₂ := Option.some.inj (by simpa [ha₁, ha₂] using hsame)
        have hcond : ((PhaseState.rootPath st.entries i₁).headD 0 ==
            (PhaseState.rootPath st.entries i₂).headD 0) = true := by
          simp [ha₁, ha₂, ha_eq]
        simp only [hsame, beq_self_eq_true, hcond, ↓reduceIte]
        obtain ⟨hr_c, hlen_c⟩ := repState_contractStep hrep hv hi₁ hi₂ u v
        exact ⟨trivial, hr_c, hlen_c⟩
      · have ha_ne : a₁ ≠ a₂ := fun h => hsame (by simp [ha₁, ha₂, h])
        have hcond : ((PhaseState.rootPath st.entries i₁).headD 0 ==
            (PhaseState.rootPath st.entries i₂).headD 0) = false := by
          simp [ha₁, ha₂, ha_ne]
        simp only [beq_eq_false_iff_ne.mpr hsame, hcond, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hr_a, hlen_a⟩ := repState_augmentStep hrep hv hsame u v
        exact ⟨trivial, hr_a, by omega⟩
    | none =>
      simp only [Option.map_none, Option.elim_none]
      have hof_rel := flatFindTightOuterFree_spec hrep hval
      cases hof : st.findTightOuterFree (symmCost (finDist D)) with
      | some q =>
        rw [hof] at hof_rel
        cases hff : flatFindTightOuterFree D fst with
        | none =>
          rw [hff] at hof_rel
          cases hof_rel
        | some fq =>
          rw [hff] at hof_rel
          cases hof_rel with
          | some hcand =>
            rcases q with ⟨u, v, y, z⟩
            obtain ⟨hu_eq, hv_eq, ⟨iy, hy₁, hy₂, hyeq, hfyeq⟩,
              ⟨iz, hz₁, hz₂, hzeq, hfzeq⟩⟩ := hcand
            simp only [Option.elim_some, hu_eq, hv_eq]
            have hmem := List.mem_of_find?_eq_some hof
            obtain ⟨_, _, _, _, _, _, _, _, _, hpm⟩ :=
              PhaseState.mem_outerFreeCandidates_spec hv hmem
            have hyz : y ≠ z := fun h => hpm.ne hv.extNodup (h ▸ rfl)
            exact ⟨trivial, repState_growStep hrep hval hy₁ hy₂ hyeq hfyeq hz₁ hz₂ hzeq hfzeq hyz,
              by simp [flatGrowStep]⟩
      | none =>
        rw [hof] at hof_rel
        cases hff : flatFindTightOuterFree D fst with
        | some fq =>
          rw [hff] at hof_rel
          cases hof_rel
        | none =>
          simp only [Option.elim_none]
          rw [flatComputeDualDelta_eq hrep hval]
          exact ⟨trivial,
            repState_dualStep hrep (PhaseState.dualStep_valid_of_computeDualDelta hv hsym),
            by simp [flatDualStep]⟩

end Cslib.Complexity.Matching
